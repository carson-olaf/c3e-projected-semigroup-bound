#!/usr/bin/env python3
"""
Generate kernel-checked Lean 4 certificate chunks (`C3eRecord/CertChunks/Chunk00..15.lean`)
and `C3eRecord/CertData.lean` from `seat1_astra_max/cert_C3e.json`.

Every generated Lean module uses ONLY pure kernel `rfl` (ZERO `native_decide`, ZERO `sorry`).
"""
import json
import os
import re
from pathlib import Path

LEAN_ROOT = Path(__file__).resolve().parent
REPO_ROOT = LEAN_ROOT.parent.parent
CERT_PATH = REPO_ROOT / "certificate" / "cert_C3e.json"
FIXED_POINT_PATH = LEAN_ROOT / "C3eRecord" / "FixedPoint.lean"
CHUNKS_DIR = LEAN_ROOT / "C3eRecord" / "CertChunks"
CERT_DATA_PATH = LEAN_ROOT / "C3eRecord" / "CertData.lean"

FP = 1 << 96
S_SCALE = 1 << 64
BOT_SCALE = 1 << 40
NUM_CHUNKS = 16


def fp_mul_hi(a: int, b: int) -> int:
    return (a * b + FP - 1) // FP


def load_utable() -> list[int]:
    src = FIXED_POINT_PATH.read_text()
    m = re.search(r"def uTable : List Nat := \[(.*?)\]", src, re.S)
    assert m is not None
    u = [int(x.strip()) for x in m.group(1).split(",") if x.strip()]
    assert len(u) == 64
    return u


def build_fast_exp(uTable: list[int]):
    nibs = []
    for k in range(6):
        step = uTable[4 * k + 3]
        tbl = [FP]
        for _ in range(15):
            tbl.append(fp_mul_hi(tbl[-1], step))
        nibs.append(tbl)
    delta24 = uTable[23] - FP

    def fp_exp2_hi_fast(E: int) -> int:
        q = E // S_SCALE
        rem = E % S_SCALE
        top = rem // BOT_SCALE
        bot = rem % BOT_SCALE
        n0 = top // 1048576
        n1 = (top // 65536) % 16
        n2 = (top // 4096) % 16
        n3 = (top // 256) % 16
        n4 = (top // 16) % 16
        n5 = top % 16
        fb = FP + (bot * delta24 + (BOT_SCALE - 1)) // BOT_SCALE
        p01 = fp_mul_hi(nibs[0][n0], nibs[1][n1])
        p23 = fp_mul_hi(nibs[2][n2], nibs[3][n3])
        p45 = fp_mul_hi(nibs[4][n4], nibs[5][n5])
        p03 = fp_mul_hi(p01, p23)
        p4b = fp_mul_hi(p45, fb)
        return fp_mul_hi(p03, p4b) * (1 << q)

    return fp_exp2_hi_fast


def in_s(n: int) -> bool:
    return n not in (1, 2, 3, 6, 7, 11)


def find_st(m: int, w_val: int) -> tuple[int, int]:
    u0 = (72 - (m % 72)) % 72
    for j in range(6):
        s = u0 + 72 * j
        if 71 * s > m:
            break
        t = (m - 71 * s) // 72
        if in_s(s) and in_s(t) and 71 * s + 72 * t == m and 2215 * s + 2216 * t == w_val:
            return (s, t)
    raise ValueError(f"No semigroup witness for m={m}, w={w_val}")


def max_exp(cnt: int, N: int, fp_exp2_hi_fast) -> int:
    lo, hi = 0, 82 * S_SCALE
    target = N * FP
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if cnt * fp_exp2_hi_fast(mid) <= target:
            lo = mid
        else:
            hi = mid - 1
    assert cnt * fp_exp2_hi_fast(lo) <= target
    return lo


def term_expr(t: tuple[int, int, int, int, int, int, int]) -> str:
    d, sa, ta, sb, tb, nd, Ed = t
    return f"(.leaf ⟨{d}, {sa}, {ta}, {sb}, {tb}, {nd}, {Ed}⟩)"


def build_tree_expr(items: list[tuple[int, int, int, int, int, int, int]]) -> str:
    if len(items) == 1:
        return term_expr(items[0])
    m = len(items) // 2
    return f"(.node {build_tree_expr(items[:m])} {build_tree_expr(items[m:])})"


def combine_names(names: list[str]) -> str:
    if len(names) == 1:
        return names[0]
    m = len(names) // 2
    return f"(.node {combine_names(names[:m])} {combine_names(names[m:])})"


def summarize(items: list[tuple[int, int, int, int, int, int, int]]):
    sum_nd = 0
    sum_cost = 0
    sum_nd_ed = 0
    for d, sa, ta, sb, tb, nd, Ed in items:
        ca = 2215 * sa + 2216 * ta
        cb = 2215 * sb + 2216 * tb
        sum_nd += nd
        sum_cost += nd * (ca + cb)
        sum_nd_ed += nd * Ed
    return {
        "len": len(items),
        "minD": items[0][0],
        "maxD": items[-1][0],
        "sumNd": sum_nd,
        "sumCost": sum_cost,
        "sumNdEd": sum_nd_ed,
    }


def main():
    uTable = load_utable()
    fp_exp2_hi_fast = build_fast_exp(uTable)

    cert = json.loads(CERT_PATH.read_text())
    N = cert["N"]
    L = 16933370200635035117298054925
    assert N == 10**24

    st_map = {m: find_st(m, w) for m, w in zip(cert["M"], cert["w"])}

    pos_raw = []
    zero_term = None
    neg_map = {}
    for entry in cert["diff_terms"]:
        d, a, b, cnt = entry["d"], entry["a"], entry["b"], entry["count"]
        if d == 0:
            assert zero_term is None and a == b == 0
            zero_term = cnt
        elif d > 0:
            pos_raw.append((d, a, b, cnt))
        else:
            neg_map[-d] = (a, b, cnt)

    assert zero_term is not None
    pos_raw.sort(key=lambda x: x[0])
    assert len(pos_raw) == 13098
    for d, a, b, cnt in pos_raw:
        assert neg_map[d] == (b, a, cnt)

    E0 = max_exp(zero_term, N, fp_exp2_hi_fast)
    pos_terms: list[tuple[int, int, int, int, int, int, int]] = []
    for d, a, b, cnt in pos_raw:
        sa, ta = st_map[a]
        sb, tb = st_map[b]
        Ed = max_exp(cnt, N, fp_exp2_hi_fast)
        pos_terms.append((d, sa, ta, sb, tb, cnt, Ed))

    CHUNKS_DIR.mkdir(parents=True, exist_ok=True)
    chunk_size = (len(pos_terms) + NUM_CHUNKS - 1) // NUM_CHUNKS
    chunk_summaries = []

    for c_idx in range(NUM_CHUNKS):
        lo = c_idx * chunk_size
        hi = min(len(pos_terms), (c_idx + 1) * chunk_size)
        chunk = pos_terms[lo:hi]
        s = summarize(chunk)
        chunk_summaries.append(s)

        # Break chunk into ~16 leaf-groups of ~52 terms each for compact AST
        group_size = 52
        groups = [chunk[i : i + group_size] for i in range(0, len(chunk), group_size)]
        tag = f"{c_idx:02d}"
        lines = [
            "module",
            "",
            "/-",
            f"  C3eRecord.CertChunks.Chunk{tag}",
            f"  Positive difference terms [{lo}..{hi - 1}] ({len(chunk)} terms), d ∈ [{s['minD']}..{s['maxD']}].",
            "  Kernel-verified by `rfl` (zero `native_decide`, zero `sorry`).",
            "-/",
            "",
            "public import C3eRecord.CertTypes",
            "",
            "@[expose] public section",
            "",
            "namespace C3eRecord",
            "",
        ]
        sub_names = []
        for g_idx, grp in enumerate(groups):
            gname = f"chunk{tag}_g{g_idx}"
            sub_names.append(gname)
            lines.append(f"def {gname} : TermTree := {build_tree_expr(grp)}")
        lines.append("")
        lines.append(f"def chunkTree{tag} : TermTree := {combine_names(sub_names)}")
        lines.append("")
        lines.append(f"def chunkSummary{tag} : ChunkSummary :=")
        lines.append(
            f"  {{ ok := true, len := {s['len']}, minD := {s['minD']}, maxD := {s['maxD']}, "
            f"sumNd := {s['sumNd']}, sumCost := {s['sumCost']}, sumNdEd := {s['sumNdEd']} }}"
        )
        lines.append("")
        lines.append(f"theorem chunkEval{tag} : evalTree chunkTree{tag} = chunkSummary{tag} := rfl")
        lines.append("")
        lines.append("end C3eRecord")
        (CHUNKS_DIR / f"Chunk{tag}.lean").write_text("\n".join(lines) + "\n")

    # Emit CertData.lean combining all 16 chunks + zero term + final exponent check
    total_pos_len = sum(s["len"] for s in chunk_summaries)
    total_pos_nd = sum(s["sumNd"] for s in chunk_summaries)
    total_pos_cost = sum(s["sumCost"] for s in chunk_summaries)
    total_pos_nd_ed = sum(s["sumNdEd"] for s in chunk_summaries)

    assert total_pos_len == 13098
    assert zero_term + 2 * total_pos_nd == N
    assert total_pos_cost == L

    k = 2 * total_pos_len + 1
    total_sum_nE = zero_term * E0 + 2 * total_pos_nd_ed
    assert k == 26197

    imports = "\n".join(f"public import C3eRecord.CertChunks.Chunk{i:02d}" for i in range(NUM_CHUNKS))
    tree_names = [f"chunkTree{i:02d}" for i in range(NUM_CHUNKS)]
    rw_list = ", ".join(f"chunkEval{i:02d}" for i in range(NUM_CHUNKS))

    cert_data = f"""module

/-
  C3eRecord.CertData
  ==================
  Aggregates the 16 kernel-checked chunks (`13,098` positive symmetric terms)
  together with the zero term (`d = 0`), proving exact count `N = 10^24`,
  exact cost `L_a = L_b = L`, `k = 26,197` distinct differences, and the final
  pure-`Nat` exponent inequality `C_3e > 1.2725583638973`.
  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/
public import C3eRecord.CertTypes
{imports}

@[expose] public section

namespace C3eRecord

def K_POS : Nat := {total_pos_len}
def K_ALL : Nat := {k}

def n0 : Nat := {zero_term}
def E0 : Nat := {E0}

def allPosTree : TermTree := {combine_names(tree_names)}

def allPosSummary : ChunkSummary :=
  {{ ok := true
    len := {total_pos_len}
    minD := {chunk_summaries[0]['minD']}
    maxD := {chunk_summaries[-1]['maxD']}
    sumNd := {total_pos_nd}
    sumCost := {total_pos_cost}
    sumNdEd := {total_pos_nd_ed} }}

theorem allPosTree_eval : evalTree allPosTree = allPosSummary := by
  unfold allPosTree
  simp only [evalTree, {rw_list}]
  rfl

theorem allPosTree_ok : (evalTree allPosTree).ok = true := by
  rw [allPosTree_eval]; rfl

theorem allPosTree_size : allPosTree.size = K_POS := by
  rw [TermTree.size_eq_len, allPosTree_eval]; rfl

theorem zero_term_pos : 0 < n0 := by decide
theorem zero_term_exp_ok : n0 * fpExp2HiFast E0 ≤ N * FP := by decide

theorem total_count_eq : n0 + 2 * (evalTree allPosTree).sumNd = N := by
  rw [allPosTree_eval]; rfl

theorem total_cost_eq : (evalTree allPosTree).sumCost = L := by
  rw [allPosTree_eval]; rfl

def TOTAL_SUM_NE : Nat := {total_sum_nE}

theorem total_sum_nE_eq : n0 * E0 + 2 * (evalTree allPosTree).sumNdEd = TOTAL_SUM_NE := by
  rw [allPosTree_eval]; rfl

/-- Pure-`Nat` type-counting overhead: `(N + 1) ≤ 2^80`. -/
theorem N_succ_le_pow2_80 : N + 1 ≤ 2 ^ 80 := by decide

/-- Exact final exponent comparison proving `C_3e > 12725583638973 / 10^13 = 1.2725583638973`. -/
def NUM_EXP : Nat := TOTAL_SUM_NE - 80 * K_ALL * S_SCALE
def DEN_EXP : Nat := 2 * L * E_y + N * E_Z

theorem total_sum_nE_ge_overhead : 80 * K_ALL * S_SCALE ≤ TOTAL_SUM_NE := by decide

theorem final_exp_ineq_14 :
    10000000000000 * NUM_EXP > 12725583638973 * DEN_EXP := by decide

theorem final_exp_ineq_12 :
    100000000000 * NUM_EXP > 127255836389 * DEN_EXP := by decide

end C3eRecord
"""
    CERT_DATA_PATH.write_text(cert_data)
    print(f"Generated {NUM_CHUNKS} chunk modules and {CERT_DATA_PATH}")
    print(f"  K_POS = {total_pos_len}, K_ALL = {k}, TOTAL_SUM_NE = {total_sum_nE}")


if __name__ == "__main__":
    main()
