#!/usr/bin/env python3
"""Red/mutation controls, exhaustive w+ cross-check and brute-force toy checks for C_3e."""
import copy
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay_c3e_stdlib as R

CERT = Path(__file__).resolve().parents[1] / "certificate" / "cert_C3e.json"


def run(cert, **kw):
    try:
        out = R.certify(cert, verbose=False, **kw)
        return {"valid": True, "bound": out["certified_lower_bound_floor"],
                "beats_limit": out["beats_limit_threshold"]}
    except (R.CertError, ValueError, KeyError) as e:
        return {"valid": False, "reason": str(e)}


def term_index(cert, d):
    return next(i for i, t in enumerate(cert["diff_terms"]) if t["d"] == d)


def mutations(base):
    out = []

    c = copy.deepcopy(base)
    c["diff_terms"][term_index(c, 1)]["a"] = 648
    out.append(("R1 witness a-b != d", c, "reject"))

    c = copy.deepcopy(base)
    t = c["diff_terms"][term_index(c, 1)]
    t["a"], t["b"] = 1, 0
    out.append(("R2 witness digit 1 not in M", c, "reject"))

    c = copy.deepcopy(base)
    t = copy.deepcopy(c["diff_terms"][term_index(c, 5)])
    c["diff_terms"][0]["count"] -= 7
    t["count"] = 7
    c["diff_terms"].append(t)
    out.append(("R3 duplicate label d=5 (sum kept = N)", c, "reject"))

    c = copy.deepcopy(base)
    c["N"] += 1
    out.append(("R4 N != sum(counts)", c, "reject"))

    for ys in ("1/1", "5000001/5000000", "0/1", "-1/2"):
        c = copy.deepcopy(base)
        c["y"] = ys
        out.append((f"R5 y = {ys}", c, "reject"))

    c = copy.deepcopy(base)
    c["w"][5] = -1
    out.append(("R6 negative weight", c, "reject"))

    c = copy.deepcopy(base)
    c["M"].append(c["M"][1])
    c["w"].append(c["w"][1])
    out.append(("R7 repeated element in M", c, "reject"))

    c = copy.deepcopy(base)
    c["diff_terms"][0]["count"] += 5
    c["diff_terms"][term_index(c, 9)]["count"] -= c["diff_terms"][term_index(c, 9)]["count"] + 5
    out.append(("R8 negative count (sum kept = N)", c, "reject"))

    c = copy.deepcopy(base)
    c["y"] = "9/10"
    out.append(("G1 valid cert, bad tilt y=9/10", c, "valid_no_record"))

    c = copy.deepcopy(base)
    shift = -7000
    c["M"] = [a + shift for a in c["M"]]
    for t in c["diff_terms"]:
        t["a"] += shift
        t["b"] += shift
    out.append(("G2 translate M by -7000 (negative digits)", c, "same_bound"))
    return out


def exhaustive_wplus(M, w):
    lo = min(M)
    span = max(M) - lo
    arr = [None] * (span + 1)
    for a, wa in zip(M, w):
        arr[a - lo] = wa
    res = {}
    for s in range(0, 2 * span + 1):
        best = None
        a0 = max(0, s - span)
        a1 = min(span, s)
        for a in range(a0, a1 + 1):
            wa = arr[a]
            if wa is None:
                continue
            wb = arr[s - a]
            if wb is None:
                continue
            v = wa + wb
            if best is None or v < best:
                best = v
        if best is not None:
            res[s + 2 * lo] = best
    return res


def toy_bruteforce():
    cases = []
    rng_cases = [
        ([0, 4, 5, 8, 9, 10], [0, 4, 5, 8, 9, 10], 4),
        ([0, 4, 5, 8, 9, 10, 12, 13], [0, 3, 4, 6, 7, 8, 9, 10], 3),
        ([-3, 1, 2, 5, 6, 7], [1, 0, 2, 4, 3, 5], 4),
        (None, None, 3),
    ]
    base = json.load(open(CERT))
    for M, w, N in rng_cases:
        if M is None:
            M, w = base["M"][:10], base["w"][:10]
            w = [v // 1000 for v in w]
        wmap = dict(zip(M, w))
        diffs = {}
        for a in M:
            for b in M:
                d = a - b
                k = wmap[a] + wmap[b]
                if d not in diffs or k < diffs[d][0]:
                    diffs[d] = (k, a, b)
        nz = sorted((d for d in diffs if d > 0), key=lambda d: (diffs[d][0], d))
        labels = [0] + nz[len(nz) // 3: len(nz) // 3 + N - 1]
        wit = {d: (diffs[d][1], diffs[d][2]) for d in labels}
        wit[0] = (max(M, key=lambda a: wmap[a]),) * 2
        top = labels[-1]
        heavy = max(((a, a - top) for a in M if (a - top) in wmap), key=lambda p: wmap[p[0]] - wmap[p[1]])
        wit[top] = heavy
        terms = [{"d": d, "a": wit[d][0], "b": wit[d][1], "count": 1} for d in labels]
        La = sum(t["count"] * wmap[t["a"]] for t in terms)
        Lb = sum(t["count"] * wmap[t["b"]] for t in terms)
        L = max(La, Lb)
        V = [x for x in itertools.product(M, repeat=N) if sum(wmap[v] for v in x) <= L]
        lo = min(M)
        Q = 2 * (max(M) - lo) + 1
        A = [sum(v * Q ** i for i, v in enumerate(x)) for x in V]
        assert len(set(A)) == len(V)
        VpV = {tuple(p + q for p, q in zip(x, y)) for x in V for y in V}
        VmV = {tuple(p - q for p, q in zip(x, y)) for x in V for y in V}
        ApA = {a + b for a in A for b in A}
        AmA = {a - b for a in A for b in A}
        Qbad = 2 * (max(M) - lo)
        Abad = [sum(v * Qbad ** i for i, v in enumerate(x)) for x in V]
        bad_pp = len({a + b for a in Abad for b in Abad})
        bad_mm = len({a - b for a in Abad for b in Abad})
        D = 1
        for k in range(2, N + 1):
            D *= k
        for t in terms:
            for k in range(2, t["count"] + 1):
                D //= k
        wplus = {}
        for a in M:
            for b in M:
                s = a + b
                v = wmap[a] + wmap[b]
                if s not in wplus or v < wplus[s]:
                    wplus[s] = v
        chern_ok = True
        worst = None
        for y in [Fraction(k, 20) for k in range(1, 20)]:
            Z = sum(y ** v for v in wplus.values())
            S = Z ** N / y ** (2 * L)
            if len(VpV) > S:
                chern_ok = False
            r = S / len(VpV)
            worst = r if worst is None or r < worst else worst
        cases.append({
            "M": M, "w": w, "N": N, "L_a": La, "L_b": Lb, "L": L, "|V|": len(V),
            "|V+V|": len(VpV), "|A+A|": len(ApA), "|V-V|": len(VmV), "|A-A|": len(AmA),
            "freiman_iso_sum": len(VpV) == len(ApA), "freiman_iso_diff": len(VmV) == len(AmA),
            "multinomial_D": D, "D_le_|A-A|": D <= len(AmA),
            "chernoff_ub_holds_all_y": chern_ok, "min_S_over_|A+A|": float(worst),
            "Q_minus_1_collapses": {"|A+A|": bad_pp, "|A-A|": bad_mm},
        })
    return cases


def main():
    base = json.load(open(CERT))
    results = {}
    print("== mutation controls ==")
    for name, cert, expect in mutations(base):
        r = run(cert)
        if expect == "reject":
            ok = not r["valid"]
        elif expect == "valid_no_record":
            ok = r["valid"] and not r["beats_limit"]
        else:
            ok = r["valid"]
        r["expect"] = expect
        r["control_passed"] = ok
        results[name] = r
        print(name, json.dumps(r))

    print("== injected verifier bug: drop one minimising pair from w+ ==")
    wmap = dict(zip(base["M"], base["w"]))
    pair = (max(base["M"]), max(base["M"]))
    bug = run(base, skip_pair=pair, spot_checks=0)
    print("bug run (pair", pair, ")", bug)
    results["R9 injected bug: skip pair in w+"] = {"pair": pair, "buggy_output": bug}

    print("== exhaustive w+ cross-check (independent per-s scan) ==")
    ref = exhaustive_wplus(base["M"], base["w"])
    fast = R.sum_weights(base["M"], base["w"])
    buggy = R.sum_weights(base["M"], base["w"], skip_pair=pair)
    results["exhaustive_wplus"] = {
        "sumset_size": len(ref),
        "matches_replay_table": ref == fast,
        "detects_injected_bug": ref != buggy,
        "n_entries_changed_by_bug": sum(1 for s in ref if ref[s] != buggy.get(s)),
    }
    print(results["exhaustive_wplus"])

    print("== brute-force toy instances ==")
    toys = toy_bruteforce()
    for t in toys:
        print(json.dumps(t))
    results["toys"] = toys
    assert all(r["control_passed"] for k, r in results.items() if isinstance(r, dict) and "control_passed" in r), "A mutation control failed"
    assert results["exhaustive_wplus"]["matches_replay_table"] and results["exhaustive_wplus"]["detects_injected_bug"], "w+ cross-check failed"
    assert all(t["freiman_iso_sum"] and t["freiman_iso_diff"] and t["D_le_|A-A|"] and t["chernoff_ub_holds_all_y"] for t in toys), "Toy brute-force check failed"
    if len(sys.argv) > 1 and sys.argv[1] == "--out" and len(sys.argv) > 2:
        with open(sys.argv[2], "w") as fh:
            json.dump(results, fh, indent=1, default=str)
    print("ALL 13 CONTROLS + EXHAUSTIVE w+ + 4 BRUTE-FORCE TOYS: PASS")


if __name__ == "__main__":
    main()
