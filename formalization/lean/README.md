# Lean 4 Kernel-Checked Proof for $C_{3e} > 1.2725583638973$

This directory contains a **pure Lean 4 (`Init`-only, zero Mathlib)** formalization proving existence of an explicit finite non-empty set $A \subset \mathbb{Z}$ with $|A + A| \ge 2$ and

$$|A - A|^{10^{13}} > |A + A|^{12725583638973}.$$

Taking positive real logarithms (valid since $|A + A| \ge 2$) immediately yields

$$C_{3e} = \sup_{A} \frac{\log |A - A|}{\log |A + A|} > 1.2725583638973.$$

## Reproduce

Install `elan` (toolchain pinned in `lean-toolchain` to `leanprover/lean4:v4.35.0`, zero external dependencies to download), then run:

```sh
lake clean && lake build
lake env leanchecker C3eRecord
lake env leanchecker Solution
lake env lean AxiomAudit.lean
```

Expected `#print axioms` output:

```text
'C3eRecord.c3e_world_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'C3eRecord.c3e_gt_127255836389' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarC3e.c3e_world_record' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Architecture

No Mathlib, no floating-point, no `Rat`, no `Real`, no `sorry` (except the single intentional Comparator placeholder in `Challenge.lean`, which `Solution.lean` never imports), and no `native_decide`.

| File | Role |
|---|---|
| `C3eRecord/Core.lean` | `HasCard`, `Sumset`, `Diffset`, finite-set pigeonhole, carry-free base-$Q$ Freiman 2-isomorphism (`encodeInt_balanced_inj`, `encodeInt_nonneg_inj`) |
| `C3eRecord/FixedPoint.lean` | Exact `Nat` fixed-point arithmetic at scale `FP = 2^96`, `S_SCALE = 2^64`, kernel-verified 64-entry dyadic chains `uTable`/`lTable` |
| `C3eRecord/FastExp.lean` | Pure-`Nat` reverse Bernoulli & weighted AM-GM (`nat_weighted_am_gm`), 6 verified 4-bit nibble tables + bottom-40-bit convexity bound (`fpExp2HiFast_spec`) |
| `C3eRecord/Chernoff.lean` | Exact pure-`Nat` weighted-sum Chernoff upper bound (`chernoff_nat_upper`) |
| `C3eRecord/Multinomial.lean` | Pure-`Nat` Csiszár–Körner type-counting theorem (`csiszar_korner_nat`) and injective type-class extractor (`exists_typeClass_inj`) |
| `C3eRecord/SemigroupTables.lean` | Balanced binary-tree lookup tables `powATree` and `powBTree` (verified by `rfl` in `Semigroup.lean`) |
| `C3eRecord/Semigroup.lean` | Semigroup $\langle 4, 5 \rangle$ closure, $O(1)$ exact minimum-cost solver `minCostUV`, verified power chains, 13-chunk `rfl` partition bound `Z_fp_hi`, and dyadic bounds `E_Z`, `E_y` |
| `C3eRecord/CertTypes.lean` | Balanced binary tree `TermTree` evaluator and soundness theorems for distinctness, semigroup witnesses, cost sums, and entropy exponents |
| `C3eRecord/CertChunks/Chunk00..15.lean` | All `13,098` positive symmetric difference terms (`k = 26,197` total labels), each chunk verified directly by kernel `rfl` |
| `C3eRecord/CertData.lean` | Combines all 16 chunks + zero term (`d = 0`), proves exact `N = 10^24`, `L_a = L_b = L`, and the final exact-integer exponent comparisons |
| `C3eRecord/Main.lean` | Concrete set `setA`, finiteness, `|A| ≥ 1`, `|A + A| ≥ 2`, `sumset_exp_upper`, `diffset_exp_lower`, `c3e_world_record`, `c3e_gt_127255836389` |
| `Challenge.lean` / `Solution.lean` / `comparator.json` | Palomar Comparator interface (`PalomarC3e.c3e_world_record`); `Solution` never imports `Challenge` |
| `AxiomAudit.lean` | Prints theorem types and exact axiom dependencies |
| `gen_cert_chunks.py` | Untrusted generator script that emitted `CertChunks/Chunk00..15.lean` and `CertData.lean` from `../../certificate/cert_C3e.json`; the Lean kernel independently verifies every generated chunk |
