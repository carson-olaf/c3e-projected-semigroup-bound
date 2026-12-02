# Projected Two-Variable Semigroup Lower Bound for $C_{3e}$

This repository contains a **pure Lean 4 (`Init`-only, zero Mathlib)** kernel-checked proof, a self-contained mathematical writeup, and an independent Python standard-library interval verifier certifying the lower bound

$$C_{3e} > 1.2725583638973$$

for the unnormalized single-set sum–difference exponent $C_{3e} = \sup_{A \subset \mathbb{Z}} \log |A - A| / \log |A + A|$ (Problem 6.43 of Georgiev–Gómez-Serrano–Tao–Wagner [GGSWT2025]; `teorth/optimizationproblems` constant `3e`). This improves on the previous lower bound $1.27255802020996$ (limiting value $1.2725580202134\dots$) by $+3.4368 \times 10^{-7}$.

## Exact Formalization Boundary

The Lean 4 formalization ([formalization/lean/](formalization/lean/README.md)) proves the following theorem directly in Lean 4's kernel (`leanprover/lean4:v4.35.0`, zero Mathlib, zero `sorry` in the proof or `Solution.lean`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

```lean
theorem PalomarC3e.c3e_world_record :
    ∃ (A : Int → Prop) (nA nDiff nSum : Nat),
      C3eRecord.HasCard A nA ∧ nA ≥ 1 ∧
      C3eRecord.HasCard (C3eRecord.Diffset A) nDiff ∧
      C3eRecord.HasCard (C3eRecord.Sumset A) nSum ∧
      nSum ≥ 2 ∧
      nDiff ^ 10000000000000 > nSum ^ 12725583638973
```

- **Kernel-checked in Lean 4:** existence of an explicit finite non-empty set $A \subset \mathbb{Z}$ (constructed at block length $N = 10^{24}$) with exact finite cardinalities $|A| = n_A \ge 1$, $|A + A| = n_{\mathrm{sum}} \ge 2$, $|A - A| = n_{\mathrm{diff}}$, and the strict exact-integer power inequality $n_{\mathrm{diff}}^{10^{13}} > n_{\mathrm{sum}}^{12725583638973}$ (plus the 12-digit corollary `C3eRecord.c3e_gt_127255836389`). Every certificate chunk, sumset weight, power table, dyadic table, Csiszár–Körner type-counting bound, and Chernoff upper bound is checked directly by Lean's kernel.
- **Outside Lean (one elementary line):** taking positive real logarithms of $n_{\mathrm{diff}}^{10^{13}} > n_{\mathrm{sum}}^{12725583638973}$ (valid since $n_{\mathrm{sum}} \ge 2$) yields $\log |A - A| / \log |A + A| > 1.2725583638973$, hence $C_{3e} > 1.2725583638973$.
- **No asymptotic limit claimed:** no limiting theorem as $N, B \to \infty$ is formalized or claimed.

## Construction Summary

Unlike 1D masked-digit constructions on $\langle 4, 5 \rangle \cap [0, B]$, we project the two-variable product semigroup $\langle 4, 5 \rangle^2$ to $\mathbb{Z}$ with unequal digit costs:

- **Numerical semigroup:** $S = \langle 4, 5 \rangle = \mathbb{N}_0 \setminus \{1, 2, 3, 6, 7, 11\}$.
- **Projected alphabet:** $M = \{71s + 72t \le B : s, t \in S\}$ at $B = 13{,}104$ ($|M| = 9{,}756$, $\min M = 0$, $\max M = 13{,}104$).
- **Unequal digit cost:** $w(s, t) = 2215s + 2216t$.
- **Carry-free base:** $Q = 2B + 1 = 26{,}209$.
- **Block length and cost budget:** $N = 10^{24}$, $L = 16{,}933{,}370{,}200{,}635{,}035{,}117{,}298{,}054{,}925$.
- **Difference labels:** $k = 26{,}197$ symmetric differences in $[-B, B]$ ($d = 0$ with $n_0 = 36{,}775{,}419{,}565{,}926{,}106{,}927{,}084$, plus $13{,}098$ positive/negative pairs with exact budget $L_a = L_b = L$ and $\sum n_d = N$).
- **Sumset Chernoff tilt:** $y = 4999637000376203 / 5000000000000000$.

See [PROOF.md](PROOF.md) for the complete self-contained proof.

## Reproduce Everything

### 1. Full reproduction script

```sh
./reproduce.sh
```

### 2. Lean 4 kernel build, `leanchecker`, and axiom check

Requires `elan` (`leanprover/lean4:v4.35.0`, zero Mathlib download):

```sh
cd formalization/lean
lake clean && lake build
lake env leanchecker C3eRecord
lake env leanchecker Solution
lake env lean AxiomAudit.lean
```

Note: `Challenge.lean` contains the single intentional `sorry` placeholder required by Palomar's Comparator protocol; `Solution.lean` does not import `Challenge.lean`.

### 3. Independent Python standard-library interval replay (zero dependencies)

```sh
python3 verification/replay_c3e_stdlib.py
python3 verification/red_controls_c3e.py
```

`replay_c3e_stdlib.py` certifies $C_{3e} \ge 1.27255836389733107323031910434$ (70-digit directed-rounding `decimal` interval arithmetic, enclosure width $1.0 \times 10^{-37}$); `red_controls_c3e.py` passes 13/13 mutation controls, an independent exhaustive $w_+$ cross-check, and 4/4 brute-force integer checks.

### 4. Checksums

```sh
shasum -a 256 -c SHA256SUMS
```

## Independent Audit

See [INDEPENDENT_AUDIT_REPORT.md](INDEPENDENT_AUDIT_REPORT.md) for the cross-family audit covering both the independent Python interval replay (zero shared code) and the Lean 4 statement-fidelity, trust-base, clean-build, and `leanchecker` verification.

## AI-Use Disclosure

Carson Olafson is the human author and responsible maintainer. AI tools across multiple model families assisted with exploring constructions and searching parameters (GPT-6.2 Astra), authoring the pure Lean 4 formalization and packaging (Gemini 4 Neon), and performing independent cross-family numerical replay and Lean auditing (Claude Opus 5.5). All mathematical claims are checked directly by the Lean 4.35.0 kernel (`lake build` and `leanchecker`) and by the independent standard-library Python verifier.

## License

Apache-2.0; see [LICENSE](LICENSE).
