# Independent Cross-Family Audit Report — $C_{3e} > 1.2725583638973$

**Date:** 2026-12-02  
**Audit scope:** Independent cross-family verification of (1) the raw finite certificate `certificate/cert_C3e.json` via zero-shared-code Python standard-library interval arithmetic, and (2) the pure Lean 4 (`v4.35.0`, `Init`-only) formalization in `formalization/lean/`.  
**Overall verdict:** **PASS**

*(Note: This audit was performed by an adversarial cross-family AI referee — Claude Opus 5.5 — separate from the models that searched the construction and authored the Lean proof. It is not a claim of external human peer review.)*

---

## 1. Independent Numerical Replay & Controls (`verification/replay_c3e_stdlib.py`)

**Verdict: PASS**

- **Method:** Re-derived the theorem directly from the `teorth/optimizationproblems` definition of $C_{3e}$ (`constants/3e.md`) and implemented a zero-shared-code verifier using only Python's standard library (`json`, `fractions`, `decimal`) with 70-digit outward-rounded `ROUND_FLOOR`/`ROUND_CEILING` intervals, explicit series remainder bounds for $\ln$ (`atanh`) and $\pi$ (Machin), Robbins's explicit Stirling bounds for $\log n!$, and trapped `Inexact`/`Rounded` exceptions on the default context.
- **Certificate verified (`certificate/cert_C3e.json`):**
  - $|M| = 9{,}756$, $\min M = 0$, $\max M = 13{,}104$, carry-free base $Q = 26{,}209$.
  - $|M + M| = 22{,}860$, $|M - M| = 26{,}197$ (all $26{,}197$ differences used as labels).
  - $N = \sum_d n_d = 10^{24}$, $L_a = L_b = L = 16{,}933{,}370{,}200{,}635{,}035{,}117{,}298{,}054{,}925$.
  - $Z(y) \in [13.4032912276700079573\dots,\; 13.4032912276700079573\dots]$.
  - $\log D_N \ge 6{,}431{,}907{,}456{,}838{,}711{,}305{,}744{,}050.823842\dots$
  - $\log S_N \le 5{,}054{,}312{,}351{,}647{,}576{,}087{,}477{,}940.971664\dots$
  - **Certified lower bound (floor, 30 digits):** $C_{3e} \ge 1.27255836389733107323031910434$ (enclosure width $1.0 \times 10^{-37}$).
- **Mutation & brute-force controls (`verification/red_controls_c3e.py`):**
  - **13/13 controls pass:** all 8 negative mutations (R1–R8: bad witness $a - b \ne d$, digit outside $M$, duplicate label, $N \ne \sum n_d$, out-of-range tilts $y \in \{1, >1, 0, -1/2\}$, negative weight, duplicate element in $M$, negative count) are rejected; valid bad tilt ($y = 9/10$) fails the record threshold; translation by $-7000$ produces the identical bound.
  - **Exhaustive $w_+$ cross-check:** an independent per-$s$ exhaustive scan matches the replay table on all $22{,}860$ sums and detects an injected bug dropping $(13104, 13104)$.
  - **4/4 small-instance brute-force checks in $\mathbb{Z}$:** confirmed exact Freiman 2-isomorphism ($|A \pm A| = |\mathcal{V} \pm \mathcal{V}|$), multinomial lower bound, and Chernoff upper bound across all 19 tested tilts, plus confirmed base $Q - 1$ breaks injectivity.

---

## 2. Lean 4 Formalization Audit (`formalization/lean/`)

**Verdict: PASS**

### 2.1 Statement Fidelity against `constants/3e.md`

- **`HasCard P n`** (`∃ f : Fin n → Int, (∀ i j, f i = f j → i = j) ∧ (∀ z, P z ↔ ∃ i, f i = z)`) captures exact finite cardinality $|\{z \in \mathbb{Z} : P(z)\}| = n$: no duplicate counting (injectivity), no infinite sets (`Fin n` domain), unique cardinality (pigeonhole), and `HasCard P 0` iff $P$ is empty.
- **`Sumset A`** and **`Diffset A`** match $A + A$ and $A - A$ over $\mathbb{Z}$ verbatim.
- **Degeneracy guards:** `nA ≥ 1` rules out $A = \emptyset$, and `nSum ≥ 2` ensures $\log |A + A| > 0$ (ruling out $0/0$ and forcing $|A| \ge 2$).
- **Expanded notation check (`pp.all`):** every operator (`^`, `>`, `≥`) and numeral in `c3e_world_record` resolves to Lean `Init` built-ins (`instLENat`, `instLTNat`, `instNatPowNat`, `instOfNatNat`). Unfolding `HasCard`, `Sumset`, and `Diffset` by hand into core-only syntax typechecks directly against `C3eRecord.c3e_world_record`.
- **Single step outside Lean:** taking positive real logarithms of $n_{\mathrm{diff}}^{10^{13}} > n_{\mathrm{sum}}^{12725583638973}$ gives $\log |A - A| / \log |A + A| > 1.2725583638973$, hence $C_{3e} > 1.2725583638973$. No asymptotic limit theorem is claimed.

### 2.2 Trust Base, Build, Axioms, and `leanchecker`

- **Pure Lean 4 (`Init`-only):** `leanprover/lean4:v4.35.0`, zero external dependencies (no Mathlib, no Std).
- **Forbidden-token scan:** zero occurrences in proof/solution code of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `lcProof`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, or custom `instance`/`notation`/`macro` declarations. (Only `Challenge.lean` contains the single intentional `sorry` placeholder required by Palomar's Comparator protocol; `Solution.lean` never imports `Challenge.lean`.)
- **Generator untrusted:** `gen_cert_chunks.py` lies outside the trust base; every chunk (`Chunk00`–`Chunk15`) and the aggregate (`CertData`) are verified directly by Lean's kernel via `rfl`/`decide`.
- **Clean-room build and kernel replay:**
  - `lake clean && lake build`: exits `0` with zero errors and zero warnings (all targets `C3eRecord`, `Challenge`, `Solution`).
  - `lake env leanchecker C3eRecord` and `lake env leanchecker Solution`: exit `0` (independent replay of every `.olean` declaration through the Lean kernel; negative control on a nonexistent module exits `1`).
  - `#print axioms` on `C3eRecord.c3e_world_record`, `C3eRecord.c3e_gt_127255836389`, and `PalomarC3e.c3e_world_record`:
    ```text
    [propext, Classical.choice, Quot.sound]
    ```
