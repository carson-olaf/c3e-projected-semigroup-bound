module

/-
  C3eRecord.Main
  ==============
  End-to-end kernel-checked Lean 4 proof of the `C_3e` world-record lower bound:
    ∃ finite non-empty A ⊂ ℤ with |A + A| ≥ 2 and
      |A - A| ^ 10000000000000 > |A + A| ^ 12725583638973
  (i.e., log |A - A| / log |A + A| > 1.2725583638973 > 1.27255836389),
  beating the prior limiting benchmark 1.2725580202135 ([M2026b]).

  Exact formalization boundary:
    Explicit finite integer set A ⊂ ℤ constructed at N = 10^24 via the carry-free
    base-Q (Q = 26209) encoding of weighted words over the projected semigroup
    {(71*s + 72*t) | s, t ∈ <4, 5>, 71*s + 72*t ≤ 13104} with digit costs 2215*s + 2216*t.
    No unproved asymptotic limit theorem is claimed.

  Pure Lean 4 `Init` only — zero Mathlib, zero `sorry`, zero `native_decide`,
  standard Lean axioms `[propext, Classical.choice, Quot.sound]` only.
-/

public import C3eRecord.Core
public import C3eRecord.FixedPoint
public import C3eRecord.Chernoff
public import C3eRecord.Multinomial
public import C3eRecord.Semigroup
public import C3eRecord.FastExp
public import C3eRecord.CertTypes
public import C3eRecord.CertData

@[expose] public section

namespace C3eRecord

/-! ## Concrete Finite Integer Set `A ⊂ ℤ` -/

def validDigit (s t : Nat) : Prop :=
  inS s = true ∧ inS t = true ∧ 71 * s + 72 * t ≤ B

@[inline] def digitVal (s t : Nat) : Int :=
  ((71 * s + 72 * t : Nat) : Int)

@[inline] def digitCost (s t : Nat) : Nat :=
  2215 * s + 2216 * t

/-- The explicit finite set `A ⊂ ℤ` at block length `N = 10^24` and cost budget `L`. -/
def setA (x : Int) : Prop :=
  ∃ (s t : Fin N → Nat),
    (∀ i, validDigit (s i) (t i)) ∧
    finSum N (fun i => digitCost (s i) (t i)) ≤ L ∧
    x = encodeInt Q N (fun i => digitVal (s i) (t i))

/-! ## Exact Bounds, Finiteness, Non-emptiness, and `|A + A| ≥ 2` -/

private theorem setA_bounds {x : Int} (hx : setA x) :
    0 ≤ x ∧ x < ((Q ^ N : Nat) : Int) := by
  rcases hx with ⟨s, t, hval, _, hxeq⟩
  rw [hxeq]
  apply encodeInt_nonneg_bounds Q Q_pos N
  intro i
  have hle := (hval i).2.2
  dsimp only [digitVal]
  have hBQ : B < Q := by decide
  omega

private theorem sumsetA_bounds {z : Int} (hz : Sumset setA z) :
    0 ≤ z ∧ z < ((2 * Q ^ N : Nat) : Int) := by
  rcases hz with ⟨x, y, hx, hy, hzeq⟩
  rw [← hzeq]
  have h1 := setA_bounds hx
  have h2 := setA_bounds hy
  omega

private theorem diffsetA_bounds {z : Int} (hz : Diffset setA z) :
    -((Q ^ N : Nat) : Int) ≤ z ∧ z < -((Q ^ N : Nat) : Int) + ((2 * Q ^ N : Nat) : Int) := by
  rcases hz with ⟨x, y, hx, hy, hzeq⟩
  rw [← hzeq]
  have h1 := setA_bounds hx
  have h2 := setA_bounds hy
  omega

private theorem encodeInt_zero_vec (Q : Nat) : ∀ (n : Nat),
    encodeInt Q n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [encodeInt, encodeInt_zero_vec Q n, Int.mul_zero, Int.add_zero]

private theorem encodeInt_single_zero (Q n : Nat) (v : Int) :
    encodeInt Q (n + 1) (fun i => if i.val = 0 then v else 0) = v := by
  simp only [encodeInt, ↓reduceIte]
  have htail : (fun i : Fin n => if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)).val = 0 then v else 0) =
      fun _ => 0 := by
    funext i; simp
  rw [htail, encodeInt_zero_vec Q n, Int.mul_zero, Int.add_zero]

private theorem zero_mem_setA : setA 0 := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · intro _; exact ⟨inS_zero, inS_zero, show 71 * 0 + 72 * 0 ≤ B by decide⟩
  · have h0 : finSum N (fun _ => digitCost 0 0) = 0 := by
      have : (fun _ : Fin N => digitCost 0 0) = fun _ => 0 := rfl
      rw [this, finSum_const 0 N, Nat.mul_zero]
    rw [h0]; exact Nat.zero_le _
  · have : (fun _ : Fin N => digitVal 0 0) = fun _ => 0 := rfl
    rw [this, encodeInt_zero_vec Q N]

private theorem elem284_mem_setA : setA 284 := by
  have hNpos : 0 < N := by decide
  let i0 : Fin N := ⟨0, hNpos⟩
  let s1 : Fin N → Nat := fun i => if i.val = 0 then 4 else 0
  let t1 : Fin N → Nat := fun _ => 0
  refine ⟨s1, t1, ?_, ?_, ?_⟩
  · intro i
    dsimp only [s1, t1, validDigit]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]; exact ⟨inS_four, inS_zero, by decide⟩
    · simp only [h0, ↓reduceIte]; exact ⟨inS_zero, inS_zero, by decide⟩
  · have hcost : finSum N (fun i => digitCost (s1 i) (t1 i)) = 8860 := by
      have heq : finSum N (fun i => digitCost (s1 i) (t1 i)) =
          finSum N (fun i => if i = i0 then 8860 else 0) := by
        apply finSum_congr; intro i
        dsimp only [s1, t1, digitCost]
        by_cases h0 : i.val = 0
        · have hi : i = i0 := Fin.ext h0
          simp only [hi, ↓reduceIte]; rfl
        · have hi : i ≠ i0 := fun e => h0 (congrArg Fin.val e)
          simp only [h0, hi, ↓reduceIte]
      rw [heq, finSum_delta N i0 (fun _ => 8860)]
    rw [hcost]; decide
  · have hNsucc : N = (N - 1) + 1 := by decide
    have hpt : (fun i : Fin N => digitVal (s1 i) (t1 i)) =
        fun i => if i.val = 0 then (284 : Int) else 0 := by
      funext i
      dsimp only [s1, t1, digitVal]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte]; rfl
      · simp only [h0, ↓reduceIte]; rfl
    rw [hpt]
    have hrew : ∀ (n m : Nat) (h : n = m + 1),
        encodeInt Q n (fun i => if i.val = 0 then (284 : Int) else 0) =
        encodeInt Q (m + 1) (fun i => if i.val = 0 then (284 : Int) else 0) := by
      intro n m hm; subst hm; rfl
    rw [hrew N (N - 1) hNsucc, encodeInt_single_zero Q (N - 1) 284]

/-! ## Helper: `finSum` Additivity and Word-Count Identity -/

private theorem finSum_add_fn : ∀ (m : Nat) (f g : Fin m → Nat),
    finSum m (fun i => f i + g i) = finSum m f + finSum m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [finSum]
    rw [finSum_add_fn m]
    omega

private theorem finSum_comp_eq_countOf (k : Nat) (f : Fin k → Nat) (n : Nat) (w : Fin n → Fin k) :
    finSum n (fun i => f (w i)) = finSum k (fun r => countOf n w r * f r) := by
  have h1 : ∀ i : Fin n, f (w i) = finSum k (fun r => if w i = r then f r else 0) := by
    intro i
    have heq : finSum k (fun r => if w i = r then f r else 0) =
        finSum k (fun r => if r = w i then f r else 0) := by
      apply finSum_congr; intro r
      by_cases h : w i = r
      · simp only [h, ↓reduceIte]
      · have h' : r ≠ w i := fun e => h e.symm
        simp only [h, h', ↓reduceIte]
    rw [heq, finSum_delta k (w i) f]
  calc
    finSum n (fun i => f (w i))
        = finSum n (fun i => finSum k (fun r => if w i = r then f r else 0)) := finSum_congr h1
    _ = finSum k (fun r => finSum n (fun i => if w i = r then f r else 0)) := finSum_swap n k _
    _ = finSum k (fun r => countOf n w r * f r) := by
        apply finSum_congr; intro r
        unfold countOf
        rw [← finSum_mul_right]
        apply finSum_congr; intro i
        by_cases h : w i = r
        · simp only [h, ↓reduceIte, Nat.one_mul]
        · simp only [h, ↓reduceIte, Nat.zero_mul]

/-! ## Upper Bound on `|A + A|` (`nSum ^ S_SCALE ≤ 2 ^ DEN_EXP`) -/

theorem sumset_exp_upper {nSum : Nat} (hSum : HasCard (Sumset setA) nSum) :
    nSum ^ S_SCALE ≤ 2 ^ DEN_EXP := by
  rcases hSum with ⟨f, hfinj, hfiff⟩
  have hex : ∀ j : Fin nSum, ∃ (p : (Fin N → Nat) × (Fin N → Nat) × (Fin N → Nat) × (Fin N → Nat)),
      (∀ i, validDigit (p.1 i) (p.2.1 i)) ∧
      finSum N (fun i => digitCost (p.1 i) (p.2.1 i)) ≤ L ∧
      (∀ i, validDigit (p.2.2.1 i) (p.2.2.2 i)) ∧
      finSum N (fun i => digitCost (p.2.2.1 i) (p.2.2.2 i)) ≤ L ∧
      encodeInt Q N (fun i => digitVal (p.1 i) (p.2.1 i)) +
      encodeInt Q N (fun i => digitVal (p.2.2.1 i) (p.2.2.2 i)) = f j := by
    intro j
    have hmem : Sumset setA (f j) := (hfiff (f j)).mpr ⟨j, rfl⟩
    rcases hmem with ⟨x, y, ⟨sx, tx, hvx, hcx, hxeq⟩, ⟨sy, ty, hvy, hcy, hyeq⟩, hxy⟩
    rw [hxeq, hyeq] at hxy
    exact ⟨⟨sx, tx, sy, ty⟩, hvx, hcx, hvy, hcy, hxy⟩
  let pick := fun j : Fin nSum => Classical.choose (hex j)
  have hpick := fun j : Fin nSum => Classical.choose_spec (hex j)
  let words : Fin nSum → (Fin N → Fin Q) := fun j i =>
    ⟨71 * ((pick j).1 i + (pick j).2.2.1 i) + 72 * ((pick j).2.1 i + (pick j).2.2.2 i), by
      have h1 := ((hpick j).1 i).2.2
      have h2 := ((hpick j).2.2.1 i).2.2
      have hQ : Q = 2 * B + 1 := Q_eq
      dsimp only [pick]
      omega⟩
  have hwords_enc : ∀ j : Fin nSum, encodeInt Q N (fun i => ((words j i).val : Int)) = f j := by
    intro j
    have hpt : (fun i : Fin N => ((words j i).val : Int)) =
        fun i => digitVal ((pick j).1 i) ((pick j).2.1 i) +
                 digitVal ((pick j).2.2.1 i) ((pick j).2.2.2 i) := by
      funext i
      dsimp only [words, digitVal]
      omega
    rw [hpt, encodeInt_add Q N]
    exact (hpick j).2.2.2.2
  have hwords_inj : ∀ j1 j2, words j1 = words j2 → j1 = j2 := by
    intro j1 j2 h
    apply hfinj
    rw [← hwords_enc j1, ← hwords_enc j2, h]
  have hwords_val : ∀ j i, sumValid (words j i) := by
    intro j i
    have hu : inS ((pick j).1 i + (pick j).2.2.1 i) = true :=
      inS_add ((hpick j).1 i).1 ((hpick j).2.2.1 i).1
    have hv : inS ((pick j).2.1 i + (pick j).2.2.2 i) = true :=
      inS_add ((hpick j).1 i).2.1 ((hpick j).2.2.1 i).2.1
    exact (sumCost_le_of_uv (words j i) ((pick j).1 i + (pick j).2.2.1 i) ((pick j).2.1 i + (pick j).2.2.2 i) hu hv rfl).1
  have hwords_cost : ∀ j, finSum N (fun i => sumCost (words j i)) ≤ 2 * L := by
    intro j
    have hpt : ∀ i, sumCost (words j i) ≤
        digitCost ((pick j).1 i) ((pick j).2.1 i) + digitCost ((pick j).2.2.1 i) ((pick j).2.2.2 i) := by
      intro i
      have hu : inS ((pick j).1 i + (pick j).2.2.1 i) = true :=
        inS_add ((hpick j).1 i).1 ((hpick j).2.2.1 i).1
      have hv : inS ((pick j).2.1 i + (pick j).2.2.2 i) = true :=
        inS_add ((hpick j).1 i).2.1 ((hpick j).2.2.1 i).2.1
      have hle := (sumCost_le_of_uv (words j i) ((pick j).1 i + (pick j).2.2.1 i) ((pick j).2.1 i + (pick j).2.2.2 i) hu hv rfl).2
      dsimp only [digitCost]
      omega
    have hsum_le := finSum_le_finSum hpt
    rw [finSum_add_fn N] at hsum_le
    have hc1 := (hpick j).2.1
    have hc2 := (hpick j).2.2.2.1
    dsimp only [pick] at hsum_le
    omega
  have hchern := chernoff_nat_upper N Q Y_num (2 * L) Z_fp_hi nSum Q_pos Y_num_le_FP
    (fun z => sumWt z.val) sumCost sumValid finSum_sumWt_le sumWt_coord_spec
    words hwords_inj hwords_val hwords_cost
  -- Lift `nSum * (FP ^ N * Y_num ^ (2 * L)) ≤ Z_fp_hi ^ N * FP ^ (2 * L)` to `^ S_SCALE`
  have hpow := nat_pow_le_pow_left hchern S_SCALE
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hpow
  -- Bound `(Z_fp_hi ^ N) ^ S_SCALE` and `(FP ^ (2 * L)) ^ S_SCALE`
  have hZpow : (Z_fp_hi ^ N) ^ S_SCALE ≤ 2 ^ (N * E_Z) * (FP ^ N) ^ S_SCALE := by
    have h1 := nat_pow_le_pow_left Z_fp_hi_pow_bound N
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        Nat.mul_comm E_Z N, Nat.mul_comm S_SCALE N,
        Nat.pow_mul Z_fp_hi N S_SCALE, Nat.pow_mul FP N S_SCALE] at h1
    exact h1
  have hYpow : (FP ^ (2 * L)) ^ S_SCALE ≤ 2 ^ (2 * L * E_y) * (Y_num ^ (2 * L)) ^ S_SCALE := by
    have h1 := nat_pow_le_pow_left inv_Y_pow_bound (2 * L)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        Nat.mul_comm E_y (2 * L), Nat.mul_comm S_SCALE (2 * L),
        Nat.pow_mul FP (2 * L) S_SCALE, Nat.pow_mul Y_num (2 * L) S_SCALE] at h1
    exact h1
  have hprod := Nat.mul_le_mul hZpow hYpow
  have hR : (2 ^ (N * E_Z) * (FP ^ N) ^ S_SCALE) * (2 ^ (2 * L * E_y) * (Y_num ^ (2 * L)) ^ S_SCALE) =
      2 ^ DEN_EXP * ((FP ^ N) ^ S_SCALE * (Y_num ^ (2 * L)) ^ S_SCALE) := by
    have hden : 2 * L * E_y + N * E_Z = DEN_EXP := rfl
    rw [← hden, Nat.pow_add 2 (2 * L * E_y) (N * E_Z),
        Nat.mul_comm (2 ^ (2 * L * E_y)) (2 ^ (N * E_Z)),
        Nat.mul_assoc (2 ^ (N * E_Z)) ((FP ^ N) ^ S_SCALE),
        ← Nat.mul_assoc ((FP ^ N) ^ S_SCALE) (2 ^ (2 * L * E_y)),
        Nat.mul_comm ((FP ^ N) ^ S_SCALE) (2 ^ (2 * L * E_y)),
        Nat.mul_assoc (2 ^ (2 * L * E_y)) ((FP ^ N) ^ S_SCALE),
        ← Nat.mul_assoc (2 ^ (N * E_Z)) (2 ^ (2 * L * E_y))]
  rw [hR] at hprod
  have hcomb := Nat.le_trans hpow hprod
  have hpos : 0 < (FP ^ N) ^ S_SCALE * (Y_num ^ (2 * L)) ^ S_SCALE :=
    Nat.mul_pos (Nat.pow_pos (Nat.pow_pos fp_pos)) (Nat.pow_pos (Nat.pow_pos Y_num_pos))
  exact Nat.le_of_mul_le_mul_right hcomb hpos

/-! ## Lower Bound on `|A - A|` (`2 ^ NUM_EXP ≤ nDiff ^ S_SCALE`) -/

private def symInfo (tr : TermTree) (r : Fin K_ALL) : Int × Nat × Nat × Nat × Nat × Nat × Nat :=
  if r.val = 0 then
    (0, 0, 0, 0, 0, n0, E0)
  else if r.val ≤ K_POS then
    let t := tr.get (r.val - 1)
    ((t.d : Int), t.sa, t.ta, t.sb, t.tb, t.nd, t.Ed)
  else
    let t := tr.get (r.val - 1 - K_POS)
    (-(t.d : Int), t.sb, t.tb, t.sa, t.ta, t.nd, t.Ed)

private def diffSym (tr : TermTree) (r : Fin K_ALL) : Int := (symInfo tr r).1
private def saSym (tr : TermTree) (r : Fin K_ALL) : Nat := (symInfo tr r).2.1
private def taSym (tr : TermTree) (r : Fin K_ALL) : Nat := (symInfo tr r).2.2.1
private def sbSym (tr : TermTree) (r : Fin K_ALL) : Nat := (symInfo tr r).2.2.2.1
private def tbSym (tr : TermTree) (r : Fin K_ALL) : Nat := (symInfo tr r).2.2.2.2.1
private def nsSym (tr : TermTree) (r : Fin K_ALL) : Nat := (symInfo tr r).2.2.2.2.2.1
private def EdSym (tr : TermTree) (r : Fin K_ALL) : Nat := (symInfo tr r).2.2.2.2.2.2

private theorem pos_term_valid {tr : TermTree} (hok : (evalTree tr).ok = true)
    (hsz : tr.size = K_POS) {idx : Nat} (hi : idx < K_POS) :
    checkPosTerm (tr.get idx) = true :=
  (tr.get_valid idx hok (hsz ▸ hi)).1

private theorem diffSym_inj {tr : TermTree} (hok : (evalTree tr).ok = true)
    (hsz : tr.size = K_POS) : ∀ r1 r2 : Fin K_ALL, diffSym tr r1 = diffSym tr r2 → r1 = r2 := by
  intro r1 r2 heq
  have hstrict : ∀ a b : Nat, a < b → b < K_POS →
      (tr.get a).d < (tr.get b).d := fun a b hab hb =>
    tr.get_d_strict_mono a b hok hab (hsz ▸ hb)
  have hd_pos : ∀ idx : Nat, idx < K_POS → 0 < (tr.get idx).d := fun idx hi =>
    (checkPosTerm_sound (pos_term_valid hok hsz hi)).1
  have hK : K_ALL = 1 + K_POS + K_POS := rfl
  unfold diffSym symInfo at heq
  by_cases h10 : r1.val = 0 <;> by_cases h20 : r2.val = 0
  · exact Fin.ext (by omega)
  · simp only [h10, h20, ↓reduceIte] at heq
    by_cases h2p : r2.val ≤ K_POS
    · simp only [h2p, ↓reduceIte] at heq
      have := hd_pos (r2.val - 1) (by omega); omega
    · simp only [h2p, ↓reduceIte] at heq
      have := hd_pos (r2.val - 1 - K_POS) (by have := r2.isLt; omega); omega
  · simp only [h10, h20, ↓reduceIte] at heq
    by_cases h1p : r1.val ≤ K_POS
    · simp only [h1p, ↓reduceIte] at heq
      have := hd_pos (r1.val - 1) (by omega); omega
    · simp only [h1p, ↓reduceIte] at heq
      have := hd_pos (r1.val - 1 - K_POS) (by have := r1.isLt; omega); omega
  · simp only [h10, h20, ↓reduceIte] at heq
    by_cases h1p : r1.val ≤ K_POS <;> by_cases h2p : r2.val ≤ K_POS
    · simp only [h1p, h2p, ↓reduceIte] at heq
      have hdeq : (tr.get (r1.val - 1)).d = (tr.get (r2.val - 1)).d := by omega
      by_cases hlt : r1.val < r2.val
      · have := hstrict (r1.val - 1) (r2.val - 1) (by omega) (by omega); omega
      · by_cases hgt : r2.val < r1.val
        · have := hstrict (r2.val - 1) (r1.val - 1) (by omega) (by omega); omega
        · exact Fin.ext (by omega)
    · simp only [h1p, h2p, ↓reduceIte] at heq
      have := hd_pos (r1.val - 1) (by omega)
      have := hd_pos (r2.val - 1 - K_POS) (by have := r2.isLt; omega)
      omega
    · simp only [h1p, h2p, ↓reduceIte] at heq
      have := hd_pos (r1.val - 1 - K_POS) (by have := r1.isLt; omega)
      have := hd_pos (r2.val - 1) (by omega)
      omega
    · simp only [h1p, h2p, ↓reduceIte] at heq
      have hdeq : (tr.get (r1.val - 1 - K_POS)).d = (tr.get (r2.val - 1 - K_POS)).d := by omega
      by_cases hlt : r1.val < r2.val
      · have := hstrict (r1.val - 1 - K_POS) (r2.val - 1 - K_POS) (by omega) (by have := r2.isLt; omega); omega
      · by_cases hgt : r2.val < r1.val
        · have := hstrict (r2.val - 1 - K_POS) (r1.val - 1 - K_POS) (by omega) (by have := r1.isLt; omega); omega
        · exact Fin.ext (by omega)

private theorem sym_valid_props {tr : TermTree} (hok : (evalTree tr).ok = true)
    (hsz : tr.size = K_POS) (r : Fin K_ALL) :
    validDigit (saSym tr r) (taSym tr r) ∧
    validDigit (sbSym tr r) (tbSym tr r) ∧
    digitVal (saSym tr r) (taSym tr r) - digitVal (sbSym tr r) (tbSym tr r) = diffSym tr r ∧
    -(B : Int) ≤ diffSym tr r ∧ diffSym tr r ≤ (B : Int) ∧
    0 < nsSym tr r ∧
    nsSym tr r * fpExp2HiFast (EdSym tr r) ≤ N * FP := by
  have hK : K_ALL = 1 + K_POS + K_POS := rfl
  unfold diffSym saSym taSym sbSym tbSym nsSym EdSym symInfo validDigit digitVal
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨⟨inS_zero, inS_zero, by decide⟩, ⟨inS_zero, inS_zero, by decide⟩,
           by decide, by decide, by decide, zero_term_pos, zero_term_exp_ok⟩
  · simp only [h0, ↓reduceIte]
    by_cases hp : r.val ≤ K_POS
    · simp only [hp, ↓reduceIte]
      have hs := checkPosTerm_sound (pos_term_valid hok hsz (idx := r.val - 1) (by omega))
      rcases hs with ⟨hd, hsa, hta, hsb, htb, haB, hbB, hab, hnd, hexp⟩
      unfold termA at haB hab
      unfold termB at hbB hab
      exact ⟨⟨hsa, hta, haB⟩, ⟨hsb, htb, hbB⟩, by omega, by omega, by omega, hnd, hexp⟩
    · simp only [hp, ↓reduceIte]
      have hs := checkPosTerm_sound (pos_term_valid hok hsz (idx := r.val - 1 - K_POS) (by have := r.isLt; omega))
      rcases hs with ⟨hd, hsa, hta, hsb, htb, haB, hbB, hab, hnd, hexp⟩
      unfold termA at haB hab
      unfold termB at hbB hab
      exact ⟨⟨hsb, htb, hbB⟩, ⟨hsa, hta, haB⟩, by omega, by omega, by omega, hnd, hexp⟩

private theorem finSum_K_ALL_split (g : Fin K_ALL → Nat) :
    finSum K_ALL g =
    g ⟨0, by decide⟩ +
    finSum K_POS (fun i =>
      g ⟨1 + i.val, by have := i.isLt; unfold K_ALL K_POS at *; omega⟩ +
      g ⟨1 + K_POS + i.val, by have := i.isLt; unfold K_ALL K_POS at *; omega⟩) := by
  have hK : K_ALL = (1 + K_POS) + K_POS := rfl
  have hrew : ∀ (n1 n2 : Nat) (heq : n1 = n2) (f : Fin n1 → Nat),
      finSum n1 f = finSum n2 (fun i => f ⟨i.val, heq ▸ i.isLt⟩) := by
    intro n1 n2 heq f; subst heq; rfl
  rw [hrew K_ALL ((1 + K_POS) + K_POS) hK g, finSum_add_split (1 + K_POS) K_POS,
      finSum_add_split 1 K_POS, finSum_add_fn K_POS]
  have h1 : finSum 1 (fun i => g ⟨i.val, by have := i.isLt; unfold K_ALL at *; omega⟩) = g ⟨0, by decide⟩ := by
    simp only [finSum, Nat.zero_add]
  rw [h1, Nat.add_assoc]

private theorem finSum_nsSym {tr : TermTree} (hsz : tr.size = K_POS)
    (hcnt : n0 + 2 * (evalTree tr).sumNd = N) : finSum K_ALL (nsSym tr) = N := by
  rw [finSum_K_ALL_split]
  have h0 : nsSym tr ⟨0, by decide⟩ = n0 := by unfold nsSym symInfo; simp only [↓reduceIte]
  have hp : finSum K_POS (fun i =>
      nsSym tr ⟨1 + i.val, by have := i.isLt; unfold K_ALL K_POS at *; omega⟩ +
      nsSym tr ⟨1 + K_POS + i.val, by have := i.isLt; unfold K_ALL K_POS at *; omega⟩) =
      2 * (evalTree tr).sumNd := by
    have htree : finSum K_POS (fun i => (tr.get i.val).nd) = (evalTree tr).sumNd := by
      have hfn := tr.finSum_nd
      rw [← hfn]
      have hrew : ∀ (n1 n2 : Nat) (heq : n1 = n2),
          finSum n1 (fun i => (tr.get i.val).nd) = finSum n2 (fun i => (tr.get i.val).nd) := by
        intro n1 n2 heq; subst heq; rfl
      exact hrew K_POS tr.size hsz.symm
    rw [← htree, Nat.two_mul, ← finSum_add_fn K_POS]
    apply finSum_congr; intro i
    unfold nsSym symInfo
    have h1 : 1 + i.val ≠ 0 := by omega
    have h2 : 1 + i.val ≤ K_POS := by have := i.isLt; omega
    have h3 : 1 + K_POS + i.val ≠ 0 := by omega
    have h4 : ¬ (1 + K_POS + i.val ≤ K_POS) := by omega
    have h5 : 1 + i.val - 1 = i.val := by omega
    have h6 : 1 + K_POS + i.val - 1 - K_POS = i.val := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  rw [h0, hp, hcnt]

private theorem finSum_costA {tr : TermTree} (hsz : tr.size = K_POS)
    (hcost : (evalTree tr).sumCost = L) :
    finSum K_ALL (fun r => nsSym tr r * digitCost (saSym tr r) (taSym tr r)) = L := by
  rw [finSum_K_ALL_split]
  have h0 : nsSym tr ⟨0, by decide⟩ * digitCost (saSym tr ⟨0, by decide⟩) (taSym tr ⟨0, by decide⟩) = 0 := by
    unfold nsSym saSym taSym symInfo digitCost; simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
  rw [h0, Nat.zero_add]
  have htree : finSum K_POS (fun i => (tr.get i.val).nd *
      (termCostA (tr.get i.val) + termCostB (tr.get i.val))) =
      (evalTree tr).sumCost := by
    have hfn := tr.finSum_cost
    rw [← hfn]
    have hrew : ∀ (n1 n2 : Nat) (heq : n1 = n2),
        finSum n1 (fun i => (tr.get i.val).nd * (termCostA (tr.get i.val) + termCostB (tr.get i.val))) =
        finSum n2 (fun i => (tr.get i.val).nd * (termCostA (tr.get i.val) + termCostB (tr.get i.val))) := by
      intro n1 n2 heq; subst heq; rfl
    exact hrew K_POS tr.size hsz.symm
  rw [← hcost, ← htree]
  apply finSum_congr; intro i
  unfold nsSym saSym taSym symInfo digitCost termCostA termCostB
  have h1 : 1 + i.val ≠ 0 := by omega
  have h2 : 1 + i.val ≤ K_POS := by have := i.isLt; omega
  have h3 : 1 + K_POS + i.val ≠ 0 := by omega
  have h4 : ¬ (1 + K_POS + i.val ≤ K_POS) := by omega
  have h5 : 1 + i.val - 1 = i.val := by omega
  have h6 : 1 + K_POS + i.val - 1 - K_POS = i.val := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  rw [← Nat.mul_add]

private theorem finSum_costB {tr : TermTree} (hsz : tr.size = K_POS)
    (hcost : (evalTree tr).sumCost = L) :
    finSum K_ALL (fun r => nsSym tr r * digitCost (sbSym tr r) (tbSym tr r)) = L := by
  rw [finSum_K_ALL_split]
  have h0 : nsSym tr ⟨0, by decide⟩ * digitCost (sbSym tr ⟨0, by decide⟩) (tbSym tr ⟨0, by decide⟩) = 0 := by
    unfold nsSym sbSym tbSym symInfo digitCost; simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
  rw [h0, Nat.zero_add]
  have htree : finSum K_POS (fun i => (tr.get i.val).nd *
      (termCostA (tr.get i.val) + termCostB (tr.get i.val))) =
      (evalTree tr).sumCost := by
    have hfn := tr.finSum_cost
    rw [← hfn]
    have hrew : ∀ (n1 n2 : Nat) (heq : n1 = n2),
        finSum n1 (fun i => (tr.get i.val).nd * (termCostA (tr.get i.val) + termCostB (tr.get i.val))) =
        finSum n2 (fun i => (tr.get i.val).nd * (termCostA (tr.get i.val) + termCostB (tr.get i.val))) := by
      intro n1 n2 heq; subst heq; rfl
    exact hrew K_POS tr.size hsz.symm
  rw [← hcost, ← htree]
  apply finSum_congr; intro i
  unfold nsSym sbSym tbSym symInfo digitCost termCostA termCostB
  have h1 : 1 + i.val ≠ 0 := by omega
  have h2 : 1 + i.val ≤ K_POS := by have := i.isLt; omega
  have h3 : 1 + K_POS + i.val ≠ 0 := by omega
  have h4 : ¬ (1 + K_POS + i.val ≤ K_POS) := by omega
  have h5 : 1 + i.val - 1 = i.val := by omega
  have h6 : 1 + K_POS + i.val - 1 - K_POS = i.val := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  rw [← Nat.mul_add, Nat.add_comm]

private theorem finSum_nE {tr : TermTree} (hsz : tr.size = K_POS)
    (hnE : n0 * E0 + 2 * (evalTree tr).sumNdEd = TOTAL_SUM_NE) :
    finSum K_ALL (fun r => nsSym tr r * EdSym tr r) = TOTAL_SUM_NE := by
  rw [finSum_K_ALL_split]
  have h0 : nsSym tr ⟨0, by decide⟩ * EdSym tr ⟨0, by decide⟩ = n0 * E0 := by
    unfold nsSym EdSym symInfo; simp only [↓reduceIte]
  have hp : finSum K_POS (fun i =>
      nsSym tr ⟨1 + i.val, by have := i.isLt; unfold K_ALL K_POS at *; omega⟩ *
        EdSym tr ⟨1 + i.val, by have := i.isLt; unfold K_ALL K_POS at *; omega⟩ +
      nsSym tr ⟨1 + K_POS + i.val, by have := i.isLt; unfold K_ALL K_POS at *; omega⟩ *
        EdSym tr ⟨1 + K_POS + i.val, by have := i.isLt; unfold K_ALL K_POS at *; omega⟩) =
      2 * (evalTree tr).sumNdEd := by
    have htree : finSum K_POS (fun i => (tr.get i.val).nd * (tr.get i.val).Ed) =
        (evalTree tr).sumNdEd := by
      have hfn := tr.finSum_ndEd
      rw [← hfn]
      have hrew : ∀ (n1 n2 : Nat) (heq : n1 = n2),
          finSum n1 (fun i => (tr.get i.val).nd * (tr.get i.val).Ed) =
          finSum n2 (fun i => (tr.get i.val).nd * (tr.get i.val).Ed) := by
        intro n1 n2 heq; subst heq; rfl
      exact hrew K_POS tr.size hsz.symm
    rw [← htree, Nat.two_mul, ← finSum_add_fn K_POS]
    apply finSum_congr; intro i
    unfold nsSym EdSym symInfo
    have h1 : 1 + i.val ≠ 0 := by omega
    have h2 : 1 + i.val ≤ K_POS := by have := i.isLt; omega
    have h3 : 1 + K_POS + i.val ≠ 0 := by omega
    have h4 : ¬ (1 + K_POS + i.val ≤ K_POS) := by omega
    have h5 : 1 + i.val - 1 = i.val := by omega
    have h6 : 1 + K_POS + i.val - 1 - K_POS = i.val := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  rw [h0, hp, hnE]

private theorem finProd_entropy_bound : ∀ (m : Nat) (ns Es : Fin m → Nat),
    (∀ r, 2 ^ (ns r * Es r) * (ns r ^ ns r) ^ S_SCALE ≤ (N ^ ns r) ^ S_SCALE) →
    2 ^ finSum m (fun r => ns r * Es r) * (finProd m (fun r => ns r ^ ns r)) ^ S_SCALE ≤
    (N ^ finSum m ns) ^ S_SCALE
  | 0, _, _, _ => by simp [finSum, finProd]
  | m + 1, ns, Es, h => by
    simp only [finSum, finProd]
    rw [Nat.pow_add 2, Nat.mul_pow, Nat.pow_add N, Nat.mul_pow]
    have hrec := finProd_entropy_bound m
      (fun r => ns ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r => Es ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r => h ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
    have hlast := h ⟨m, Nat.lt_succ_self m⟩
    have hmul := Nat.mul_le_mul hrec hlast
    have hL : (2 ^ finSum m (fun r => ns ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ * Es ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) *
        2 ^ (ns ⟨m, Nat.lt_succ_self m⟩ * Es ⟨m, Nat.lt_succ_self m⟩)) *
        ((finProd m (fun r => ns ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ^ ns ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)) ^ S_SCALE *
        (ns ⟨m, Nat.lt_succ_self m⟩ ^ ns ⟨m, Nat.lt_succ_self m⟩) ^ S_SCALE) =
        (2 ^ finSum m (fun r => ns ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ * Es ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) *
        (finProd m (fun r => ns ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ^ ns ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)) ^ S_SCALE) *
        (2 ^ (ns ⟨m, Nat.lt_succ_self m⟩ * Es ⟨m, Nat.lt_succ_self m⟩) *
        (ns ⟨m, Nat.lt_succ_self m⟩ ^ ns ⟨m, Nat.lt_succ_self m⟩) ^ S_SCALE) := by
      rw [Nat.mul_assoc (2 ^ finSum _ _) (2 ^ _),
          ← Nat.mul_assoc (2 ^ (_ * _)) ((finProd _ _) ^ S_SCALE),
          Nat.mul_comm (2 ^ (_ * _)) ((finProd _ _) ^ S_SCALE),
          Nat.mul_assoc ((finProd _ _) ^ S_SCALE) (2 ^ (_ * _)),
          ← Nat.mul_assoc (2 ^ finSum _ _) ((finProd _ _) ^ S_SCALE)]
    rw [hL]
    exact hmul

private theorem finProd_pos_of_pos : ∀ (m : Nat) (f : Fin m → Nat),
    (∀ r, 0 < f r) → 0 < finProd m f
  | 0, _, _ => Nat.zero_lt_one
  | m + 1, f, h => by
    simp only [finProd]
    exact Nat.mul_pos (finProd_pos_of_pos m (fun r => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r => h ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)) (h ⟨m, Nat.lt_succ_self m⟩)

private theorem diffset_exp_lower_gen (tr : TermTree)
    (hok : (evalTree tr).ok = true)
    (hsz : tr.size = K_POS)
    (hcnt : n0 + 2 * (evalTree tr).sumNd = N)
    (hcost : (evalTree tr).sumCost = L)
    (hnE : n0 * E0 + 2 * (evalTree tr).sumNdEd = TOTAL_SUM_NE)
    {nDiff : Nat} (hDiff : HasCard (Diffset setA) nDiff) :
    2 ^ NUM_EXP ≤ nDiff ^ S_SCALE := by
  have hKpos : 0 < K_ALL := by decide
  let M := typeCard N K_ALL hKpos (nsSym tr)
  -- Step 1: Inject the `M` words of exact type `nsSym tr` into `Diffset setA`
  rcases exists_typeClass_inj N K_ALL hKpos (nsSym tr) with ⟨wordOf, hwinj, hwtype⟩
  let g : Fin M → Int := fun j =>
    encodeInt Q N (fun i => diffSym tr (wordOf j i))
  have hg_inj : ∀ j1 j2, g j1 = g j2 → j1 = j2 := by
    intro j1 j2 heq
    apply hwinj
    have hvec : (fun i : Fin N => diffSym tr (wordOf j1 i)) =
        fun i => diffSym tr (wordOf j2 i) := by
      apply encodeInt_balanced_inj B N
      · intro i; have hp := sym_valid_props hok hsz (wordOf j1 i); exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
      · intro i; have hp := sym_valid_props hok hsz (wordOf j2 i); exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
      · exact heq
    funext i
    exact diffSym_inj hok hsz _ _ (congrFun hvec i)
  have hg_mem : ∀ j : Fin M, Diffset setA (g j) := by
    intro j
    let w := wordOf j
    let x := encodeInt Q N (fun i => digitVal (saSym tr (w i)) (taSym tr (w i)))
    let y := encodeInt Q N (fun i => digitVal (sbSym tr (w i)) (tbSym tr (w i)))
    refine ⟨x, y, ?_, ?_, ?_⟩
    · refine ⟨fun i => saSym tr (w i), fun i => taSym tr (w i), ?_, ?_, rfl⟩
      · intro i; exact (sym_valid_props hok hsz (w i)).1
      · rw [finSum_comp_eq_countOf K_ALL (fun r => digitCost (saSym tr r) (taSym tr r)) N w]
        have hcongr : finSum K_ALL (fun r => countOf N w r * digitCost (saSym tr r) (taSym tr r)) =
            finSum K_ALL (fun r => nsSym tr r * digitCost (saSym tr r) (taSym tr r)) := by
          apply finSum_congr; intro r; rw [hwtype j r]
        rw [hcongr, finSum_costA hsz hcost]; exact Nat.le_refl L
    · refine ⟨fun i => sbSym tr (w i), fun i => tbSym tr (w i), ?_, ?_, rfl⟩
      · intro i; exact (sym_valid_props hok hsz (w i)).2.1
      · rw [finSum_comp_eq_countOf K_ALL (fun r => digitCost (sbSym tr r) (tbSym tr r)) N w]
        have hcongr : finSum K_ALL (fun r => countOf N w r * digitCost (sbSym tr r) (tbSym tr r)) =
            finSum K_ALL (fun r => nsSym tr r * digitCost (sbSym tr r) (tbSym tr r)) := by
          apply finSum_congr; intro r; rw [hwtype j r]
        rw [hcongr, finSum_costB hsz hcost]; exact Nat.le_refl L
    · dsimp only [x, y, g]
      rw [← encodeInt_sub Q N]
      congr 1; funext i
      exact (sym_valid_props hok hsz (w i)).2.2.1
  have hM_le : M ≤ nDiff := hasCard_ge_of_inj hDiff g hg_inj hg_mem
  -- Step 2: Combine Csiszár–Körner with per-term entropy bounds
  have hsum_ns := finSum_nsSym hsz hcnt
  have hck := csiszar_korner_nat N K_ALL hKpos (nsSym tr) hsum_ns
  have hckS := nat_pow_le_pow_left hck S_SCALE
  rw [Nat.mul_pow, Nat.mul_pow] at hckS
  have hent := finProd_entropy_bound K_ALL (nsSym tr) (EdSym tr) (fun r =>
    term_entropy_pow_bound (sym_valid_props hok hsz r).2.2.2.2.2.2)
  rw [finSum_nE hsz hnE, hsum_ns] at hent
  have hchain := Nat.le_trans hent hckS
  have hprod_pos : 0 < (finProd K_ALL (fun r => nsSym tr r ^ nsSym tr r)) ^ S_SCALE := by
    apply Nat.pow_pos
    apply finProd_pos_of_pos
    intro r
    exact Nat.pow_pos (sym_valid_props hok hsz r).2.2.2.2.2.1
  have hstep1 : 2 ^ TOTAL_SUM_NE ≤ ((N + 1) ^ K_ALL) ^ S_SCALE * M ^ S_SCALE :=
    Nat.le_of_mul_le_mul_right hchain hprod_pos
  have hpow_pow : ∀ (a c b k : Nat), a ≤ 2 ^ c → (a ^ b) ^ k ≤ 2 ^ (c * b * k) := by
    intro a c b k h
    have h1 := nat_pow_le_pow_left (nat_pow_le_pow_left h b) k
    rw [← Nat.pow_mul 2 c b, ← Nat.pow_mul 2 (c * b) k] at h1
    exact h1
  have hov : ((N + 1) ^ K_ALL) ^ S_SCALE ≤ 2 ^ (80 * K_ALL * S_SCALE) :=
    hpow_pow (N + 1) 80 K_ALL S_SCALE N_succ_le_pow2_80
  have hstep2 : 2 ^ TOTAL_SUM_NE ≤ 2 ^ (80 * K_ALL * S_SCALE) * nDiff ^ S_SCALE :=
    Nat.le_trans hstep1 (Nat.mul_le_mul hov (nat_pow_le_pow_left hM_le S_SCALE))
  have hsplit : TOTAL_SUM_NE = 80 * K_ALL * S_SCALE + NUM_EXP := by
    unfold NUM_EXP
    exact (Nat.add_sub_of_le total_sum_nE_ge_overhead).symm
  rw [hsplit, Nat.pow_add] at hstep2
  exact Nat.le_of_mul_le_mul_left hstep2 (Nat.pow_pos (by decide))

theorem diffset_exp_lower {nDiff : Nat} (hDiff : HasCard (Diffset setA) nDiff) :
    2 ^ NUM_EXP ≤ nDiff ^ S_SCALE :=
  diffset_exp_lower_gen allPosTree allPosTree_ok allPosTree_size
    total_count_eq total_cost_eq total_sum_nE_eq hDiff

/-! ## Headline Theorems (`C_3e > 1.2725583638973` and `C_3e > 1.27255836389`) -/

private theorem pow_cancel_lt {a b M : Nat} (h : a ^ M < b ^ M) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · exfalso
    have hle : b ≤ a := by omega
    have hp := nat_pow_le_pow_left hle M
    omega

private theorem pow2_strict_mono {x y : Nat} (h : x < y) : 2 ^ x < 2 ^ y := by
  have heq : y = x + (y - x) := (Nat.add_sub_of_le (Nat.le_of_lt h)).symm
  have hpos : 1 ≤ y - x := by omega
  have hge2 : 2 ≤ 2 ^ (y - x) := by
    have h1 : y - x = (y - x - 1) + 1 := by omega
    rw [h1, Nat.pow_succ]
    have hp : 0 < 2 ^ (y - x - 1) := Nat.pow_pos (by decide)
    omega
  rw [heq, Nat.pow_add]
  have hxpos : 0 < 2 ^ x := Nat.pow_pos (by decide)
  have : 2 ^ x * 2 ≤ 2 ^ x * 2 ^ (y - x) := Nat.mul_le_mul_left _ hge2
  omega

private theorem c3e_ratio_of_exp {P_e Q_e : Nat} (hexp : Q_e * NUM_EXP > P_e * DEN_EXP) :
    ∃ (A : Int → Prop) (nA nDiff nSum : Nat),
      HasCard A nA ∧ nA ≥ 1 ∧
      HasCard (Diffset A) nDiff ∧
      HasCard (Sumset A) nSum ∧
      nSum ≥ 2 ∧
      nDiff ^ Q_e > nSum ^ P_e := by
  have hA_bnd : ∀ z, setA z → (0 : Int) ≤ z ∧ z < (0 : Int) + ((Q ^ N : Nat) : Int) := fun _ hx => by
    rw [Int.zero_add]; exact setA_bounds hx
  have hSum_bnd : ∀ z, Sumset setA z → (0 : Int) ≤ z ∧ z < (0 : Int) + ((2 * Q ^ N : Nat) : Int) := fun _ hz => by
    rw [Int.zero_add]; exact sumsetA_bounds hz
  rcases hasCard_of_bounded 0 (Q ^ N) hA_bnd with ⟨nA, hA⟩
  rcases hasCard_of_bounded 0 (2 * Q ^ N) hSum_bnd with ⟨nSum, hSum⟩
  rcases hasCard_of_bounded (-((Q ^ N : Nat) : Int)) (2 * Q ^ N) (fun _ hz => diffsetA_bounds hz) with ⟨nDiff, hDiff⟩
  have hnA : nA ≥ 1 := by
    apply hasCard_ge_of_inj hA (fun (_ : Fin 1) => (0 : Int))
    · intro i j _; exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    · intro _; exact zero_mem_setA
  have hnSum : nSum ≥ 2 := by
    let g2 : Fin 2 → Int := fun i => if i.val = 0 then 0 else 284
    apply hasCard_ge_of_inj hSum g2
    · intro i j hij
      dsimp only [g2] at hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi, hj, ↓reduceIte] at hij; omega
      · simp only [hi, hj, ↓reduceIte] at hij; omega
      · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    · intro i
      dsimp only [g2]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]; exact ⟨0, 0, zero_mem_setA, zero_mem_setA, rfl⟩
      · simp only [hi, ↓reduceIte]; exact ⟨0, 284, zero_mem_setA, elem284_mem_setA, rfl⟩
  have hU := sumset_exp_upper hSum
  have hL := diffset_exp_lower hDiff
  have hU_P : (nSum ^ P_e) ^ S_SCALE ≤ 2 ^ (P_e * DEN_EXP) := by
    have h1 := nat_pow_le_pow_left hU P_e
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm S_SCALE P_e, Nat.pow_mul nSum P_e S_SCALE,
        Nat.mul_comm DEN_EXP P_e] at h1
    exact h1
  have hL_Q : 2 ^ (Q_e * NUM_EXP) ≤ (nDiff ^ Q_e) ^ S_SCALE := by
    have h1 := nat_pow_le_pow_left hL Q_e
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm NUM_EXP Q_e, Nat.mul_comm S_SCALE Q_e,
        Nat.pow_mul nDiff Q_e S_SCALE] at h1
    exact h1
  have hstrict : (nSum ^ P_e) ^ S_SCALE < (nDiff ^ Q_e) ^ S_SCALE :=
    Nat.lt_of_le_of_lt hU_P (Nat.lt_of_lt_of_le (pow2_strict_mono hexp) hL_Q)
  have hfinal : nSum ^ P_e < nDiff ^ Q_e := pow_cancel_lt hstrict
  exact ⟨setA, nA, nDiff, nSum, hA, hnA, hDiff, hSum, hnSum, hfinal⟩

/-- Main headline theorem: explicit finite non-empty `A ⊂ ℤ` with `|A + A| ≥ 2` and
    `|A - A| ^ 10^13 > |A + A| ^ 12725583638973`, i.e., `C_3e > 1.2725583638973`. -/
theorem c3e_world_record :
    ∃ (A : Int → Prop) (nA nDiff nSum : Nat),
      HasCard A nA ∧ nA ≥ 1 ∧
      HasCard (Diffset A) nDiff ∧
      HasCard (Sumset A) nSum ∧
      nSum ≥ 2 ∧
      nDiff ^ 10000000000000 > nSum ^ 12725583638973 :=
  @c3e_ratio_of_exp 12725583638973 10000000000000 final_exp_ineq_14

/-- 12-digit corollary: `|A - A| ^ 10^11 > |A + A| ^ 127255836389` (`C_3e > 1.27255836389`). -/
theorem c3e_gt_127255836389 :
    ∃ (A : Int → Prop) (nA nDiff nSum : Nat),
      HasCard A nA ∧ nA ≥ 1 ∧
      HasCard (Diffset A) nDiff ∧
      HasCard (Sumset A) nSum ∧
      nSum ≥ 2 ∧
      nDiff ^ 100000000000 > nSum ^ 127255836389 :=
  @c3e_ratio_of_exp 127255836389 100000000000 final_exp_ineq_12

end C3eRecord
