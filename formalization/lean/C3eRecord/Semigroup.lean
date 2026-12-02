module

/-
  C3eRecord.Semigroup
  ===================
  Semigroup `<4, 5>` closure, O(1) exact minimum-cost decomposition of
  `z = 71*u + 72*v` (`u, v ∈ <4, 5>`) for `z ≤ 26208`, verified power tables
  `powA`/`powB`, and kernel-checked Chernoff partition sum `Z_fp_hi`.
  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

public import C3eRecord.FixedPoint
public import C3eRecord.Chernoff
public import C3eRecord.SemigroupTables

@[expose] public section

namespace C3eRecord

def B : Nat := 13104
def Q : Nat := 26209
def N : Nat := 1000000000000000000000000
def L : Nat := 16933370200635035117298054925

def Y_num : Nat := 79222410555626976487105416364
def A1 : Nat := 67458807473087305476244139056
def B1 : Nat := 67453909968740400487426136448

def Z_fp_hi : Nat := 1061918135611852957753409792000
def E_Z : Nat := 69074117230081911668
def E_y : Nat := 1932173838113270

theorem Q_eq : Q = 2 * B + 1 := rfl
theorem Q_pos : 0 < Q := by decide
theorem Y_num_le_FP : Y_num ≤ FP := by decide
theorem Y_num_pos : 0 < Y_num := by decide
theorem Z_fp_hi_pos : 0 < Z_fp_hi := by decide

/-- Membership in the numerical semigroup `<4, 5> = ℕ \ {1, 2, 3, 6, 7, 11}`. -/
@[inline] def inS (n : Nat) : Bool :=
  n != 1 && n != 2 && n != 3 && n != 6 && n != 7 && n != 11

theorem inS_iff (n : Nat) :
    inS n = true ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 11 := by
  unfold inS
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]

theorem inS_zero : inS 0 = true := rfl
theorem inS_four : inS 4 = true := rfl

theorem inS_ge_twelve {n : Nat} (h : 12 ≤ n) : inS n = true := by
  rw [inS_iff]; omega

theorem inS_add {a b : Nat} (ha : inS a = true) (hb : inS b = true) :
    inS (a + b) = true := by
  rw [inS_iff] at ha hb ⊢
  omega

/-! ## O(1) Exact Minimum-Cost Decomposition for `71*u + 72*v = z` -/

/-- Returns the minimum-cost `(u, v) ∈ <4, 5>²` solving `71*u + 72*v = z`, if any exists.
    Since `u ≡ -z (mod 72)` and cost `2215*u + 2216*v` increases by `+2144` per step
    `(u, v) ↦ (u + 72, v - 71)`, only `j = 0` (`u0`) and `j = 1` (`u0 + 72`) can ever
    be optimal. -/
def minCostUV (z : Nat) : Option (Nat × Nat) :=
  let u0 := (72 - z % 72) % 72
  if 71 * u0 ≤ z then
    let v0 := (z - 71 * u0) / 72
    if inS u0 && inS v0 then
      some (u0, v0)
    else
      let u1 := u0 + 72
      if 71 * u1 ≤ z then
        let v1 := (z - 71 * u1) / 72
        if inS u1 && inS v1 then
          some (u1, v1)
        else
          none
      else
        none
  else
    none

theorem minCostUV_valid {z u' v' : Nat} (h : minCostUV z = some (u', v')) :
    inS u' = true ∧ inS v' = true ∧ 71 * u' + 72 * v' = z ∧ u' ≤ 83 ∧ v' ≤ z / 72 := by
  unfold minCostUV at h
  dsimp only at h
  generalize hu0_def : (72 - z % 72) % 72 = u0 at h
  have hu0_lt : u0 < 72 := by omega
  by_cases h1 : 71 * u0 ≤ z
  · simp only [h1, ↓reduceIte] at h
    generalize hv0_def : (z - 71 * u0) / 72 = v0 at h
    have hdiv0 : 71 * u0 + 72 * v0 = z := by omega
    by_cases hs0 : (inS u0 && inS v0) = true
    · simp only [hs0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true] at hs0
      exact ⟨hs0.1, hs0.2, hdiv0, by omega, by omega⟩
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : 71 * (u0 + 72) ≤ z
      · simp only [h2, ↓reduceIte] at h
        generalize hv1_def : (z - 71 * (u0 + 72)) / 72 = v1 at h
        have hdiv1 : 71 * (u0 + 72) + 72 * v1 = z := by omega
        by_cases hs1 : (inS (u0 + 72) && inS v1) = true
        · simp only [hs1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true] at hs1
          have hv0_inS : inS v0 = true := inS_ge_twelve (by omega)
          have hu0_le : u0 ≤ 11 := by
            by_cases hle : u0 ≤ 11
            · exact hle
            · exfalso
              have hu0_inS : inS u0 = true := inS_ge_twelve (by omega)
              exact hs0 ((Bool.and_eq_true _ _).mpr ⟨hu0_inS, hv0_inS⟩)
          exact ⟨hs1.1, hs1.2, hdiv1, by omega, by omega⟩
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      · simp only [h2, ↓reduceIte] at h
        cases h
  · simp only [h1, ↓reduceIte] at h
    cases h

theorem minCostUV_spec {z u v : Nat} (hu : inS u = true) (hv : inS v = true)
    (hsum : 71 * u + 72 * v = z) :
    ∃ u' v', minCostUV z = some (u', v') ∧
      u' ≤ 83 ∧ v' ≤ z / 72 ∧
      2215 * u' + 2216 * v' ≤ 2215 * u + 2216 * v := by
  unfold minCostUV
  dsimp only
  generalize hu0_def : (72 - z % 72) % 72 = u0
  have hu_mod : u % 72 = u0 := by omega
  let j := u / 72
  have hu_eq : u = u0 + 72 * j := by omega
  have h1 : 71 * u0 ≤ z := by omega
  simp only [h1, ↓reduceIte]
  generalize hv0_def : (z - 71 * u0) / 72 = v0
  have hv0_eq : v0 = v + 71 * j := by omega
  by_cases hs0 : (inS u0 && inS v0) = true
  · simp only [hs0, ↓reduceIte]
    refine ⟨u0, v0, rfl, by omega, by omega, ?_⟩
    omega
  · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
    have hj_pos : 1 ≤ j := by
      by_cases hge : 1 ≤ j
      · exact hge
      · exfalso
        have hjz : j = 0 := by omega
        have hu0_eq : u0 = u := by omega
        have hv0_eq' : v0 = v := by omega
        rw [hu0_eq, hv0_eq'] at hs0
        exact hs0 ((Bool.and_eq_true _ _).mpr ⟨hu, hv⟩)
    have h2 : 71 * (u0 + 72) ≤ z := by omega
    simp only [h2, ↓reduceIte]
    generalize hv1_def : (z - 71 * (u0 + 72)) / 72 = v1
    have hv1_eq : v1 = v + 71 * (j - 1) := by omega
    have hu1_inS : inS (u0 + 72) = true := inS_ge_twelve (by omega)
    have hv1_inS : inS v1 = true := by
      by_cases hj1 : j = 1
      · have : v1 = v := by omega
        rw [this]; exact hv
      · exact inS_ge_twelve (by omega)
    have hs1 : (inS (u0 + 72) && inS v1) = true := (Bool.and_eq_true _ _).mpr ⟨hu1_inS, hv1_inS⟩
    simp only [hs1, ↓reduceIte]
    have hv0_inS : inS v0 = true := inS_ge_twelve (by omega)
    have hu0_le : u0 ≤ 11 := by
      by_cases hle : u0 ≤ 11
      · exact hle
      · exfalso
        have hu0_inS : inS u0 = true := inS_ge_twelve (by omega)
        exact hs0 ((Bool.and_eq_true _ _).mpr ⟨hu0_inS, hv0_inS⟩)
    refine ⟨u0 + 72, v1, rfl, by omega, by omega, ?_⟩
    omega

/-! ## Verified Fixed-Point Power Tables `powA` and `powB` -/

@[inline] def getPowA (u : Nat) : Nat := powATree.get 7 u
@[inline] def getPowB (v : Nat) : Nat := powBTree.get 9 v

private theorem fpPow_step_mul {a e x y e2 : Nat}
    (hx : a ^ e * FP ≤ x * FP ^ e) (hy : a ^ e2 * FP ≤ y * FP ^ e2) :
    a ^ (e + e2) * FP ≤ fpMulHi x y * FP ^ (e + e2) := by
  have hmul := fpMulHi_spec x y
  have hL : a ^ (e + e2) * FP * FP = (a ^ e * FP) * (a ^ e2 * FP) := by
    rw [Nat.pow_add a, Nat.mul_assoc (a ^ e) (a ^ e2) FP,
        Nat.mul_assoc (a ^ e) FP (a ^ e2 * FP), Nat.mul_comm FP (a ^ e2 * FP),
        ← Nat.mul_assoc (a ^ e) (a ^ e2 * FP) FP]
  have hR : (x * FP ^ e) * (y * FP ^ e2) = (x * y) * FP ^ (e + e2) := by
    rw [Nat.pow_add FP, Nat.mul_assoc x (FP ^ e) (y * FP ^ e2),
        ← Nat.mul_assoc (FP ^ e) y (FP ^ e2), Nat.mul_comm (FP ^ e) y,
        Nat.mul_assoc y (FP ^ e) (FP ^ e2), ← Nat.mul_assoc x y]
  have hcomb : a ^ (e + e2) * FP * FP ≤ fpMulHi x y * FP ^ (e + e2) * FP := by
    calc
      a ^ (e + e2) * FP * FP
          = (a ^ e * FP) * (a ^ e2 * FP) := hL
      _ ≤ (x * FP ^ e) * (y * FP ^ e2) := Nat.mul_le_mul hx hy
      _ = (x * y) * FP ^ (e + e2) := hR
      _ ≤ (fpMulHi x y * FP) * FP ^ (e + e2) := Nat.mul_le_mul_right _ hmul
      _ = fpMulHi x y * FP ^ (e + e2) * FP := by
          rw [Nat.mul_assoc, Nat.mul_comm FP (FP ^ (e + e2)), ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hcomb fp_pos

-- Structural binary-chain exponentiation: `fpPowHiBin a fuel e` divides by 2 every step.
private def fpPowHiBin (a : Nat) : Nat → Nat → Nat
  | 0, _ => FP
  | fuel + 1, e =>
      if e == 0 then FP
      else
        let h := fpPowHiBin a fuel (e / 2)
        let sq := fpMulHi h h
        if e % 2 == 0 then sq else fpMulHi sq a

private theorem fpPowHiBin_spec (a : Nat) : ∀ fuel e,
    e < 2 ^ fuel → a ^ e * FP ≤ fpPowHiBin a fuel e * FP ^ e
  | 0, e, he => by
    have : e = 0 := by omega
    subst this; simp [fpPowHiBin]
  | fuel + 1, e, he => by
    unfold fpPowHiBin
    by_cases h0 : e == 0
    · simp only [h0, ↓reduceIte]
      have : e = 0 := beq_iff_eq.mp h0
      subst this; simp
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hrec := fpPowHiBin_spec a fuel (e / 2) hhalf
      have hsq := fpPow_step_mul hrec hrec
      by_cases hev : e % 2 == 0
      · simp only [hev, ↓reduceIte]
        have hm : e % 2 = 0 := beq_iff_eq.mp hev
        have heq : e / 2 + e / 2 = e := by omega
        rw [heq] at hsq
        exact hsq
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hm : e % 2 = 1 := by
          have : e % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
          omega
        have h1 : a ^ 1 * FP ≤ a * FP ^ 1 := by simp
        have hstep := fpPow_step_mul hsq h1
        have heq : e / 2 + e / 2 + 1 = e := by omega
        rw [heq] at hstep
        exact hstep

private theorem A1_eq : fpPowHiBin Y_num 12 2215 = A1 := rfl
theorem B1_eq : fpMulHi A1 Y_num = B1 := rfl

theorem A1_spec : Y_num ^ 2215 * FP ≤ A1 * FP ^ 2215 := by
  rw [← A1_eq]
  exact fpPowHiBin_spec Y_num 12 2215 (by decide)

theorem B1_spec : Y_num ^ 2216 * FP ≤ B1 * FP ^ 2216 := by
  have h1 : Y_num ^ 1 * FP ≤ Y_num * FP ^ 1 := by simp
  have hstep := fpPow_step_mul A1_spec h1
  rw [B1_eq] at hstep
  have h2216 : (2215 + 1 : Nat) = 2216 := rfl
  rw [h2216] at hstep
  exact hstep

/-- Balanced range checker for `get (i + 1) == fpMulHi (get i) step` over `[lo, lo + 2^d)`. -/
def checkStepPow2 (get : Nat → Nat) (step : Nat) : Nat → Nat → Bool
  | 0, lo => get (lo + 1) == fpMulHi (get lo) step
  | d + 1, lo => checkStepPow2 get step d lo && checkStepPow2 get step d (lo + 2 ^ d)

theorem checkStepPow2_sound (get : Nat → Nat) (step : Nat) : ∀ (d lo i : Nat),
    checkStepPow2 get step d lo = true →
    lo ≤ i → i < lo + 2 ^ d →
    get (i + 1) = fpMulHi (get i) step
  | 0, lo, i, h, hlo, hhi => by
    have heq : i = lo := by omega
    subst heq
    unfold checkStepPow2 at h
    exact beq_iff_eq.mp h
  | d + 1, lo, i, h, hlo, hhi => by
    unfold checkStepPow2 at h
    simp only [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    by_cases hlt : i < lo + 2 ^ d
    · exact checkStepPow2_sound get step d lo i h.1 hlo hlt
    · exact checkStepPow2_sound get step d (lo + 2 ^ d) i h.2 (by omega) (by omega)

theorem powA_base : getPowA 0 = FP := rfl
theorem powB_base : getPowB 0 = FP := rfl
theorem powA_chain1 : checkStepPow2 getPowA A1 6 0 = true := rfl
theorem powA_chain2 : checkStepPow2 getPowA A1 5 64 = true := rfl
theorem powB_chain : checkStepPow2 getPowB B1 8 0 = true := rfl
theorem powB_chain2 : checkStepPow2 getPowB B1 7 256 = true := rfl

private theorem pow_table_ind (get : Nat → Nat) (step c : Nat)
    (hbase : get 0 = FP)
    (hstep_spec : Y_num ^ c * FP ≤ step * FP ^ c)
    (hlim : Nat)
    (hchain : ∀ i, i < hlim → get (i + 1) = fpMulHi (get i) step) :
    ∀ u, u ≤ hlim → Y_num ^ (c * u) * FP ≤ get u * FP ^ (c * u) := by
  intro u
  induction u with
  | zero =>
    intro _
    rw [hbase, Nat.mul_zero, Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact Nat.le_refl _
  | succ u ih =>
    intro hu
    have hprev := ih (by omega)
    have hrec := hchain u (by omega)
    have hmul := fpMulHi_spec (get u) step
    rw [← hrec] at hmul
    have hexp : c * (u + 1) = c * u + c := Nat.mul_succ c u
    have hL : Y_num ^ (c * (u + 1)) * FP * FP = (Y_num ^ (c * u) * FP) * (Y_num ^ c * FP) := by
      rw [hexp, Nat.pow_add Y_num,
          Nat.mul_assoc (Y_num ^ (c * u)) (Y_num ^ c) FP,
          Nat.mul_assoc (Y_num ^ (c * u)) FP (Y_num ^ c * FP),
          Nat.mul_comm FP (Y_num ^ c * FP),
          ← Nat.mul_assoc (Y_num ^ (c * u)) (Y_num ^ c * FP) FP]
    have hR : (get u * FP ^ (c * u)) * (step * FP ^ c) = (get u * step) * FP ^ (c * (u + 1)) := by
      rw [hexp, Nat.pow_add FP,
          Nat.mul_assoc (get u) (FP ^ (c * u)) (step * FP ^ c),
          ← Nat.mul_assoc (FP ^ (c * u)) step (FP ^ c),
          Nat.mul_comm (FP ^ (c * u)) step,
          Nat.mul_assoc step (FP ^ (c * u)) (FP ^ c),
          ← Nat.mul_assoc (get u) step]
    have hcomb : Y_num ^ (c * (u + 1)) * FP * FP ≤ get (u + 1) * FP ^ (c * (u + 1)) * FP := by
      calc
        Y_num ^ (c * (u + 1)) * FP * FP
            = (Y_num ^ (c * u) * FP) * (Y_num ^ c * FP) := hL
        _ ≤ (get u * FP ^ (c * u)) * (step * FP ^ c) := Nat.mul_le_mul hprev hstep_spec
        _ = (get u * step) * FP ^ (c * (u + 1)) := hR
        _ ≤ (get (u + 1) * FP) * FP ^ (c * (u + 1)) := Nat.mul_le_mul_right _ hmul
        _ = get (u + 1) * FP ^ (c * (u + 1)) * FP := by
            rw [Nat.mul_assoc, Nat.mul_comm FP (FP ^ (c * (u + 1))), ← Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hcomb fp_pos

theorem powA_spec (u : Nat) (hu : u ≤ 83) :
    Y_num ^ (2215 * u) * FP ≤ getPowA u * FP ^ (2215 * u) :=
  pow_table_ind getPowA A1 2215 powA_base A1_spec 96
    (fun i hi => by
      by_cases h64 : i < 64
      · exact checkStepPow2_sound getPowA A1 6 0 i powA_chain1 (Nat.zero_le i) h64
      · exact checkStepPow2_sound getPowA A1 5 64 i powA_chain2 (by omega) (by omega))
    u (by omega)

theorem powB_spec (v : Nat) (hv : v ≤ 364) :
    Y_num ^ (2216 * v) * FP ≤ getPowB v * FP ^ (2216 * v) :=
  pow_table_ind getPowB B1 2216 powB_base B1_spec 384
    (fun i hi => by
      by_cases h256 : i < 256
      · exact checkStepPow2_sound getPowB B1 8 0 i powB_chain (Nat.zero_le i) h256
      · exact checkStepPow2_sound getPowB B1 7 256 i powB_chain2 (by omega) (by omega))
    v (by omega)

/-! ## Per-Symbol Sumset Weight & Cost -/

def sumWt (z : Nat) : Nat :=
  if z < Q then
    match minCostUV z with
    | some (u, v) => fpMulHi (getPowA u) (getPowB v)
    | none => 0
  else
    0

def sumCost (z : Fin Q) : Nat :=
  match minCostUV z.val with
  | some (u, v) => 2215 * u + 2216 * v
  | none => 0

def sumValid (z : Fin Q) : Prop :=
  (minCostUV z.val).isSome = true

theorem sumWt_coord_spec (z : Fin Q) (hv : sumValid z) :
    Y_num ^ sumCost z * FP ≤ sumWt z.val * FP ^ sumCost z := by
  unfold sumValid at hv
  unfold sumWt sumCost
  simp only [z.isLt, ↓reduceIte]
  cases hmin : minCostUV z.val with
  | none =>
    rw [hmin] at hv; simp at hv
  | some p =>
    rcases p with ⟨u, v⟩
    have hval := minCostUV_valid hmin
    have hz_le : z.val ≤ 26208 := by have := z.isLt; unfold Q at this; omega
    have hu_le : u ≤ 83 := hval.2.2.2.1
    have hv_le : v ≤ 364 := by have := hval.2.2.2.2; omega
    have hA := powA_spec u hu_le
    have hB := powB_spec v hv_le
    have hmul := fpMulHi_spec (getPowA u) (getPowB v)
    have hL : Y_num ^ (2215 * u + 2216 * v) * FP * FP =
        (Y_num ^ (2215 * u) * FP) * (Y_num ^ (2216 * v) * FP) := by
      rw [Nat.pow_add Y_num,
          Nat.mul_assoc (Y_num ^ (2215 * u)) (Y_num ^ (2216 * v)) FP,
          Nat.mul_assoc (Y_num ^ (2215 * u)) FP (Y_num ^ (2216 * v) * FP),
          Nat.mul_comm FP (Y_num ^ (2216 * v) * FP),
          ← Nat.mul_assoc (Y_num ^ (2215 * u)) (Y_num ^ (2216 * v) * FP) FP]
    have hR : (getPowA u * FP ^ (2215 * u)) * (getPowB v * FP ^ (2216 * v)) =
        (getPowA u * getPowB v) * FP ^ (2215 * u + 2216 * v) := by
      rw [Nat.pow_add FP,
          Nat.mul_assoc (getPowA u) (FP ^ (2215 * u)) (getPowB v * FP ^ (2216 * v)),
          ← Nat.mul_assoc (FP ^ (2215 * u)) (getPowB v) (FP ^ (2216 * v)),
          Nat.mul_comm (FP ^ (2215 * u)) (getPowB v),
          Nat.mul_assoc (getPowB v) (FP ^ (2215 * u)) (FP ^ (2216 * v)),
          ← Nat.mul_assoc (getPowA u) (getPowB v)]
    have hcomb : Y_num ^ (2215 * u + 2216 * v) * FP * FP ≤
        fpMulHi (getPowA u) (getPowB v) * FP ^ (2215 * u + 2216 * v) * FP := by
      calc
        Y_num ^ (2215 * u + 2216 * v) * FP * FP
            = (Y_num ^ (2215 * u) * FP) * (Y_num ^ (2216 * v) * FP) := hL
        _ ≤ (getPowA u * FP ^ (2215 * u)) * (getPowB v * FP ^ (2216 * v)) :=
            Nat.mul_le_mul hA hB
        _ = (getPowA u * getPowB v) * FP ^ (2215 * u + 2216 * v) := hR
        _ ≤ (fpMulHi (getPowA u) (getPowB v) * FP) * FP ^ (2215 * u + 2216 * v) :=
            Nat.mul_le_mul_right _ hmul
        _ = fpMulHi (getPowA u) (getPowB v) * FP ^ (2215 * u + 2216 * v) * FP := by
            rw [Nat.mul_assoc, Nat.mul_comm FP (FP ^ (2215 * u + 2216 * v)), ← Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hcomb fp_pos

theorem sumCost_le_of_uv (z : Fin Q) (u v : Nat) (hu : inS u = true) (hv : inS v = true)
    (hsum : 71 * u + 72 * v = z.val) :
    sumValid z ∧ sumCost z ≤ 2215 * u + 2216 * v := by
  rcases minCostUV_spec hu hv hsum with ⟨u', v', hmin, _, _, hle⟩
  unfold sumValid sumCost
  rw [hmin]
  exact ⟨rfl, hle⟩

/-! ## Kernel-Checked Partition Function `finSum Q sumWt ≤ Z_fp_hi` -/

def sumRange (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f lo n + f (lo + n)

def sumPow2 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

theorem finSum_eq_sumRange (f : Nat → Nat) : ∀ n, finSum n (fun i => f i.val) = sumRange f 0 n
  | 0 => rfl
  | n + 1 => by
    simp only [finSum, sumRange, Nat.zero_add]
    rw [finSum_eq_sumRange f n]

theorem sumRange_add (f : Nat → Nat) (lo a : Nat) : ∀ b,
    sumRange f lo (a + b) = sumRange f lo a + sumRange f (lo + a) b
  | 0 => by simp [sumRange]
  | b + 1 => by
    change sumRange f lo ((a + b) + 1) = sumRange f lo a + (sumRange f (lo + a) b + f (lo + a + b))
    simp only [sumRange]
    rw [sumRange_add f lo a b, Nat.add_assoc (lo) a b, Nat.add_assoc]

theorem sumRange_mono (f : Nat → Nat) (lo : Nat) : ∀ {a b : Nat}, a ≤ b →
    sumRange f lo a ≤ sumRange f lo b := by
  intro a b hab
  have h : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  rw [h, sumRange_add]
  exact Nat.le_add_right _ _

theorem sumRange_eq_sumPow2 (f : Nat → Nat) : ∀ d lo, sumRange f lo (2 ^ d) = sumPow2 f d lo
  | 0, lo => by simp [sumRange, sumPow2]
  | d + 1, lo => by
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    rw [h2, sumRange_add, sumRange_eq_sumPow2 f d lo, sumRange_eq_sumPow2 f d (lo + 2 ^ d)]
    rfl

private theorem z_chunk_0 : sumPow2 sumWt 11 0 = 942700675183857269825184286551 := rfl
private theorem z_chunk_1 : sumPow2 sumWt 11 2048 = 116698161904752125128226870528 := rfl
private theorem z_chunk_2 : sumPow2 sumWt 11 4096 = 2484050933031559374487962867 := rfl
private theorem z_chunk_3 : sumPow2 sumWt 11 6144 = 34883223342794404713571105 := rfl
private theorem z_chunk_4 : sumPow2 sumWt 11 8192 = 360613475633355038442806 := rfl
private theorem z_chunk_5 : sumPow2 sumWt 11 10240 = 3714763563036541134977 := rfl
private theorem z_chunk_6 : sumPow2 sumWt 11 12288 = 38232695589979729921 := rfl
private theorem z_chunk_7 : sumPow2 sumWt 11 14336 = 393222863153204814 := rfl
private theorem z_chunk_8 : sumPow2 sumWt 11 16384 = 4052114857838738 := rfl
private theorem z_chunk_9 : sumPow2 sumWt 11 18432 = 41627448458819 := rfl
private theorem z_chunk_10 : sumPow2 sumWt 11 20480 = 429324919170 := rfl
private theorem z_chunk_11 : sumPow2 sumWt 11 22528 = 4408618571 := rfl
private theorem z_chunk_12 : sumPow2 sumWt 11 24576 = 44753133 := rfl

theorem finSum_sumWt_le : finSum Q (fun z => sumWt z.val) ≤ Z_fp_hi := by
  rw [finSum_eq_sumRange]
  have hle : sumRange sumWt 0 Q ≤ sumRange sumWt 0 26624 := sumRange_mono sumWt 0 (by decide)
  have hdecomp : sumRange sumWt 0 26624 =
      sumPow2 sumWt 11 0 + sumPow2 sumWt 11 2048 + sumPow2 sumWt 11 4096 +
      sumPow2 sumWt 11 6144 + sumPow2 sumWt 11 8192 + sumPow2 sumWt 11 10240 +
      sumPow2 sumWt 11 12288 + sumPow2 sumWt 11 14336 + sumPow2 sumWt 11 16384 +
      sumPow2 sumWt 11 18432 + sumPow2 sumWt 11 20480 + sumPow2 sumWt 11 22528 +
      sumPow2 sumWt 11 24576 := by
    have hstep : ∀ k, sumRange sumWt 0 (k + 2048) = sumRange sumWt 0 k + sumPow2 sumWt 11 k := fun k => by
      rw [sumRange_add, Nat.zero_add]
      exact congrArg (sumRange sumWt 0 k + ·) (sumRange_eq_sumPow2 sumWt 11 k)
    have h0 : sumRange sumWt 0 2048 = sumPow2 sumWt 11 0 := sumRange_eq_sumPow2 sumWt 11 0
    rw [show (26624 : Nat) = 24576 + 2048 from rfl, hstep 24576,
        show (24576 : Nat) = 22528 + 2048 from rfl, hstep 22528,
        show (22528 : Nat) = 20480 + 2048 from rfl, hstep 20480,
        show (20480 : Nat) = 18432 + 2048 from rfl, hstep 18432,
        show (18432 : Nat) = 16384 + 2048 from rfl, hstep 16384,
        show (16384 : Nat) = 14336 + 2048 from rfl, hstep 14336,
        show (14336 : Nat) = 12288 + 2048 from rfl, hstep 12288,
        show (12288 : Nat) = 10240 + 2048 from rfl, hstep 10240,
        show (10240 : Nat) = 8192 + 2048 from rfl, hstep 8192,
        show (8192 : Nat) = 6144 + 2048 from rfl, hstep 6144,
        show (6144 : Nat) = 4096 + 2048 from rfl, hstep 4096,
        show (4096 : Nat) = 2048 + 2048 from rfl, hstep 2048, h0]
  rw [hdecomp, z_chunk_0, z_chunk_1, z_chunk_2, z_chunk_3, z_chunk_4, z_chunk_5,
      z_chunk_6, z_chunk_7, z_chunk_8, z_chunk_9, z_chunk_10, z_chunk_11, z_chunk_12] at hle
  exact hle

/-! ## Dyadic Upper Bounds on `Z_fp_hi` and `FP / Y_num` -/

theorem Z_fp_hi_le_exp2 : Z_fp_hi ≤ fpExp2Lo E_Z := by decide
theorem inv_Y_le_exp2 : FP * FP ≤ Y_num * fpExp2Lo E_y := by decide

theorem Z_fp_hi_pow_bound : Z_fp_hi ^ S_SCALE ≤ 2 ^ E_Z * FP ^ S_SCALE :=
  Nat.le_trans (nat_pow_le_pow_left Z_fp_hi_le_exp2 S_SCALE) (fpExp2Lo_spec E_Z)

theorem inv_Y_pow_bound : FP ^ S_SCALE ≤ 2 ^ E_y * Y_num ^ S_SCALE := by
  have h1 := nat_pow_le_pow_left inv_Y_le_exp2 S_SCALE
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  have h2 := Nat.mul_le_mul_left (Y_num ^ S_SCALE) (fpExp2Lo_spec E_y)
  have h3 := Nat.le_trans h1 h2
  have hR : Y_num ^ S_SCALE * (2 ^ E_y * FP ^ S_SCALE) = (2 ^ E_y * Y_num ^ S_SCALE) * FP ^ S_SCALE := by
    rw [← Nat.mul_assoc, Nat.mul_comm (Y_num ^ S_SCALE) (2 ^ E_y)]
  rw [hR] at h3
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos fp_pos)

end C3eRecord
