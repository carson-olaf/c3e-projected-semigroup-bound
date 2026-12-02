module

/-
  C3eRecord.Core
  ==============
  Pure Lean 4 `Init` foundations for finite integer set cardinality (`HasCard`),
  sumsets/difference sets (`Sumset`, `Diffset`), finite-set pigeonhole / injection
  cardinality bounds, and carry-free base-Q Freiman 2-isomorphism.
  Zero external libraries, zero Mathlib, standard Lean axioms only.
-/

@[expose] public section

namespace C3eRecord

/-- `HasCard P n` states that `{ z : Int | P z }` has exact finite cardinality `n`,
    witnessed by an injective enumeration `f : Fin n → Int` with image `P`. -/
def HasCard (P : Int → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → Int, (∀ i j, f i = f j → i = j) ∧ (∀ z, P z ↔ ∃ i, f i = z)

/-- Sumset `A + A` of an integer predicate `A`. -/
def Sumset (A : Int → Prop) (z : Int) : Prop :=
  ∃ x y, A x ∧ A y ∧ x + y = z

/-- Difference set `A - A` of an integer predicate `A`. -/
def Diffset (A : Int → Prop) (z : Int) : Prop :=
  ∃ x y, A x ∧ A y ∧ x - y = z

/-! ## Finite-set Pigeonhole & Injection Bounds -/

/-- Delete an element `a : Fin (n + 1)` from the codomain of an injection `f : Fin (m + 1) → Fin (n + 1)`. -/
private def shrinkFin {n : Nat} (a x : Fin (n + 1)) (h : x ≠ a) : Fin n :=
  if hlt : x.val < a.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by omega⟩

private theorem shrinkFin_inj {n : Nat} (a x y : Fin (n + 1)) (hx : x ≠ a) (hy : y ≠ a)
    (heq : shrinkFin a x hx = shrinkFin a y hy) : x = y := by
  unfold shrinkFin at heq
  by_cases h1 : x.val < a.val <;> by_cases h2 : y.val < a.val
  · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
    exact Fin.ext heq
  · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
    have hya : y.val ≠ a.val := fun h => hy (Fin.ext h)
    omega
  · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
    have hxa : x.val ≠ a.val := fun h => hx (Fin.ext h)
    omega
  · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
    have hxa : x.val ≠ a.val := fun h => hx (Fin.ext h)
    have hya : y.val ≠ a.val := fun h => hy (Fin.ext h)
    exact Fin.ext (by omega)

/-- Pigeonhole principle: an injection `Fin m → Fin n` implies `m ≤ n`. -/
theorem fin_card_le_of_inj : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ i j, f i = f j → i = j) → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, f, hinj => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let a := f last
    let g : Fin m → Fin n := fun i =>
      let i' : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hne : f i' ≠ a := fun h => by
        have hi := hinj i' last h
        have hv : i'.val = last.val := congrArg Fin.val hi
        dsimp [i', last] at hv
        omega
      shrinkFin a (f i') hne
    have hginj : ∀ i j, g i = g j → i = j := fun i j h => by
      have hf := shrinkFin_inj a _ _ _ _ h
      have hi := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hf
      exact Fin.ext (congrArg (fun (x : Fin (m + 1)) => x.val) hi)
    exact Nat.succ_le_succ (fin_card_le_of_inj g hginj)

/-- If `HasCard P n` and there is an injection `g : Fin m → Int` landing in `P`, then `m ≤ n`. -/
theorem hasCard_ge_of_inj {P : Int → Prop} {n m : Nat}
    (hcard : HasCard P n) (g : Fin m → Int) (hginj : ∀ i j, g i = g j → i = j)
    (hmem : ∀ i, P (g i)) : m ≤ n := by
  rcases hcard with ⟨f, hfinj, hfiff⟩
  -- For each `i : Fin m`, pick the unique `j : Fin n` with `f j = g i`.
  have hex : ∀ i : Fin m, ∃ j : Fin n, f j = g i := fun i => (hfiff (g i)).mp (hmem i)
  let h : Fin m → Fin n := fun i => Classical.choose (hex i)
  have hspec : ∀ i, f (h i) = g i := fun i => Classical.choose_spec (hex i)
  apply fin_card_le_of_inj h
  intro i j hij
  apply hginj
  rw [← hspec i, ← hspec j, hij]

/-- If `HasCard P n` and every `z` with `P z` maps injectively into `Fin m`, then `n ≤ m`. -/
theorem hasCard_le_of_inj_to_fin {P : Int → Prop} {n m : Nat}
    (hcard : HasCard P n) (φ : Int → Fin m)
    (hφinj : ∀ x y, P x → P y → φ x = φ y → x = y) : n ≤ m := by
  rcases hcard with ⟨f, hfinj, hfiff⟩
  apply fin_card_le_of_inj (fun i => φ (f i))
  intro i j hij
  apply hfinj
  apply hφinj (f i) (f j)
  · exact (hfiff (f i)).mpr ⟨i, rfl⟩
  · exact (hfiff (f j)).mpr ⟨j, rfl⟩
  · exact hij

/-- Any bounded subset of `Int` (even non-constructively via `Classical.propDecidable`) has a finite cardinality `n`. -/
private theorem hasCard_bounded_aux : ∀ (len : Nat) (lo : Int) (P : Int → Prop),
    ∃ n : Nat, HasCard (fun z => lo ≤ z ∧ z < lo + (len : Int) ∧ P z) n
  | 0, lo, P =>
    ⟨0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun z =>
      ⟨fun ⟨h1, h2, _⟩ => by omega, fun ⟨i, _⟩ => Fin.elim0 i⟩⟩⟩
  | len + 1, lo, P => by
    rcases hasCard_bounded_aux len lo P with ⟨n, f, hfinj, hfiff⟩
    let hi : Int := lo + (len : Int)
    by_cases hP : P hi
    · refine ⟨n + 1, ?_⟩
      let f' : Fin (n + 1) → Int := fun i =>
        if h : i.val < n then f ⟨i.val, h⟩ else hi
      refine ⟨f', ?_, ?_⟩
      · intro i j hij
        dsimp [f'] at hij
        by_cases hi1 : i.val < n <;> by_cases hj1 : j.val < n
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          have := hfinj ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ hij
          exact Fin.ext (congrArg (fun (x : Fin n) => x.val) this)
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          have hmem := (hfiff (f ⟨i.val, hi1⟩)).mpr ⟨⟨i.val, hi1⟩, rfl⟩
          omega
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          have hmem := (hfiff (f ⟨j.val, hj1⟩)).mpr ⟨⟨j.val, hj1⟩, rfl⟩
          omega
        · exact Fin.ext (by omega)
      · intro z
        constructor
        · intro ⟨hlo, hlt, hPz⟩
          by_cases hzeq : z = hi
          · exact ⟨⟨n, Nat.lt_succ_self n⟩, by simp [f', hzeq]⟩
          · have hlt' : z < hi := by omega
            rcases (hfiff z).mp ⟨hlo, hlt', hPz⟩ with ⟨i, hfi⟩
            exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, by simp [f', i.isLt, hfi]⟩
        · intro ⟨i, hfi⟩
          dsimp [f'] at hfi
          by_cases hlt : i.val < n
          · simp only [hlt, ↓reduceDIte] at hfi
            rcases (hfiff z).mpr ⟨⟨i.val, hlt⟩, hfi⟩ with ⟨h1, h2, h3⟩
            exact ⟨h1, by omega, h3⟩
          · simp only [hlt, ↓reduceDIte] at hfi
            subst hfi
            exact ⟨by omega, by omega, hP⟩
    · refine ⟨n, f, hfinj, fun z => ?_⟩
      rw [← hfiff z]
      constructor
      · intro ⟨hlo, hlt, hPz⟩
        have hne : z ≠ hi := fun h => hP (h ▸ hPz)
        exact ⟨hlo, by omega, hPz⟩
      · intro ⟨hlo, hlt, hPz⟩
        exact ⟨hlo, by omega, hPz⟩

theorem hasCard_of_bounded {P : Int → Prop} (lo : Int) (len : Nat)
    (hbnd : ∀ z, P z → lo ≤ z ∧ z < lo + (len : Int)) :
    ∃ n : Nat, HasCard P n := by
  rcases hasCard_bounded_aux len lo P with ⟨n, f, hfinj, hfiff⟩
  refine ⟨n, f, hfinj, fun z => ?_⟩
  rw [← hfiff z]
  exact ⟨fun h => ⟨(hbnd z h).1, (hbnd z h).2, h⟩, fun ⟨_, _, h⟩ => h⟩

/-! ## Carry-Free Base-Q Encoding (`Int` Vectors ↔ `Int`) -/

/-- Base-`Q` polynomial evaluation of an integer digit vector `d : Fin N → Int`:
    `encodeInt Q N d = ∑_{i=0}^{N-1} d(i) * Q^i`. -/
def encodeInt (Q : Nat) : (N : Nat) → (Fin N → Int) → Int
  | 0, _ => 0
  | N + 1, d =>
      d ⟨0, Nat.zero_lt_succ N⟩ +
      (Q : Int) * encodeInt Q N (fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem encodeInt_add (Q : Nat) : ∀ (N : Nat) (a b : Fin N → Int),
    encodeInt Q N (fun i => a i + b i) = encodeInt Q N a + encodeInt Q N b
  | 0, _, _ => rfl
  | N + 1, a, b => by
    simp only [encodeInt]
    rw [encodeInt_add Q N]
    have hmul : (Q : Int) * (encodeInt Q N (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
        encodeInt Q N (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
        (Q : Int) * encodeInt Q N (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
        (Q : Int) * encodeInt Q N (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      Int.mul_add _ _ _
    omega

theorem encodeInt_sub (Q : Nat) : ∀ (N : Nat) (a b : Fin N → Int),
    encodeInt Q N (fun i => a i - b i) = encodeInt Q N a - encodeInt Q N b
  | 0, _, _ => rfl
  | N + 1, a, b => by
    simp only [encodeInt]
    rw [encodeInt_sub Q N]
    have hmul : (Q : Int) * (encodeInt Q N (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) -
        encodeInt Q N (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
        (Q : Int) * encodeInt Q N (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) -
        (Q : Int) * encodeInt Q N (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      Int.mul_sub _ _ _
    omega

/-- Key divisibility lemma: if `|x| < Q` and `x + Q * k = 0`, then `x = 0` and `k = 0`. -/
private theorem eq_zero_of_abs_lt_mul (Q : Nat) (hQ : 0 < Q) (x k : Int)
    (hlo : -(Q : Int) < x) (hhi : x < (Q : Int)) (heq : x + (Q : Int) * k = 0) :
    x = 0 ∧ k = 0 := by
  have hk0 : k = 0 := by
    by_cases hpos : k ≥ 1
    · have : (Q : Int) * k ≥ (Q : Int) * 1 := Int.mul_le_mul_of_nonneg_left hpos (by omega)
      omega
    · by_cases hneg : k ≤ -1
      · have : (Q : Int) * k ≤ (Q : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
        omega
      · omega
  subst hk0
  exact ⟨by omega, rfl⟩

/-- Carry-free balanced-digit injectivity: if `Q = 2 * B + 1` and every digit of `d1, d2`
    lies in `[-B, B]`, then `encodeInt Q N d1 = encodeInt Q N d2 → d1 = d2`. -/
theorem encodeInt_balanced_inj (B : Nat) : ∀ (N : Nat) (d1 d2 : Fin N → Int),
    (∀ i, -(B : Int) ≤ d1 i ∧ d1 i ≤ (B : Int)) →
    (∀ i, -(B : Int) ≤ d2 i ∧ d2 i ≤ (B : Int)) →
    encodeInt (2 * B + 1) N d1 = encodeInt (2 * B + 1) N d2 →
    d1 = d2
  | 0, d1, d2, _, _, _ => funext (fun i => Fin.elim0 i)
  | N + 1, d1, d2, h1, h2, heq => by
    simp only [encodeInt] at heq
    let i0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
    have hb1 := h1 i0
    have hb2 := h2 i0
    let Q := 2 * B + 1
    let r1 := encodeInt Q N (fun i => d1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    let r2 := encodeInt Q N (fun i => d2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hdiff : (d1 i0 - d2 i0) + (Q : Int) * (r1 - r2) = 0 := by
      have hmul : (Q : Int) * (r1 - r2) = (Q : Int) * r1 - (Q : Int) * r2 := Int.mul_sub _ _ _
      have heq' : d1 i0 + (Q : Int) * r1 = d2 i0 + (Q : Int) * r2 := heq
      omega
    have hzero := eq_zero_of_abs_lt_mul Q (by omega) (d1 i0 - d2 i0) (r1 - r2)
      (by omega) (by omega) hdiff
    have hhead : d1 i0 = d2 i0 := by omega
    have htail_enc : r1 = r2 := by omega
    have htail := encodeInt_balanced_inj B N
      (fun i => d1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => d2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => h1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => h2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      htail_enc
    funext i
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact hhead
      | succ k =>
        exact congrFun htail ⟨k, Nat.lt_of_succ_lt_succ hv⟩

/-- Bounds for `encodeInt Q N d` when every digit lies in `[0, Q - 1]`. -/
theorem encodeInt_nonneg_bounds (Q : Nat) (hQ : 0 < Q) : ∀ (N : Nat) (d : Fin N → Int),
    (∀ i, 0 ≤ d i ∧ d i < (Q : Int)) →
    0 ≤ encodeInt Q N d ∧ encodeInt Q N d < ((Q ^ N : Nat) : Int)
  | 0, _, _ => ⟨by simp [encodeInt], by simp [encodeInt]⟩
  | N + 1, d, hb => by
    simp only [encodeInt]
    have h0 := hb ⟨0, Nat.zero_lt_succ N⟩
    have hrest := encodeInt_nonneg_bounds Q hQ N
      (fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => hb ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hpow : ((Q ^ (N + 1) : Nat) : Int) = (Q : Int) * ((Q ^ N : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    constructor
    · have : 0 ≤ (Q : Int) * encodeInt Q N (fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
        Int.mul_nonneg (by omega) hrest.1
      omega
    · rw [hpow]
      have hle : encodeInt Q N (fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤ ((Q ^ N : Nat) : Int) - 1 := by omega
      have hmul : (Q : Int) * encodeInt Q N (fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤
          (Q : Int) * (((Q ^ N : Nat) : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_left hle (by omega)
      have hexp : (Q : Int) * (((Q ^ N : Nat) : Int) - 1) = (Q : Int) * ((Q ^ N : Nat) : Int) - (Q : Int) := by
        rw [Int.mul_sub, Int.mul_one]
      omega

/-- Carry-free non-negative digit injectivity: if `0 ≤ d1 i < Q` and `0 ≤ d2 i < Q` for all `i`,
    then `encodeInt Q N d1 = encodeInt Q N d2 → d1 = d2`. -/
theorem encodeInt_nonneg_inj (Q : Nat) (hQ : 0 < Q) : ∀ (N : Nat) (d1 d2 : Fin N → Int),
    (∀ i, 0 ≤ d1 i ∧ d1 i < (Q : Int)) →
    (∀ i, 0 ≤ d2 i ∧ d2 i < (Q : Int)) →
    encodeInt Q N d1 = encodeInt Q N d2 →
    d1 = d2
  | 0, _, _, _, _, _ => funext (fun i => Fin.elim0 i)
  | N + 1, d1, d2, h1, h2, heq => by
    simp only [encodeInt] at heq
    let i0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
    have hb1 := h1 i0
    have hb2 := h2 i0
    let r1 := encodeInt Q N (fun i => d1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    let r2 := encodeInt Q N (fun i => d2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hdiff : (d1 i0 - d2 i0) + (Q : Int) * (r1 - r2) = 0 := by
      have hmul : (Q : Int) * (r1 - r2) = (Q : Int) * r1 - (Q : Int) * r2 := Int.mul_sub _ _ _
      have heq' : d1 i0 + (Q : Int) * r1 = d2 i0 + (Q : Int) * r2 := heq
      omega
    have hzero := eq_zero_of_abs_lt_mul Q hQ (d1 i0 - d2 i0) (r1 - r2)
      (by omega) (by omega) hdiff
    have hhead : d1 i0 = d2 i0 := by omega
    have htail_enc : r1 = r2 := by omega
    have htail := encodeInt_nonneg_inj Q hQ N
      (fun i => d1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => d2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => h1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => h2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      htail_enc
    funext i
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact hhead
      | succ k => exact congrFun htail ⟨k, Nat.lt_of_succ_lt_succ hv⟩

end C3eRecord
