module

/-
  C3eRecord.Multinomial
  =====================
  Pure Lean 4 `Init` proof of the Csiszár–Körner Type-Counting Lower Bound:
    N^N ≤ (N + 1)^k * typeCard N k hk ns * ∏_{r : Fin k} (ns r)^(ns r)
  using zero factorials, zero Stirling, zero `Rat`, zero `Real`, zero Mathlib.
-/

public import C3eRecord.Chernoff

@[expose] public section

namespace C3eRecord

/-! ## Shared Small Helpers -/

theorem finProd_congr : ∀ {m : Nat} {g1 g2 : Fin m → Nat},
    (∀ r, g1 r = g2 r) → finProd m g1 = finProd m g2
  | 0, _, _, _ => rfl
  | m + 1, g1, g2, h => by
    simp only [finProd]
    rw [finProd_congr (fun r => h ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_zero_fn : ∀ (m : Nat), finSum m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp [finSum, finSum_zero_fn m]

theorem finSum_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Nat),
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => by
    simp only [finSum]
    exact (finSum_zero_fn n).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap m n (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    have hadd : ∀ (t : Nat) (g1 g2 : Fin t → Nat),
        finSum t g1 + finSum t g2 = finSum t (fun j => g1 j + g2 j) := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t iht =>
        intro g1 g2
        simp only [finSum]
        rw [← iht (fun j => g1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j => g2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
        omega
    exact hadd n _ _

theorem finSum_delta : ∀ (m : Nat) (a : Fin m) (g : Fin m → Nat),
    finSum m (fun x => if x = a then g x else 0) = g a
  | 0, a, _ => Fin.elim0 a
  | m + 1, a, g => by
    simp only [finSum]
    by_cases ha : a.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a := fun e => by
        have := congrArg Fin.val e; dsimp at this; omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hpref : finSum m (fun x => if (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) = a then g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ else 0) =
          finSum m (fun x => if x = ⟨a.val, ha⟩ then g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ else 0) := by
        apply finSum_congr; intro x
        by_cases hx : x.val = a.val
        · have e2 : x = ⟨a.val, ha⟩ := Fin.ext hx
          simp only [e2, ↓reduceIte]
        · have e1 : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) ≠ a := fun e => hx (congrArg Fin.val e)
          have e2 : x ≠ ⟨a.val, ha⟩ := fun e => hx (congrArg Fin.val e)
          simp only [e1, e2, ↓reduceIte]
      rw [hpref, finSum_delta m ⟨a.val, ha⟩]
    · have haval : a.val = m := by have := a.isLt; omega
      have haeq : a = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext haval
      subst haeq
      simp only [↓reduceIte]
      have hzero : finSum m (fun x => if (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ then g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ else 0) = 0 := by
        conv => rhs; rw [← finSum_zero_fn m]
        apply finSum_congr; intro x
        have hne : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := fun e => by
          have hv : x.val = m := congrArg Fin.val e
          have hlt := x.isLt; omega
        simp only [hne, ↓reduceIte]
      rw [hzero, Nat.zero_add]

theorem finSum_erase_add : ∀ (m : Nat) (a : Fin m) (g : Fin m → Nat),
    finSum m (fun x => if x = a then 0 else g x) + g a = finSum m g
  | 0, a, _ => Fin.elim0 a
  | m + 1, a, g => by
    simp only [finSum]
    by_cases ha : a.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a := fun e => by
        have := congrArg Fin.val e; dsimp at this; omega
      simp only [hne, ↓reduceIte]
      have hpref : finSum m (fun x => if (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) = a then 0 else g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) =
          finSum m (fun x => if x = ⟨a.val, ha⟩ then 0 else g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) := by
        apply finSum_congr; intro x
        by_cases hx : x.val = a.val
        · have e2 : x = ⟨a.val, ha⟩ := Fin.ext hx
          simp only [e2, ↓reduceIte]
        · have e1 : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) ≠ a := fun e => hx (congrArg Fin.val e)
          have e2 : x ≠ ⟨a.val, ha⟩ := fun e => hx (congrArg Fin.val e)
          simp only [e1, e2, ↓reduceIte]
      rw [hpref]
      have hrec := finSum_erase_add m ⟨a.val, ha⟩ (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
      have haeq : (⟨a.val, Nat.lt_succ_of_lt ha⟩ : Fin (m + 1)) = a := Fin.ext rfl
      rw [haeq] at hrec
      omega
    · have haval : a.val = m := by have := a.isLt; omega
      have haeq : a = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext haval
      subst haeq
      simp only [↓reduceIte, Nat.add_zero]
      have hpref : finSum m (fun x => if (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ then 0 else g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) =
          finSum m (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) := by
        apply finSum_congr; intro x
        have hne : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := fun e => by
          have hv : x.val = m := congrArg Fin.val e
          have hlt := x.isLt; omega
        simp [hne]
      rw [hpref]

theorem finSum_le_of_inj {M : Nat} : ∀ {n : Nat} (g : Fin n → Fin M) (h : Fin M → Nat),
    (∀ a b, g a = g b → a = b) → finSum n (fun a => h (g a)) ≤ finSum M h
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, g, h, hginj => by
    let last := g ⟨n, Nat.lt_succ_self n⟩
    let h' : Fin M → Nat := fun z => if z = last then 0 else h z
    have hsplit := finSum_erase_add M last h
    have hstep : finSum (n + 1) (fun a => h (g a)) =
        finSum n (fun a => h (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)) + h last := rfl
    have hpref : finSum n (fun a => h (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)) =
        finSum n (fun a => h' (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)) := by
      apply finSum_congr; intro a
      have hne : g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ≠ last := fun e => by
        have := hginj _ _ e
        have hv := congrArg (fun (x : Fin (n + 1)) => x.val) this
        dsimp at hv; omega
      simp [h', hne]
    rw [hstep, hpref, ← hsplit]
    apply Nat.add_le_add_right
    exact finSum_le_of_inj (fun a => g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) h' (fun a b e => by
      have := hginj _ _ e
      exact Fin.ext (congrArg (fun (x : Fin (n + 1)) => x.val) this))

theorem finSum_bijection {M : Nat} (σ τ : Fin M → Fin M)
    (h1 : ∀ x, τ (σ x) = x) (h2 : ∀ y, σ (τ y) = y) (f : Fin M → Nat) :
    finSum M (fun x => f (σ x)) = finSum M f := by
  have hσ_inj : ∀ a b, σ a = σ b → a = b := fun a b h => by
    have := congrArg τ h; rw [h1, h1] at this; exact this
  have hτ_inj : ∀ a b, τ a = τ b → a = b := fun a b h => by
    have := congrArg σ h; rw [h2, h2] at this; exact this
  have hle_fwd := finSum_le_of_inj σ f hσ_inj
  have hle_bwd : finSum M f ≤ finSum M (fun x => f (σ x)) := by
    have heq : finSum M f = finSum M (fun y => (fun x => f (σ x)) (τ y)) := by
      apply finSum_congr; intro y; dsimp only; rw [h2 y]
    rw [heq]
    exact finSum_le_of_inj τ (fun x => f (σ x)) hτ_inj
  exact Nat.le_antisymm hle_fwd hle_bwd

theorem finProd_mul_at : ∀ (m : Nat) (p : Fin m) (g : Fin m → Nat) (c : Nat),
    finProd m g * c = finProd m (fun r => if r = p then g r * c else g r)
  | 0, p, _, _ => Fin.elim0 p
  | m + 1, p, g, c => by
    simp only [finProd]
    by_cases hp : p.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ p := fun e => by
        have := congrArg Fin.val e; dsimp at this; omega
      simp only [hne, ↓reduceIte]
      rw [Nat.mul_assoc, Nat.mul_comm (g ⟨m, Nat.lt_succ_self m⟩) c, ← Nat.mul_assoc]
      congr 1
      rw [finProd_mul_at m ⟨p.val, hp⟩ (fun r => g ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) c]
      apply finProd_congr; intro r
      by_cases hr : r.val = p.val
      · have e1 : r = ⟨p.val, hp⟩ := Fin.ext hr
        simp only [e1, ↓reduceIte]
      · have e1 : r ≠ ⟨p.val, hp⟩ := fun e => hr (congrArg Fin.val e)
        have e2 : (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (m + 1)) ≠ p := fun e => hr (congrArg Fin.val e)
        simp only [e1, e2, ↓reduceIte]
    · have hpval : p.val = m := by have := p.isLt; omega
      have hpeq : p = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hpval
      subst hpeq
      simp only [↓reduceIte, Nat.mul_assoc]
      congr 1
      apply finProd_congr; intro r
      have hne : (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := fun e => by
        have hv : r.val = m := congrArg Fin.val e
        have hlt := r.isLt; omega
      simp [hne]

theorem encodeWord_decodeWord (K : Nat) (hK : 0 < K) : ∀ (n : Nat) (z : Fin (K ^ n)),
    encodeWord K n (decodeWord K hK n z) = z.val
  | 0, z => by
    simp only [encodeWord]
    have hlt : z.val < 1 := z.isLt
    omega
  | n + 1, z => by
    unfold encodeWord
    have hpref : (fun t : Fin n => decodeWord K hK (n + 1) z ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) =
        decodeWord K hK n ⟨z.val / K, by
          have hlt : z.val < K ^ n * K := (Nat.pow_succ K n) ▸ z.isLt
          exact Nat.div_lt_of_lt_mul (Nat.mul_comm (K ^ n) K ▸ hlt)⟩ := by
      funext t
      conv => lhs; unfold decodeWord
      simp only [t.isLt, ↓reduceDIte]
    have hlast : (decodeWord K hK (n + 1) z ⟨n, Nat.lt_succ_self n⟩).val = z.val % K := by
      conv => lhs; unfold decodeWord
      have hnot : ¬ (n < n) := Nat.lt_irrefl n
      simp only [hnot, ↓reduceDIte]
    rw [hpref, encodeWord_decodeWord K hK n, hlast, Nat.mul_comm (z.val / K) K, Nat.div_add_mod]

theorem decodeWord_inj (K : Nat) (hK : 0 < K) (n : Nat) (a b : Fin (K ^ n))
    (h : decodeWord K hK n a = decodeWord K hK n b) : a = b := by
  apply Fin.ext
  rw [← encodeWord_decodeWord K hK n a, ← encodeWord_decodeWord K hK n b, h]

theorem finSum_lt_of_le_lt : ∀ (m : Nat) (a b : Fin m → Nat) (p : Fin m),
    (∀ r, a r ≤ b r) → a p < b p → finSum m a < finSum m b
  | 0, _, _, p, _, _ => Fin.elim0 p
  | m + 1, a, b, p, hle, hlt => by
    simp only [finSum]
    by_cases hp : p.val < m
    · have hrec := finSum_lt_of_le_lt m (fun r => a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
        (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ⟨p.val, hp⟩ (fun r => hle _) hlt
      have hlast := hle ⟨m, Nat.lt_succ_self m⟩
      omega
    · have hpval : p.val = m := by have := p.isLt; omega
      have hpeq : p = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hpval
      subst hpeq
      have hpref := finSum_le_finSum (f := fun r : Fin m => a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
        (g := fun r : Fin m => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) (fun r => hle _)
      omega

/-! ## Symbol Counts and Type Classes -/

def countOf {k : Nat} (N : Nat) (w : Fin N → Fin k) (r : Fin k) : Nat :=
  finSum N (fun i => if w i = r then 1 else 0)

theorem countOf_le (N k : Nat) (w : Fin N → Fin k) (r : Fin k) : countOf N w r ≤ N := by
  unfold countOf
  have h1 : finSum N (fun i => if w i = r then 1 else 0) ≤ finSum N (fun _ => 1) :=
    finSum_le_finSum (fun i => by by_cases h : w i = r <;> simp [h])
  rw [finSum_const 1 N, Nat.mul_one] at h1
  exact h1

theorem finSum_countOf (N k : Nat) (w : Fin N → Fin k) :
    finSum k (fun r => countOf N w r) = N := by
  unfold countOf
  rw [finSum_swap]
  have h1 : ∀ i : Fin N, finSum k (fun r => if w i = r then 1 else 0) = 1 := by
    intro i
    have heq : finSum k (fun r => if w i = r then 1 else 0) =
        finSum k (fun r => if r = w i then 1 else 0) :=
      finSum_congr (fun r => by
        by_cases h : w i = r
        · simp only [h, ↓reduceIte]
        · have h' : r ≠ w i := fun e => h e.symm
          simp only [h, h', ↓reduceIte])
    rw [heq, finSum_delta k (w i) (fun _ => 1)]
  rw [finSum_congr h1, finSum_const 1 N, Nat.mul_one]

theorem finProd_eq_count_pow (k : Nat) (f : Fin k → Nat) : ∀ (N : Nat) (w : Fin N → Fin k),
    finProd N (fun i => f (w i)) = finProd k (fun r => (f r) ^ countOf N w r)
  | 0, _ => by
    simp only [finProd]
    have h1 : ∀ (m : Nat), finProd m (fun (_ : Fin m) => 1) = 1 := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [finProd, ihm]
    rw [← h1 k]
    apply finProd_congr; intro r
    simp [countOf, finSum]
  | N + 1, w => by
    simp only [finProd]
    let w' : Fin N → Fin k := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let a : Fin k := w ⟨N, Nat.lt_succ_self N⟩
    rw [finProd_eq_count_pow k f N w']
    rw [finProd_mul_at k a (fun r => f r ^ countOf N w' r) (f a)]
    apply finProd_congr; intro r
    have hcnt : countOf (N + 1) w r = countOf N w' r + (if a = r then 1 else 0) := rfl
    rw [hcnt]
    by_cases hr : r = a
    · subst hr
      simp only [↓reduceIte, Nat.pow_succ]
    · have har : a ≠ r := fun e => hr e.symm
      simp only [hr, har, ↓reduceIte, Nat.add_zero]

def hasTypeB {N k : Nat} (w : Fin N → Fin k) (ms : Fin k → Nat) : Bool :=
  let rec go : (j : Nat) → j ≤ k → Bool
    | 0, _ => true
    | j + 1, hj => decide (countOf N w ⟨j, hj⟩ = ms ⟨j, hj⟩) && go j (Nat.le_of_succ_le hj)
  go k (Nat.le_refl k)

theorem hasTypeB_iff {N k : Nat} (w : Fin N → Fin k) (ms : Fin k → Nat) :
    hasTypeB w ms = true ↔ ∀ r : Fin k, countOf N w r = ms r := by
  unfold hasTypeB
  have hgo : ∀ (j : Nat) (hj : j ≤ k),
      hasTypeB.go w ms j hj = true ↔ ∀ (r : Fin k), r.val < j → countOf N w r = ms r := by
    intro j
    induction j with
    | zero => intro _; simp [hasTypeB.go]
    | succ j ihj =>
      intro hj
      simp only [hasTypeB.go, Bool.and_eq_true, decide_eq_true_eq]
      rw [ihj (Nat.le_of_succ_le hj)]
      constructor
      · intro ⟨hlast, hprev⟩ r hr
        by_cases hlt : r.val < j
        · exact hprev r hlt
        · have hrval : r.val = j := by omega
          have hreq : r = ⟨j, hj⟩ := Fin.ext hrval
          rw [hreq]; exact hlast
      · intro h
        exact ⟨h ⟨j, hj⟩ (Nat.lt_succ_self j), fun r hr => h r (Nat.lt_succ_of_lt hr)⟩
  rw [hgo k (Nat.le_refl k)]
  exact ⟨fun h r => h r r.isLt, fun h r _ => h r⟩

def typeCard (N k : Nat) (hk : 0 < k) (ms : Fin k → Nat) : Nat :=
  finSum (k ^ N) (fun idx => if hasTypeB (decodeWord k hk N idx) ms then 1 else 0)

def updateWord {N k : Nat} (w : Fin N → Fin k) (pos : Fin N) (x : Fin k) : Fin N → Fin k :=
  fun t => if t = pos then x else w t

theorem countOf_updateWord {N k : Nat} (w : Fin N → Fin k) (pos : Fin N) (x r : Fin k) :
    countOf N (updateWord w pos x) r + (if w pos = r then 1 else 0) =
    countOf N w r + (if x = r then 1 else 0) := by
  unfold countOf updateWord
  have h1 := finSum_erase_add N pos (fun t => if (if t = pos then x else w t) = r then 1 else 0)
  have h2 := finSum_erase_add N pos (fun t => if w t = r then 1 else 0)
  have hsame : finSum N (fun t => if t = pos then 0 else if (if t = pos then x else w t) = r then 1 else 0) =
      finSum N (fun t => if t = pos then 0 else if w t = r then 1 else 0) := by
    apply finSum_congr; intro t
    by_cases ht : t = pos <;> simp [ht]
  simp only [↓reduceIte] at h1
  omega

theorem typeCard_swap (N k : Nat) (hk : 0 < k) (ms : Fin k → Nat) (i j : Fin k)
    (hne : i ≠ j) (hpos : 0 < ms j) :
    let ms' : Fin k → Nat := fun r => if r = i then ms i + 1 else if r = j then ms j - 1 else ms r
    typeCard N k hk ms * ms j = typeCard N k hk ms' * (ms i + 1) := by
  intro ms'
  have hLHS : typeCard N k hk ms * ms j =
      finSum N (fun pos => finSum (k ^ N) (fun idx =>
        if hasTypeB (decodeWord k hk N idx) ms && decide (decodeWord k hk N idx pos = j) then 1 else 0)) := by
    rw [finSum_swap]
    unfold typeCard
    rw [← finSum_mul_right]
    apply finSum_congr; intro idx
    by_cases ht : hasTypeB (decodeWord k hk N idx) ms = true
    · simp only [ht, ↓reduceIte, Nat.one_mul, Bool.true_and, decide_eq_true_eq]
      exact ((hasTypeB_iff (decodeWord k hk N idx) ms).mp ht j).symm
    · have htf : hasTypeB (decodeWord k hk N idx) ms = false := Bool.eq_false_iff.mpr ht
      simp only [htf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Bool.false_and]
      exact (finSum_zero_fn N).symm
  have hRHS : typeCard N k hk ms' * (ms i + 1) =
      finSum N (fun pos => finSum (k ^ N) (fun idx =>
        if hasTypeB (decodeWord k hk N idx) ms' && decide (decodeWord k hk N idx pos = i) then 1 else 0)) := by
    rw [finSum_swap]
    unfold typeCard
    rw [← finSum_mul_right]
    apply finSum_congr; intro idx
    by_cases ht : hasTypeB (decodeWord k hk N idx) ms' = true
    · simp only [ht, ↓reduceIte, Nat.one_mul, Bool.true_and, decide_eq_true_eq]
      have hcnt := (hasTypeB_iff (decodeWord k hk N idx) ms').mp ht i
      have hmsi : ms' i = ms i + 1 := by simp [ms']
      rw [hmsi] at hcnt
      exact hcnt.symm
    · have htf : hasTypeB (decodeWord k hk N idx) ms' = false := Bool.eq_false_iff.mpr ht
      simp only [htf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Bool.false_and]
      exact (finSum_zero_fn N).symm
  rw [hLHS, hRHS]
  apply finSum_congr; intro pos
  let flip : Fin (k ^ N) → Fin (k ^ N) := fun idx =>
    let w := decodeWord k hk N idx
    let x := w pos
    let y := if x = j then i else if x = i then j else x
    ⟨encodeWord k N (updateWord w pos y), encodeWord_lt k hk N (updateWord w pos y)⟩
  have hflip_invol : ∀ idx, flip (flip idx) = idx := by
    intro idx
    dsimp only [flip]
    rw [decodeWord_encodeWord k hk N]
    let w := decodeWord k hk N idx
    let x := w pos
    let y := if x = j then i else if x = i then j else x
    have hupd_pos : updateWord w pos y pos = y := by simp [updateWord]
    have hy_back : (if y = j then i else if y = i then j else y) = x := by
      dsimp only [y]
      by_cases hxj : x = j
      · subst hxj; simp [hne]
      · by_cases hxi : x = i
        · subst hxi; simp
        · simp [hxj, hxi]
    have hw_back : updateWord (updateWord w pos y) pos
        (if updateWord w pos y pos = j then i else if updateWord w pos y pos = i then j else updateWord w pos y pos) = w := by
      funext t
      rw [hupd_pos, hy_back]
      unfold updateWord
      by_cases ht : t = pos
      · subst ht; simp [x]
      · simp [ht]
    rw [hw_back]
    exact Fin.ext (encodeWord_decodeWord k hk N idx)
  conv => rhs; rw [← finSum_bijection flip flip hflip_invol hflip_invol]
  apply finSum_congr; intro idx
  dsimp only [flip]
  rw [decodeWord_encodeWord k hk N]
  let w := decodeWord k hk N idx
  let y := if w pos = j then i else if w pos = i then j else w pos
  have hcheck : (hasTypeB w ms && decide (w pos = j)) =
      (hasTypeB (updateWord w pos y) ms' && decide (updateWord w pos y pos = i)) := by
    by_cases hcond : (hasTypeB w ms && decide (w pos = j)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨ht, hwp⟩
      have hy : y = i := by simp [y, hwp]
      have hpos' : updateWord w pos y pos = i := by simp [updateWord, hy]
      have ht' : hasTypeB (updateWord w pos y) ms' = true := by
        rw [hasTypeB_iff]
        intro r
        have hcnt := countOf_updateWord w pos y r
        have hold := (hasTypeB_iff w ms).mp ht r
        rw [hy] at hcnt ⊢
        rw [hwp, hold] at hcnt
        dsimp only [ms']
        by_cases hri : r = i
        · subst hri
          have hji : j ≠ r := Ne.symm hne
          simp only [hji, ↓reduceIte] at hcnt
          simp only [↓reduceIte]
          omega
        · by_cases hrj : r = j
          · subst hrj
            have hji : r ≠ i := Ne.symm hne
            simp only [hne, ↓reduceIte] at hcnt
            simp only [hji, ↓reduceIte]
            omega
          · have hji : j ≠ r := fun e => hrj e.symm
            have hii : i ≠ r := fun e => hri e.symm
            simp only [hji, hii, ↓reduceIte] at hcnt
            simp only [hri, hrj, ↓reduceIte]
            omega
      rw [(Bool.and_eq_true _ _).mpr ⟨ht, decide_eq_true hwp⟩,
          (Bool.and_eq_true _ _).mpr ⟨ht', decide_eq_true hpos'⟩]
    · have hnot' : ¬ ((hasTypeB (updateWord w pos y) ms' && decide (updateWord w pos y pos = i)) = true) := by
        intro h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rcases h2 with ⟨ht', hup⟩
        have hyp : y = i := by simp [updateWord] at hup; exact hup
        have hwp : w pos = j := by
          dsimp only [y] at hyp
          by_cases hxj : w pos = j
          · exact hxj
          · by_cases hxi : w pos = i
            · rw [hxi] at hyp; simp only [hne, ↓reduceIte] at hyp; exact absurd hyp.symm hne
            · simp only [hxj, hxi, ↓reduceIte] at hyp
        have ht : hasTypeB w ms = true := by
          rw [hasTypeB_iff]
          intro r
          have hcnt := countOf_updateWord w pos y r
          have hnew := (hasTypeB_iff (updateWord w pos y) ms').mp ht' r
          rw [hnew, hwp, hyp] at hcnt
          dsimp only [ms'] at hcnt
          by_cases hri : r = i
          · subst hri
            have hji : j ≠ r := Ne.symm hne
            simp only [hji, ↓reduceIte] at hcnt
            omega
          · by_cases hrj : r = j
            · subst hrj
              have hji : r ≠ i := Ne.symm hne
              simp only [hji, hne, ↓reduceIte] at hcnt
              omega
            · have hji : j ≠ r := fun e => hrj e.symm
              have hii : i ≠ r := fun e => hri e.symm
              simp only [hri, hrj, hji, hii, ↓reduceIte] at hcnt
              omega
        exact hcond ((Bool.and_eq_true _ _).mpr ⟨ht, decide_eq_true hwp⟩)
      rw [Bool.eq_false_iff.mpr hcond, Bool.eq_false_iff.mpr hnot']
  change (if (hasTypeB w ms && decide (w pos = j)) = true then 1 else 0) =
         (if (hasTypeB (updateWord w pos y) ms' && decide (updateWord w pos y pos = i)) = true then 1 else 0)
  rw [hcheck]

/-! ## Maximum Type Weight & Csiszár–Körner Bound -/

def typeWeight (N k : Nat) (hk : 0 < k) (ns ms : Fin k → Nat) : Nat :=
  typeCard N k hk ms * finProd k (fun r => (ns r) ^ (ms r))

def l1Dist (k : Nat) (ms ns : Fin k → Nat) : Nat :=
  finSum k (fun r => (ms r - ns r) + (ns r - ms r))

private theorem exists_imbalance (k : Nat) (ms ns : Fin k → Nat)
    (hsum : finSum k ms = finSum k ns) (hpos : 0 < l1Dist k ms ns) :
    ∃ i j : Fin k, ms i < ns i ∧ ns j < ms j := by
  have hex_pos : ∀ (m : Nat) (f : Fin m → Nat), 0 < finSum m f → ∃ r : Fin m, 0 < f r := by
    intro m; induction m with
    | zero => intro _ h; simp [finSum] at h
    | succ m ihm =>
      intro f h; simp only [finSum] at h
      by_cases hl : 0 < f ⟨m, Nat.lt_succ_self m⟩
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, hl⟩
      · rcases ihm (fun r => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) (by omega) with ⟨r, hr⟩
        exact ⟨⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, hr⟩
  have hgt_imp_lt : ∀ (f g : Fin k → Nat), finSum k f = finSum k g →
      (∃ j, g j < f j) → ∃ i, f i < g i := by
    intro f g heq ⟨j, hj⟩
    by_cases hex : ∃ i, f i < g i
    · exact hex
    · have hle : ∀ r, g r ≤ f r := fun r => by
        by_cases hlt : f r < g r
        · exact absurd ⟨r, hlt⟩ hex
        · omega
      have hlt := finSum_lt_of_le_lt k g f j hle hj
      omega
  rcases hex_pos k _ hpos with ⟨r, hr⟩
  by_cases hlt : ms r < ns r
  · rcases hgt_imp_lt ns ms hsum.symm ⟨r, hlt⟩ with ⟨j, hj⟩
    exact ⟨r, j, hlt, hj⟩
  · have hgt : ns r < ms r := by omega
    rcases hgt_imp_lt ms ns hsum ⟨r, hgt⟩ with ⟨i, hi⟩
    exact ⟨i, r, hi, hgt⟩

private theorem l1Dist_swap_lt (k : Nat) (ms ns : Fin k → Nat) (i j : Fin k)
    (hi : ms i < ns i) (hj : ns j < ms j) :
    let ms' : Fin k → Nat := fun r => if r = i then ms i + 1 else if r = j then ms j - 1 else ms r
    l1Dist k ms' ns < l1Dist k ms ns := by
  intro ms'
  have hne : i ≠ j := fun e => by subst e; omega
  have hle : ∀ r : Fin k, ((ms' r - ns r) + (ns r - ms' r)) ≤ ((ms r - ns r) + (ns r - ms r)) := by
    intro r; dsimp only [ms']
    by_cases hri : r = i
    · subst hri; simp; omega
    · by_cases hrj : r = j
      · subst hrj; simp [Ne.symm hne]; omega
      · simp [hri, hrj]
  have hstrict_i : ((ms' i - ns i) + (ns i - ms' i)) < ((ms i - ns i) + (ns i - ms i)) := by
    dsimp only [ms']; simp; omega
  exact finSum_lt_of_le_lt k _ _ i hle hstrict_i

private theorem finProd_swap_eq (k : Nat) (ns ms : Fin k → Nat) (i j : Fin k)
    (hne : i ≠ j) (hpos : 0 < ms j) :
    let ms' : Fin k → Nat := fun r => if r = i then ms i + 1 else if r = j then ms j - 1 else ms r
    finProd k (fun r => (ns r) ^ (ms r)) * ns i = finProd k (fun r => (ns r) ^ (ms' r)) * ns j := by
  intro ms'
  rw [finProd_mul_at k i _ (ns i), finProd_mul_at k j _ (ns j)]
  apply finProd_congr; intro r
  dsimp only [ms']
  by_cases hri : r = i
  · subst hri; simp [hne, Nat.pow_succ]
  · by_cases hrj : r = j
    · subst hrj
      have hne' : r ≠ i := Ne.symm hne
      simp only [hne', ↓reduceIte]
      rw [← Nat.pow_succ]
      exact congrArg (ns r ^ ·) (Nat.sub_add_cancel hpos).symm
    · simp [hri, hrj]

theorem typeWeight_le_max (N k : Nat) (hk : 0 < k) (ns : Fin k → Nat)
    (hsum_ns : finSum k ns = N) :
    ∀ ms : Fin k → Nat, typeWeight N k hk ns ms ≤ typeWeight N k hk ns ns := by
  suffices h : ∀ (d : Nat) (ms : Fin k → Nat),
      l1Dist k ms ns = d → typeWeight N k hk ns ms ≤ typeWeight N k hk ns ns from
    fun ms => h (l1Dist k ms ns) ms rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ms hd
    by_cases hsum_ms : finSum k ms = N
    · by_cases hd0 : d = 0
      · have heq : ms = ns := by
          funext r
          have h0 : ∀ (m : Nat) (f : Fin m → Nat), finSum m f = 0 → ∀ x, f x = 0 := by
            intro m; induction m with
            | zero => intro _ _ x; exact Fin.elim0 x
            | succ m ihm =>
              intro f hf x; simp only [finSum] at hf
              by_cases hx : x.val < m
              · exact ihm (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) (by omega) ⟨x.val, hx⟩
              · have hxval : x.val = m := by have := x.isLt; omega
                have hxeq : x = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hxval
                rw [hxeq]; omega
          have hr0 := h0 k _ (hd0 ▸ hd) r
          omega
        subst heq; exact Nat.le_refl _
      · rcases exists_imbalance k ms ns (hsum_ms.trans hsum_ns.symm) (by omega) with ⟨i, j, hi, hj⟩
        have hne : i ≠ j := fun e => by subst e; omega
        have hposj : 0 < ms j := by omega
        let ms' : Fin k → Nat := fun r => if r = i then ms i + 1 else if r = j then ms j - 1 else ms r
        have hlt_dist : l1Dist k ms' ns < d := hd ▸ l1Dist_swap_lt k ms ns i j hi hj
        have hrec := ih (l1Dist k ms' ns) hlt_dist ms' rfl
        have hstep : typeWeight N k hk ns ms ≤ typeWeight N k hk ns ms' := by
          unfold typeWeight
          have hswap := typeCard_swap N k hk ms i j hne hposj
          have hprod := finProd_swap_eq k ns ms i j hne hposj
          have h1 : (typeCard N k hk ms * finProd k (fun r => (ns r) ^ (ms r))) * (ms j * ns i) =
              (typeCard N k hk ms' * finProd k (fun r => (ns r) ^ (ms' r))) * ((ms i + 1) * ns j) := by
            calc
              (typeCard N k hk ms * finProd k (fun r => (ns r) ^ (ms r))) * (ms j * ns i)
                  = (typeCard N k hk ms * ms j) * (finProd k (fun r => (ns r) ^ (ms r)) * ns i) := by
                    rw [Nat.mul_assoc (typeCard N k hk ms), ← Nat.mul_assoc (finProd _ _) (ms j),
                        Nat.mul_comm (finProd _ _) (ms j), Nat.mul_assoc (ms j), ← Nat.mul_assoc (typeCard N k hk ms)]
              _ = (typeCard N k hk ms' * (ms i + 1)) * (finProd k (fun r => (ns r) ^ (ms' r)) * ns j) := by
                    rw [hswap, hprod]
              _ = (typeCard N k hk ms' * finProd k (fun r => (ns r) ^ (ms' r))) * ((ms i + 1) * ns j) := by
                    rw [Nat.mul_assoc (typeCard N k hk ms'), ← Nat.mul_assoc (ms i + 1),
                        Nat.mul_comm (ms i + 1) (finProd _ _), Nat.mul_assoc (finProd _ _),
                        ← Nat.mul_assoc (typeCard N k hk ms')]
          have hcoeff : (ms i + 1) * ns j ≤ ms j * ns i := by
            have hle1 : ms i + 1 ≤ ns i := hi
            have hle2 : ns j ≤ ms j := Nat.le_of_lt hj
            have hm := Nat.mul_le_mul hle1 hle2
            rw [Nat.mul_comm (ns i) (ms j)] at hm
            exact hm
          have hpos_coeff : 0 < ms j * ns i := Nat.mul_pos hposj (by omega)
          have h2 : (typeCard N k hk ms * finProd k (fun r => (ns r) ^ (ms r))) * (ms j * ns i) ≤
              (typeCard N k hk ms' * finProd k (fun r => (ns r) ^ (ms' r))) * (ms j * ns i) := by
            rw [h1]
            exact Nat.mul_le_mul_left _ hcoeff
          exact Nat.le_of_mul_le_mul_right h2 hpos_coeff
        exact Nat.le_trans hstep hrec
    · have htc0 : typeCard N k hk ms = 0 := by
        unfold typeCard
        conv => rhs; rw [← finSum_zero_fn (k ^ N)]
        apply finSum_congr; intro idx
        have hfalse : hasTypeB (decodeWord k hk N idx) ms = false := by
          apply Bool.eq_false_iff.mpr; intro ht
          have hall := (hasTypeB_iff (decodeWord k hk N idx) ms).mp ht
          have hsum_eq : finSum k ms = N := by
            rw [← finSum_congr hall, finSum_countOf N k (decodeWord k hk N idx)]
          exact hsum_ms hsum_eq
        rw [hfalse]; rfl
      unfold typeWeight
      rw [htc0, Nat.zero_mul]
      exact Nat.zero_le _

theorem csiszar_korner_nat (N k : Nat) (hk : 0 < k) (ns : Fin k → Nat)
    (hsum_ns : finSum k ns = N) :
    N ^ N ≤ (N + 1) ^ k * typeCard N k hk ns * finProd k (fun r => (ns r) ^ (ns r)) := by
  have h1 : N ^ N = finSum (k ^ N) (fun idx => finProd N (fun i => ns (decodeWord k hk N idx i))) := by
    rw [finSum_word_prod k hk ns N, hsum_ns]
  have hNp : 0 < N + 1 := Nat.zero_lt_succ N
  let msOf : Fin ((N + 1) ^ k) → (Fin k → Nat) := fun t r => (decodeWord (N + 1) hNp k t r).val
  let tOf : Fin (k ^ N) → Fin ((N + 1) ^ k) := fun idx =>
    let w := decodeWord k hk N idx
    let cFin : Fin k → Fin (N + 1) := fun r => ⟨countOf N w r, Nat.lt_succ_of_le (countOf_le N k w r)⟩
    ⟨encodeWord (N + 1) k cFin, encodeWord_lt (N + 1) hNp k cFin⟩
  have hterm_eq : ∀ idx : Fin (k ^ N),
      finProd N (fun i => ns (decodeWord k hk N idx i)) =
      finSum ((N + 1) ^ k) (fun t =>
        if hasTypeB (decodeWord k hk N idx) (msOf t) then
          finProd k (fun r => (ns r) ^ (msOf t r))
        else 0) := by
    intro idx
    rw [finProd_eq_count_pow k ns N (decodeWord k hk N idx)]
    let t0 := tOf idx
    have ht0_true : hasTypeB (decodeWord k hk N idx) (msOf t0) = true := by
      rw [hasTypeB_iff]; intro r
      dsimp only [msOf, t0, tOf]
      rw [decodeWord_encodeWord (N + 1) hNp k]
    have ht_unique : ∀ t : Fin ((N + 1) ^ k), hasTypeB (decodeWord k hk N idx) (msOf t) = true → t = t0 := by
      intro t ht
      have hall := (hasTypeB_iff (decodeWord k hk N idx) (msOf t)).mp ht
      have hdec_eq : decodeWord (N + 1) hNp k t = decodeWord (N + 1) hNp k t0 := by
        funext r
        apply Fin.ext
        have h1' : (decodeWord (N + 1) hNp k t r).val = countOf N (decodeWord k hk N idx) r := (hall r).symm
        have h2' : (decodeWord (N + 1) hNp k t0 r).val = countOf N (decodeWord k hk N idx) r := by
          dsimp only [t0, tOf]; rw [decodeWord_encodeWord (N + 1) hNp k]
        exact h1'.trans h2'.symm
      exact decodeWord_inj (N + 1) hNp k t t0 hdec_eq
    have hcongr_t : finSum ((N + 1) ^ k) (fun t =>
          if hasTypeB (decodeWord k hk N idx) (msOf t) then finProd k (fun r => (ns r) ^ (msOf t r)) else 0) =
        finSum ((N + 1) ^ k) (fun t => if t = t0 then finProd k (fun r => (ns r) ^ (msOf t r)) else 0) := by
      apply finSum_congr; intro t
      by_cases hteq : t = t0
      · subst hteq; simp [ht0_true]
      · have hf : hasTypeB (decodeWord k hk N idx) (msOf t) = false :=
          Bool.eq_false_iff.mpr (fun h => hteq (ht_unique t h))
        simp [hteq, hf]
    rw [hcongr_t, finSum_delta ((N + 1) ^ k) t0]
    apply finProd_congr; intro r
    have heq_r := (hasTypeB_iff (decodeWord k hk N idx) (msOf t0)).mp ht0_true r
    rw [heq_r]
  rw [h1, finSum_congr hterm_eq, finSum_swap]
  have hinner : ∀ t : Fin ((N + 1) ^ k),
      finSum (k ^ N) (fun idx =>
        if hasTypeB (decodeWord k hk N idx) (msOf t) then finProd k (fun r => (ns r) ^ (msOf t r)) else 0) =
      typeWeight N k hk ns (msOf t) := by
    intro t
    unfold typeWeight typeCard
    rw [← finSum_mul_right]
    apply finSum_congr; intro idx
    by_cases h : hasTypeB (decodeWord k hk N idx) (msOf t) = true <;> simp [h]
  rw [finSum_congr hinner]
  have hbound : finSum ((N + 1) ^ k) (fun t => typeWeight N k hk ns (msOf t)) ≤
      finSum ((N + 1) ^ k) (fun _ => typeWeight N k hk ns ns) :=
    finSum_le_finSum (fun t => typeWeight_le_max N k hk ns hsum_ns (msOf t))
  rw [finSum_const _ ((N + 1) ^ k)] at hbound
  unfold typeWeight at hbound
  rw [← Nat.mul_assoc] at hbound
  exact hbound

theorem exists_enum_of_bool : ∀ (M : Nat) (P : Fin M → Bool),
    ∃ g : Fin (finSum M (fun i => if P i then 1 else 0)) → Fin M,
      (∀ a b, g a = g b → a = b) ∧ (∀ a, P (g a) = true)
  | 0, _ => ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | M + 1, P => by
    let P' : Fin M → Bool := fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    rcases exists_enum_of_bool M P' with ⟨g', hginj, hgP⟩
    let c := finSum M (fun i => if P' i then 1 else 0)
    have hsum : finSum (M + 1) (fun i => if P i then 1 else 0) =
        c + (if P ⟨M, Nat.lt_succ_self M⟩ then 1 else 0) := rfl
    by_cases hlast : P ⟨M, Nat.lt_succ_self M⟩ = true
    · simp only [hlast, ↓reduceIte] at hsum
      rw [hsum]
      refine ⟨fun a => if h : a.val < c then ⟨(g' ⟨a.val, h⟩).val, Nat.lt_succ_of_lt (g' ⟨a.val, h⟩).isLt⟩
        else ⟨M, Nat.lt_succ_self M⟩, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.val < c <;> by_cases hb : b.val < c
        · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
          have := hginj ⟨a.val, ha⟩ ⟨b.val, hb⟩ (Fin.ext hab)
          exact Fin.ext (congrArg (fun (x : Fin c) => x.val) this)
        · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
          have := (g' ⟨a.val, ha⟩).isLt; omega
        · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
          have := (g' ⟨b.val, hb⟩).isLt; omega
        · have ha2 := a.isLt
          have hb2 := b.isLt
          exact Fin.ext (by omega)
      · intro a
        by_cases ha : a.val < c
        · simp only [ha, ↓reduceDIte]; exact hgP ⟨a.val, ha⟩
        · simp only [ha, ↓reduceDIte]; exact hlast
    · have hlf : P ⟨M, Nat.lt_succ_self M⟩ = false := Bool.eq_false_iff.mpr hlast
      simp only [hlf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsum
      rw [hsum]
      refine ⟨fun a => ⟨(g' a).val, Nat.lt_succ_of_lt (g' a).isLt⟩, ?_, ?_⟩
      · intro a b hab
        simp only [Fin.mk.injEq] at hab
        exact hginj a b (Fin.ext hab)
      · intro a; exact hgP a

theorem exists_typeClass_inj (N k : Nat) (hk : 0 < k) (ns : Fin k → Nat) :
    ∃ enum : Fin (typeCard N k hk ns) → (Fin N → Fin k),
      (∀ a b, enum a = enum b → a = b) ∧
      (∀ a r, countOf N (enum a) r = ns r) := by
  rcases exists_enum_of_bool (k ^ N) (fun idx => hasTypeB (decodeWord k hk N idx) ns) with ⟨g, hginj, hgP⟩
  refine ⟨fun a => decodeWord k hk N (g a), ?_, ?_⟩
  · intro a b hab
    exact hginj a b (decodeWord_inj k hk N (g a) (g b) hab)
  · intro a r
    exact (hasTypeB_iff (decodeWord k hk N (g a)) ns).mp (hgP a) r

end C3eRecord
