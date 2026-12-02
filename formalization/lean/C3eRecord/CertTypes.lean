module

/-
  C3eRecord.CertTypes
  ===================
  Balanced binary tree representation of the symmetric positive difference terms
  in the `C_3e` certificate, with O(log n)-depth kernel evaluator and exact
  soundness theorems for distinctness, semigroup membership, cost sums, and
  entropy-exponent sums. Zero `sorry`, zero `native_decide`.
-/

public import C3eRecord.Semigroup
public import C3eRecord.FastExp

@[expose] public section

namespace C3eRecord

structure PosTerm where
  d : Nat
  sa : Nat
  ta : Nat
  sb : Nat
  tb : Nat
  nd : Nat
  Ed : Nat

inductive TermTree where
  | leaf (t : PosTerm)
  | node (l r : TermTree)

structure ChunkSummary where
  ok : Bool
  len : Nat
  minD : Nat
  maxD : Nat
  sumNd : Nat
  sumCost : Nat
  sumNdEd : Nat
deriving DecidableEq

@[inline] def termA (t : PosTerm) : Nat := 71 * t.sa + 72 * t.ta
@[inline] def termB (t : PosTerm) : Nat := 71 * t.sb + 72 * t.tb
@[inline] def termCostA (t : PosTerm) : Nat := 2215 * t.sa + 2216 * t.ta
@[inline] def termCostB (t : PosTerm) : Nat := 2215 * t.sb + 2216 * t.tb

def checkPosTerm (t : PosTerm) : Bool :=
  decide (0 < t.d) &&
  inS t.sa && inS t.ta && inS t.sb && inS t.tb &&
  decide (termA t ≤ B) &&
  decide (termB t ≤ B) &&
  decide (termA t = termB t + t.d) &&
  decide (0 < t.nd) &&
  decide (t.nd * fpExp2HiFast t.Ed ≤ N * FP)

def evalTree : TermTree → ChunkSummary
  | TermTree.leaf t =>
    { ok := checkPosTerm t
      len := 1
      minD := t.d
      maxD := t.d
      sumNd := t.nd
      sumCost := t.nd * (termCostA t + termCostB t)
      sumNdEd := t.nd * t.Ed }
  | TermTree.node l r =>
    let sl := evalTree l
    let sr := evalTree r
    { ok := sl.ok && sr.ok && decide (sl.maxD < sr.minD)
      len := sl.len + sr.len
      minD := sl.minD
      maxD := sr.maxD
      sumNd := sl.sumNd + sr.sumNd
      sumCost := sl.sumCost + sr.sumCost
      sumNdEd := sl.sumNdEd + sr.sumNdEd }

def TermTree.size : TermTree → Nat
  | TermTree.leaf _ => 1
  | TermTree.node l r => l.size + r.size

def TermTree.get : TermTree → Nat → PosTerm
  | TermTree.leaf t, _ => t
  | TermTree.node l r, idx =>
      if idx < l.size then l.get idx else r.get (idx - l.size)

theorem TermTree.size_eq_len : ∀ tr : TermTree, tr.size = (evalTree tr).len
  | TermTree.leaf _ => rfl
  | TermTree.node l r => by
    simp only [TermTree.size, evalTree]
    rw [l.size_eq_len, r.size_eq_len]

theorem checkPosTerm_sound {t : PosTerm} (h : checkPosTerm t = true) :
    0 < t.d ∧
    inS t.sa = true ∧ inS t.ta = true ∧ inS t.sb = true ∧ inS t.tb = true ∧
    termA t ≤ B ∧ termB t ≤ B ∧ termA t = termB t + t.d ∧
    0 < t.nd ∧ t.nd * fpExp2HiFast t.Ed ≤ N * FP := by
  unfold checkPosTerm at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem evalTree_node_ok {l r : TermTree} (h : (evalTree (TermTree.node l r)).ok = true) :
    (evalTree l).ok = true ∧ (evalTree r).ok = true ∧ (evalTree l).maxD < (evalTree r).minD := by
  simp only [evalTree, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem TermTree.size_pos : ∀ tr : TermTree, 0 < tr.size
  | TermTree.leaf _ => Nat.zero_lt_one
  | TermTree.node l _ => Nat.lt_of_lt_of_le l.size_pos (Nat.le_add_right _ _)

theorem TermTree.get_valid : ∀ (tr : TermTree) (i : Nat),
    (evalTree tr).ok = true → i < tr.size →
    checkPosTerm (tr.get i) = true ∧
    (evalTree tr).minD ≤ (tr.get i).d ∧ (tr.get i).d ≤ (evalTree tr).maxD
  | TermTree.leaf t, _, hok, _ =>
    ⟨hok, Nat.le_refl _, Nat.le_refl _⟩
  | TermTree.node l r, i, hok, hi => by
    rcases evalTree_node_ok hok with ⟨hl, hr, hord⟩
    have hl_le : (evalTree l).minD ≤ (evalTree l).maxD := by
      have hg := l.get_valid 0 hl l.size_pos
      omega
    have hr_le : (evalTree r).minD ≤ (evalTree r).maxD := by
      have hg := r.get_valid 0 hr r.size_pos
      omega
    simp only [TermTree.get, evalTree]
    by_cases hlt : i < l.size
    · simp only [hlt, ↓reduceIte]
      have hg := l.get_valid i hl hlt
      exact ⟨hg.1, hg.2.1, by omega⟩
    · simp only [hlt, ↓reduceIte]
      simp only [TermTree.size] at hi
      have hg := r.get_valid (i - l.size) hr (by omega)
      exact ⟨hg.1, by omega, hg.2.2⟩

theorem TermTree.get_d_strict_mono : ∀ (tr : TermTree) (i j : Nat),
    (evalTree tr).ok = true → i < j → j < tr.size →
    (tr.get i).d < (tr.get j).d
  | TermTree.leaf _, i, j, _, hij, hj => by
    simp only [TermTree.size] at hj; omega
  | TermTree.node l r, i, j, hok, hij, hj => by
    rcases evalTree_node_ok hok with ⟨hl, hr, hord⟩
    simp only [TermTree.size] at hj
    simp only [TermTree.get]
    by_cases hi : i < l.size <;> by_cases hjl : j < l.size
    · simp only [hi, hjl, ↓reduceIte]
      exact l.get_d_strict_mono i j hl hij hjl
    · simp only [hi, hjl, ↓reduceIte]
      have gi := l.get_valid i hl hi
      have gj := r.get_valid (j - l.size) hr (by omega)
      omega
    · omega
    · simp only [hi, hjl, ↓reduceIte]
      exact r.get_d_strict_mono (i - l.size) (j - l.size) hr (by omega) (by omega)

/-- Split `finSum (a + b) f` into `finSum a` + `finSum b`. -/
theorem finSum_add_split (a b : Nat) (f : Fin (a + b) → Nat) :
    finSum (a + b) f =
    finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    have hrew : ∀ (n1 n2 : Nat) (heq : n1 = n2) (g : Fin n1 → Nat),
        finSum n1 g = finSum n2 (fun i => g ⟨i.val, heq ▸ i.isLt⟩) := by
      intro n1 n2 heq g; subst heq; rfl
    rw [hrew (a + 0) a (Nat.add_zero a) f]
    simp only [finSum, Nat.add_zero]
  | succ b ih =>
    have h1 : finSum (a + (b + 1)) f =
        finSum (a + b) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨a + b, Nat.lt_succ_self (a + b)⟩ := rfl
    rw [h1, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Nat.add_assoc]
    rfl

theorem TermTree.finSum_map (val : PosTerm → Nat) : ∀ (tr : TermTree),
    finSum tr.size (fun i => val (tr.get i.val)) =
      match tr with
      | TermTree.leaf t => val t
      | TermTree.node l r =>
          finSum l.size (fun i => val (l.get i.val)) +
          finSum r.size (fun j => val (r.get j.val))
  | TermTree.leaf t => by
    simp only [TermTree.size, finSum, TermTree.get, Nat.zero_add]
  | TermTree.node l r => by
    simp only [TermTree.size]
    rw [finSum_add_split l.size r.size]
    congr 1
    · apply finSum_congr; intro i
      simp only [TermTree.get, i.isLt, ↓reduceIte]
    · apply finSum_congr; intro j
      have hnot : ¬ (l.size + j.val < l.size) := by omega
      simp only [TermTree.get, hnot, ↓reduceIte, Nat.add_sub_cancel_left]

theorem TermTree.finSum_nd : ∀ tr : TermTree,
    finSum tr.size (fun i => (tr.get i.val).nd) = (evalTree tr).sumNd
  | TermTree.leaf t => by
    simp only [TermTree.size, finSum, TermTree.get, evalTree, Nat.zero_add]
  | TermTree.node l r => by
    rw [TermTree.finSum_map (fun t => t.nd) (TermTree.node l r)]
    simp only [evalTree]
    rw [l.finSum_nd, r.finSum_nd]

theorem TermTree.finSum_cost : ∀ tr : TermTree,
    finSum tr.size (fun i => (tr.get i.val).nd * (termCostA (tr.get i.val) + termCostB (tr.get i.val))) =
    (evalTree tr).sumCost
  | TermTree.leaf t => by
    simp only [TermTree.size, finSum, TermTree.get, evalTree, Nat.zero_add]
  | TermTree.node l r => by
    rw [TermTree.finSum_map (fun t => t.nd * (termCostA t + termCostB t)) (TermTree.node l r)]
    simp only [evalTree]
    rw [l.finSum_cost, r.finSum_cost]

theorem TermTree.finSum_ndEd : ∀ tr : TermTree,
    finSum tr.size (fun i => (tr.get i.val).nd * (tr.get i.val).Ed) = (evalTree tr).sumNdEd
  | TermTree.leaf t => by
    simp only [TermTree.size, finSum, TermTree.get, evalTree, Nat.zero_add]
  | TermTree.node l r => by
    rw [TermTree.finSum_map (fun t => t.nd * t.Ed) (TermTree.node l r)]
    simp only [evalTree]
    rw [l.finSum_ndEd, r.finSum_ndEd]

/-- From `nd * fpExp2HiFast Ed ≤ N * FP`, derive `2^(nd * Ed) * (nd^nd)^S_SCALE ≤ (N^nd)^S_SCALE`. -/
theorem term_entropy_pow_bound {nd Ed : Nat} (h : nd * fpExp2HiFast Ed ≤ N * FP) :
    2 ^ (nd * Ed) * (nd ^ nd) ^ S_SCALE ≤ (N ^ nd) ^ S_SCALE := by
  have hexp := fpExp2HiFast_spec Ed
  have hpow := nat_pow_le_pow_left h S_SCALE
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hmul := Nat.mul_le_mul_left (nd ^ S_SCALE) hexp
  have h1 := Nat.le_trans hmul hpow
  have hL : nd ^ S_SCALE * (2 ^ Ed * FP ^ S_SCALE) = (2 ^ Ed * nd ^ S_SCALE) * FP ^ S_SCALE := by
    rw [← Nat.mul_assoc, Nat.mul_comm (nd ^ S_SCALE) (2 ^ Ed)]
  rw [hL] at h1
  have hsingle : 2 ^ Ed * nd ^ S_SCALE ≤ N ^ S_SCALE :=
    Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos fp_pos)
  have hnd := nat_pow_le_pow_left hsingle nd
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm Ed nd, Nat.mul_comm S_SCALE nd, Nat.pow_mul nd nd S_SCALE,
      Nat.pow_mul N nd S_SCALE] at hnd
  exact hnd

end C3eRecord
