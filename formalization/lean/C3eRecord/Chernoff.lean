module

/-
  C3eRecord.Chernoff
  ==================
  Pure Lean 4 `Init` weighted-sum Chernoff upper bound on sumset cardinality.
  Zero `Rat`, zero `Real`, zero Mathlib, zero `sorry`.
-/

public import C3eRecord.Core
public import C3eRecord.FixedPoint

@[expose] public section

namespace C3eRecord

/-- Finite sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Finite product over `Fin n`. -/
def finProd : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => finProd n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → Nat}, (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_le_finSum : ∀ {n : Nat} {f g : Fin n → Nat}, (∀ i, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    simp only [finSum]
    exact Nat.add_le_add (finSum_le_finSum (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_const (c : Nat) : ∀ (n : Nat), finSum n (fun _ => c) = n * c
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_const c n, Nat.succ_mul]

theorem finSum_mul_right (c : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    finSum n (fun i => f i * c) = finSum n f * c
  | 0, _ => by simp [finSum]
  | n + 1, f => by
    simp only [finSum]
    rw [finSum_mul_right c n, Nat.add_mul]

theorem finSum_mul_left (c : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    finSum n (fun i => c * f i) = c * finSum n f
  | 0, _ => by simp [finSum]
  | n + 1, f => by
    simp only [finSum]
    rw [finSum_mul_left c n, Nat.mul_add]

/-- Sum of `∏_{i : Fin N} wt (w i)` over all words `w : Fin N → Fin K` equals `(∑ wt)^N`.
    We state it directly via an explicit `Fin (K ^ N)` bijection `decodeWord`. -/
def decodeWord (K : Nat) (hK : 0 < K) : (N : Nat) → Fin (K ^ N) → (Fin N → Fin K)
  | 0, _ => fun i => Fin.elim0 i
  | N + 1, idx =>
    have hpow : K ^ (N + 1) = K ^ N * K := Nat.pow_succ K N
    let q : Fin (K ^ N) := ⟨idx.val / K, by
      have hlt : idx.val < K ^ N * K := hpow ▸ idx.isLt
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm (K ^ N) K ▸ hlt)⟩
    let r : Fin K := ⟨idx.val % K, Nat.mod_lt idx.val hK⟩
    fun i =>
      if h : i.val < N then
        decodeWord K hK N q ⟨i.val, h⟩
      else
        r

def encodeWord (K : Nat) : (N : Nat) → (Fin N → Fin K) → Nat
  | 0, _ => 0
  | N + 1, w =>
    encodeWord K N (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * K + (w ⟨N, Nat.lt_succ_self N⟩).val

theorem encodeWord_lt (K : Nat) (hK : 0 < K) : ∀ (N : Nat) (w : Fin N → Fin K),
    encodeWord K N w < K ^ N
  | 0, _ => by simp [encodeWord]
  | N + 1, w => by
    simp only [encodeWord]
    have hrec := encodeWord_lt K hK N (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast := (w ⟨N, Nat.lt_succ_self N⟩).isLt
    rw [Nat.pow_succ]
    have hle : encodeWord K N (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 1 ≤ K ^ N := hrec
    have hmul := Nat.mul_le_mul_right K hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem decodeWord_encodeWord (K : Nat) (hK : 0 < K) : ∀ (N : Nat) (w : Fin N → Fin K),
    decodeWord K hK N ⟨encodeWord K N w, encodeWord_lt K hK N w⟩ = w
  | 0, w => funext (fun i => Fin.elim0 i)
  | N + 1, w => by
    funext i
    unfold decodeWord
    dsimp only
    let prev := encodeWord K N (fun j => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    let last := w ⟨N, Nat.lt_succ_self N⟩
    have hdiv : (prev * K + last.val) / K = prev := by
      rw [Nat.mul_comm prev K, Nat.mul_add_div hK, Nat.div_eq_of_lt last.isLt, Nat.add_zero]
    have hmod : (prev * K + last.val) % K = last.val := by
      rw [Nat.mul_comm prev K, Nat.mul_add_mod, Nat.mod_eq_of_lt last.isLt]
    by_cases hlt : i.val < N
    · simp only [hlt, ↓reduceDIte]
      have hq : (⟨encodeWord K (N + 1) w / K, by
          have hlt' : encodeWord K (N + 1) w < K ^ N * K := (Nat.pow_succ K N) ▸ encodeWord_lt K hK (N + 1) w
          exact Nat.div_lt_of_lt_mul (Nat.mul_comm (K ^ N) K ▸ hlt')⟩ : Fin (K ^ N)) =
          ⟨prev, encodeWord_lt K hK N (fun j => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)⟩ :=
        Fin.ext hdiv
      change decodeWord K hK N _ ⟨i.val, hlt⟩ = w i
      rw [hq, decodeWord_encodeWord K hK N]
    · simp only [hlt, ↓reduceDIte]
      have hival : i.val = N := by have := i.isLt; omega
      have hieq : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hival
      rw [hieq]
      exact Fin.ext hmod

/-- Split a `finSum (M * K)` into a double sum over `Fin M` and `Fin K`. -/
theorem finSum_mul_split (M K : Nat) (f : Fin (M * K) → Nat) :
    finSum (M * K) f =
    finSum M (fun q => finSum K (fun r => f ⟨q.val * K + r.val, by
      have h1 : q.val + 1 ≤ M := q.isLt
      have h2 := Nat.mul_le_mul_right K h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega⟩)) := by
  have hrew : ∀ (n1 n2 : Nat) (heq : n1 = n2) (g : Fin n1 → Nat),
      finSum n1 g = finSum n2 (fun i => g ⟨i.val, heq ▸ i.isLt⟩) := by
    intro n1 n2 heq g; subst heq; rfl
  induction M with
  | zero =>
    rw [hrew (0 * K) 0 (Nat.zero_mul K)]
    rfl
  | succ m ih =>
    have hadd : (m + 1) * K = m * K + K := Nat.succ_mul m K
    have hsplit : ∀ (A B : Nat) (g : Fin (A + B) → Nat),
        finSum (A + B) g =
        finSum A (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right A B)⟩) +
        finSum B (fun j => g ⟨A + j.val, Nat.add_lt_add_left j.isLt A⟩) := by
      intro A B
      induction B with
      | zero =>
        intro g
        rw [hrew (A + 0) A (Nat.add_zero A)]
        simp only [finSum, Nat.add_zero]
      | succ b ihb =>
        intro g
        have h1 : finSum (A + (b + 1)) g =
            finSum (A + b) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨A + b, Nat.lt_succ_self (A + b)⟩ := rfl
        rw [h1, ihb (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Nat.add_assoc]
        rfl
    rw [hrew ((m + 1) * K) (m * K + K) hadd f, hsplit (m * K) K]
    rw [ih]
    rfl

/-- Exact product-of-sums identity: `∑_{idx : Fin (K^N)} ∏_{i : Fin N} wt (decodeWord idx i) = (∑ wt)^N`. -/
theorem finSum_word_prod (K : Nat) (hK : 0 < K) (wt : Fin K → Nat) : ∀ (N : Nat),
    finSum (K ^ N) (fun idx => finProd N (fun i => wt (decodeWord K hK N idx i))) =
    (finSum K wt) ^ N
  | 0 => by simp [finSum, finProd]
  | N + 1 => by
    have hpow : K ^ (N + 1) = K ^ N * K := Nat.pow_succ K N
    have hrew : ∀ (n1 n2 : Nat) (heq : n1 = n2) (g : Fin n1 → Nat),
        finSum n1 g = finSum n2 (fun i => g ⟨i.val, heq ▸ i.isLt⟩) := by
      intro n1 n2 heq g; subst heq; rfl
    rw [hrew (K ^ (N + 1)) (K ^ N * K) hpow]
    rw [finSum_mul_split (K ^ N) K]
    have hinner : ∀ q : Fin (K ^ N),
        finSum K (fun r => finProd (N + 1) (fun i => wt (decodeWord K hK (N + 1)
          ⟨q.val * K + r.val, by
            have h1 : q.val + 1 ≤ K ^ N := q.isLt
            have h2 := Nat.mul_le_mul_right K h1
            rw [Nat.add_mul, Nat.one_mul] at h2
            rw [hpow]; omega⟩ i))) =
        finProd N (fun i => wt (decodeWord K hK N q i)) * finSum K wt := by
      intro q
      rw [← finSum_mul_left]
      apply finSum_congr
      intro r
      simp only [finProd]
      have hdiv : (q.val * K + r.val) / K = q.val := by
        rw [Nat.mul_comm q.val K, Nat.mul_add_div hK, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hmod : (q.val * K + r.val) % K = r.val := by
        rw [Nat.mul_comm q.val K, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      congr 1
      · -- Prefix positions `i < N`
        have hfp : ∀ (m : Nat) (f1 f2 : Fin m → Nat), (∀ i, f1 i = f2 i) → finProd m f1 = finProd m f2 := by
          intro m
          induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm =>
            intro f1 f2 h
            simp only [finProd]
            rw [ihm _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]
        apply hfp
        intro i
        have hstep : decodeWord K hK (N + 1)
            ⟨q.val * K + r.val, by
              have h1 : q.val + 1 ≤ K ^ N := q.isLt
              have h2 := Nat.mul_le_mul_right K h1
              rw [Nat.add_mul, Nat.one_mul] at h2
              rw [hpow]; omega⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
            decodeWord K hK N q i := by
          conv => lhs; unfold decodeWord
          simp only [i.isLt, ↓reduceDIte]
          have hqeq : (⟨(q.val * K + r.val) / K, by
              have h1 : q.val + 1 ≤ K ^ N := q.isLt
              have h2 := Nat.mul_le_mul_right K h1
              rw [Nat.add_mul, Nat.one_mul] at h2
              exact Nat.div_lt_of_lt_mul (Nat.mul_comm (K ^ N) K ▸ (by omega : q.val * K + r.val < K ^ N * K))⟩ : Fin (K ^ N)) = q :=
            Fin.ext hdiv
          rw [hqeq]
        rw [hstep]
      · -- Last position `N`
        unfold decodeWord
        have hnot : ¬ (N < N) := Nat.lt_irrefl N
        simp only [hnot, ↓reduceDIte]
        have hreq : (⟨(q.val * K + r.val) % K, Nat.mod_lt _ hK⟩ : Fin K) = r := Fin.ext hmod
        rw [hreq]
    rw [finSum_congr hinner, finSum_mul_right, finSum_word_prod K hK wt N, Nat.pow_succ]

/-- Sum over a subset injected into `Fin M` is at most the full sum over `Fin M`. -/
private theorem finSum_le_of_inj_aux : ∀ {m M : Nat} (f : Fin m → Fin M) (wt : Fin M → Nat),
    (∀ i j, f i = f j → i = j) →
    finSum m (fun i => wt (f i)) ≤ finSum M wt
  | 0, _, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, M + 1, f, wt, hinj => by
    -- Peel the last element `last := f ⟨m, ...⟩` from `Fin (M + 1)` by replacing `wt last` with `0`
    let last := f ⟨m, Nat.lt_succ_self m⟩
    let wt' : Fin (M + 1) → Nat := fun x => if x = last then 0 else wt x
    have hsplit_wt : finSum (M + 1) wt' + wt last = finSum (M + 1) wt := by
      -- Prove for any `n` and `a : Fin n`, `finSum n (if x=a then 0 else wt x) + wt a = finSum n wt`
      have hgen : ∀ (n : Nat) (a : Fin n) (g : Fin n → Nat),
          finSum n (fun x => if x = a then 0 else g x) + g a = finSum n g := by
        intro n
        induction n with
        | zero => intro a; exact Fin.elim0 a
        | succ k ihk =>
          intro a g
          simp only [finSum]
          by_cases ha : a.val < k
          · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
            have hprefix : finSum k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a then 0 else g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                finSum k (fun i => if i = ⟨a.val, ha⟩ then 0 else g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
              apply finSum_congr; intro i
              by_cases hi : i.val = a.val
              · have e1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a := Fin.ext hi
                have e2 : i = ⟨a.val, ha⟩ := Fin.ext hi
                simp [e2]
              · have e1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ a := fun h => hi (congrArg Fin.val h)
                have e2 : i ≠ ⟨a.val, ha⟩ := fun h => hi (congrArg Fin.val h)
                simp [e1, e2]
            rw [hprefix]
            have hrec := ihk ⟨a.val, ha⟩ (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            have haeq : (⟨a.val, Nat.lt_succ_of_lt ha⟩ : Fin (k + 1)) = a := Fin.ext rfl
            rw [haeq] at hrec
            omega
          · have haval : a.val = k := by have := a.isLt; omega
            have haeq : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext haval
            subst haeq
            simp only [↓reduceIte, Nat.add_zero]
            have hprefix : finSum k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then 0 else g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                finSum k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
              apply finSum_congr; intro i
              have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [hne]
            rw [hprefix]
      exact hgen (M + 1) last wt
    -- Now on the first `m` elements of `f`, `wt (f i) = wt' (f i)` since `f i ≠ last`
    have hstep_lhs : finSum (m + 1) (fun i => wt (f i)) =
        finSum m (fun i => wt (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) + wt last := rfl
    have heq_pref : finSum m (fun i => wt (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        finSum m (fun i => wt' (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
      apply finSum_congr; intro i
      have hne : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := fun h => by
        have := hinj _ _ h
        have hv := congrArg (fun (x : Fin (m + 1)) => x.val) this
        dsimp at hv; omega
      simp [wt', hne]
    rw [hstep_lhs, heq_pref, ← hsplit_wt]
    apply Nat.add_le_add_right
    -- Recurse on `m` with `wt'`!
    exact finSum_le_of_inj_aux (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) wt' (fun i j h => by
      have := hinj _ _ h
      exact Fin.ext (congrArg (fun (x : Fin (m + 1)) => x.val) this))

/-- Word-level weight lower bound from per-coordinate `Y^c * FP ≤ wt z * FP^c` on valid symbols. -/
theorem word_weight_lower (K Y twoL : Nat) (hY : Y ≤ FP) (wt : Fin K → Nat) (cost : Fin K → Nat)
    (valid : Fin K → Prop)
    (hcoord : ∀ z : Fin K, valid z → Y ^ cost z * FP ≤ wt z * FP ^ cost z) :
    ∀ (N : Nat) (w : Fin N → Fin K),
      (∀ t, valid (w t)) →
      finSum N (fun i => cost (w i)) ≤ twoL →
      FP ^ N * Y ^ twoL ≤ finProd N (fun i => wt (w i)) * FP ^ twoL := by
  intro N w hval hsum
  -- First prove by induction on `N`: `Y^(∑ cost) * FP^N ≤ (∏ wt) * FP^(∑ cost)`.
  have hprod : ∀ (n : Nat) (u : Fin n → Fin K),
      (∀ t, valid (u t)) →
      Y ^ finSum n (fun i => cost (u i)) * FP ^ n ≤
      finProd n (fun i => wt (u i)) * FP ^ finSum n (fun i => cost (u i)) := by
    intro n
    induction n with
    | zero => intro _ _; simp [finSum, finProd]
    | succ n ihn =>
      intro u hu
      simp only [finSum, finProd]
      rw [Nat.pow_add Y, Nat.pow_succ FP n, Nat.pow_add FP]
      have h1 := ihn (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hu ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have h2 := hcoord (u ⟨n, Nat.lt_succ_self n⟩) (hu ⟨n, Nat.lt_succ_self n⟩)
      have hmul := Nat.mul_le_mul h1 h2
      have hL : Y ^ finSum n (fun i => cost (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
          Y ^ cost (u ⟨n, Nat.lt_succ_self n⟩) * (FP ^ n * FP) =
          (Y ^ finSum n (fun i => cost (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) * FP ^ n) *
          (Y ^ cost (u ⟨n, Nat.lt_succ_self n⟩) * FP) := by
        rw [Nat.mul_assoc (Y ^ _) (Y ^ _) (FP ^ n * FP),
            ← Nat.mul_assoc (Y ^ cost _) (FP ^ n) FP,
            Nat.mul_comm (Y ^ cost _) (FP ^ n),
            Nat.mul_assoc (FP ^ n) (Y ^ cost _) FP,
            ← Nat.mul_assoc (Y ^ finSum _ _) (FP ^ n)]
      have hR : (finProd n (fun i => wt (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
          FP ^ finSum n (fun i => cost (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) *
          (wt (u ⟨n, Nat.lt_succ_self n⟩) * FP ^ cost (u ⟨n, Nat.lt_succ_self n⟩)) =
          finProd n (fun i => wt (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) * wt (u ⟨n, Nat.lt_succ_self n⟩) *
          (FP ^ finSum n (fun i => cost (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
          FP ^ cost (u ⟨n, Nat.lt_succ_self n⟩)) := by
        rw [Nat.mul_assoc (finProd _ _) (FP ^ finSum _ _),
            ← Nat.mul_assoc (FP ^ finSum _ _) (wt _) (FP ^ cost _),
            Nat.mul_comm (FP ^ finSum _ _) (wt _),
            Nat.mul_assoc (wt _) (FP ^ finSum _ _) (FP ^ cost _),
            ← Nat.mul_assoc (finProd _ _) (wt _)]
      rw [hL, ← hR]
      exact hmul
  let C := finSum N (fun i => cost (w i))
  have h1 := hprod N w hval
  have hdiff : C + (twoL - C) = twoL := Nat.add_sub_of_le hsum
  have hYpow : Y ^ (twoL - C) ≤ FP ^ (twoL - C) := nat_pow_le_pow_left hY (twoL - C)
  have hstep1 : FP ^ N * Y ^ twoL ≤ (Y ^ C * FP ^ N) * FP ^ (twoL - C) := by
    have hrew : FP ^ N * Y ^ twoL = (Y ^ C * FP ^ N) * Y ^ (twoL - C) := by
      conv => lhs; rw [← hdiff]
      rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (FP ^ N) (Y ^ C)]
    rw [hrew]
    exact Nat.mul_le_mul_left _ hYpow
  have hstep2 : (Y ^ C * FP ^ N) * FP ^ (twoL - C) ≤ finProd N (fun i => wt (w i)) * FP ^ twoL := by
    calc
      (Y ^ C * FP ^ N) * FP ^ (twoL - C)
          ≤ (finProd N (fun i => wt (w i)) * FP ^ C) * FP ^ (twoL - C) :=
        Nat.mul_le_mul_right _ h1
      _ = finProd N (fun i => wt (w i)) * (FP ^ C * FP ^ (twoL - C)) := Nat.mul_assoc _ _ _
      _ = finProd N (fun i => wt (w i)) * FP ^ twoL := by rw [← Nat.pow_add, hdiff]
  exact Nat.le_trans hstep1 hstep2

/-- Master Pure-`Nat` Chernoff Upper Bound Theorem:
    If `nSum` distinct elements of `Fin N → Fin K` each use only `valid` symbols and have
    coordinate sum `∑ cost ≤ twoL`, and `wt : Fin K → Nat` satisfies `Y^(cost z) * FP ≤ wt z * FP^(cost z)`
    for every `valid z`, with `Z_fp ≥ ∑ wt`, then `nSum * FP^N * Y^twoL ≤ Z_fp^N * FP^twoL`. -/
theorem chernoff_nat_upper (N K Y twoL Z_fp nSum : Nat) (hK : 0 < K) (hY : Y ≤ FP)
    (wt : Fin K → Nat) (cost : Fin K → Nat) (valid : Fin K → Prop)
    (hZ : finSum K wt ≤ Z_fp)
    (hcoord : ∀ z : Fin K, valid z → Y ^ cost z * FP ≤ wt z * FP ^ cost z)
    (words : Fin nSum → (Fin N → Fin K))
    (hinj : ∀ i j, words i = words j → i = j)
    (hval : ∀ i t, valid (words i t))
    (hcost : ∀ i, finSum N (fun t => cost (words i t)) ≤ twoL) :
    nSum * (FP ^ N * Y ^ twoL) ≤ Z_fp ^ N * FP ^ twoL := by
  let idxOf : Fin nSum → Fin (K ^ N) := fun i => ⟨encodeWord K N (words i), encodeWord_lt K hK N (words i)⟩
  have hidx_inj : ∀ i j, idxOf i = idxOf j → i = j := fun i j h => by
    apply hinj
    have hd := congrArg (decodeWord K hK N) h
    rw [decodeWord_encodeWord K hK N, decodeWord_encodeWord K hK N] at hd
    exact hd
  let W : Fin (K ^ N) → Nat := fun idx => finProd N (fun t => wt (decodeWord K hK N idx t))
  have hterm : ∀ i : Fin nSum, FP ^ N * Y ^ twoL ≤ W (idxOf i) * FP ^ twoL := fun i => by
    dsimp [W, idxOf]
    rw [decodeWord_encodeWord K hK N]
    exact word_weight_lower K Y twoL hY wt cost valid hcoord N (words i) (hval i) (hcost i)
  have hsum1 : nSum * (FP ^ N * Y ^ twoL) ≤ finSum nSum (fun i => W (idxOf i) * FP ^ twoL) := by
    rw [← finSum_const (FP ^ N * Y ^ twoL) nSum]
    exact finSum_le_finSum hterm
  rw [finSum_mul_right] at hsum1
  have hsum2 : finSum nSum (fun i => W (idxOf i)) ≤ finSum (K ^ N) W :=
    finSum_le_of_inj_aux idxOf W hidx_inj
  have hsum3 : finSum (K ^ N) W = (finSum K wt) ^ N := finSum_word_prod K hK wt N
  have hsum4 : (finSum K wt) ^ N ≤ Z_fp ^ N := nat_pow_le_pow_left hZ N
  exact Nat.le_trans hsum1 (Nat.mul_le_mul_right _ (Nat.le_trans hsum2 (hsum3 ▸ hsum4)))

end C3eRecord
