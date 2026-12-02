module

/-
  C3eRecord.FixedPoint
  ====================
  Pure Lean 4 `Init` fixed-point arithmetic at scale `FP = 2^96` and dyadic
  exponent scale `S_SCALE = 2^64`, with kernel-checked exact `Nat` bounds for
  `fpPowHi`, `fpExp2Hi`, and `fpExp2Lo`. Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

namespace C3eRecord

def FP : Nat := 79228162514264337593543950336
def S_BITS : Nat := 64
def S_SCALE : Nat := 2 ^ 64

theorem fp_pos : 0 < FP := by decide
theorem s_scale_eq : S_SCALE = 2 ^ 64 := rfl

@[inline] def fpMulHi (a b : Nat) : Nat := (a * b + (FP - 1)) / FP
@[inline] def fpMulLo (a b : Nat) : Nat := (a * b) / FP

theorem fpMulHi_spec (a b : Nat) : a * b ≤ fpMulHi a b * FP := by
  unfold fpMulHi
  have hpos : 0 < FP := fp_pos
  have hdiv := Nat.div_add_mod (a * b + (FP - 1)) FP
  have hmod := Nat.mod_lt (a * b + (FP - 1)) hpos
  rw [Nat.mul_comm ((a * b + (FP - 1)) / FP) FP]
  omega

theorem fpMulLo_spec (a b : Nat) : fpMulLo a b * FP ≤ a * b := by
  unfold fpMulLo
  have hdiv := Nat.div_add_mod (a * b) FP
  rw [Nat.mul_comm ((a * b) / FP) FP]
  omega

/-- Binary exponentiation with ceiling rounding in fixed-point `FP`. -/
def fpPowHi (a : Nat) : Nat → Nat
  | 0 => FP
  | n + 1 =>
    if (n + 1) % 2 == 0 then
      let half := fpPowHi a ((n + 1) / 2)
      fpMulHi half half
    else
      fpMulHi (fpPowHi a n) a
termination_by n => n

theorem fpPowHi_spec (a : Nat) : ∀ e : Nat, a ^ e * FP ≤ fpPowHi a e * FP ^ e := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero =>
      simp [fpPowHi]
    | succ n =>
      rw [fpPowHi]
      by_cases hev : (n + 1) % 2 == 0
      · simp only [hev, ↓reduceIte]
        have h2 : (n + 1) % 2 = 0 := by simpa using hev
        let k := (n + 1) / 2
        have hnk : n + 1 = k + k := by omega
        have hklt : k < n + 1 := by omega
        have hk := ih k hklt
        have hsq : (a ^ k * FP) * (a ^ k * FP) ≤ (fpPowHi a k * FP ^ k) * (fpPowHi a k * FP ^ k) :=
          Nat.mul_le_mul hk hk
        have hmul := fpMulHi_spec (fpPowHi a k) (fpPowHi a k)
        have h1 : a ^ (n + 1) * FP * FP = (a ^ k * FP) * (a ^ k * FP) := by
          rw [hnk, Nat.pow_add]
          rw [Nat.mul_assoc (a ^ k) (a ^ k) FP, Nat.mul_assoc (a ^ k) FP (a ^ k * FP),
              Nat.mul_comm FP (a ^ k * FP), ← Nat.mul_assoc (a ^ k) (a ^ k * FP) FP]
        have h2' : (fpPowHi a k * FP ^ k) * (fpPowHi a k * FP ^ k) ≤
            fpMulHi (fpPowHi a k) (fpPowHi a k) * FP ^ (n + 1) * FP := by
          have hstep : (fpPowHi a k * FP ^ k) * (fpPowHi a k * FP ^ k) =
              (fpPowHi a k * fpPowHi a k) * FP ^ (n + 1) := by
            rw [hnk, Nat.pow_add]
            rw [Nat.mul_assoc (fpPowHi a k) (FP ^ k), Nat.mul_comm (FP ^ k) (fpPowHi a k * FP ^ k),
                ← Nat.mul_assoc (fpPowHi a k) (fpPowHi a k * FP ^ k),
                ← Nat.mul_assoc (fpPowHi a k) (fpPowHi a k) (FP ^ k),
                Nat.mul_assoc (fpPowHi a k * fpPowHi a k) (FP ^ k) (FP ^ k)]
          rw [hstep]
          calc
            (fpPowHi a k * fpPowHi a k) * FP ^ (n + 1)
                ≤ (fpMulHi (fpPowHi a k) (fpPowHi a k) * FP) * FP ^ (n + 1) :=
              Nat.mul_le_mul_right _ hmul
            _ = fpMulHi (fpPowHi a k) (fpPowHi a k) * FP ^ (n + 1) * FP := by
              rw [Nat.mul_assoc, Nat.mul_comm FP (FP ^ (n + 1)), ← Nat.mul_assoc]
        have hcomb : a ^ (n + 1) * FP * FP ≤ fpMulHi (fpPowHi a k) (fpPowHi a k) * FP ^ (n + 1) * FP := by
          rw [h1]
          exact Nat.le_trans hsq h2'
        exact Nat.le_of_mul_le_mul_right hcomb fp_pos
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hn := ih n (Nat.lt_succ_self n)
        have hmul := fpMulHi_spec (fpPowHi a n) a
        have h1 : a ^ (n + 1) * FP * FP = (a ^ n * FP) * a * FP := by
          rw [Nat.pow_succ]
          rw [Nat.mul_assoc (a ^ n) a FP, Nat.mul_comm a FP, ← Nat.mul_assoc (a ^ n) FP a]
        have h2' : (fpPowHi a n * FP ^ n) * a * FP = (fpPowHi a n * a) * (FP ^ n * FP) := by
          rw [Nat.mul_assoc (fpPowHi a n) (FP ^ n) a, Nat.mul_comm (FP ^ n) a,
              ← Nat.mul_assoc (fpPowHi a n) a (FP ^ n), Nat.mul_assoc]
        have h3' : (fpMulHi (fpPowHi a n) a * FP) * (FP ^ n * FP) = fpMulHi (fpPowHi a n) a * FP ^ (n + 1) * FP := by
          rw [Nat.pow_succ, Nat.mul_assoc (fpMulHi (fpPowHi a n) a) FP,
              Nat.mul_comm FP (FP ^ n * FP), ← Nat.mul_assoc]
        have hcomb : a ^ (n + 1) * FP * FP ≤ fpMulHi (fpPowHi a n) a * FP ^ (n + 1) * FP := by
          calc
            a ^ (n + 1) * FP * FP
                = (a ^ n * FP) * a * FP := h1
            _ ≤ (fpPowHi a n * FP ^ n) * a * FP :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
            _ = (fpPowHi a n * a) * (FP ^ n * FP) := h2'
            _ ≤ (fpMulHi (fpPowHi a n) a * FP) * (FP ^ n * FP) :=
                Nat.mul_le_mul_right _ hmul
            _ = fpMulHi (fpPowHi a n) a * FP ^ (n + 1) * FP := h3'
        exact Nat.le_of_mul_le_mul_right hcomb fp_pos

/-! ## Dyadic `2^(E / 2^64)` Upper and Lower Tables -/

def uTable : List Nat := [
  112045541949572279837463876455,
  94218694570555024373110687281,
  86398923866664962375130072335,
  82735892943544661968409507609,
  80963033366431698391403892407,
  80090900639232773493759855184,
  79658363602065864296602447412,
  79442971854562650309779985389,
  79335494482037593178543608470,
  79281810334857995344526032842,
  79254981885274639038225885639,
  79241571065139888961741854323,
  79234866506068713947867698355,
  79231514439261175779748764726,
  79229838459036794155212045659,
  79229000482219122111440011084,
  79228581497133874770443338219,
  79228372005422143143813826734,
  79228267259773999700675265241,
  79228214887001858491551355115,
  79228188700628770505088420374,
  79228175607445472165130168568,
  79228169060854634408312904165,
  79228165787559418383175182043,
  79228164150911861083921604090,
  79228163332588095112623330339,
  79228162923426215296556284076,
  79228162718845276180918278823,
  79228162616554806821198155069,
  79228162565409572190862812836,
  79228162539836954888076321621,
  79228162527050646239778370988,
  79228162520657491916403219415,
  79228162517460914754909099564,
  79228162515862626174210403623,
  79228162515063481883873146648,
  79228162514663909738707540910,
  79228162514464123666125493728,
  79228162514364230629834659059,
  79228162514314284111689288955,
  79228162514289310852616615710,
  79228162514276824223080282040,
  79228162514270580908312115943,
  79228162514267459250928033079,
  79228162514265898422235991693,
  79228162514265118007889971011,
  79228162514264727800716960673,
  79228162514264532697130455505,
  79228162514264435145337202921,
  79228162514264386369440576629,
  79228162514264361981492263483,
  79228162514264349787518106910,
  79228162514264343690531028623,
  79228162514264340642037489480,
  79228162514264339117790719908,
  79228162514264338355667335122,
  79228162514264337974605642729,
  79228162514264337784074796533,
  79228162514264337688809373435,
  79228162514264337641176661886,
  79228162514264337617360306111,
  79228162514264337605452128224,
  79228162514264337599498039280,
  79228162514264337596520994808
]

def lTable : List Nat := [
  112045541949572279837463876454,
  94218694570555024373110687279,
  86398923866664962375130072334,
  82735892943544661968409507607,
  80963033366431698391403892405,
  80090900639232773493759855182,
  79658363602065864296602447410,
  79442971854562650309779985387,
  79335494482037593178543608468,
  79281810334857995344526032840,
  79254981885274639038225885637,
  79241571065139888961741854321,
  79234866506068713947867698353,
  79231514439261175779748764724,
  79229838459036794155212045657,
  79229000482219122111440011082,
  79228581497133874770443338217,
  79228372005422143143813826732,
  79228267259773999700675265239,
  79228214887001858491551355113,
  79228188700628770505088420372,
  79228175607445472165130168566,
  79228169060854634408312904163,
  79228165787559418383175182041,
  79228164150911861083921604088,
  79228163332588095112623330337,
  79228162923426215296556284074,
  79228162718845276180918278821,
  79228162616554806821198155067,
  79228162565409572190862812834,
  79228162539836954888076321619,
  79228162527050646239778370986,
  79228162520657491916403219413,
  79228162517460914754909099562,
  79228162515862626174210403621,
  79228162515063481883873146646,
  79228162514663909738707540908,
  79228162514464123666125493726,
  79228162514364230629834659057,
  79228162514314284111689288953,
  79228162514289310852616615708,
  79228162514276824223080282038,
  79228162514270580908312115941,
  79228162514267459250928033077,
  79228162514265898422235991691,
  79228162514265118007889971009,
  79228162514264727800716960671,
  79228162514264532697130455503,
  79228162514264435145337202919,
  79228162514264386369440576627,
  79228162514264361981492263481,
  79228162514264349787518106908,
  79228162514264343690531028621,
  79228162514264340642037489478,
  79228162514264339117790719906,
  79228162514264338355667335120,
  79228162514264337974605642727,
  79228162514264337784074796531,
  79228162514264337688809373433,
  79228162514264337641176661884,
  79228162514264337617360306109,
  79228162514264337605452128222,
  79228162514264337599498039278,
  79228162514264337596520994806
]

def checkUChain (prev : Nat) : List Nat → Bool
  | [] => true
  | u :: rest => decide (prev * FP ≤ u * u) && checkUChain u rest

def checkLChain (prev : Nat) : List Nat → Bool
  | [] => true
  | l :: rest => decide (l * l ≤ prev * FP) && checkLChain l rest

theorem uTable_len : uTable.length = 64 := rfl
theorem lTable_len : lTable.length = 64 := rfl
theorem uTable_valid : checkUChain (2 * FP) uTable = true := rfl
theorem lTable_valid : checkLChain (2 * FP) lTable = true := rfl

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_pow_left h k) h

private theorem u_step_pow {prev u j : Nat}
    (hprev : 2 * FP ^ (2 ^ j) ≤ prev ^ (2 ^ j))
    (hstep : prev * FP ≤ u * u) :
    2 * FP ^ (2 ^ (j + 1)) ≤ u ^ (2 ^ (j + 1)) := by
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp1 : (prev * FP) ^ (2 ^ j) ≤ (u * u) ^ (2 ^ j) := nat_pow_le_pow_left hstep (2 ^ j)
  rw [Nat.mul_pow] at hp1
  have hu : (u * u) ^ (2 ^ j) = u ^ (2 ^ (j + 1)) := by
    rw [h2, Nat.pow_mul, Nat.pow_two]
  rw [hu] at hp1
  have hfp : FP ^ (2 ^ j) * FP ^ (2 ^ j) = FP ^ (2 ^ (j + 1)) := by
    rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
  calc
    2 * FP ^ (2 ^ (j + 1))
        = (2 * FP ^ (2 ^ j)) * FP ^ (2 ^ j) := by rw [← hfp]; ac_rfl
    _ ≤ prev ^ (2 ^ j) * FP ^ (2 ^ j) := Nat.mul_le_mul_right _ hprev
    _ ≤ u ^ (2 ^ (j + 1)) := hp1

private theorem l_step_pow {prev l j : Nat}
    (hprev : prev ^ (2 ^ j) ≤ 2 * FP ^ (2 ^ j))
    (hstep : l * l ≤ prev * FP) :
    l ^ (2 ^ (j + 1)) ≤ 2 * FP ^ (2 ^ (j + 1)) := by
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp1 : (l * l) ^ (2 ^ j) ≤ (prev * FP) ^ (2 ^ j) := nat_pow_le_pow_left hstep (2 ^ j)
  have hl : (l * l) ^ (2 ^ j) = l ^ (2 ^ (j + 1)) := by
    rw [h2, Nat.pow_mul, Nat.pow_two]
  rw [hl, Nat.mul_pow] at hp1
  have hfp : FP ^ (2 ^ j) * FP ^ (2 ^ j) = FP ^ (2 ^ (j + 1)) := by
    rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
  calc
    l ^ (2 ^ (j + 1))
        ≤ prev ^ (2 ^ j) * FP ^ (2 ^ j) := hp1
    _ ≤ (2 * FP ^ (2 ^ j)) * FP ^ (2 ^ j) := Nat.mul_le_mul_right _ hprev
    _ = 2 * FP ^ (2 ^ (j + 1)) := by rw [← hfp]; ac_rfl

def UpperAt (j u : Nat) : Prop :=
  j ≤ 64 ∧ 2 ^ (2 ^ (64 - j)) * FP ^ S_SCALE ≤ u ^ S_SCALE

def LowerAt (j l : Nat) : Prop :=
  j ≤ 64 ∧ l ^ S_SCALE ≤ 2 ^ (2 ^ (64 - j)) * FP ^ S_SCALE

private theorem lift_upper {j u : Nat} (hj : j ≤ 64)
    (h : 2 * FP ^ (2 ^ j) ≤ u ^ (2 ^ j)) : UpperAt j u := by
  refine ⟨hj, ?_⟩
  let m := 2 ^ (64 - j)
  have hpow := nat_pow_le_pow_left h m
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hexp : 2 ^ j * m = S_SCALE := by
    dsimp [m]
    rw [← Nat.pow_add, Nat.add_sub_of_le hj]
    rfl
  rw [hexp] at hpow
  exact hpow

private theorem lift_lower {j l : Nat} (hj : j ≤ 64)
    (h : l ^ (2 ^ j) ≤ 2 * FP ^ (2 ^ j)) : LowerAt j l := by
  refine ⟨hj, ?_⟩
  let m := 2 ^ (64 - j)
  have hpow := nat_pow_le_pow_left h m
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hexp : 2 ^ j * m = S_SCALE := by
    dsimp [m]
    rw [← Nat.pow_add, Nat.add_sub_of_le hj]
    rfl
  rw [hexp] at hpow
  exact hpow

def AllUpperFrom : Nat → List Nat → Prop
  | _, [] => True
  | j, u :: rest => UpperAt (j + 1) u ∧ AllUpperFrom (j + 1) rest

def AllLowerFrom : Nat → List Nat → Prop
  | _, [] => True
  | j, l :: rest => LowerAt (j + 1) l ∧ AllLowerFrom (j + 1) rest

private theorem checkUChain_sound : ∀ (us : List Nat) (j prev : Nat),
    j + us.length ≤ 64 →
    2 * FP ^ (2 ^ j) ≤ prev ^ (2 ^ j) →
    checkUChain prev us = true →
    AllUpperFrom j us
  | [], _, _, _, _, _ => trivial
  | u :: rest, j, prev, hlen, hprev, hchk => by
    simp only [checkUChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    simp only [List.length_cons] at hlen
    have hu := u_step_pow hprev hchk.1
    exact ⟨lift_upper (by omega) hu, checkUChain_sound rest (j + 1) u (by omega) hu hchk.2⟩

private theorem checkLChain_sound : ∀ (ls : List Nat) (j prev : Nat),
    j + ls.length ≤ 64 →
    prev ^ (2 ^ j) ≤ 2 * FP ^ (2 ^ j) →
    checkLChain prev ls = true →
    AllLowerFrom j ls
  | [], _, _, _, _, _ => trivial
  | l :: rest, j, prev, hlen, hprev, hchk => by
    simp only [checkLChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    simp only [List.length_cons] at hlen
    have hl := l_step_pow hprev hchk.1
    exact ⟨lift_lower (by omega) hl, checkLChain_sound rest (j + 1) l (by omega) hl hchk.2⟩

theorem uTable_allUpper : AllUpperFrom 0 uTable :=
  checkUChain_sound uTable 0 (2 * FP) (by rw [uTable_len]; omega) (by rw [Nat.pow_zero, Nat.pow_one, Nat.pow_one]; exact Nat.le_refl _) uTable_valid

theorem lTable_allLower : AllLowerFrom 0 lTable :=
  checkLChain_sound lTable 0 (2 * FP) (by rw [lTable_len]; omega) (by rw [Nat.pow_zero, Nat.pow_one, Nat.pow_one]; exact Nat.le_refl _) lTable_valid

def fpExp2HiAux (acc rem : Nat) (j : Nat) : List Nat → Nat
  | [] => acc
  | u :: rest =>
    let shift := 64 - (j + 1)
    let acc' := if ((rem >>> shift) &&& 1) == 1 then fpMulHi acc u else acc
    fpExp2HiAux acc' rem (j + 1) rest

def fpExp2LoAux (acc rem : Nat) (j : Nat) : List Nat → Nat
  | [] => acc
  | l :: rest =>
    let shift := 64 - (j + 1)
    let acc' := if ((rem >>> shift) &&& 1) == 1 then fpMulLo acc l else acc
    fpExp2LoAux acc' rem (j + 1) rest

def bitsFrom (rem : Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    let shift := 64 - (j + 1)
    let bit := if ((rem >>> shift) &&& 1) == 1 then 2 ^ shift else 0
    bit + bitsFrom rem (j + 1) len

theorem fpMulHi_pow_spec {a b Ea Eb : Nat}
    (ha : 2 ^ Ea * FP ^ S_SCALE ≤ a ^ S_SCALE)
    (hb : 2 ^ Eb * FP ^ S_SCALE ≤ b ^ S_SCALE) :
    2 ^ (Ea + Eb) * FP ^ S_SCALE ≤ (fpMulHi a b) ^ S_SCALE := by
  have hm := nat_pow_le_pow_left (fpMulHi_spec a b) S_SCALE
  rw [Nat.mul_pow, Nat.mul_pow] at hm
  have hprod := Nat.mul_le_mul ha hb
  have hrearr : (2 ^ (Ea + Eb) * FP ^ S_SCALE) * FP ^ S_SCALE =
      (2 ^ Ea * FP ^ S_SCALE) * (2 ^ Eb * FP ^ S_SCALE) := by
    rw [Nat.pow_add, Nat.mul_assoc (2 ^ Ea) (FP ^ S_SCALE),
        Nat.mul_comm (FP ^ S_SCALE) (2 ^ Eb * FP ^ S_SCALE),
        ← Nat.mul_assoc (2 ^ Ea) (2 ^ Eb * FP ^ S_SCALE),
        ← Nat.mul_assoc (2 ^ Ea) (2 ^ Eb) (FP ^ S_SCALE)]
  have hcomb : (2 ^ (Ea + Eb) * FP ^ S_SCALE) * FP ^ S_SCALE ≤ (fpMulHi a b) ^ S_SCALE * FP ^ S_SCALE := by
    rw [hrearr]
    exact Nat.le_trans hprod hm
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos fp_pos)

theorem fpMulLo_pow_spec {a b Ea Eb : Nat}
    (ha : a ^ S_SCALE ≤ 2 ^ Ea * FP ^ S_SCALE)
    (hb : b ^ S_SCALE ≤ 2 ^ Eb * FP ^ S_SCALE) :
    (fpMulLo a b) ^ S_SCALE ≤ 2 ^ (Ea + Eb) * FP ^ S_SCALE := by
  have hm := nat_pow_le_pow_left (fpMulLo_spec a b) S_SCALE
  rw [Nat.mul_pow, Nat.mul_pow] at hm
  have hprod := Nat.mul_le_mul ha hb
  have hrearr : (2 ^ Ea * FP ^ S_SCALE) * (2 ^ Eb * FP ^ S_SCALE) =
      (2 ^ (Ea + Eb) * FP ^ S_SCALE) * FP ^ S_SCALE := by
    rw [Nat.pow_add, Nat.mul_assoc (2 ^ Ea) (FP ^ S_SCALE),
        Nat.mul_comm (FP ^ S_SCALE) (2 ^ Eb * FP ^ S_SCALE),
        ← Nat.mul_assoc (2 ^ Ea) (2 ^ Eb * FP ^ S_SCALE),
        ← Nat.mul_assoc (2 ^ Ea) (2 ^ Eb) (FP ^ S_SCALE)]
  have hcomb : (fpMulLo a b) ^ S_SCALE * FP ^ S_SCALE ≤ (2 ^ (Ea + Eb) * FP ^ S_SCALE) * FP ^ S_SCALE := by
    rw [← hrearr]
    exact Nat.le_trans hm hprod
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos fp_pos)

private theorem fpExp2HiAux_spec : ∀ (us : List Nat) (acc Eacc rem j : Nat),
    AllUpperFrom j us →
    2 ^ Eacc * FP ^ S_SCALE ≤ acc ^ S_SCALE →
    2 ^ (Eacc + bitsFrom rem j us.length) * FP ^ S_SCALE ≤ (fpExp2HiAux acc rem j us) ^ S_SCALE
  | [], acc, Eacc, rem, j, _, hacc => by
    unfold fpExp2HiAux bitsFrom
    rw [List.length_nil, Nat.add_zero]
    exact hacc
  | u :: rest, acc, Eacc, rem, j, ⟨hu, hrest⟩, hacc => by
    unfold fpExp2HiAux
    dsimp only
    rw [List.length_cons]
    unfold bitsFrom
    dsimp only
    by_cases hb : ((rem >>> (64 - (j + 1))) &&& 1) == 1
    · simp only [hb, ↓reduceIte]
      have hacc' := fpMulHi_pow_spec hacc hu.2
      have hrec := fpExp2HiAux_spec rest (fpMulHi acc u) (Eacc + 2 ^ (64 - (j + 1))) rem (j + 1) hrest hacc'
      rw [Nat.add_assoc] at hrec
      exact hrec
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact fpExp2HiAux_spec rest acc Eacc rem (j + 1) hrest hacc

private theorem fpExp2LoAux_spec : ∀ (ls : List Nat) (acc Eacc rem j : Nat),
    AllLowerFrom j ls →
    acc ^ S_SCALE ≤ 2 ^ Eacc * FP ^ S_SCALE →
    (fpExp2LoAux acc rem j ls) ^ S_SCALE ≤ 2 ^ (Eacc + bitsFrom rem j ls.length) * FP ^ S_SCALE
  | [], acc, Eacc, rem, j, _, hacc => by
    unfold fpExp2LoAux bitsFrom
    rw [List.length_nil, Nat.add_zero]
    exact hacc
  | l :: rest, acc, Eacc, rem, j, ⟨hl, hrest⟩, hacc => by
    unfold fpExp2LoAux
    dsimp only
    rw [List.length_cons]
    unfold bitsFrom
    dsimp only
    by_cases hb : ((rem >>> (64 - (j + 1))) &&& 1) == 1
    · simp only [hb, ↓reduceIte]
      have hacc' := fpMulLo_pow_spec hacc hl.2
      have hrec := fpExp2LoAux_spec rest (fpMulLo acc l) (Eacc + 2 ^ (64 - (j + 1))) rem (j + 1) hrest hacc'
      rw [Nat.add_assoc] at hrec
      exact hrec
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact fpExp2LoAux_spec rest acc Eacc rem (j + 1) hrest hacc

private theorem bitsFrom_eq_mod : ∀ (k rem : Nat), k ≤ 64 →
    bitsFrom rem (64 - k) k = rem % 2 ^ k
  | 0, rem, _ => by
    unfold bitsFrom
    rw [Nat.pow_zero, Nat.mod_one]
  | k + 1, rem, hk => by
    have hshift : 64 - (64 - (k + 1) + 1) = k := by omega
    have hnext : 64 - (k + 1) + 1 = 64 - k := by omega
    unfold bitsFrom
    dsimp only
    rw [hshift, hnext, bitsFrom_eq_mod k rem (by omega)]
    have hbit : ((rem >>> k) &&& 1) = (rem / 2 ^ k) % 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rw [hbit]
    have hdiv : rem % 2 ^ (k + 1) = ((rem / 2 ^ k) % 2) * 2 ^ k + rem % 2 ^ k := by
      have h1 : rem = (rem / 2 ^ k) * 2 ^ k + rem % 2 ^ k := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod rem (2 ^ k)).symm
      have h2 : rem / 2 ^ k = 2 * ((rem / 2 ^ k) / 2) + (rem / 2 ^ k) % 2 :=
        (Nat.div_add_mod (rem / 2 ^ k) 2).symm
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlt : rem % 2 ^ k < 2 ^ k := Nat.mod_lt rem (Nat.pow_pos (by omega))
      have hblt : (rem / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
      let q := (rem / 2 ^ k) / 2
      let b := (rem / 2 ^ k) % 2
      let r := rem % 2 ^ k
      have hrem_eq : rem = 2 ^ (k + 1) * q + (b * 2 ^ k + r) := by
        have hstep1 : (2 * q + b) * 2 ^ k = 2 ^ (k + 1) * q + b * 2 ^ k := by
          rw [Nat.add_mul, hpow, Nat.mul_assoc, Nat.mul_comm q (2 ^ k), ← Nat.mul_assoc]
        calc
          rem = (rem / 2 ^ k) * 2 ^ k + r := h1
          _ = (2 * q + b) * 2 ^ k + r := by rw [h2]
          _ = (2 ^ (k + 1) * q + b * 2 ^ k) + r := by rw [hstep1]
          _ = 2 ^ (k + 1) * q + (b * 2 ^ k + r) := Nat.add_assoc _ _ _
      have hsmall : b * 2 ^ k + r < 2 ^ (k + 1) := by
        rw [hpow]
        have hle1 : b ≤ 1 := by omega
        have hmul1 : b * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hle1
        omega
      conv => lhs; rw [hrem_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsmall]
    rw [hdiv]
    have hmod2 : (rem / 2 ^ k) % 2 = 0 ∨ (rem / 2 ^ k) % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp

def fpExp2Hi (E : Nat) : Nat :=
  let q := E >>> 64
  let rem := E % S_SCALE
  (fpExp2HiAux FP rem 0 uTable) <<< q

def fpExp2Lo (E : Nat) : Nat :=
  let q := E >>> 64
  let rem := E % S_SCALE
  (fpExp2LoAux FP rem 0 lTable) <<< q

theorem fpExp2Hi_spec (E : Nat) : 2 ^ E * FP ^ S_SCALE ≤ (fpExp2Hi E) ^ S_SCALE := by
  unfold fpExp2Hi
  dsimp only
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hbase : 2 ^ 0 * FP ^ S_SCALE ≤ FP ^ S_SCALE := by
    rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
  have haux := fpExp2HiAux_spec uTable FP 0 (E % S_SCALE) 0 uTable_allUpper hbase
  rw [Nat.zero_add, uTable_len] at haux
  have hbits : bitsFrom (E % S_SCALE) 0 64 = E % S_SCALE := by
    have h1 := bitsFrom_eq_mod 64 (E % S_SCALE) (Nat.le_refl 64)
    simp only [Nat.sub_self] at h1
    rw [h1, ← s_scale_eq, Nat.mod_mod]
  rw [hbits] at haux
  rw [Nat.mul_pow, ← Nat.pow_mul]
  have hEq : E = (E / S_SCALE) * S_SCALE + E % S_SCALE := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod E S_SCALE).symm
  have hdiv : E / 2 ^ 64 = E / S_SCALE := by rw [← s_scale_eq]
  rw [hdiv]
  have hsplit : 2 ^ E * FP ^ S_SCALE = (2 ^ (E % S_SCALE) * FP ^ S_SCALE) * 2 ^ ((E / S_SCALE) * S_SCALE) := by
    have hpe : 2 ^ E = 2 ^ ((E / S_SCALE) * S_SCALE) * 2 ^ (E % S_SCALE) := by
      conv => lhs; rw [hEq]
      exact Nat.pow_add 2 ((E / S_SCALE) * S_SCALE) (E % S_SCALE)
    rw [hpe, Nat.mul_comm (2 ^ ((E / S_SCALE) * S_SCALE)) (2 ^ (E % S_SCALE)),
        Nat.mul_assoc, Nat.mul_comm (2 ^ ((E / S_SCALE) * S_SCALE)) (FP ^ S_SCALE), ← Nat.mul_assoc]
  rw [hsplit]
  exact Nat.mul_le_mul_right _ haux

theorem fpExp2Lo_spec (E : Nat) : (fpExp2Lo E) ^ S_SCALE ≤ 2 ^ E * FP ^ S_SCALE := by
  unfold fpExp2Lo
  dsimp only
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hbase : FP ^ S_SCALE ≤ 2 ^ 0 * FP ^ S_SCALE := by
    rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
  have haux := fpExp2LoAux_spec lTable FP 0 (E % S_SCALE) 0 lTable_allLower hbase
  rw [Nat.zero_add, lTable_len] at haux
  have hbits : bitsFrom (E % S_SCALE) 0 64 = E % S_SCALE := by
    have h1 := bitsFrom_eq_mod 64 (E % S_SCALE) (Nat.le_refl 64)
    simp only [Nat.sub_self] at h1
    rw [h1, ← s_scale_eq, Nat.mod_mod]
  rw [hbits] at haux
  rw [Nat.mul_pow, ← Nat.pow_mul]
  have hEq : E = (E / S_SCALE) * S_SCALE + E % S_SCALE := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod E S_SCALE).symm
  have hdiv : E / 2 ^ 64 = E / S_SCALE := by rw [← s_scale_eq]
  rw [hdiv]
  have hsplit : 2 ^ E * FP ^ S_SCALE = (2 ^ (E % S_SCALE) * FP ^ S_SCALE) * 2 ^ ((E / S_SCALE) * S_SCALE) := by
    have hpe : 2 ^ E = 2 ^ ((E / S_SCALE) * S_SCALE) * 2 ^ (E % S_SCALE) := by
      conv => lhs; rw [hEq]
      exact Nat.pow_add 2 ((E / S_SCALE) * S_SCALE) (E % S_SCALE)
    rw [hpe, Nat.mul_comm (2 ^ ((E / S_SCALE) * S_SCALE)) (2 ^ (E % S_SCALE)),
        Nat.mul_assoc, Nat.mul_comm (2 ^ ((E / S_SCALE) * S_SCALE)) (FP ^ S_SCALE), ← Nat.mul_assoc]
  rw [hsplit]
  exact Nat.mul_le_mul_right _ haux

end C3eRecord
