module

/-
  C3eRecord.FastExp
  =================
  Fast kernel-reducible upper bound `fpExp2HiFast E` satisfying
    `2 ^ E * FP ^ S_SCALE ≤ (fpExp2HiFast E) ^ S_SCALE`
  using 6 verified 4-bit nibble tables for the top 24 fractional bits and
  a pure-`Nat` weighted AM-GM / convexity linear bound for the bottom 40 bits.
  Only 6 `fpMulHi` calls per evaluation, zero recursion, ~52-bit accuracy.
  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

public import C3eRecord.FixedPoint

@[expose] public section

namespace C3eRecord

/-! ## Pure-`Nat` Reverse Bernoulli & Weighted AM-GM (Convexity) -/

theorem nat_reverse_bernoulli (B c : Nat) : ∀ n : Nat,
    (B + c) ^ (n + 1) ≤ B ^ (n + 1) + (n + 1) * (B + c) ^ n * c
  | 0 => by simp
  | n + 1 => by
    have ih := nat_reverse_bernoulli B c n
    have hsplit : (B + c) ^ (n + 2) = (B + c) ^ (n + 1) * B + (B + c) ^ (n + 1) * c := by
      rw [Nat.pow_succ, Nat.mul_add]
    have h1 : (B + c) ^ (n + 1) * B ≤ B ^ (n + 2) + (n + 1) * ((B + c) ^ n * B) * c := by
      calc
        (B + c) ^ (n + 1) * B
            ≤ (B ^ (n + 1) + (n + 1) * (B + c) ^ n * c) * B := Nat.mul_le_mul_right B ih
        _ = B ^ (n + 1) * B + ((n + 1) * (B + c) ^ n * c) * B := Nat.add_mul _ _ _
        _ = B ^ (n + 2) + (n + 1) * ((B + c) ^ n * B) * c := by
            rw [← Nat.pow_succ, Nat.mul_assoc ((n + 1) * (B + c) ^ n) c B,
                Nat.mul_comm c B, ← Nat.mul_assoc ((n + 1) * (B + c) ^ n) B c,
                Nat.mul_assoc (n + 1) ((B + c) ^ n) B]
    have hB : (B + c) ^ n * B ≤ (B + c) ^ (n + 1) := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right B c)
    have h2 : (n + 1) * ((B + c) ^ n * B) * c ≤ (n + 1) * (B + c) ^ (n + 1) * c :=
      Nat.mul_le_mul_right c (Nat.mul_le_mul_left (n + 1) hB)
    calc
      (B + c) ^ (n + 2)
          = (B + c) ^ (n + 1) * B + (B + c) ^ (n + 1) * c := hsplit
      _ ≤ (B ^ (n + 2) + (n + 1) * ((B + c) ^ n * B) * c) + (B + c) ^ (n + 1) * c :=
          Nat.add_le_add_right h1 _
      _ ≤ (B ^ (n + 2) + (n + 1) * (B + c) ^ (n + 1) * c) + (B + c) ^ (n + 1) * c :=
          Nat.add_le_add_right (Nat.add_le_add_left h2 _) _
      _ = B ^ (n + 2) + (n + 2) * (B + c) ^ (n + 1) * c := by
          rw [Nat.add_assoc]
          congr 1
          rw [← Nat.add_mul]
          congr 1
          rw [show n + 2 = (n + 1) + 1 from rfl, Nat.succ_mul (n + 1), Nat.succ_mul n]

/-- Pure-`Nat` weighted AM-GM / discrete convexity:
    `D ^ D * a ^ (D - m) * (a + δ) ^ m ≤ (D * a + m * δ) ^ D` for all `m ≤ D`. -/
theorem nat_weighted_am_gm (a δ : Nat) : ∀ (D m : Nat), m ≤ D →
    D ^ D * a ^ (D - m) * (a + δ) ^ m ≤ (D * a + m * δ) ^ D
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this; simp
  | D + 1, m, hm => by
    by_cases htop : m = D + 1
    · subst htop
      rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one, ← Nat.mul_pow, Nat.mul_add]
      exact Nat.le_refl _
    · have hmD : m ≤ D := by omega
      cases D with
      | zero =>
        have : m = 0 := by omega
        subst this; simp
      | succ d =>
        let D := d + 1
        have hih := nat_weighted_am_gm a δ D m hmD
        let X := D * a + m * δ
        let S := (D + 1) * a + m * δ
        have hDX : (D + 1) * X = D * S + m * δ := by
          dsimp only [X, S]
          rw [Nat.mul_add (D + 1), Nat.mul_add D, Nat.succ_mul D (m * δ),
              Nat.mul_comm (D + 1) (D * a), Nat.mul_assoc D a (D + 1),
              Nat.mul_comm a (D + 1), ← Nat.mul_assoc D (D + 1) a,
              Nat.mul_assoc D (D + 1) a, ← Nat.add_assoc]
        have hS_eq : S = (D + 1) * a + m * δ := rfl
        have hbern := nat_reverse_bernoulli (D * S) (m * δ) d
        change (D * S + m * δ) ^ D ≤ (D * S) ^ D + D * (D * S + m * δ) ^ d * (m * δ) at hbern
        rw [← hDX] at hbern
        have hstep1 : ((D + 1) * X) ^ D * S ≤
            (D * S) ^ D * S + D * ((D + 1) * X) ^ d * (m * δ) * S := by
          have := Nat.mul_le_mul_right S hbern
          rw [Nat.add_mul ((D * S) ^ D)] at this
          exact this
        have hDS_le : D * S ≤ (D + 1) * X := by
          rw [hDX]; exact Nat.le_add_right _ _
        have hstep2 : D * ((D + 1) * X) ^ d * (m * δ) * S ≤ ((D + 1) * X) ^ D * (m * δ) := by
          have hrearrL : D * ((D + 1) * X) ^ d * (m * δ) * S =
              (((D + 1) * X) ^ d * (D * S)) * (m * δ) := by
            rw [Nat.mul_assoc (D * ((D + 1) * X) ^ d) (m * δ) S,
                Nat.mul_comm (m * δ) S,
                ← Nat.mul_assoc (D * ((D + 1) * X) ^ d) S (m * δ),
                Nat.mul_comm D (((D + 1) * X) ^ d),
                Nat.mul_assoc (((D + 1) * X) ^ d) D S]
          have hrearrR : ((D + 1) * X) ^ D * (m * δ) =
              (((D + 1) * X) ^ d * ((D + 1) * X)) * (m * δ) := by
            dsimp only [D]; rw [Nat.pow_succ]
          rw [hrearrL, hrearrR]
          exact Nat.mul_le_mul_right (m * δ) (Nat.mul_le_mul_left _ hDS_le)
        have hstep3 : ((D + 1) * X) ^ D * ((D + 1) * a) + ((D + 1) * X) ^ D * (m * δ) ≤
            (D * S) ^ D * S + ((D + 1) * X) ^ D * (m * δ) := by
          rw [← Nat.mul_add, ← hS_eq]
          exact Nat.le_trans hstep1 (Nat.add_le_add_left hstep2 _)
        have hkey : ((D + 1) * X) ^ D * ((D + 1) * a) ≤ (D * S) ^ D * S :=
          Nat.le_of_add_le_add_right hstep3
        have hkey' : (D + 1) ^ (D + 1) * a * X ^ D ≤ D ^ D * S ^ (D + 1) := by
          have hL : ((D + 1) * X) ^ D * ((D + 1) * a) = (D + 1) ^ (D + 1) * a * X ^ D := by
            rw [Nat.mul_pow, Nat.pow_succ (D + 1) D,
                Nat.mul_assoc ((D + 1) ^ D) (X ^ D),
                Nat.mul_comm (X ^ D) ((D + 1) * a),
                ← Nat.mul_assoc ((D + 1) ^ D) ((D + 1) * a) (X ^ D),
                ← Nat.mul_assoc ((D + 1) ^ D) (D + 1) a]
          have hR : (D * S) ^ D * S = D ^ D * S ^ (D + 1) := by
            rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_succ]
          rw [← hL, ← hR]; exact hkey
        have hsub : D + 1 - m = (D - m) + 1 := by omega
        have hmul_ih := Nat.mul_le_mul_left ((D + 1) ^ (D + 1) * a) hih
        have hcomb : ((D + 1) ^ (D + 1) * a ^ (D + 1 - m) * (a + δ) ^ m) * D ^ D ≤
            S ^ (D + 1) * D ^ D := by
          have hL : ((D + 1) ^ (D + 1) * a ^ (D + 1 - m) * (a + δ) ^ m) * D ^ D =
              ((D + 1) ^ (D + 1) * a) * (D ^ D * a ^ (D - m) * (a + δ) ^ m) := by
            rw [hsub, Nat.pow_succ a (D - m)]
            -- Pure commutativity/associativity on 5 factors
            calc
              ((D + 1) ^ (D + 1) * (a ^ (D - m) * a) * (a + δ) ^ m) * D ^ D
                  = (D + 1) ^ (D + 1) * (a * a ^ (D - m)) * (a + δ) ^ m * D ^ D := by
                      rw [Nat.mul_comm (a ^ (D - m)) a]
              _ = ((D + 1) ^ (D + 1) * a) * a ^ (D - m) * (a + δ) ^ m * D ^ D := by
                      rw [← Nat.mul_assoc ((D + 1) ^ (D + 1)) a (a ^ (D - m))]
              _ = ((D + 1) ^ (D + 1) * a) * (a ^ (D - m) * (a + δ) ^ m * D ^ D) := by
                      rw [Nat.mul_assoc ((D + 1) ^ (D + 1) * a), Nat.mul_assoc ((D + 1) ^ (D + 1) * a)]
              _ = ((D + 1) ^ (D + 1) * a) * (D ^ D * a ^ (D - m) * (a + δ) ^ m) := by
                      congr 1
                      rw [Nat.mul_comm (a ^ (D - m) * (a + δ) ^ m) (D ^ D), Nat.mul_assoc]
          have hR : D ^ D * S ^ (D + 1) = S ^ (D + 1) * D ^ D := Nat.mul_comm _ _
          rw [hL, ← hR]
          exact Nat.le_trans hmul_ih hkey'
        have hDpos : 0 < D ^ D := Nat.pow_pos (Nat.zero_lt_succ d)
        exact Nat.le_of_mul_le_mul_right hcomb hDpos

/-! ## Extracting Entries from Verified `uTable` -/

private theorem allUpper_get : ∀ (us : List Nat) (j idx : Nat),
    AllUpperFrom j us → (h : idx < us.length) → UpperAt (j + idx + 1) (us.get ⟨idx, h⟩)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: rest, j, 0, ⟨hu, _⟩, _ => by
    simp only [Nat.add_zero, List.get]
    exact hu
  | _ :: rest, j, idx + 1, ⟨_, hrest⟩, h => by
    have hlt : idx < rest.length := Nat.lt_of_succ_lt_succ h
    have hrec := allUpper_get rest (j + 1) idx hrest hlt
    have heq : j + 1 + idx + 1 = j + (idx + 1) + 1 := by omega
    rw [heq] at hrec
    exact hrec

private theorem uTable_upper_at (idx : Nat) (h : idx < uTable.length) :
    2 ^ (2 ^ (64 - (idx + 1))) * FP ^ S_SCALE ≤ (uTable.get ⟨idx, h⟩) ^ S_SCALE := by
  have hu := allUpper_get uTable 0 idx uTable_allUpper h
  rw [Nat.zero_add] at hu
  exact hu.2

/-! ## Six 4-Bit Nibble Tables for Top 24 Fractional Bits -/

def nib0 (i : Nat) : Nat := match i with
  | 0 => 79228162514264337593543950336
  | 1 => 82735892943544661968409507609
  | 2 => 86398923866664962375130072337
  | 3 => 90224131023900379835901260229
  | 4 => 94218694570555024373110687286
  | 5 => 98390112554566735217733811739
  | 6 => 102746214990816381813873376973
  | 7 => 107295178558560072632100802973
  | 8 => 112045541949572279837463876468
  | 9 => 117006221895809313323853430652
  | 10 => 122186529906678080217575432612
  | 11 => 127596189747327039868334966579
  | 12 => 133245355690767209784526313354
  | 13 => 139144631578083605824131901987
  | 14 => 145305090722514336709137329028
  | _ => 151738296694758565788513868054

def nib1 (i : Nat) : Nat := match i with
  | 0 => 79228162514264337593543950336
  | 1 => 79442971854562650309779985389
  | 2 => 79658363602065864296602447414
  | 3 => 79874339335840103260992964442
  | 4 => 80090900639232773493759855189
  | 5 => 80308049099884171604190524790
  | 6 => 80525786309739123726465212950
  | 7 => 80744113865058656283160695844
  | 8 => 80963033366431698391403892418
  | 9 => 81182546418786815997467302300
  | 10 => 81402654631403977825830808039
  | 11 => 81623359617926353228967610561
  | 12 => 81844662996372142024345935270
  | 13 => 82066566389146436405372648835
  | 14 => 82289071423053115013240065133
  | _ => 82512179729306769256872994746

def nib2 (i : Nat) : Nat := match i with
  | 0 => 79228162514264337593543950336
  | 1 => 79241571065139888961741854323
  | 2 => 79254981885274639038225885640
  | 3 => 79268394975052636581039811679
  | 4 => 79281810334857995344526032847
  | 5 => 79295227965074894090325536992
  | 6 => 79308647866087576598379715459
  | 7 => 79322070038280351677934041090
  | 8 => 79335494482037593178543608482
  | 9 => 79348921197743740001080536820
  | 10 => 79362350185783296108743235600
  | 11 => 79375781446540830538067533557
  | 12 => 79389214980400977409939671113
  | 13 => 79402650787748435940611156660
  | 14 => 79416088868967970452715486993
  | _ => 79429529224444410386286732214

def nib3 (i : Nat) : Nat := match i with
  | 0 => 79228162514264337593543950336
  | 1 => 79229000482219122111440011084
  | 2 => 79229838459036794155212045661
  | 3 => 79230676444717447464453373632
  | 4 => 79231514439261175779748764732
  | 5 => 79232352442668072842674449355
  | 6 => 79233190454938232395798129038
  | 7 => 79234028476071748182678986948
  | 8 => 79234866506068713947867698370
  | 9 => 79235704544929223436906441191
  | 10 => 79236542592653370396328906389
  | 11 => 79237380649241248573660308520
  | 12 => 79238218714692951717417396202
  | 13 => 79239056789008573577108462606
  | 14 => 79239894872188207903233355941
  | _ => 79240732964231948447283489942

def nib4 (i : Nat) : Nat := match i with
  | 0 => 79228162514264337593543950336
  | 1 => 79228214887001858491551355115
  | 2 => 79228267259773999700675265243
  | 3 => 79228319632580761243800983236
  | 4 => 79228372005422143143813826739
  | 5 => 79228424378298145423599128525
  | 6 => 79228476751208768106042236495
  | 7 => 79228529124154011214028513678
  | 8 => 79228581497133874770443338231
  | 9 => 79228633870148358798172103439
  | 10 => 79228686243197463320100217716
  | 11 => 79228738616281188359113104603
  | 12 => 79228790989399533938096202770
  | 13 => 79228843362552500079934966014
  | 14 => 79228895735740086807514863261
  | _ => 79228948108962294143721378565

def nib5 (i : Nat) : Nat := match i with
  | 0 => 79228162514264337593543950336
  | 1 => 79228165787559418383175182043
  | 2 => 79228169060854634408312904167
  | 3 => 79228172334149985668962703935
  | 4 => 79228175607445472165130168574
  | 5 => 79228178880741093896820885311
  | 6 => 79228182154036850864040441374
  | 7 => 79228185427332743066794423990
  | 8 => 79228188700628770505088420388
  | 9 => 79228191973924933178928017796
  | 10 => 79228195247221231088318803442
  | 11 => 79228198520517664233266364555
  | 12 => 79228201793814232613776288364
  | 13 => 79228205067110936229854162098
  | 14 => 79228208340407775081505572987
  | _ => 79228211613704749168736108260

private def checkNibChain (f : Nat → Nat) (step : Nat) : Nat → Bool
  | 0 => f 0 == FP
  | n + 1 => (f (n + 1) == fpMulHi (f n) step) && checkNibChain f step n

private theorem checkNibChain_sound (f : Nat → Nat) (step EStep : Nat)
    (hstep : 2 ^ EStep * FP ^ S_SCALE ≤ step ^ S_SCALE) :
    ∀ n, checkNibChain f step n = true →
      ∀ i, i ≤ n → 2 ^ (i * EStep) * FP ^ S_SCALE ≤ (f i) ^ S_SCALE
  | 0, hchk, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    have hf0 : f 0 = FP := beq_iff_eq.mp hchk
    rw [hf0, Nat.zero_mul, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | n + 1, hchk, i, hi => by
    unfold checkNibChain at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hlt : i ≤ n
    · exact checkNibChain_sound f step EStep hstep n hchk.2 i hlt
    · have hieq : i = n + 1 := by omega
      subst hieq
      have hprev := checkNibChain_sound f step EStep hstep n hchk.2 n (Nat.le_refl n)
      have hmul := fpMulHi_pow_spec hprev hstep
      have hfeq : f (n + 1) = fpMulHi (f n) step := beq_iff_eq.mp hchk.1
      rw [← hfeq, ← Nat.succ_mul] at hmul
      exact hmul

private theorem nib0_chk : checkNibChain nib0 (uTable.get ⟨3, by decide⟩) 15 = true := rfl
private theorem nib1_chk : checkNibChain nib1 (uTable.get ⟨7, by decide⟩) 15 = true := rfl
private theorem nib2_chk : checkNibChain nib2 (uTable.get ⟨11, by decide⟩) 15 = true := rfl
private theorem nib3_chk : checkNibChain nib3 (uTable.get ⟨15, by decide⟩) 15 = true := rfl
private theorem nib4_chk : checkNibChain nib4 (uTable.get ⟨19, by decide⟩) 15 = true := rfl
private theorem nib5_chk : checkNibChain nib5 (uTable.get ⟨23, by decide⟩) 15 = true := rfl

private theorem uTable_upper_at_eq (idx k : Nat) (h : idx < uTable.length) (hk : 64 - (idx + 1) = k) :
    2 ^ (2 ^ k) * FP ^ S_SCALE ≤ (uTable.get ⟨idx, h⟩) ^ S_SCALE := by
  have hu := uTable_upper_at idx h
  rw [hk] at hu
  exact hu

private theorem nib0_spec {i : Nat} (hi : i < 16) :
    2 ^ (i * 2 ^ 60) * FP ^ S_SCALE ≤ (nib0 i) ^ S_SCALE :=
  checkNibChain_sound nib0 _ (2 ^ 60) (uTable_upper_at_eq 3 60 (by decide) rfl) 15 nib0_chk i (by omega)

private theorem nib1_spec {i : Nat} (hi : i < 16) :
    2 ^ (i * 2 ^ 56) * FP ^ S_SCALE ≤ (nib1 i) ^ S_SCALE :=
  checkNibChain_sound nib1 _ (2 ^ 56) (uTable_upper_at_eq 7 56 (by decide) rfl) 15 nib1_chk i (by omega)

private theorem nib2_spec {i : Nat} (hi : i < 16) :
    2 ^ (i * 2 ^ 52) * FP ^ S_SCALE ≤ (nib2 i) ^ S_SCALE :=
  checkNibChain_sound nib2 _ (2 ^ 52) (uTable_upper_at_eq 11 52 (by decide) rfl) 15 nib2_chk i (by omega)

private theorem nib3_spec {i : Nat} (hi : i < 16) :
    2 ^ (i * 2 ^ 48) * FP ^ S_SCALE ≤ (nib3 i) ^ S_SCALE :=
  checkNibChain_sound nib3 _ (2 ^ 48) (uTable_upper_at_eq 15 48 (by decide) rfl) 15 nib3_chk i (by omega)

private theorem nib4_spec {i : Nat} (hi : i < 16) :
    2 ^ (i * 2 ^ 44) * FP ^ S_SCALE ≤ (nib4 i) ^ S_SCALE :=
  checkNibChain_sound nib4 _ (2 ^ 44) (uTable_upper_at_eq 19 44 (by decide) rfl) 15 nib4_chk i (by omega)

private theorem nib5_spec {i : Nat} (hi : i < 16) :
    2 ^ (i * 2 ^ 40) * FP ^ S_SCALE ≤ (nib5 i) ^ S_SCALE :=
  checkNibChain_sound nib5 _ (2 ^ 40) (uTable_upper_at_eq 23 40 (by decide) rfl) 15 nib5_chk i (by omega)

/-! ## Bottom-40-Bit Linear Convexity Bound -/

def BOT_SCALE : Nat := 1099511627776 -- 2^40
def DELTA24 : Nat := 3273295080789631231707 -- uTable[23] - FP

private theorem u24_eq : uTable.get ⟨23, by decide⟩ = FP + DELTA24 := rfl
private theorem bot_scale_eq : (2 ^ 40 : Nat) = BOT_SCALE := rfl

@[inline] def fpBotHi (bot : Nat) : Nat :=
  FP + (bot * DELTA24 + (BOT_SCALE - 1)) / BOT_SCALE

private theorem fpBotHi_spec_aux (D bot out : Nat) (hDpos : 0 < D) (hbot : bot ≤ D)
    (hu24 : 2 ^ D * FP ^ S_SCALE ≤ (FP + DELTA24) ^ S_SCALE)
    (hceil : D * FP + bot * DELTA24 ≤ D * out) :
    2 ^ bot * FP ^ S_SCALE ≤ out ^ S_SCALE := by
  have h1 := nat_pow_le_pow_left hu24 bot
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  have h2 := Nat.mul_le_mul_right (FP ^ (S_SCALE * (D - bot))) h1
  have hL : 2 ^ (D * bot) * FP ^ (S_SCALE * bot) * FP ^ (S_SCALE * (D - bot)) =
      (2 ^ bot * FP ^ S_SCALE) ^ D := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add,
        ← Nat.mul_add, Nat.add_sub_of_le hbot, Nat.mul_comm bot D]
  have hR : (FP + DELTA24) ^ (S_SCALE * bot) * FP ^ (S_SCALE * (D - bot)) =
      (FP ^ (D - bot) * (FP + DELTA24) ^ bot) ^ S_SCALE := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
        Nat.mul_comm (D - bot) S_SCALE, Nat.mul_comm bot S_SCALE, Nat.mul_comm]
  rw [hL, hR] at h2
  have ham := nat_weighted_am_gm FP DELTA24 D bot hbot
  have hamS := nat_pow_le_pow_left ham S_SCALE
  rw [Nat.mul_assoc, Nat.mul_pow] at hamS
  have hceil_pow := nat_pow_le_pow_left (nat_pow_le_pow_left hceil D) S_SCALE
  rw [Nat.mul_pow, Nat.mul_pow] at hceil_pow
  have hmulD := Nat.mul_le_mul_left ((D ^ D) ^ S_SCALE) h2
  have hchain := Nat.le_trans (Nat.le_trans hmulD hamS) hceil_pow
  have hR2 : ((D ^ D) ^ S_SCALE) * (out ^ D) ^ S_SCALE =
      (out ^ S_SCALE) ^ D * (D ^ D) ^ S_SCALE := by
    rw [Nat.mul_comm]
    congr 1
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm D S_SCALE]
  rw [hR2, Nat.mul_comm ((D ^ D) ^ S_SCALE)] at hchain
  have hposD : 0 < (D ^ D) ^ S_SCALE := Nat.pow_pos (Nat.pow_pos hDpos)
  have hpow_le := Nat.le_of_mul_le_mul_right hchain hposD
  have hcancel : ∀ {x y M : Nat}, 0 < M → x ^ M ≤ y ^ M → x ≤ y := by
    intro x y M hM hxy
    by_cases hle : x ≤ y
    · exact hle
    · exfalso
      have hlt : y < x := by omega
      have hpow_lt : ∀ {u v n : Nat}, 0 < n → u < v → u ^ n < v ^ n := by
        intro u v n hn huv
        cases n with
        | zero => omega
        | succ m =>
          induction m with
          | zero => simpa using huv
          | succ m ihm =>
            have h1 := ihm (Nat.zero_lt_succ m)
            have hvpos : 0 < v := by omega
            have hupos : u ^ (m + 1) ≤ v ^ (m + 1) := Nat.le_of_lt h1
            have hstep1 : u ^ (m + 1) * u ≤ v ^ (m + 1) * u := Nat.mul_le_mul_right u hupos
            have hstep2 : v ^ (m + 1) * u < v ^ (m + 1) * v :=
              Nat.mul_lt_mul_of_pos_left huv (Nat.pow_pos hvpos)
            rw [Nat.pow_succ u (m + 1), Nat.pow_succ v (m + 1)]
            omega
      have := hpow_lt hM hlt
      omega
  exact hcancel hDpos hpow_le

private theorem fpBotHi_spec (bot : Nat) (hbot : bot ≤ BOT_SCALE) :
    2 ^ bot * FP ^ S_SCALE ≤ (fpBotHi bot) ^ S_SCALE := by
  have hu24 : 2 ^ BOT_SCALE * FP ^ S_SCALE ≤ (FP + DELTA24) ^ S_SCALE := by
    have h := uTable_upper_at_eq 23 40 (by decide) rfl
    rw [u24_eq, bot_scale_eq] at h
    exact h
  have hDpos : 0 < BOT_SCALE := by decide
  have hceil : BOT_SCALE * FP + bot * DELTA24 ≤ BOT_SCALE * fpBotHi bot := by
    unfold fpBotHi
    rw [Nat.mul_add]
    apply Nat.add_le_add_left
    have hdiv := Nat.div_add_mod (bot * DELTA24 + (BOT_SCALE - 1)) BOT_SCALE
    have hmod := Nat.mod_lt (bot * DELTA24 + (BOT_SCALE - 1)) hDpos
    omega
  exact fpBotHi_spec_aux BOT_SCALE bot (fpBotHi bot) hDpos hbot hu24 hceil

/-! ## Fast `fpExp2HiFast` and Its Exact Specification -/

def fpExp2HiFast (E : Nat) : Nat :=
  let q := E / 18446744073709551616
  let rem := E % 18446744073709551616
  let top := rem / BOT_SCALE
  let bot := rem % BOT_SCALE
  let n0 := top / 1048576
  let n1 := (top / 65536) % 16
  let n2 := (top / 4096) % 16
  let n3 := (top / 256) % 16
  let n4 := (top / 16) % 16
  let n5 := top % 16
  let p01 := fpMulHi (nib0 n0) (nib1 n1)
  let p23 := fpMulHi (nib2 n2) (nib3 n3)
  let p45 := fpMulHi (nib4 n4) (nib5 n5)
  let p03 := fpMulHi p01 p23
  let p4b := fpMulHi p45 (fpBotHi bot)
  fpMulHi p03 p4b * (2 ^ q)

theorem fpExp2HiFast_spec (E : Nat) :
    2 ^ E * FP ^ S_SCALE ≤ (fpExp2HiFast E) ^ S_SCALE := by
  unfold fpExp2HiFast
  dsimp only
  have hS : (18446744073709551616 : Nat) = S_SCALE := rfl
  let q := E / 18446744073709551616
  let rem := E % 18446744073709551616
  let top := rem / BOT_SCALE
  let bot := rem % BOT_SCALE
  let n0 := top / 1048576
  let n1 := (top / 65536) % 16
  let n2 := (top / 4096) % 16
  let n3 := (top / 256) % 16
  let n4 := (top / 16) % 16
  let n5 := top % 16
  have hrem_lt : rem < 18446744073709551616 := Nat.mod_lt E (by decide)
  have htop_lt : top < 16777216 := by
    dsimp only [top, BOT_SCALE] at *; omega
  have hbot_le : bot ≤ BOT_SCALE := by
    dsimp only [bot, BOT_SCALE]; omega
  have hn0 : n0 < 16 := by dsimp only [n0]; omega
  have hn1 : n1 < 16 := Nat.mod_lt _ (by decide)
  have hn2 : n2 < 16 := Nat.mod_lt _ (by decide)
  have hn3 : n3 < 16 := Nat.mod_lt _ (by decide)
  have hn4 : n4 < 16 := Nat.mod_lt _ (by decide)
  have hn5 : n5 < 16 := Nat.mod_lt _ (by decide)
  have h01 := fpMulHi_pow_spec (nib0_spec hn0) (nib1_spec hn1)
  have h23 := fpMulHi_pow_spec (nib2_spec hn2) (nib3_spec hn3)
  have h45 := fpMulHi_pow_spec (nib4_spec hn4) (nib5_spec hn5)
  have h03 := fpMulHi_pow_spec h01 h23
  have h4b := fpMulHi_pow_spec h45 (fpBotHi_spec bot hbot_le)
  have hall := fpMulHi_pow_spec h03 h4b
  have hrem_eq :
      (n0 * 2 ^ 60 + n1 * 2 ^ 56) + (n2 * 2 ^ 52 + n3 * 2 ^ 48) +
      ((n4 * 2 ^ 44 + n5 * 2 ^ 40) + bot) = rem := by
    dsimp only [n0, n1, n2, n3, n4, n5, top, bot, BOT_SCALE]
    omega
  rw [hrem_eq] at hall
  rw [Nat.mul_pow, ← Nat.pow_mul]
  have hE_eq : E = q * S_SCALE + rem := by
    dsimp only [q, rem]; rw [hS, Nat.mul_comm]; exact (Nat.div_add_mod E S_SCALE).symm
  have hsplit : 2 ^ E * FP ^ S_SCALE = (2 ^ rem * FP ^ S_SCALE) * 2 ^ (q * S_SCALE) := by
    have hpe : 2 ^ E = 2 ^ (q * S_SCALE) * 2 ^ rem := by
      conv => lhs; rw [hE_eq]
      exact Nat.pow_add 2 (q * S_SCALE) rem
    rw [hpe, Nat.mul_comm (2 ^ (q * S_SCALE)) (2 ^ rem),
        Nat.mul_assoc, Nat.mul_comm (2 ^ (q * S_SCALE)) (FP ^ S_SCALE), ← Nat.mul_assoc]
  rw [hsplit]
  exact Nat.mul_le_mul_right _ hall

end C3eRecord
