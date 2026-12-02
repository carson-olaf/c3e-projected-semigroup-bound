module

@[expose] public section

/-!
# A finite projected-semigroup lower bound for the sum-difference constant `C₃ₑ`

For a finite non-empty set `A ⊂ ℤ`, the unnormalized single-set sum-difference
exponent `C₃ₑ` (Problem 6.43 of [GGSWT2025]) is the least constant such that
`|A - A| ≤ |A + A| ^ C₃ₑ` for all such `A`, equivalently
`C₃ₑ = sup_A log |A - A| / log |A + A|`.

We state the exact finite integer-cardinality inequality proving existence of a
finite non-empty set `A ⊂ ℤ` with `|A + A| ≥ 2` and

  `|A - A| ^ 10000000000000 > |A + A| ^ 12725583638973`,

which by taking positive real logarithms gives `C₃ₑ > 1.2725583638973`.

The three concrete definitions (`HasCard`, `Sumset`, `Diffset`) match
`C3eRecord/Core.lean` verbatim; no definition is left for `Solution` to fill.
This file contains the single intentional theorem placeholder for Comparator;
`Solution.lean` does not import `Challenge`.
-/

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

end C3eRecord

namespace PalomarC3e

/-- Explicit finite set `A ⊂ ℤ` with `|A| ≥ 1`, `|A + A| ≥ 2`, and
    `|A - A| ^ 10^13 > |A + A| ^ 12725583638973` (implying `C₃ₑ > 1.2725583638973`). -/
theorem c3e_world_record :
    ∃ (A : Int → Prop) (nA nDiff nSum : Nat),
      C3eRecord.HasCard A nA ∧ nA ≥ 1 ∧
      C3eRecord.HasCard (C3eRecord.Diffset A) nDiff ∧
      C3eRecord.HasCard (C3eRecord.Sumset A) nSum ∧
      nSum ≥ 2 ∧
      nDiff ^ 10000000000000 > nSum ^ 12725583638973 := by
  sorry

end PalomarC3e
