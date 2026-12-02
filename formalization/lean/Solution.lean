module

public import C3eRecord.Main

@[expose] public section

/-! # Palomar interface to the finite projected-semigroup `C₃ₑ` proof

This module proves `PalomarC3e.c3e_world_record` from `C3eRecord.c3e_world_record`
without importing `Challenge` or its deliberate Comparator placeholder.
-/

namespace PalomarC3e

/-- Explicit finite set `A ⊂ ℤ` with `|A| ≥ 1`, `|A + A| ≥ 2`, and
    `|A - A| ^ 10^13 > |A + A| ^ 12725583638973` (implying `C₃ₑ > 1.2725583638973`). -/
theorem c3e_world_record :
    ∃ (A : Int → Prop) (nA nDiff nSum : Nat),
      C3eRecord.HasCard A nA ∧ nA ≥ 1 ∧
      C3eRecord.HasCard (C3eRecord.Diffset A) nDiff ∧
      C3eRecord.HasCard (C3eRecord.Sumset A) nSum ∧
      nSum ≥ 2 ∧
      nDiff ^ 10000000000000 > nSum ^ 12725583638973 :=
  C3eRecord.c3e_world_record

end PalomarC3e
