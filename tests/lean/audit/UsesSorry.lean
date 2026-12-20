import CarmichaelBounds

/-! Audit self-test: this file compiles, but only because of `sorry`.  The harness must
detect it (both the `declaration uses 'sorry'` warning and `sorryAx` in `#print axioms`). -/

open CarmichaelBounds

theorem cheating_with_sorry : IsCarmichael 15 := by
  sorry

#print axioms cheating_with_sorry
