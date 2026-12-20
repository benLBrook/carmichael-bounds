import CarmichaelBounds

/-! Negative test: `15 = 3 · 5` is not a Carmichael number (`5 - 1 = 4 ∤ 14`), so the
Korselt route must be rejected by Lean.  This file is expected to FAIL to compile. -/

open CarmichaelBounds

example : IsCarmichael 15 := by
  have h := korselt_of_prod_primes (S := {3, 5}) (by decide) (by decide) (by decide)
  simpa using h
