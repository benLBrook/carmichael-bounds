import CarmichaelBounds

/-! Negative test: Larsen's construction needs `∏ q ≡ 1 (mod L)`.  With `L = 81` the
product `561 = 3 · 11 · 17` is `≡ 75 (mod 81)` (and `d = 10 ∤ 81`), so this proof attempt
must be rejected.  This file is expected to FAIL to compile. -/

open CarmichaelBounds

example : IsCarmichael 561 := by
  have h := larsen_product_isCarmichael (k₀ := 1) (L := 81) (S := {3, 11, 17})
    (by decide) (by decide) (by decide)
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨10, by decide, by decide⟩
      · exact ⟨16, by decide, by decide⟩)
    (by decide)
  simpa using h
