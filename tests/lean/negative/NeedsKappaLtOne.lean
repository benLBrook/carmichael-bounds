import CarmichaelBounds

/-! Negative test: the comparison with Larsen's Theorem 1 genuinely uses `κ < 1`.  With
`κ = 1` the "interval" `x · exp(log log x) / √(log x) = x √(log x)` is longer than `x`, and the
same proof script must fail.  This file is expected to FAIL to compile. -/

open CarmichaelBounds Filter

example {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x : ℝ in atTop, Real.exp (c * Real.log x / (L₂ x * L₃ x) ^ 2) ≤
        (carmichaelCount x (x + x * Real.exp (L₂ x ^ (1 : ℝ)) / Real.sqrt (Real.log x)) : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (Real.log x / L₂ x ^ (2 + δ)) ≤
        (carmichaelCount x (x + x / Real.log x ^ (1 / (2 + δ))) : ℝ) :=
  larsen_theorem1_of_improved hc (by norm_num) h hδ
