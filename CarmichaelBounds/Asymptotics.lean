import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary asymptotic estimates

Small `∀ᶠ y in atTop` lemmas used to check the parameter bookkeeping of the improved
version of Larsen's theorem.  The only analytic input is Mathlib's
`log x = o(x ^ r)` for `r > 0`.
-/

open Real Filter Asymptotics

namespace CarmichaelBounds

/-- `log y ≤ ε y ^ r` for all large `y` (any `r > 0`, `ε > 0`). -/
theorem eventually_log_le_mul_rpow {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, Real.log y ≤ ε * y ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hε, eventually_ge_atTop 1] with y hy hy1
  rwa [Real.norm_of_nonneg (Real.log_nonneg hy1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) r)] at hy

/-- `(log y) ^ s ≤ ε y ^ r` for all large `y` (any real `s`, `r > 0`, `ε > 0`). -/
theorem eventually_log_rpow_le_mul_rpow (s : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, Real.log y ^ s ≤ ε * y ^ r := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop s hr).bound hε, eventually_ge_atTop 1]
    with y hy hy1
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hy1) s),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) r)] at hy

/-- `t ^ κ ≤ a t` for all large `t`, when `κ < 1` and `a > 0`. -/
theorem eventually_rpow_le_mul_self {κ a : ℝ} (hκ : κ < 1) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, t ^ κ ≤ a * t := by
  have h := (tendsto_order.1 (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - κ))).2 a ha
  filter_upwards [h, eventually_gt_atTop 0] with t ht ht0
  have hsplit : t ^ κ = t ^ (-(1 - κ)) * t := by
    rw [← Real.rpow_add_one ht0.ne']
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right ht.le ht0.le

/-- If `X ≤ B / (3 (|C| + 1))` then `|C| X ≤ B / 3`. -/
theorem abs_mul_le_third {C X B : ℝ} (hB : 0 ≤ B) (h : X ≤ B / (3 * (|C| + 1))) :
    |C| * X ≤ B / 3 := by
  have h1 : |C| * X ≤ |C| * (B / (3 * (|C| + 1))) := mul_le_mul_of_nonneg_left h (abs_nonneg C)
  have h2 : |C| * (B / (3 * (|C| + 1))) = B / 3 * (|C| / (|C| + 1)) := by
    rw [← div_div]
    ring
  have h3 : |C| / (|C| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h4 : B / 3 * (|C| / (|C| + 1)) ≤ B / 3 :=
    mul_le_of_le_one_right (div_nonneg hB (by norm_num)) h3
  linarith

/-- **Key estimate.**  For `ρ > 1 - E` the function `(η y / (2 log y)) ^ ρ` eventually
dominates `C₀ + C₁ log y + C₂ y ^ (1 - E)`, whatever the constants `C₀, C₁, C₂`.

This is what makes all the losses of the improved parameter choice (powers of `y`, and the
factor `λ(L) ≤ exp(2 y^{1-E}/(1-E))`) negligible against `u(y) = η y / (2 log y)`. -/
theorem key_asymp {η E ρ : ℝ} (hη : 0 < η) (hρ : 1 - E < ρ) (hE : E < 1) (C₀ C₁ C₂ : ℝ) :
    ∀ᶠ y : ℝ in atTop,
      C₀ + C₁ * Real.log y + C₂ * y ^ (1 - E) ≤ (η * y / (2 * Real.log y)) ^ ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hs : 0 < ρ - (1 - E) := by linarith
  set a := (η / 2) ^ ρ with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos (by linarith) ρ
  have e₀ := eventually_log_rpow_le_mul_rpow ρ hρ0 (by positivity : 0 < a / (3 * (|C₀| + 1)))
  have e₁ := eventually_log_rpow_le_mul_rpow (ρ + 1) hρ0
    (by positivity : 0 < a / (3 * (|C₁| + 1)))
  have e₂ := eventually_log_rpow_le_mul_rpow ρ hs (by positivity : 0 < a / (3 * (|C₂| + 1)))
  filter_upwards [e₀, e₁, e₂, eventually_gt_atTop (Real.exp 1)] with y h₀ h₁ h₂ hy
  have hy0 : 0 < y := lt_trans (Real.exp_pos 1) hy
  have hlog : 1 < Real.log y := by rwa [Real.lt_log_iff_exp_lt hy0]
  have hlog0 : 0 < Real.log y := by linarith
  have hD0 : 0 < Real.log y ^ ρ := Real.rpow_pos_of_pos hlog0 ρ
  have hyρ : 0 < y ^ ρ := Real.rpow_pos_of_pos hy0 ρ
  have hy1E : 0 ≤ y ^ (1 - E) := Real.rpow_nonneg hy0.le _
  have hrhs : (η * y / (2 * Real.log y)) ^ ρ = a * y ^ ρ / Real.log y ^ ρ := by
    rw [show η * y / (2 * Real.log y) = η / 2 * y / Real.log y by ring,
      Real.div_rpow (by positivity) hlog0.le, Real.mul_rpow (by positivity) hy0.le]
  rw [hrhs, le_div_iff₀ hD0]
  have hB : 0 ≤ a * y ^ ρ := by positivity
  -- the constant term
  have t₀ : |C₀| * Real.log y ^ ρ ≤ a * y ^ ρ / 3 :=
    abs_mul_le_third hB (by
      linarith [h₀, show a / (3 * (|C₀| + 1)) * y ^ ρ = a * y ^ ρ / (3 * (|C₀| + 1)) by ring])
  -- the `log y` term
  have t₁ : |C₁| * (Real.log y * Real.log y ^ ρ) ≤ a * y ^ ρ / 3 := by
    have hpow : Real.log y * Real.log y ^ ρ = Real.log y ^ (ρ + 1) := by
      rw [Real.rpow_add_one hlog0.ne', mul_comm]
    rw [hpow]
    exact abs_mul_le_third hB (by
      linarith [h₁, show a / (3 * (|C₁| + 1)) * y ^ ρ = a * y ^ ρ / (3 * (|C₁| + 1)) by ring])
  -- the `y ^ (1 - E)` term
  have t₂ : |C₂| * (y ^ (1 - E) * Real.log y ^ ρ) ≤ a * y ^ ρ / 3 := by
    have hsplit : y ^ (1 - E) * y ^ (ρ - (1 - E)) = y ^ ρ := by
      rw [← Real.rpow_add hy0]
      congr 1
      ring
    apply abs_mul_le_third hB
    calc y ^ (1 - E) * Real.log y ^ ρ
        ≤ y ^ (1 - E) * (a / (3 * (|C₂| + 1)) * y ^ (ρ - (1 - E))) :=
          mul_le_mul_of_nonneg_left h₂ hy1E
      _ = a * (y ^ (1 - E) * y ^ (ρ - (1 - E))) / (3 * (|C₂| + 1)) := by ring
      _ = a * y ^ ρ / (3 * (|C₂| + 1)) := by rw [hsplit]
  have hsum : C₀ + C₁ * Real.log y + C₂ * y ^ (1 - E) ≤
      |C₀| + |C₁| * Real.log y + |C₂| * y ^ (1 - E) := by
    have i₀ := le_abs_self C₀
    have i₁ : C₁ * Real.log y ≤ |C₁| * Real.log y :=
      mul_le_mul_of_nonneg_right (le_abs_self C₁) hlog0.le
    have i₂ : C₂ * y ^ (1 - E) ≤ |C₂| * y ^ (1 - E) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₂) hy1E
    linarith
  calc (C₀ + C₁ * Real.log y + C₂ * y ^ (1 - E)) * Real.log y ^ ρ
      ≤ (|C₀| + |C₁| * Real.log y + |C₂| * y ^ (1 - E)) * Real.log y ^ ρ :=
        mul_le_mul_of_nonneg_right hsum hD0.le
    _ = |C₀| * Real.log y ^ ρ + |C₁| * (Real.log y * Real.log y ^ ρ)
          + |C₂| * (y ^ (1 - E) * Real.log y ^ ρ) := by ring
    _ ≤ a * y ^ ρ / 3 + a * y ^ ρ / 3 + a * y ^ ρ / 3 := by linarith
    _ = a * y ^ ρ := by ring

/-- `√y ≤ η y / (2 log y)` for all large `y`. -/
theorem eventually_sqrt_le_u {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop, Real.sqrt y ≤ η * y / (2 * Real.log y) := by
  filter_upwards [eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < η / 2), eventually_gt_atTop (Real.exp 1)] with y hlog hy
  have hy0 : 0 < y := lt_trans (Real.exp_pos 1) hy
  have hl : 1 < Real.log y := by rwa [Real.lt_log_iff_exp_lt hy0]
  rw [← Real.sqrt_eq_rpow] at hlog
  have hs : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hss : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end CarmichaelBounds
