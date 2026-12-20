import CarmichaelBounds.Asymptotics

/-!
# Theorem 3′: the modulus condition in Larsen's Theorem 3 can be relaxed

In the proof of Larsen's Theorem 3 (paper, p. 7) the hypothesis
`log x ≥ (log d₊)^{2+ε}` is used exactly once, to bound the Bombieri–Vinogradov error

  `2 d₊ x / exp(C √(log (2 d₊ x)))  ≤  2 x / exp(C √(log x) - (log x)^{1/(2+ε)})`,

which must be `≪ x / (log x)^{100 N² + 1}`.  Here `C > 0` is the constant of Theorem 2.
We check that the weaker hypothesis `log d₊ ≤ (C/2) √(log x)` gives the same conclusion,
that it is implied by Larsen's hypothesis for large `x`, and that it is satisfied with
`log Υ = K y²` once `K ≥ 64 / C²` (instead of Larsen's `log Υ = y^{2+2Δ}`).
-/

open Real Filter

namespace CarmichaelBounds

/-- Theorem 3′, error-term step: under `log d ≤ (C/2) √(log x)` the Bombieri–Vinogradov
error at level `2 d x` is at most `2 x exp(-(C/2) √(log x))`. -/
theorem error_term_le {C x d : ℝ} (hC : 0 ≤ C) (hx : 1 ≤ x) (hd : 1 ≤ d)
    (h : Real.log d ≤ C / 2 * Real.sqrt (Real.log x)) :
    2 * d * x / Real.exp (C * Real.sqrt (Real.log (2 * d * x))) ≤
      2 * x / Real.exp (C / 2 * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < d := by linarith
  have hlog : Real.log x ≤ Real.log (2 * d * x) := Real.log_le_log hx0 (by nlinarith)
  have hsqrt : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log (2 * d * x)) :=
    Real.sqrt_le_sqrt hlog
  have hdexp : d ≤ Real.exp (C / 2 * Real.sqrt (Real.log x)) := by
    calc d = Real.exp (Real.log d) := (Real.exp_log hd0).symm
      _ ≤ _ := Real.exp_le_exp.mpr h
  rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
  have hsplit : Real.exp (C * Real.sqrt (Real.log x)) =
      Real.exp (C / 2 * Real.sqrt (Real.log x)) * Real.exp (C / 2 * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    ring_nf
  have hmono : Real.exp (C * Real.sqrt (Real.log x)) ≤
      Real.exp (C * Real.sqrt (Real.log (2 * d * x))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt hC)
  calc 2 * d * x * Real.exp (C / 2 * Real.sqrt (Real.log x))
      ≤ 2 * Real.exp (C / 2 * Real.sqrt (Real.log x)) * x *
          Real.exp (C / 2 * Real.sqrt (Real.log x)) := by gcongr
    _ = 2 * x * Real.exp (C * Real.sqrt (Real.log x)) := by rw [hsplit]; ring
    _ ≤ 2 * x * Real.exp (C * Real.sqrt (Real.log (2 * d * x))) := by gcongr

/-- The relaxed error term still beats every power of `log x`, as Theorem 3 requires
(`≪ x / (log x)^{100 N² + 1}`). -/
theorem error_term_small {C : ℝ} (hC : 0 < C) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      2 * x / Real.exp (C / 2 * Real.sqrt (Real.log x)) ≤ x / Real.log x ^ B := by
  -- first in the variable `t = log x`
  have ht : ∀ᶠ t : ℝ in atTop, Real.log 2 + |B| * Real.log t ≤ C / 2 * Real.sqrt t := by
    have e₁ := eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
      (by positivity : 0 < C / (4 * (|B| + 1)))
    have e₂ : ∀ᶠ t : ℝ in atTop, (4 * Real.log 2 / C) ^ 2 ≤ t := eventually_ge_atTop _
    filter_upwards [e₁, e₂, eventually_ge_atTop 1] with t h₁ h₂ h₃
    rw [← Real.sqrt_eq_rpow] at h₁
    have hs : 4 * Real.log 2 / C ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      exact h₂
    have hl2 : Real.log 2 ≤ C / 4 * Real.sqrt t := by
      rw [div_le_iff₀ hC] at hs
      nlinarith
    have hlt : 0 ≤ Real.log t := Real.log_nonneg h₃
    have hb : |B| * Real.log t ≤ C / 4 * Real.sqrt t := by
      have : |B| * Real.log t ≤ |B| * (C / (4 * (|B| + 1)) * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left h₁ (abs_nonneg B)
      have hfrac : |B| * (C / (4 * (|B| + 1)) * Real.sqrt t) =
          C / 4 * Real.sqrt t * (|B| / (|B| + 1)) := by
        rw [← div_div]
        ring
      have hle : |B| / (|B| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have : C / 4 * Real.sqrt t * (|B| / (|B| + 1)) ≤ C / 4 * Real.sqrt t :=
        mul_le_of_le_one_right (by positivity) hle
      linarith
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually ht, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), eventually_gt_atTop 0] with x hx hlog hx0
  have hlog0 : 0 < Real.log x := by linarith
  have hpow : Real.log x ^ B ≤ Real.exp (|B| * Real.log (Real.log x)) := by
    rw [Real.rpow_def_of_pos hlog0]
    apply Real.exp_le_exp.mpr
    have := Real.log_nonneg hlog
    nlinarith [le_abs_self B]
  have hpos : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlog0 B
  rw [div_le_div_iff₀ (Real.exp_pos _) hpos]
  have h2 : 2 * Real.log x ^ B ≤ Real.exp (C / 2 * Real.sqrt (Real.log x)) := by
    calc 2 * Real.log x ^ B ≤ 2 * Real.exp (|B| * Real.log (Real.log x)) := by gcongr
      _ = Real.exp (Real.log 2 + |B| * Real.log (Real.log x)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (C / 2 * Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr hx
  nlinarith

/-- Larsen's hypothesis `log x ≥ (log d₊)^{2+ε}` implies the relaxed hypothesis
`log d₊ ≤ (C/2) √(log x)` once `x` is large: Theorem 3′ generalizes Theorem 3. -/
theorem paper_condition_implies_new {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ d : ℝ, 1 ≤ d → Real.log d ^ (2 + ε) ≤ Real.log x →
      Real.log d ≤ C / 2 * Real.sqrt (Real.log x) := by
  -- `t ^ (1/(2+ε)) ≤ (C/2) t ^ (1/2)` for large `t`
  have hexp : 1 / (2 + ε) - 1 / 2 < 0 := by
    rw [sub_neg, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have ht := (tendsto_order.1 (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 / (2 + ε) - 1 / 2)))).2
    (C / 2) (by positivity)
  filter_upwards [Real.tendsto_log_atTop.eventually ht,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with x hx hlog d hd hdx
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd
  have hne : (2 + ε) ≠ 0 := by linarith
  -- `log d ≤ (log x)^{1/(2+ε)}`
  have h1 : Real.log d ≤ Real.log x ^ (1 / (2 + ε)) := by
    calc Real.log d = (Real.log d ^ (2 + ε)) ^ (2 + ε)⁻¹ := (Real.rpow_rpow_inv hlogd hne).symm
      _ ≤ Real.log x ^ (2 + ε)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hlogd _) hdx (by positivity)
      _ = Real.log x ^ (1 / (2 + ε)) := by rw [one_div]
  -- `(log x)^{1/(2+ε)} = (log x)^{1/(2+ε) - 1/2} · √(log x) ≤ (C/2) √(log x)`
  have h2 : Real.log x ^ (1 / (2 + ε)) =
      Real.log x ^ (-(-(1 / (2 + ε) - 1 / 2))) * Real.sqrt (Real.log x) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlog]
    congr 1
    ring
  rw [h2] at h1
  have hs : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_right hx.le hs
  linarith

/-- With `log Υ ≥ K y²` and `K ≥ 64 / C²`, the moduli `d₊ = (L*)² ≤ e^{4y}` of the
application satisfy Theorem 3′. -/
theorem upsilon_admissible {C K y logΥ logd : ℝ} (hC : 0 < C) (hK : 64 / C ^ 2 ≤ K)
    (hy : 0 ≤ y) (hΥ : K * y ^ 2 ≤ logΥ) (hd : logd ≤ 4 * y) :
    logd ≤ C / 2 * Real.sqrt logΥ := by
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have h1 : 8 / C * y ≤ Real.sqrt logΥ := by
    rw [Real.le_sqrt (by positivity) (le_trans (by positivity) hΥ)]
    calc (8 / C * y) ^ 2 = 64 / C ^ 2 * y ^ 2 := by ring
      _ ≤ K * y ^ 2 := by gcongr
      _ ≤ logΥ := hΥ
  have h2 : C / 2 * (8 / C * y) = 4 * y := by field_simp; ring
  have h3 : C / 2 * (8 / C * y) ≤ C / 2 * Real.sqrt logΥ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

end CarmichaelBounds
