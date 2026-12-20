import CarmichaelBounds.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The improved parameter choice and its admissibility

Notation of Larsen's paper (§3–§4).  At scale `y` the construction uses `≈ e^{u(y)}`
pairs of primes with `u(y) = η y / (2 log y)`, each prime of size `≈ Υ = exp(K y²)`.
Larsen takes

* `V = e^{η y / ((4+2Δ) log y)}`, `W = e^{η y / ((4+4Δ) log y)}`, `A = e^{η y / ((4+6Δ) log y)}`,
* `Υ = ⌈exp(y^{2+2Δ})⌉`,

losing a power `y^{Δ}`-type factor in every step.  We take instead (`λ̄ = e^{lam y}` is the
bound `λ(L) ≤ exp(2 y^{1-E}/(1-E))` of equation (5) in the paper)

* `V = e^{u/2} / (8 √y λ̄)`, `W = V / (2 K y²)^{M+5}`, `A = W / (8 y λ̄)`,
* `Υ = ⌈exp(K y²)⌉` (allowed by Theorem 3′, see `ErrorTerm.lean`).

This file checks, for all large `y`, every inequality that Larsen's §3–§4 needs from
`V, W, A`:

* (C1) `4 τ λ(L) ≤ 1` where `τ = 8 √(log Φ / N)` is the threshold of Theorem 4
  (handles `k = 0` in hypothesis (4) of Theorem 4);
* (C2) `τ λ(L) / (2π) ≤ 1 / V` and (C3) `4 A log Φ λ(L) / (2π) ≤ W`
  (transfer of the non-clustering property from `α = 1` to every `α ≥ 2π/λ(L)`);
* (C4) `W / V ≤ (log Y)^{-(M+5)}`, which with Lemma 4 gives `|U_j| = o(Y / (log Y)^M)`;
* (C5) `A ≥ e` (so `A > 1` and `e^{1/A} ≤ 1 + 2/A`);
* (C6) `log Φ ≤ 5 y`, (C7) `V W ≤ Y / y` (the hypothesis `V W ≪ n` of Lemma 4).

and the size bookkeeping of §3–§4 that involves `log Y ≈ log Υ` (which changes from
`y^{2+2Δ}` to `K y²`):

* (C8) the pigeonhole count `|Q| ≥ (1-o(1)) 2^{ηy/log y} / (2M (log Y)^M) > e^{u}`;
* (C9) the existence of `n ∈ [N₋, N₊]` with `|log z - log Q_n / 2| < log Y`;
* (C10) the side conditions `N > (log q₀)^5`, `N > (λ(L) log φ(L))^5`, `|B| ≤ √N log q₀ / 36`
  of Theorem 4;
* (C11) the final count `2^{2N₋ - O(√N₊ + log Φ)} ≥ e^{e^{u}/3}`.
-/

open Real Filter

namespace CarmichaelBounds

/-- The fixed constants of the construction. -/
structure Params where
  /-- `η = γ / 2`, where `γ x / log x` primes `p ≤ x` have `P⁺(p - 1) ≤ x^{1-E}`. -/
  η : ℝ
  /-- The smoothness exponent `E` of Alford–Granville–Pomerance / Erdős. -/
  E : ℝ
  /-- `log Υ = K y²`; Theorem 3′ needs `K ≥ 64 / C²`, `C` the constant of Theorem 2. -/
  K : ℝ
  /-- Exponent in the new interval length `x · exp((log log x)^κ) / √(log x)`. -/
  κ : ℝ
  /-- The number `M` of linear forms (a fixed power of two, from Maynard's theorem). -/
  M : ℕ
  hη : 0 < η
  hE0 : 0 < E
  hE1 : E < 1
  hK : 1 ≤ K
  hκ0 : 1 - E < κ
  hκ1 : κ < 1

namespace Params

variable (P : Params)

/-- `u(y) = η y / (2 log y)`; the construction at scale `y` uses `≍ e^{u(y)}` prime pairs. -/
noncomputable def u (y : ℝ) : ℝ := P.η * y / (2 * Real.log y)

/-- `log λ̄(y) = 2 y^{1-E} / (1-E)`, the logarithm of the bound for `λ(L)` (paper, eq. (5)). -/
noncomputable def lam (y : ℝ) : ℝ := 2 * y ^ (1 - P.E) / (1 - P.E)

/-- `log V`, with `V = e^{u/2} / (8 √y λ̄)`. -/
noncomputable def logV (y : ℝ) : ℝ := P.u y / 2 - Real.log 8 - Real.log y / 2 - P.lam y

/-- `log W`, with `W = V / (2 K y²)^{M+5}`. -/
noncomputable def logW (y : ℝ) : ℝ := P.logV y - (P.M + 5) * Real.log (2 * P.K * y ^ 2)

/-- `log A`, with `A = W / (8 y λ̄)`. -/
noncomputable def logA (y : ℝ) : ℝ := P.logW y - Real.log 8 - Real.log y - P.lam y

/-- `A(y)`: the Carmichael numbers produced at scale `y` lie in windows `[z, z e^{1/A}]`. -/
noncomputable def A (y : ℝ) : ℝ := Real.exp (P.logA y)

/-- The constant of the improved count `exp(c log x / (log log x · log log log x)²)`. -/
noncomputable def c : ℝ := P.η ^ 2 / (48 * P.K)

/-- The total logarithmic loss: `log A = u/2 - R`. -/
noncomputable def R (y : ℝ) : ℝ :=
  2 * Real.log 8 + 3 / 2 * Real.log y + 2 * P.lam y + (P.M + 5) * Real.log (2 * P.K * y ^ 2)

theorem c_pos : 0 < P.c := by
  have := P.hη
  have := P.hK
  unfold c
  positivity

theorem logA_eq (y : ℝ) : P.logA y = P.u y / 2 - P.R y := by
  simp only [logA, logW, logV, R]
  ring

theorem lam_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ P.lam y := by
  have hE : 0 < 1 - P.E := by linarith [P.hE1]
  exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hy _)) hE.le

theorem log_two_K_y_sq {y : ℝ} (hy : 0 < y) :
    Real.log (2 * P.K * y ^ 2) = Real.log (2 * P.K) + 2 * Real.log y := by
  have hK : 0 < 2 * P.K := by linarith [P.hK]
  rw [Real.log_mul hK.ne' (by positivity), Real.log_pow]
  push_cast
  ring

theorem R_eq {y : ℝ} (hy : 0 < y) :
    P.R y = (2 * Real.log 8 + (P.M + 5) * Real.log (2 * P.K))
      + (3 / 2 + 2 * (P.M + 5)) * Real.log y + 4 / (1 - P.E) * y ^ (1 - P.E) := by
  rw [R, lam, P.log_two_K_y_sq hy]
  ring

theorem R_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ P.R y := by
  have h1 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h3 : 0 ≤ P.lam y := P.lam_nonneg (by linarith)
  have hK := P.hK
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have h4 : 0 ≤ Real.log (2 * P.K * y ^ 2) := Real.log_nonneg (by nlinarith)
  have h5 : 0 ≤ ((P.M : ℝ) + 5) * Real.log (2 * P.K * y ^ 2) := mul_nonneg (by positivity) h4
  unfold R
  linarith

/-! ### (C5) `A ≥ e`, and the budget for the interval length -/

/-- (C5): `log A(y) ≥ 1` for all large `y`. -/
theorem eventually_one_le_logA : ∀ᶠ y : ℝ in atTop, 1 ≤ P.logA y := by
  have hρ : 1 - P.E < 1 := by linarith [P.hE0]
  filter_upwards [key_asymp P.hη hρ P.hE1
      (2 * (2 * Real.log 8 + (P.M + 5) * Real.log (2 * P.K)) + 2)
      (2 * (3 / 2 + 2 * (P.M + 5))) (2 * (4 / (1 - P.E))),
    eventually_gt_atTop 0] with y h hy
  rw [Real.rpow_one] at h
  rw [logA_eq, R_eq P hy]
  simp only [u]
  linarith

/-- The budget used for the interval length: for all large `y`,
`log 2 + R(y) + ½ log (K y² + 1) ≤ u(y)^κ`. -/
theorem eventually_interval_budget :
    ∀ᶠ y : ℝ in atTop, Real.log 2 + P.R y + Real.log (P.K * y ^ 2 + 1) / 2 ≤ P.u y ^ P.κ := by
  filter_upwards [key_asymp P.hη P.hκ0 P.hE1
      (Real.log 2 + (2 * Real.log 8 + (P.M + 5) * Real.log (2 * P.K)) + Real.log (2 * P.K) / 2)
      (3 / 2 + 2 * (P.M + 5) + 1) (4 / (1 - P.E)),
    eventually_ge_atTop 1] with y h hy
  have hy0 : 0 < y := by linarith
  have hK := P.hK
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hlog : Real.log (P.K * y ^ 2 + 1) ≤ Real.log (2 * P.K) + 2 * Real.log y := by
    rw [← P.log_two_K_y_sq hy0]
    exact Real.log_le_log (by positivity) (by nlinarith)
  rw [R_eq P hy0]
  simp only [u]
  linarith

/-! ### (C1), (C2): the Fourier threshold of Theorem 4 -/

/-- The threshold `τ = 8 √(log Φ / N)` of Theorem 4 is at most `8 √(10 y) e^{-u/2}` when
`N ≥ e^{u}/2` (we use `N = 2n ≥ 2N₋`) and `log Φ ≤ 5 y`. -/
theorem tau_le {y N logΦ : ℝ} (hy : 0 ≤ y) (hN : Real.exp (P.u y) / 2 ≤ N)
    (h5 : logΦ ≤ 5 * y) :
    8 * Real.sqrt (logΦ / N) ≤ 8 * (Real.sqrt (10 * y) * Real.exp (-(P.u y / 2))) := by
  have hU := Real.exp_pos (P.u y)
  have hN0 : 0 < N := by linarith
  have hq : logΦ / N ≤ 10 * y / Real.exp (P.u y) := by
    rw [div_le_div_iff₀ hN0 hU]
    nlinarith
  have hsq : Real.sqrt (10 * y / Real.exp (P.u y)) =
      Real.sqrt (10 * y) * Real.exp (-(P.u y / 2)) := by
    rw [Real.sqrt_div (by linarith), ← Real.exp_half, Real.exp_neg, div_eq_mul_inv]
  have := Real.sqrt_le_sqrt hq
  rw [hsq] at this
  linarith

/-- (C1) and (C2), for all large `y`, uniformly in `N ≥ e^{u}/2`, `0 ≤ log Φ ≤ 5 y` and
`0 ≤ λ(L) ≤ λ̄`. -/
theorem eventually_threshold :
    ∀ᶠ y : ℝ in atTop, ∀ N logΦ lamL : ℝ, Real.exp (P.u y) / 2 ≤ N → 0 ≤ logΦ →
      logΦ ≤ 5 * y → 0 ≤ lamL → lamL ≤ Real.exp (P.lam y) →
      4 * (8 * Real.sqrt (logΦ / N)) * lamL ≤ 1 ∧
      8 * Real.sqrt (logΦ / N) * lamL / (2 * π) ≤ Real.exp (-P.logV y) := by
  have hρ : 1 - P.E < 1 := by linarith [P.hE0]
  filter_upwards [key_asymp P.hη hρ P.hE1 (2 * Real.log 32 + Real.log 10) 1 (4 / (1 - P.E)),
    eventually_ge_atTop 1] with y hkey hy N logΦ lamL hN h0 h5 hl0 hl
  rw [Real.rpow_one] at hkey
  have hy0 : 0 < y := by linarith
  have hτ := P.tau_le hy0.le hN h5
  set τ := 8 * Real.sqrt (logΦ / N) with hτ_def
  have hτ0 : 0 ≤ τ := by positivity
  -- `√(10 y) = exp(log(10 y) / 2)` and `√y = exp(log y / 2)`
  have hs10 : Real.sqrt (10 * y) = Real.exp (Real.log (10 * y) / 2) := by
    rw [Real.exp_half, Real.exp_log (by positivity)]
  have hsy : Real.sqrt y = Real.exp (Real.log y / 2) := by
    rw [Real.exp_half, Real.exp_log hy0]
  have hl10 : Real.log (10 * y) = Real.log 10 + Real.log y :=
    Real.log_mul (by norm_num) hy0.ne'
  have hlam := P.lam_nonneg hy0.le
  constructor
  · -- (C1): `4 τ λ ≤ 32 √(10y) e^{-u/2} λ̄ = exp(log 32 + log(10y)/2 - u/2 + lam) ≤ 1`
    have hbound : 4 * τ * lamL ≤ 32 * Real.sqrt (10 * y) * Real.exp (-(P.u y / 2)) *
        Real.exp (P.lam y) := by
      have h1 : 4 * τ * lamL ≤ 4 * (8 * (Real.sqrt (10 * y) * Real.exp (-(P.u y / 2)))) *
          Real.exp (P.lam y) := by
        apply mul_le_mul (by linarith) hl hl0 (by positivity)
      linarith
    have hexp : 32 * Real.sqrt (10 * y) * Real.exp (-(P.u y / 2)) * Real.exp (P.lam y) =
        Real.exp (Real.log 32 + Real.log (10 * y) / 2 - P.u y / 2 + P.lam y) := by
      rw [hs10, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num),
        Real.exp_neg]
      field_simp
    have hle : Real.exp (Real.log 32 + Real.log (10 * y) / 2 - P.u y / 2 + P.lam y) ≤ 1 := by
      rw [Real.exp_le_one_iff, hl10]
      have e1 : 4 / (1 - P.E) * y ^ (1 - P.E) = 2 * P.lam y := by
        simp only [lam]
        ring
      have e2 : P.u y = P.η * y / (2 * Real.log y) := rfl
      linarith
    linarith
  · -- (C2): `τ λ / (2π) ≤ 8 √(10 y) e^{-u/2} λ̄ / 6 ≤ 8 √y e^{-u/2} λ̄ = 1 / V`
    have hpi : 6 ≤ 2 * π := by linarith [Real.pi_gt_three]
    have hs : Real.sqrt (10 * y) ≤ 4 * Real.sqrt y := by
      rw [show (10 : ℝ) * y = 10 * y from rfl, Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 10 ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg y)
    have hV : Real.exp (-P.logV y) =
        8 * Real.sqrt y * Real.exp (-(P.u y / 2)) * Real.exp (P.lam y) := by
      rw [hsy, show -P.logV y = Real.log 8 + Real.log y / 2 + -(P.u y / 2) + P.lam y by
        simp only [logV]; ring, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_log (by norm_num)]
    rw [hV, div_le_iff₀ (by positivity)]
    have hE := Real.exp_pos (-(P.u y / 2))
    have hL := Real.exp_pos (P.lam y)
    have h1 : τ * lamL ≤ 8 * (Real.sqrt (10 * y) * Real.exp (-(P.u y / 2))) *
        Real.exp (P.lam y) := mul_le_mul hτ hl hl0 (by positivity)
    have h2 : 8 * (Real.sqrt (10 * y) * Real.exp (-(P.u y / 2))) * Real.exp (P.lam y) ≤
        8 * (4 * Real.sqrt y * Real.exp (-(P.u y / 2))) * Real.exp (P.lam y) := by
      gcongr
    have h3 : 0 ≤ 8 * Real.sqrt y * Real.exp (-(P.u y / 2)) * Real.exp (P.lam y) := by
      positivity
    nlinarith

/-! ### (C3), (C4): rescaling `ω` by `λ(L)` and the size of `U_j` -/

/-- `A = W / (8 y λ̄)`. -/
theorem A_mul {y : ℝ} (hy : 0 < y) :
    P.A y * (8 * y * Real.exp (P.lam y)) = Real.exp (P.logW y) := by
  unfold A logA
  rw [show P.logW y - Real.log 8 - Real.log y - P.lam y =
      P.logW y - (Real.log 8 + Real.log y + P.lam y) by ring, Real.exp_sub, Real.exp_add,
    Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hy]
  field_simp

/-- (C3): `4 A log Φ λ(L) / (2π) ≤ W` whenever `0 ≤ log Φ ≤ 5 y` and `0 ≤ λ(L) ≤ λ̄`. -/
theorem window_scale {y logΦ lamL : ℝ} (hy : 0 < y) (h5 : logΦ ≤ 5 * y)
    (hl0 : 0 ≤ lamL) (hl : lamL ≤ Real.exp (P.lam y)) :
    4 * P.A y * logΦ * lamL / (2 * π) ≤ Real.exp (P.logW y) := by
  have hpi : 6 ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hA0 : 0 < P.A y := Real.exp_pos _
  have hAm := P.A_mul hy
  have hW := Real.exp_pos (P.logW y)
  rw [div_le_iff₀ (by linarith)]
  have h1 : 4 * P.A y * logΦ * lamL ≤ 4 * P.A y * (5 * y) * Real.exp (P.lam y) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) hl hl0 (by positivity)
  have h2 : 4 * P.A y * (5 * y) * Real.exp (P.lam y) = 5 / 2 * Real.exp (P.logW y) := by
    rw [← hAm]
    ring
  nlinarith

/-- (C4): `W / V = (2 K y²)^{-(M+5)} ≤ (log Y)^{-(M+5)}` whenever `0 < log Y ≤ 2 K y²`. -/
theorem W_div_V {y logY : ℝ} (hy : 0 < y) (hY0 : 0 < logY) (hY : logY ≤ 2 * P.K * y ^ 2) :
    Real.exp (P.logW y) / Real.exp (P.logV y) ≤ (logY ^ (P.M + 5))⁻¹ := by
  have hK := P.hK
  have hpos : 0 < 2 * P.K * y ^ 2 := by positivity
  rw [← Real.exp_sub,
    show P.logW y - P.logV y = -(((P.M + 5 : ℕ) : ℝ) * Real.log (2 * P.K * y ^ 2)) by
      simp only [logW]
      push_cast
      ring,
    Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hpos]
  exact inv_anti₀ (pow_pos hY0 _) (pow_le_pow_left₀ hY0.le hY _)

/-- Lemma 4 of the paper with `A = 2 log Y`, `n = Y`: the exceptional set has size
`≪ (2 log Y)³ W log(2 W log Y) Y / V`, and (C4) makes this `≤ 8 Y / (log Y)^{M+1}`,
which is `o(Y / (log Y)^M)` as required. -/
theorem lemma4_bound {logY W V n : ℝ} (M : ℕ) (hY : 1 ≤ logY) (hW : 0 < W) (hV : 0 < V)
    (hn : 0 ≤ n) (hWV : W / V ≤ (logY ^ (M + 5))⁻¹)
    (hlog : Real.log (2 * logY * W) ≤ logY) :
    (2 * logY) ^ 3 * W * Real.log (2 * logY * W) * n / V ≤ 8 * n / logY ^ (M + 1) := by
  have hY0 : 0 < logY := by linarith
  have hrw : (2 * logY) ^ 3 * W * Real.log (2 * logY * W) * n / V =
      8 * logY ^ 3 * Real.log (2 * logY * W) * n * (W / V) := by
    field_simp
    ring
  rw [hrw]
  have h1 : 8 * logY ^ 3 * Real.log (2 * logY * W) * n * (W / V) ≤
      8 * logY ^ 3 * logY * n * (logY ^ (M + 5))⁻¹ := by
    apply mul_le_mul _ hWV (div_nonneg hW.le hV.le) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (by positivity)) hn
  have h2 : 8 * logY ^ 3 * logY * n * (logY ^ (M + 5))⁻¹ = 8 * n / logY ^ (M + 1) := by
    rw [show M + 5 = (M + 1) + 4 by ring, pow_add]
    field_simp
  linarith

/-! ### (C6), (C7) -/

/-- `log V ≤ u/2` and `log W ≤ log V` for `y ≥ 1`. -/
theorem logW_le_logV_le {y : ℝ} (hy : 1 ≤ y) : P.logW y ≤ P.logV y ∧ P.logV y ≤ P.u y / 2 := by
  have hK := P.hK
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have h4 : 0 ≤ Real.log (2 * P.K * y ^ 2) := Real.log_nonneg (by nlinarith)
  have h5 : 0 ≤ ((P.M : ℝ) + 5) * Real.log (2 * P.K * y ^ 2) := mul_nonneg (by positivity) h4
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlam := P.lam_nonneg (by linarith : (0 : ℝ) ≤ y)
  constructor
  · simp only [logW]
    linarith
  · simp only [logV]
    linarith

/-- (C6): `log Φ = 2 (log A + log N + log φ(L) + log log q₀) ≤ 5 y` for all large `y`,
whenever `N ≤ 2 e^{u}`, `φ(L) ≤ e^{2y}` and `log q₀ ≤ 4 K y²`. -/
theorem eventually_logΦ_le :
    ∀ᶠ y : ℝ in atTop, ∀ N φL logq₀ : ℝ, 0 < N → N ≤ 2 * Real.exp (P.u y) → 1 ≤ φL →
      φL ≤ Real.exp (2 * y) → 1 ≤ logq₀ → logq₀ ≤ 4 * P.K * y ^ 2 →
      2 * (P.logA y + Real.log N + Real.log φL + Real.log logq₀) ≤ 5 * y := by
  have hK := P.hK
  filter_upwards [eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 16),
    eventually_ge_atTop (Real.exp (3 * P.η)),
    eventually_ge_atTop (4 * (2 * Real.log 2 + 2 * Real.log (4 * P.K))),
    eventually_ge_atTop 1] with y hlog hyη hyc hy N φL logq₀ hN0 hN hφ1 hφ hq1 hq
  rw [Real.rpow_one] at hlog
  have hy0 : 0 < y := by linarith
  have hl3 : 3 * P.η ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
  have hl0 : 0 < Real.log y := by linarith [P.hη]
  -- `u ≤ y / 6`
  have hu : P.u y ≤ y / 6 := by
    simp only [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [P.hη]
  -- the four logarithms
  have hA : P.logA y ≤ P.u y / 2 := by
    rw [logA_eq]
    linarith [P.R_nonneg hy]
  have hNl : Real.log N ≤ Real.log 2 + P.u y := by
    calc Real.log N ≤ Real.log (2 * Real.exp (P.u y)) := Real.log_le_log hN0 hN
      _ = Real.log 2 + P.u y := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',
          Real.log_exp]
  have hφl : Real.log φL ≤ 2 * y := by
    calc Real.log φL ≤ Real.log (Real.exp (2 * y)) := Real.log_le_log (by linarith) hφ
      _ = 2 * y := Real.log_exp _
  have hql : Real.log logq₀ ≤ Real.log (4 * P.K) + 2 * Real.log y := by
    have h4K : 0 < 4 * P.K := by linarith
    calc Real.log logq₀ ≤ Real.log (4 * P.K * y ^ 2) := Real.log_le_log (by linarith) hq
      _ = Real.log (4 * P.K) + 2 * Real.log y := by
        rw [Real.log_mul h4K.ne' (by positivity), Real.log_pow]
        push_cast
        ring
  linarith

/-- (C7): `V W ≤ Υ / y ≤ Y / y` for all large `y` (Lemma 4 needs `V W ≪ n = Y`). -/
theorem eventually_VW_le :
    ∀ᶠ y : ℝ in atTop, Real.exp (P.logV y) * Real.exp (P.logW y) ≤
      Real.exp (P.K * y ^ 2) / y := by
  have hK := P.hK
  filter_upwards [eventually_ge_atTop (Real.exp (P.η / 2)), eventually_ge_atTop 2]
    with y hyη hy2
  have hy0 : 0 < y := by linarith
  have hlη : P.η / 2 ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
  have hl0 : 0 < Real.log y := lt_of_lt_of_le (by linarith [P.hη]) hlη
  obtain ⟨hWV, hVu⟩ := P.logW_le_logV_le (by linarith : (1 : ℝ) ≤ y)
  have hu : P.u y ≤ y := by
    simp only [u]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [P.hη]
  have hly : Real.log y ≤ y := by
    have := Real.log_le_sub_one_of_pos hy0
    linarith
  rw [← Real.exp_add, le_div_iff₀ hy0]
  calc Real.exp (P.logV y + P.logW y) * y
      = Real.exp (P.logV y + P.logW y + Real.log y) := by
        rw [Real.exp_add (P.logV y + P.logW y) (Real.log y), Real.exp_log hy0]
    _ ≤ Real.exp (P.K * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-- `W ≥ 1` for all large `y` (so `log(2 W log Y) ≥ 0` in Lemma 4). -/
theorem eventually_one_le_W : ∀ᶠ y : ℝ in atTop, 0 ≤ P.logW y := by
  filter_upwards [P.eventually_one_le_logA, eventually_ge_atTop 1] with y h hy
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlam := P.lam_nonneg (by linarith : (0 : ℝ) ≤ y)
  simp only [logA] at h
  linarith

/-- `log(2 W log Y) ≤ log Y` for all large `y`, uniformly in `K y² ≤ log Y ≤ 2 K y²`
(the last hypothesis of `lemma4_bound`). -/
theorem eventually_log_2WlogY_le :
    ∀ᶠ y : ℝ in atTop, ∀ logY : ℝ, P.K * y ^ 2 ≤ logY → logY ≤ 2 * P.K * y ^ 2 →
      Real.log (2 * logY * Real.exp (P.logW y)) ≤ logY := by
  have hK := P.hK
  filter_upwards [eventually_ge_atTop (Real.exp (P.η / 2)),
    eventually_ge_atTop (4 * (Real.log 2 + Real.log (2 * P.K)) + 4)] with y hyη hyc logY h1 h2
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2K : 0 ≤ Real.log (2 * P.K) := Real.log_nonneg (by linarith)
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlη : P.η / 2 ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
  have hl0 : 0 < Real.log y := lt_of_lt_of_le (by linarith [P.hη]) hlη
  obtain ⟨hWV, hVu⟩ := P.logW_le_logV_le hy1
  have hu : P.u y ≤ y := by
    simp only [u]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [P.hη]
  have hY0 : 0 < logY := lt_of_lt_of_le (by positivity) h1
  have hly : Real.log y ≤ y := by
    have := Real.log_le_sub_one_of_pos hy0
    linarith
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) hY0.ne']
  have hlY : Real.log logY ≤ Real.log (2 * P.K) + 2 * Real.log y := by
    rw [← P.log_two_K_y_sq hy0]
    exact Real.log_le_log hY0 h2
  have hy2 : y ≤ y ^ 2 := by nlinarith
  have hKy : y ^ 2 ≤ P.K * y ^ 2 := by nlinarith
  nlinarith

/-! ### (C8)–(C11): size bookkeeping of §3–§4 with `log Υ = K y²` -/

theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- (C8) The pigeonhole step of §3: with `|D_P| = 2^{|P|} ≥ 2^{η y / log y} = e^{2 log 2 · u}`
and `log Y ≤ 2 K y²`, for all large `y`
`e^{u} · 4 (M + 1) (2 K y²)^M ≤ e^{2 log 2 · u}`, i.e. `|Q| ≥ ½ |D_P| / (2M (log Y)^M) ≥ e^{u}`. -/
theorem eventually_pigeonhole :
    ∀ᶠ y : ℝ in atTop, Real.exp (P.u y) * (4 * ((P.M : ℝ) + 1) * (2 * P.K * y ^ 2) ^ P.M) ≤
      Real.exp (2 * Real.log 2 * P.u y) := by
  have hρ : 1 - P.E < 1 := by linarith [P.hE0]
  have hk : 0 < 2 * Real.log 2 - 1 := by linarith [half_lt_log_two]
  set k := 2 * Real.log 2 - 1 with hk_def
  set C₀ := Real.log (4 * ((P.M : ℝ) + 1)) + P.M * Real.log (2 * P.K) with hC₀
  filter_upwards [key_asymp P.hη hρ P.hE1 (C₀ / k) (2 * P.M / k) 0, eventually_ge_atTop 1]
    with y h hy
  rw [Real.rpow_one] at h
  have hy0 : 0 < y := by linarith
  have hK := P.hK
  have hpos : 0 < 2 * P.K * y ^ 2 := by positivity
  have h4 : 0 < 4 * ((P.M : ℝ) + 1) := by positivity
  have hlhs : Real.exp (P.u y) * (4 * ((P.M : ℝ) + 1) * (2 * P.K * y ^ 2) ^ P.M) =
      Real.exp (P.u y + Real.log (4 * ((P.M : ℝ) + 1)) +
        P.M * Real.log (2 * P.K * y ^ 2)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log h4, Real.exp_natCast_mul, Real.exp_log hpos]
    ring
  rw [hlhs, Real.exp_le_exp, P.log_two_K_y_sq hy0]
  have hlin : C₀ / k + 2 * P.M / k * Real.log y ≤ P.u y := by
    simp only [u]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlin hk.le
  have hexp : k * (C₀ / k + 2 * P.M / k * Real.log y) = C₀ + 2 * P.M * Real.log y := by
    field_simp
  rw [hexp] at hmul
  simp only [hk_def, hC₀] at hmul
  nlinarith

/-- (C9) The window of `n ∈ [N₋, N₊]` in §4.  Writing `U = e^{u}`, `T = log Υ`, and using
`log Y ≥ T`, `log(2 Y L + 1) ≤ T + 4 y + 3`, `N₊ ≥ U - 1`, `2 N₋ ≤ U / 2 + 2`:
`Q_{N₊} ≥ Y^{2N₊} > Z₊²`, `Q_{N₋} ≤ (2YL+1)^{2N₋} < Z₋²` and consecutive `log Q_N / 2` differ by
less than `2 log Y`, for all large `y`. -/
theorem eventually_sizes :
    ∀ᶠ y : ℝ in atTop, ∀ T : ℝ, P.K * y ^ 2 ≤ T →
      11 / 6 * Real.exp (P.u y) * T ≤ 2 * (Real.exp (P.u y) - 1) * T ∧
      (Real.exp (P.u y) / 2 + 2) * (T + 4 * y + 3) ≤ 2 / 3 * Real.exp (P.u y) * T ∧
      T + 4 * y + 3 ≤ 2 * T := by
  have hK := P.hK
  have hρ : 1 - P.E < 1 := by linarith [P.hE0]
  filter_upwards [key_asymp P.hη hρ P.hE1 (Real.log 24) 0 0, eventually_ge_atTop 49]
    with y h hy T hT
  rw [Real.rpow_one] at h
  simp only [zero_mul, add_zero] at h
  -- `e^{u} ≥ 24`
  have hU : 24 ≤ Real.exp (P.u y) := by
    calc (24 : ℝ) = Real.exp (Real.log 24) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (P.u y) := Real.exp_le_exp.mpr (by simp only [u]; linarith)
  -- `T ≥ 12 (4 y + 3)`
  have hy2 : 49 * y ≤ y ^ 2 := by nlinarith
  have hKy : y ^ 2 ≤ P.K * y ^ 2 := by nlinarith
  have hT12 : 12 * (4 * y + 3) ≤ T := by nlinarith
  have hT0 : 0 < T := by nlinarith
  refine ⟨?_, ?_, by linarith⟩
  · nlinarith
  · have hs : 4 * y + 3 ≤ T / 12 := by linarith
    have h1 : (Real.exp (P.u y) / 2 + 2) * (T + 4 * y + 3) ≤
        (Real.exp (P.u y) / 2 + 2) * (13 / 12 * T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

/-- (C10) Side conditions of Theorem 4 for all large `y`: with `N ≥ e^{u}/2`,
`log q₀ ≤ 4 K y²`, `λ(L) ≤ λ̄`, `log φ(L) ≤ 2 y`, `log q₀ ≥ K y²` and `log Y ≤ 2 K y²`,
`N > (log q₀)^5`, `N > (λ(L) log φ(L))^5` and `|B| < log Y + 1 ≤ √N log q₀ / 36`. -/
theorem eventually_theorem4_hyps :
    ∀ᶠ y : ℝ in atTop,
      (4 * P.K * y ^ 2) ^ 5 ≤ Real.exp (P.u y) / 2 ∧
      (Real.exp (P.lam y) * (2 * y)) ^ 5 ≤ Real.exp (P.u y) / 2 ∧
      2 * P.K * y ^ 2 + 1 ≤ Real.sqrt (Real.exp (P.u y) / 2) * (P.K * y ^ 2) / 36 := by
  have hK := P.hK
  have hρ : 1 - P.E < 1 := by linarith [P.hE0]
  filter_upwards [key_asymp P.hη hρ P.hE1 (5 * Real.log (4 * P.K) + Real.log 2) 10 0,
    key_asymp P.hη hρ P.hE1 (6 * Real.log 2) 5 (10 / (1 - P.E)),
    key_asymp P.hη hρ P.hE1 (Real.log 23328) 0 0, eventually_ge_atTop 1]
    with y h1 h2 h3 hy
  rw [Real.rpow_one] at h1 h2 h3
  have hy0 : 0 < y := by linarith
  have hlog4 : Real.log (4 * P.K * y ^ 2) = Real.log (4 * P.K) + 2 * Real.log y := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hU2 : Real.exp (P.u y) / 2 = Real.exp (P.u y - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have e2 : 10 / (1 - P.E) * y ^ (1 - P.E) = 5 * P.lam y := by
    simp only [lam]
    ring
  have hu : P.u y = P.η * y / (2 * Real.log y) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hU2, ← Real.exp_log (by positivity : (0 : ℝ) < 4 * P.K * y ^ 2),
      ← Real.exp_natCast_mul, Real.exp_le_exp, hlog4]
    push_cast
    linarith
  · rw [hU2, ← Real.exp_log (by positivity : (0 : ℝ) < Real.exp (P.lam y) * (2 * y)),
      ← Real.exp_natCast_mul, Real.exp_le_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_mul (by norm_num) hy0.ne']
    push_cast
    linarith
  · have hU : 23328 ≤ Real.exp (P.u y) := by
      calc (23328 : ℝ) = Real.exp (Real.log 23328) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (P.u y) := Real.exp_le_exp.mpr (by linarith)
    have hsq : (108 : ℝ) ≤ Real.sqrt (Real.exp (P.u y) / 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have hKy : 1 ≤ P.K * y ^ 2 := by nlinarith
    have : 108 * (P.K * y ^ 2) ≤ Real.sqrt (Real.exp (P.u y) / 2) * (P.K * y ^ 2) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    linarith

/-- (C11) The final count of §4: with `N = 2n ≥ e^{u}/2`, `√N₊ ≤ e^{u/2}` and `log Φ ≤ 5y`,
Theorem 4 gives `≥ 2^{N - C'(√N₊ + log Φ)}` Carmichael numbers (for some constant `C'`), and
this is `≥ exp(e^{u}/3)` for all large `y`. -/
theorem eventually_final_count {C' : ℝ} (hC' : 0 ≤ C') :
    ∀ᶠ y : ℝ in atTop, Real.exp (P.u y) / 3 ≤
      Real.log 2 * (Real.exp (P.u y) / 2 - C' * (Real.exp (P.u y / 2) + 5 * y)) := by
  have hρ : 1 - P.E < 1 := by linarith [P.hE0]
  filter_upwards [key_asymp P.hη hρ P.hE1
      (2 * Real.log (200 * C' + 1) + Real.log (1000 * C' + 1)) 1 0,
    eventually_ge_atTop 1] with y h hy
  rw [Real.rpow_one] at h
  simp only [zero_mul, add_zero, one_mul] at h
  have hy0 : 0 < y := by linarith
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have hl1 : 0 ≤ Real.log (200 * C' + 1) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (1000 * C' + 1) := Real.log_nonneg (by linarith)
  have hu : P.u y = P.η * y / (2 * Real.log y) := rfl
  set V := Real.exp (P.u y / 2) with hV
  have hVsq : Real.exp (P.u y) = V ^ 2 := by
    rw [hV, sq, ← Real.exp_add]
    ring_nf
  -- `V ≥ 200 C' + 1` and `V² ≥ (1000 C' + 1) y`
  have hV1 : 200 * C' + 1 ≤ V := by
    calc 200 * C' + 1 = Real.exp (Real.log (200 * C' + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ V := Real.exp_le_exp.mpr (by linarith)
  have hV2 : (1000 * C' + 1) * y ≤ V ^ 2 := by
    rw [← hVsq]
    calc (1000 * C' + 1) * y = Real.exp (Real.log (1000 * C' + 1) + Real.log y) := by
          rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log hy0]
      _ ≤ Real.exp (P.u y) := Real.exp_le_exp.mpr (by linarith)
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  rw [hVsq]
  have hV0 : 0 ≤ V := by positivity
  have hCV : C' * V ≤ V ^ 2 / 200 := by nlinarith
  have hCy : 5 * C' * y ≤ V ^ 2 / 200 := by nlinarith
  nlinarith

/-- `e^{u(y)} ≥ B` for all large `y`. -/
theorem eventually_exp_u_ge (B : ℝ) : ∀ᶠ y : ℝ in atTop, B ≤ Real.exp (P.u y) := by
  have hρ : 1 - P.E < 1 := by linarith [P.hE0]
  filter_upwards [key_asymp P.hη hρ P.hE1 (Real.log (|B| + 1)) 0 0] with y h
  rw [Real.rpow_one] at h
  simp only [zero_mul, add_zero] at h
  calc B ≤ |B| + 1 := by linarith [le_abs_self B]
    _ = Real.exp (Real.log (|B| + 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (P.u y) := Real.exp_le_exp.mpr (by simp only [u]; linarith)

/-! ### Facts used for the final bookkeeping -/

/-! ### Facts used for the final bookkeeping -/

/-- `√y ≤ u(y)` for all large `y`. -/
theorem eventually_sqrt_le_u : ∀ᶠ y : ℝ in atTop, Real.sqrt y ≤ P.u y := by
  simpa [u] using CarmichaelBounds.eventually_sqrt_le_u P.hη

/-- The windows `[Z₋(y), Z₊(y)]` of consecutive scales overlap (paper, end of §4):
`e^{u(y+1)} (K (y+1)² + 1) / 3 ≤ 11 e^{u(y)} K y² / 12` for all large `y`. -/
theorem eventually_overlap :
    ∀ᶠ y : ℝ in atTop, Real.exp (P.u (y + 1)) * (P.K * (y + 1) ^ 2 + 1) / 3 ≤
      11 * Real.exp (P.u y) * (P.K * y ^ 2) / 12 := by
  have hK := P.hK
  filter_upwards [eventually_ge_atTop (max 8 (Real.exp P.η))] with y hy
  have hy8 : 8 ≤ y := le_trans (le_max_left _ _) hy
  have hyη : Real.exp P.η ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  have hlη : P.η ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
  have hl0 : 0 < Real.log y := lt_of_lt_of_le P.hη hlη
  have hl1 : Real.log y ≤ Real.log (y + 1) := Real.log_le_log hy0 (by linarith)
  -- `u(y+1) ≤ u(y) + t` with `t = η / (2 log y) ≤ 1/2`
  set t := P.η / (2 * Real.log y) with ht_def
  have hu : P.u (y + 1) ≤ P.u y + t := by
    simp only [u, ht_def]
    calc P.η * (y + 1) / (2 * Real.log (y + 1)) ≤ P.η * (y + 1) / (2 * Real.log y) :=
          div_le_div_of_nonneg_left (by nlinarith [P.hη]) (by linarith) (by linarith)
      _ = P.η * y / (2 * Real.log y) + P.η / (2 * Real.log y) := by ring
  have ht0 : 0 ≤ t := div_nonneg P.hη.le (by linarith)
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def, div_le_iff₀ (by positivity)]
    linarith
  have hexp_t : Real.exp t ≤ 2 := by
    have := Real.abs_exp_sub_one_le (x := t) (by rw [abs_of_nonneg ht0]; linarith)
    rw [abs_of_nonneg ht0] at this
    have := le_abs_self (Real.exp t - 1)
    linarith
  have hexp : Real.exp (P.u (y + 1)) ≤ 2 * Real.exp (P.u y) := by
    calc Real.exp (P.u (y + 1)) ≤ Real.exp (P.u y + t) := Real.exp_le_exp.mpr hu
      _ = Real.exp (P.u y) * Real.exp t := Real.exp_add _ _
      _ ≤ Real.exp (P.u y) * 2 := by gcongr
      _ = 2 * Real.exp (P.u y) := mul_comm _ _
  have hq : 7 ≤ 3 / 8 * y ^ 2 - 2 * y - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy8) (by linarith : (0 : ℝ) ≤ 3 / 8 * y + 1)]
  have hKq : P.K * 7 ≤ P.K * (3 / 8 * y ^ 2 - 2 * y - 1) :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  have hpoly : P.K * (y + 1) ^ 2 + 1 ≤ 11 / 8 * (P.K * y ^ 2) := by nlinarith
  have hE := Real.exp_pos (P.u y)
  have hE1 := Real.exp_pos (P.u (y + 1))
  have hpos : 0 ≤ P.K * (y + 1) ^ 2 + 1 := by positivity
  calc Real.exp (P.u (y + 1)) * (P.K * (y + 1) ^ 2 + 1) / 3
      ≤ 2 * Real.exp (P.u y) * (11 / 8 * (P.K * y ^ 2)) / 3 := by
        gcongr
    _ = 11 * Real.exp (P.u y) * (P.K * y ^ 2) / 12 := by ring

end Params

end CarmichaelBounds
