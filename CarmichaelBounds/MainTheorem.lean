import CarmichaelBounds.Korselt
import CarmichaelBounds.Parameters
import Mathlib.Data.Set.Card

/-!
# The improved form of Larsen's theorem

Larsen (Theorem 1): for every `δ > 0` and `x ≥ x₀(δ)` there are at least
`exp(log x / (log log x)^{2+δ})` Carmichael numbers in `[x, x + x / (log x)^{1/(2+δ)}]`.

Improved form (`improved_theorem`): there are constants `c > 0` and `κ < 1` such that for all
large `x` there are at least

  `exp(c · log x / (log log x · log log log x)²)`

Carmichael numbers in `[x, x + x · exp((log log x)^κ) / √(log x)]`.

The analytic part of Larsen's argument (Maynard's sieve via Theorem 3′, the pigeonhole and
non-clustering step of §3, and the Fourier-analytic Theorem 4) is *not* formalized: its
output, for the improved parameters, is the hypothesis `ConstructionOutput` below, which
is exactly the statement proved in §4 of the paper ("there exist at least
`e^{(1/3) e^{ηy/(2 log y)}}` Carmichael numbers with a logarithm in `(log z, log z + 1/A)`
for every `z` between `Z₋(y)` and `Z₊(y)`").  The admissibility of the improved
parameters for that machinery is checked in `Parameters.lean` and `ErrorTerm.lean`.  This
file checks the remaining bookkeeping (eliminating `y` and covering all large `x`), and that
the improved statement implies Larsen's Theorem 1 for every `δ > 0`.
-/

open Real Filter Topology

namespace CarmichaelBounds

/-- The number of Carmichael numbers `n` with `a ≤ n ≤ b`. -/
noncomputable def carmichaelCount (a b : ℝ) : ℕ :=
  Set.ncard {n : ℕ | IsCarmichael n ∧ a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b}

theorem carmichaelCount_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    carmichaelCount a b ≤ carmichaelCount a' b' := by
  unfold carmichaelCount
  apply Set.ncard_le_ncard
  · rintro n ⟨h1, h2, h3⟩
    exact ⟨h1, ha.trans h2, h3.trans hb⟩
  · apply (Set.finite_Iic ⌊b'⌋₊).subset
    rintro n ⟨-, -, h3⟩
    exact Nat.le_floor h3

/-- `L₂ x = log log x`. -/
noncomputable def L₂ (x : ℝ) : ℝ := Real.log (Real.log x)

/-- `L₃ x = log log log x`. -/
noncomputable def L₃ (x : ℝ) : ℝ := Real.log (L₂ x)

theorem tendsto_L₂ : Tendsto L₂ atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- **The analytic output of Larsen's construction, run with the improved parameters.**
`T y = log Υ(y)` with `Υ(y) = ⌈exp(K y²)⌉`, so `K y² ≤ T y ≤ K y² + 1`.  For every large
integer `y` and every `z` with `Z₋(y) = Υ^{e^{u}/3} ≤ z ≤ Z₊(y) = Υ^{11 e^{u}/12}` there are
at least `exp(e^{u(y)} / 3)` Carmichael numbers in `[z, z e^{1/A(y)}]`.  (Paper, §4, with
`V, W, A, Υ` replaced by the choices of `Parameters.lean`.) -/
def ConstructionOutput (P : Params) (T : ℕ → ℝ) : Prop :=
  ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y → ∀ z : ℝ,
    Real.exp (Real.exp (P.u y) * T y / 3) ≤ z →
    z ≤ Real.exp (11 * Real.exp (P.u y) * T y / 12) →
    Real.exp (Real.exp (P.u y) / 3) ≤ (carmichaelCount z (z * Real.exp (1 / P.A y)) : ℝ)

namespace Params

variable (P : Params)

/-- The eventual facts about the scale `y` used in the final bookkeeping. -/
structure Good (y : ℝ) : Prop where
  y_ge : 8 ≤ y
  logA_ge : 1 ≤ P.logA y
  budget : Real.log 2 + P.R y + Real.log (P.K * y ^ 2 + 1) / 2 ≤ P.u y ^ P.κ
  sqrt_le : Real.sqrt y ≤ P.u y
  Ky2 : 11 ≤ P.K * y ^ 2
  overlap : Real.exp (P.u (y + 1)) * (P.K * (y + 1) ^ 2 + 1) / 3 ≤
    11 * Real.exp (P.u y) * (P.K * y ^ 2) / 12

theorem eventually_good : ∀ᶠ y : ℝ in atTop, P.Good y := by
  have hK := P.hK
  filter_upwards [eventually_ge_atTop 11, P.eventually_one_le_logA,
    P.eventually_interval_budget, P.eventually_sqrt_le_u, P.eventually_overlap]
    with y hy h1 h2 h3 h5
  have hy2 : 121 ≤ y ^ 2 := by nlinarith
  have hKy : 1 * y ^ 2 ≤ P.K * y ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg y)
  exact ⟨by linarith, h1, h2, h3, by linarith, h5⟩

/-- **Eliminating `y`** (paper, end of §4, with the improved parameters).  For `z` in the
window `[Z₋(y), Z₊(y)]` of a good scale `y`:
(a) `exp(e^{u}/3) ≥ exp(c log z / (L₂ z · L₃ z)²)`, and
(b) `z e^{1/A(y)} ≤ z + z exp((L₂ z)^κ) / √(log z)`. -/
theorem window_bounds {y T z : ℝ} (hy : P.Good y) (hT1 : P.K * y ^ 2 ≤ T)
    (hT2 : T ≤ P.K * y ^ 2 + 1) (hz1 : Real.exp (Real.exp (P.u y) * T / 3) ≤ z)
    (hz2 : z ≤ Real.exp (11 * Real.exp (P.u y) * T / 12)) :
    P.c * Real.log z / (L₂ z * L₃ z) ^ 2 ≤ Real.exp (P.u y) / 3 ∧
      z * Real.exp (1 / P.A y) ≤ z + z * Real.exp (L₂ z ^ P.κ) / Real.sqrt (Real.log z) := by
  have hy8 := hy.y_ge
  have hy0 : 0 < y := by linarith
  have hK := P.hK
  have hKy := hy.Ky2
  set U := Real.exp (P.u y) with hU
  have hU0 : 0 < U := Real.exp_pos _
  have hT0 : 0 < T := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz1
  -- `log z ∈ [U T / 3, 11 U T / 12]`
  have hlz1 : U * T / 3 ≤ Real.log z := by
    rw [Real.le_log_iff_exp_le hz0]
    exact hz1
  have hlz2 : Real.log z ≤ 11 * U * T / 12 := by
    rw [Real.log_le_iff_le_exp hz0]
    exact hz2
  have hlz0 : 0 < Real.log z := lt_of_lt_of_le (by positivity) hlz1
  -- `L₂ z ∈ [u, u + log (K y² + 1)]`
  have hu0 : 0 < P.u y := lt_of_lt_of_le (Real.sqrt_pos.mpr hy0) hy.sqrt_le
  have hL2lo : P.u y ≤ L₂ z := by
    unfold L₂
    rw [Real.le_log_iff_exp_le hlz0]
    calc Real.exp (P.u y) = U * 1 := by rw [mul_one]
      _ ≤ U * (T / 3) := by
          apply mul_le_mul_of_nonneg_left _ hU0.le
          linarith
      _ = U * T / 3 := by ring
      _ ≤ Real.log z := hlz1
  have hL2hi : L₂ z ≤ P.u y + Real.log (P.K * y ^ 2 + 1) := by
    unfold L₂
    rw [Real.log_le_iff_le_exp hlz0, Real.exp_add, Real.exp_log (by positivity)]
    calc Real.log z ≤ 11 * U * T / 12 := hlz2
      _ ≤ U * T := by nlinarith
      _ ≤ U * (P.K * y ^ 2 + 1) := mul_le_mul_of_nonneg_left hT2 hU0.le
  constructor
  · -- (a): the count
    have hL2pos : 0 < L₂ z := lt_of_lt_of_le hu0 hL2lo
    have hL3 : Real.log y / 2 ≤ L₃ z := by
      unfold L₃
      calc Real.log y / 2 = Real.log (Real.sqrt y) := (Real.log_sqrt hy0.le).symm
        _ ≤ Real.log (P.u y) := Real.log_le_log (Real.sqrt_pos.mpr hy0) hy.sqrt_le
        _ ≤ Real.log (L₂ z) := Real.log_le_log hu0 hL2lo
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
    have hprod : P.η * y / 4 ≤ L₂ z * L₃ z := by
      have h1 : P.u y * (Real.log y / 2) = P.η * y / 4 := by
        simp only [u]
        field_simp
        ring
      calc P.η * y / 4 = P.u y * (Real.log y / 2) := h1.symm
        _ ≤ L₂ z * L₃ z := mul_le_mul hL2lo hL3 (by positivity) hL2pos.le
    have hη := P.hη
    have hηy : 0 < P.η * y / 4 := by positivity
    have hsq : (P.η * y / 4) ^ 2 ≤ (L₂ z * L₃ z) ^ 2 := pow_le_pow_left₀ hηy.le hprod 2
    have hpos : 0 < (L₂ z * L₃ z) ^ 2 := lt_of_lt_of_le (by positivity) hsq
    rw [div_le_iff₀ hpos]
    have hlz3 : Real.log z ≤ U * (P.K * y ^ 2) := by
      calc Real.log z ≤ 11 * U * T / 12 := hlz2
        _ ≤ 11 * U * (P.K * y ^ 2 + 1) / 12 := by gcongr
        _ ≤ U * (P.K * y ^ 2) := by nlinarith
    have hc : P.c * P.K = P.η ^ 2 / 48 := by
      simp only [c]
      field_simp
    calc P.c * Real.log z ≤ P.c * (U * (P.K * y ^ 2)) :=
          mul_le_mul_of_nonneg_left hlz3 P.c_pos.le
      _ = (P.c * P.K) * U * y ^ 2 := by ring
      _ = U / 3 * (P.η * y / 4) ^ 2 := by rw [hc]; ring
      _ ≤ U / 3 * (L₂ z * L₃ z) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  · -- (b): the interval
    have hA1 : 1 ≤ P.logA y := hy.logA_ge
    have hApos : 0 < P.A y := Real.exp_pos _
    set a := 1 / P.A y with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := by
      rw [ha, div_le_one hApos]
      exact Real.one_le_exp (by linarith)
    have hexp : Real.exp a ≤ 1 + 2 * a := by
      have h := Real.abs_exp_sub_one_le (x := a) (by rw [abs_of_nonneg ha0]; exact ha1)
      rw [abs_of_nonneg ha0] at h
      linarith [le_abs_self (Real.exp a - 1)]
    have hsqrt : Real.sqrt (Real.log z) = Real.exp (L₂ z / 2) := by
      unfold L₂
      rw [Real.exp_half, Real.exp_log hlz0]
    have h2a : 2 * a = Real.exp (Real.log 2 - P.logA y) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), ha]
      unfold Params.A
      ring
    have hκ0 : 0 ≤ P.κ := by linarith [P.hκ0, P.hE1]
    have hL2κ : P.u y ^ P.κ ≤ L₂ z ^ P.κ := Real.rpow_le_rpow hu0.le hL2lo hκ0
    have hkey : Real.log 2 - P.logA y ≤ L₂ z ^ P.κ - L₂ z / 2 := by
      have := hy.budget
      rw [logA_eq]
      linarith
    have h2a' : 2 * a ≤ Real.exp (L₂ z ^ P.κ) / Real.sqrt (Real.log z) := by
      rw [h2a, hsqrt, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr hkey
    calc z * Real.exp a ≤ z * (1 + 2 * a) := mul_le_mul_of_nonneg_left hexp hz0.le
      _ = z + z * (2 * a) := by ring
      _ ≤ z + z * (Real.exp (L₂ z ^ P.κ) / Real.sqrt (Real.log z)) := by gcongr
      _ = z + z * Real.exp (L₂ z ^ P.κ) / Real.sqrt (Real.log z) := by ring

end Params

/-- **Improved Larsen theorem.**  Given the output of the analytic construction with the
improved parameters, for all large `x` there are at least
`exp(c log x / (log log x · log log log x)²)` Carmichael numbers in
`[x, x + x exp((log log x)^κ) / √(log x)]`, with `c = η² / (48 K) > 0` and `κ < 1`. -/
theorem improved_theorem (P : Params) (T : ℕ → ℝ)
    (hT : ∀ y : ℕ, P.K * (y : ℝ) ^ 2 ≤ T y ∧ T y ≤ P.K * (y : ℝ) ^ 2 + 1)
    (hC : ConstructionOutput P T) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (P.c * Real.log x / (L₂ x * L₃ x) ^ 2) ≤
        (carmichaelCount x (x + x * Real.exp (L₂ x ^ P.κ) / Real.sqrt (Real.log x)) : ℝ) := by
  obtain ⟨y₀, hy₀⟩ := hC
  obtain ⟨y₁, hy₁⟩ :=
    eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually P.eventually_good)
  set Y₀ := max y₀ y₁ with hY₀
  set Zm : ℕ → ℝ := fun n => Real.exp (Real.exp (P.u n) * T n / 3) with hZm_def
  set Zp : ℕ → ℝ := fun n => Real.exp (11 * Real.exp (P.u n) * T n / 12) with hZp_def
  have hgood : ∀ n : ℕ, Y₀ ≤ n → P.Good n := fun n hn => hy₁ n (le_trans (le_max_right _ _) hn)
  -- `Zm n ≥ n / 3`
  have hZm : ∀ n : ℕ, Y₀ ≤ n → (n : ℝ) / 3 ≤ Zm n := by
    intro n hn
    have hg := hgood n hn
    have hn8 : (8 : ℝ) ≤ n := hg.y_ge
    have hu0 : 0 ≤ P.u n := le_trans (Real.sqrt_nonneg _) hg.sqrt_le
    have hT1 := (hT n).1
    have hK := P.hK
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hKn : (n : ℝ) ^ 2 ≤ P.K * (n : ℝ) ^ 2 := by nlinarith
    have h1 : (n : ℝ) ≤ T n := by linarith
    have h2 : 1 ≤ Real.exp (P.u n) := Real.one_le_exp hu0
    have hT0 : 0 ≤ T n := by linarith
    have h3 : T n ≤ Real.exp (P.u n) * T n := by nlinarith
    have h4 := Real.add_one_le_exp (Real.exp (P.u n) * T n / 3)
    change (n : ℝ) / 3 ≤ Real.exp (Real.exp (P.u n) * T n / 3)
    linarith
  -- consecutive windows overlap: `Zm (n + 1) ≤ Zp n`
  have hov : ∀ n : ℕ, Y₀ ≤ n → Zm (n + 1) ≤ Zp n := by
    intro n hn
    have hg := hgood n hn
    have hovl := hg.overlap
    have hT1 := (hT n).1
    have hT2 := (hT (n + 1)).2
    push_cast at hT2
    change Real.exp (Real.exp (P.u ((n + 1 : ℕ) : ℝ)) * T (n + 1) / 3) ≤
      Real.exp (11 * Real.exp (P.u n) * T n / 12)
    apply Real.exp_le_exp.mpr
    push_cast
    have hE1 := Real.exp_pos (P.u ((n : ℝ) + 1))
    have hE0 := Real.exp_pos (P.u (n : ℝ))
    calc Real.exp (P.u ((n : ℝ) + 1)) * T (n + 1) / 3
        ≤ Real.exp (P.u ((n : ℝ) + 1)) * (P.K * ((n : ℝ) + 1) ^ 2 + 1) / 3 := by gcongr
      _ ≤ 11 * Real.exp (P.u n) * (P.K * (n : ℝ) ^ 2) / 12 := hovl
      _ ≤ 11 * Real.exp (P.u n) * T n / 12 := by gcongr
  refine eventually_atTop.mpr ⟨Zm Y₀, fun x hx => ?_⟩
  -- locate the scale `y` with `Zm y ≤ x < Zm (y + 1) ≤ Zp y`
  have hex : ∃ m : ℕ, x < Zm (Y₀ + m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (3 * x)
    refine ⟨m, ?_⟩
    have h := hZm (Y₀ + m + 1) (by omega)
    have hcast : (m : ℝ) ≤ ((Y₀ + m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ Y₀ + m + 1)
    linarith
  classical
  set m := Nat.find hex with hm_def
  have hm1 : x < Zm (Y₀ + m + 1) := Nat.find_spec hex
  have hm0 : Zm (Y₀ + m) ≤ x := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, add_zero]
      exact hx
    · have hmin := not_lt.mp (Nat.find_min hex (Nat.sub_lt h one_pos))
      rwa [show Y₀ + (m - 1) + 1 = Y₀ + m by omega] at hmin
  set y := Y₀ + m with hy_def
  have hyY : Y₀ ≤ y := Nat.le_add_right _ _
  have hg : P.Good y := hgood y hyY
  have hxZp : x ≤ Zp y := le_trans hm1.le (hov y hyY)
  have hbox := hy₀ y (le_trans (le_max_left _ _) hyY) x hm0 hxZp
  obtain ⟨ha, hb⟩ := P.window_bounds hg (hT y).1 (hT y).2 hm0 hxZp
  calc Real.exp (P.c * Real.log x / (L₂ x * L₃ x) ^ 2)
      ≤ Real.exp (Real.exp (P.u y) / 3) := Real.exp_le_exp.mpr ha
    _ ≤ (carmichaelCount x (x * Real.exp (1 / P.A y)) : ℝ) := hbox
    _ ≤ (carmichaelCount x (x + x * Real.exp (L₂ x ^ P.κ) / Real.sqrt (Real.log x)) : ℝ) := by
        exact_mod_cast carmichaelCount_mono le_rfl hb

/-- **The improved theorem implies Larsen's Theorem 1** for every `δ > 0`: the new count is
at least `exp(log x / (log log x)^{2+δ})` and the new interval is contained in
`[x, x + x / (log x)^{1/(2+δ)}]`, for all large `x`. -/
theorem larsen_theorem1_of_improved {c κ : ℝ} (hc : 0 < c) (hκ : κ < 1)
    (h : ∀ᶠ x : ℝ in atTop, Real.exp (c * Real.log x / (L₂ x * L₃ x) ^ 2) ≤
        (carmichaelCount x (x + x * Real.exp (L₂ x ^ κ) / Real.sqrt (Real.log x)) : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (Real.log x / L₂ x ^ (2 + δ)) ≤
        (carmichaelCount x (x + x / Real.log x ^ (1 / (2 + δ))) : ℝ) := by
  have e1 : ∀ᶠ t : ℝ in atTop, Real.log t ^ 2 ≤ c * t ^ δ := by
    filter_upwards [eventually_log_rpow_le_mul_rpow 2 hδ hc] with t ht
    rwa [Real.rpow_two] at ht
  have e2 := eventually_rpow_le_mul_self hκ (by positivity : 0 < δ / (2 * (2 + δ)))
  filter_upwards [h, tendsto_L₂.eventually e1, tendsto_L₂.eventually e2,
    tendsto_L₂.eventually (eventually_gt_atTop 1), eventually_gt_atTop 1]
    with x hx h1 h2 hL2 hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hL2pos : 0 < L₂ x := by linarith
  have hL3 : 0 < L₃ x := Real.log_pos hL2
  -- the count
  have hcount : Real.log x / L₂ x ^ (2 + δ) ≤ c * Real.log x / (L₂ x * L₃ x) ^ 2 := by
    have hpow : L₂ x ^ (2 + δ) = L₂ x ^ 2 * L₂ x ^ δ := by
      rw [Real.rpow_add hL2pos, Real.rpow_two]
    have hδpos : 0 < L₂ x ^ δ := Real.rpow_pos_of_pos hL2pos δ
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmain : (L₂ x * L₃ x) ^ 2 ≤ c * (L₂ x ^ 2 * L₂ x ^ δ) := by
      calc (L₂ x * L₃ x) ^ 2 = L₂ x ^ 2 * L₃ x ^ 2 := by ring
        _ ≤ L₂ x ^ 2 * (c * L₂ x ^ δ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c * (L₂ x ^ 2 * L₂ x ^ δ) := by ring
    calc Real.log x * (L₂ x * L₃ x) ^ 2 ≤ Real.log x * (c * (L₂ x ^ 2 * L₂ x ^ δ)) :=
          mul_le_mul_of_nonneg_left hmain hlx.le
      _ = c * Real.log x * (L₂ x ^ 2 * L₂ x ^ δ) := by ring
  -- the interval
  have hint : x * Real.exp (L₂ x ^ κ) / Real.sqrt (Real.log x) ≤
      x / Real.log x ^ (1 / (2 + δ)) := by
    have hsqrt : Real.sqrt (Real.log x) = Real.exp (L₂ x / 2) := by
      unfold L₂
      rw [Real.exp_half, Real.exp_log hlx]
    have hrp : Real.log x ^ (1 / (2 + δ)) = Real.exp (L₂ x * (1 / (2 + δ))) := by
      unfold L₂
      rw [Real.rpow_def_of_pos hlx]
    rw [hsqrt, hrp, mul_div_assoc, ← Real.exp_sub, div_eq_mul_inv x, ← Real.exp_neg]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    have h2δ : (2 + δ) ≠ 0 := by positivity
    have hsplit : L₂ x * (1 / (2 + δ)) + δ / (2 * (2 + δ)) * L₂ x = L₂ x / 2 := by
      field_simp
    linarith
  calc Real.exp (Real.log x / L₂ x ^ (2 + δ))
      ≤ Real.exp (c * Real.log x / (L₂ x * L₃ x) ^ 2) := Real.exp_le_exp.mpr hcount
    _ ≤ _ := hx
    _ ≤ _ := by
        exact_mod_cast carmichaelCount_mono (le_refl x)
          (by linarith : x + x * Real.exp (L₂ x ^ κ) / Real.sqrt (Real.log x) ≤
            x + x / Real.log x ^ (1 / (2 + δ)))

/-- **The new interval is genuinely shorter.**  For every `δ > 0` the ratio
`(x exp((log log x)^κ) / √(log x)) / (x / (log x)^{1/(2+δ)})` tends to `0`. -/
theorem interval_ratio_tendsto_zero {κ δ : ℝ} (hκ : κ < 1) (hδ : 0 < δ) :
    Tendsto (fun x => Real.exp (L₂ x ^ κ) / Real.sqrt (Real.log x) * Real.log x ^ (1 / (2 + δ)))
      atTop (𝓝 0) := by
  set a := δ / (4 * (2 + δ)) with ha
  have ha0 : 0 < a := by positivity
  have hlim : Tendsto (fun x => Real.exp (-(a * L₂ x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_L₂.const_mul_atTop ha0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_gt_atTop 1] with x hx1
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (Real.log_pos hx1).le _)
  · filter_upwards [tendsto_L₂.eventually (eventually_rpow_le_mul_self hκ ha0),
      eventually_gt_atTop 1] with x h2 hx1
    have hlx : 0 < Real.log x := Real.log_pos hx1
    have hsqrt : Real.sqrt (Real.log x) = Real.exp (L₂ x / 2) := by
      unfold L₂
      rw [Real.exp_half, Real.exp_log hlx]
    have hrp : Real.log x ^ (1 / (2 + δ)) = Real.exp (L₂ x * (1 / (2 + δ))) := by
      unfold L₂
      rw [Real.rpow_def_of_pos hlx]
    rw [hsqrt, hrp, ← Real.exp_sub, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h2δ : (2 + δ) ≠ 0 := by positivity
    have hsplit : L₂ x * (1 / (2 + δ)) + 2 * a * L₂ x = L₂ x / 2 := by
      rw [ha]
      field_simp
      ring
    linarith

/-- **The new count is genuinely larger.**  For every `δ > 0` the ratio of the exponents,
`(c log x / (log log x · log log log x)²) / (log x / (log log x)^{2+δ})`, tends to `∞`. -/
theorem count_ratio_tendsto_top {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun x => (c * Real.log x / (L₂ x * L₃ x) ^ 2) / (Real.log x / L₂ x ^ (2 + δ)))
      atTop atTop := by
  rw [tendsto_atTop]
  intro b
  set B := max b 1 with hB
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [tendsto_L₂.eventually (eventually_log_rpow_le_mul_rpow 2 hδ
      (by positivity : 0 < c / B)),
    tendsto_L₂.eventually (eventually_gt_atTop 1), eventually_gt_atTop 1] with x h1 hL2 hx1
  rw [Real.rpow_two] at h1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hL2pos : 0 < L₂ x := by linarith
  have hL3 : 0 < L₃ x := Real.log_pos hL2
  have hδpos : 0 < L₂ x ^ δ := Real.rpow_pos_of_pos hL2pos δ
  have hpow : L₂ x ^ (2 + δ) = L₂ x ^ 2 * L₂ x ^ δ := by
    rw [Real.rpow_add hL2pos, Real.rpow_two]
  have hratio : (c * Real.log x / (L₂ x * L₃ x) ^ 2) / (Real.log x / L₂ x ^ (2 + δ)) =
      c * L₂ x ^ δ / L₃ x ^ 2 := by
    rw [hpow]
    field_simp
  rw [hratio, le_div_iff₀ (by positivity)]
  -- `L₃² ≤ (c / B) L₂^δ`, so `b L₃² ≤ B L₃² ≤ c L₂^δ`
  have h1' : L₃ x ^ 2 ≤ c / B * L₂ x ^ δ := h1
  have hbB : b ≤ B := le_max_left _ _
  have hstep : B * L₃ x ^ 2 ≤ c * L₂ x ^ δ := by
    calc B * L₃ x ^ 2 ≤ B * (c / B * L₂ x ^ δ) := mul_le_mul_of_nonneg_left h1' hB0.le
      _ = c * L₂ x ^ δ := by field_simp
  nlinarith [sq_nonneg (L₃ x)]

/-- **Larsen's Theorem 1** (for every `δ > 0`), obtained from the improved theorem. -/
theorem larsen_theorem1 (P : Params) (T : ℕ → ℝ)
    (hT : ∀ y : ℕ, P.K * (y : ℝ) ^ 2 ≤ T y ∧ T y ≤ P.K * (y : ℝ) ^ 2 + 1)
    (hC : ConstructionOutput P T) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (Real.log x / L₂ x ^ (2 + δ)) ≤
        (carmichaelCount x (x + x / Real.log x ^ (1 / (2 + δ))) : ℝ) :=
  larsen_theorem1_of_improved P.c_pos P.hκ1 (improved_theorem P T hT hC) hδ

end CarmichaelBounds
