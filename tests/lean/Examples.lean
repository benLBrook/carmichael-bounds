import CarmichaelBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.DivMod

/-!
# Concrete checks of the formalized arithmetic

Every statement below is checked by Lean's kernel through the theorems of the library
(no `native_decide`).  The first block uses Larsen's construction exactly as in the paper:
primes `d k₀ + 1` with `d ∣ L`, `gcd(k₀, L) = 1` and product `≡ 1 (mod L)`.
-/

open CarmichaelBounds

/-- `561 = 3 · 11 · 17`: Larsen's construction with `k₀ = 1`, `L = 80`, `d ∈ {2, 10, 16}`. -/
theorem carmichael_561 : IsCarmichael 561 := by
  have h := larsen_product_isCarmichael (k₀ := 1) (L := 80) (S := {3, 11, 17})
    (by norm_num) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨10, by norm_num, by norm_num⟩
      · exact ⟨16, by norm_num, by norm_num⟩)
    (by decide)
  simpa using h

/-- `2821 = 7 · 13 · 31`: Larsen's construction with a nontrivial `k₀ = 3`, `L = 20`
(`d ∈ {2, 4, 10}`, `gcd(3, 20) = 1`). -/
theorem carmichael_2821 : IsCarmichael 2821 := by
  have h := larsen_product_isCarmichael (k₀ := 3) (L := 20) (S := {7, 13, 31})
    (by norm_num) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨4, by norm_num, by norm_num⟩
      · exact ⟨10, by norm_num, by norm_num⟩)
    (by decide)
  simpa using h

/-- `8911 = 7 · 19 · 67`: Larsen's construction with `k₀ = 2`, `L = 99`
(`d ∈ {3, 9, 33}`, `gcd(2, 99) = 1`). -/
theorem carmichael_8911 : IsCarmichael 8911 := by
  have h := larsen_product_isCarmichael (k₀ := 2) (L := 99) (S := {7, 19, 67})
    (by norm_num) (by norm_num) (by decide)
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨3, by norm_num, by norm_num⟩
      · exact ⟨9, by norm_num, by norm_num⟩
      · exact ⟨33, by norm_num, by norm_num⟩)
    (by decide)
  simpa using h

/-- Korselt's criterion for products of distinct primes: `1105, 1729, 2465, 6601, 41041`. -/
theorem carmichael_1105 : IsCarmichael 1105 := by
  have h := korselt_of_prod_primes (S := {5, 13, 17}) (by norm_num) (by decide) (by decide)
  simpa using h

theorem carmichael_1729 : IsCarmichael 1729 := by
  have h := korselt_of_prod_primes (S := {7, 13, 19}) (by norm_num) (by decide) (by decide)
  simpa using h

theorem carmichael_2465 : IsCarmichael 2465 := by
  have h := korselt_of_prod_primes (S := {5, 17, 29}) (by norm_num) (by decide) (by decide)
  simpa using h

theorem carmichael_6601 : IsCarmichael 6601 := by
  have h := korselt_of_prod_primes (S := {7, 23, 41}) (by norm_num) (by decide) (by decide)
  simpa using h

theorem carmichael_41041 : IsCarmichael 41041 := by
  have h := korselt_of_prod_primes (S := {7, 11, 13, 41}) (by norm_num) (by decide) (by decide)
  simpa using h

/-- The definition is not vacuous: `15` is not a Carmichael number (`15 ∤ 2^15 - 2`). -/
theorem not_carmichael_15 : ¬ IsCarmichael 15 := fun h => by
  have := h.2.2 2
  norm_num at this

set_option exponentiation.threshold 400 in
/-- `341 = 11 · 31` is a base-2 Fermat pseudoprime: `341 ∣ 2^341 - 2` ... -/
theorem fermat_pseudoprime_341 : (341 : ℤ) ∣ 2 ^ 341 - 2 := by norm_num

set_option exponentiation.threshold 400 in
/-- ... but it is not a Carmichael number: `341 ∤ 3^341 - 3`. -/
theorem not_carmichael_341 : ¬ IsCarmichael 341 := fun h => by
  have := h.2.2 3
  norm_num at this

/-- Primes are excluded. -/
theorem not_carmichael_prime : ¬ IsCarmichael 7 := fun h => h.2.1 (by norm_num)

#print axioms carmichael_561
#print axioms carmichael_2821
#print axioms carmichael_8911
#print axioms carmichael_1105
#print axioms carmichael_1729
#print axioms carmichael_2465
#print axioms carmichael_6601
#print axioms carmichael_41041
#print axioms not_carmichael_15
#print axioms fermat_pseudoprime_341
#print axioms not_carmichael_341
#print axioms not_carmichael_prime

/-- The improved bound implies Larsen's bound for every `δ > 0` (re-stated here so that the
test file depends on it). -/
example (P : Params) (T : ℕ → ℝ)
    (hT : ∀ y : ℕ, P.K * (y : ℝ) ^ 2 ≤ T y ∧ T y ≤ P.K * (y : ℝ) ^ 2 + 1)
    (hC : ConstructionOutput P T) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (Real.log x / L₂ x ^ (2 + δ)) ≤
        (carmichaelCount x (x + x / Real.log x ^ (1 / (2 + δ))) : ℝ) :=
  fun _ hδ => larsen_theorem1 P T hT hC hδ
