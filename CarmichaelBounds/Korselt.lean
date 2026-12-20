import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Squarefree

/-!
# Korselt's criterion and the arithmetic core of Larsen's construction

D. Larsen, *Bertrand's Postulate for Carmichael Numbers* (IMRN 2023, arXiv:2111.06963), builds
Carmichael numbers as products `Π` of distinct primes of the form `d k₀ + 1` with `d ∣ L`,
`gcd(k₀, L) = 1` and `Π ≡ 1 (mod L)` (last paragraphs of §2 and §4 of the paper).  This file
proves, with no hypotheses left open, that every such product is a Carmichael number.
-/

namespace CarmichaelBounds

/-- A Carmichael number: a composite `n > 1` such that `n ∣ a ^ n - a` for every integer `a`. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℤ, (n : ℤ) ∣ a ^ n - a

/-- Fermat step of Korselt's criterion: if `p` is prime and `p - 1 ∣ n - 1`, then
`p ∣ a ^ n - a` for every integer `a`. -/
theorem prime_dvd_pow_sub_self {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (h : p - 1 ∣ n - 1)
    (a : ℤ) : (p : ℤ) ∣ a ^ n - a := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  rcases eq_or_ne (a : ZMod p) 0 with ha | ha
  · rw [ha, zero_pow (by omega)]
  · obtain ⟨t, ht⟩ := h
    have h1 : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    calc (a : ZMod p) ^ n = (a : ZMod p) ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
      _ = (a : ZMod p) ^ (n - 1) * a := pow_succ _ _
      _ = ((a : ZMod p) ^ (p - 1)) ^ t * a := by rw [ht, pow_mul]
      _ = a := by rw [h1, one_pow, one_mul]

/-- A product of distinct primes divides `a ^ n - a` as soon as `p - 1 ∣ n - 1` for each of
its prime factors `p`. -/
theorem prod_dvd_pow_sub_self {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ p ∈ S, p - 1 ∣ n - 1) (a : ℤ) : ((∏ p ∈ S, p : ℕ) : ℤ) ∣ a ^ n - a := by
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · intro p hp
    exact prime_dvd_pow_sub_self (hS p hp) hn (h p hp) a

/-- **Korselt's criterion** (the direction used by Larsen) for a product of at least two
distinct primes. -/
theorem korselt_of_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card)
    (h : ∀ p ∈ S, p - 1 ∣ (∏ q ∈ S, q) - 1) : IsCarmichael (∏ q ∈ S, q) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hpn : p ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem (fun r => r) hp
  have hqn : q ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem (fun r => r) hq
  have hn0 : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (hS r hr).ne_zero
  have hn1 : 1 < ∏ r ∈ S, r :=
    lt_of_lt_of_le (hS p hp).one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
  refine ⟨hn1, fun hprime => ?_, fun a => prod_dvd_pow_sub_self hS hn1.le h a⟩
  have h1 : p = ∏ r ∈ S, r := (Nat.prime_dvd_prime_iff_eq (hS p hp) hprime).mp hpn
  have h2 : q = ∏ r ∈ S, r := (Nat.prime_dvd_prime_iff_eq (hS q hq) hprime).mp hqn
  exact hpq (h1.trans h2.symm)

/-- **Korselt's criterion** (sufficiency), classical form: a squarefree composite `n` with
`p - 1 ∣ n - 1` for every prime `p ∣ n` is a Carmichael number. -/
theorem korselt {n : ℕ} (hn1 : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p, p.Prime → p ∣ n → p - 1 ∣ n - 1) : IsCarmichael n := by
  refine ⟨hn1, hnp, fun a => ?_⟩
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have key := prod_dvd_pow_sub_self (S := n.primeFactors)
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hn1.le
    (fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) a
  rwa [hprod] at key

/-- **The Carmichael numbers of Larsen's construction.**  Let `gcd(k₀, L) = 1` and let `S` be a
set of at least two primes, each of the form `d * k₀ + 1` with `d ∣ L`.  If `∏ S ≡ 1 (mod L)`,
then `∏ S` is a Carmichael number.  (Larsen, end of §4: "Each prime factor of `Π` looks like
`d k₀ + 1` for some `d ∣ L`.  It follows that `p - 1 ∣ Π - 1` for every `p ∣ Π`".) -/
theorem larsen_product_isCarmichael {k₀ L : ℕ} (hcop : Nat.Coprime k₀ L) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hcard : 2 ≤ S.card)
    (hform : ∀ q ∈ S, ∃ d, d ∣ L ∧ q = d * k₀ + 1)
    (hL : (∏ q ∈ S, q) ≡ 1 [MOD L]) : IsCarmichael (∏ q ∈ S, q) := by
  -- every prime factor is `≡ 1 (mod k₀)`, hence so is the product
  have hk : (∏ q ∈ S, q) ≡ 1 [MOD k₀] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_one]
    apply Finset.prod_eq_one
    intro q hq
    obtain ⟨d, -, hqd⟩ := hform q hq
    rw [hqd]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  -- Chinese remainder theorem: `Π ≡ 1 (mod k₀ L)`
  have hkL : (∏ q ∈ S, q) ≡ 1 [MOD k₀ * L] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hk, hL⟩
  have hn1 : 1 ≤ ∏ q ∈ S, q :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r hr => (hS r hr).ne_zero)
  have hdvd : k₀ * L ∣ (∏ q ∈ S, q) - 1 := (Nat.modEq_iff_dvd' hn1).mp hkL.symm
  apply korselt_of_prod_primes hS hcard
  intro q hq
  obtain ⟨d, hdL, hqd⟩ := hform q hq
  rw [hqd, Nat.add_sub_cancel]
  calc d * k₀ ∣ L * k₀ := mul_dvd_mul_right hdL k₀
    _ = k₀ * L := mul_comm L k₀
    _ ∣ (∏ q ∈ S, q) - 1 := hdvd

end CarmichaelBounds
