import CarmichaelBounds

/-!
# Axiom audit

`#print axioms` lists every axiom a theorem depends on.  A complete, `sorry`-free proof in
Lean + Mathlib uses only `propext`, `Classical.choice` and `Quot.sound`; a `sorry` would show
up as `sorryAx` and an unproved assumption smuggled in with `axiom` would show up by name.
The test harness parses this output.
-/

open CarmichaelBounds

-- arithmetic core (Korselt, Larsen's product construction)
#print axioms prime_dvd_pow_sub_self
#print axioms korselt
#print axioms korselt_of_prod_primes
#print axioms larsen_product_isCarmichael
-- Theorem 3′ (relaxed modulus condition)
#print axioms error_term_le
#print axioms error_term_small
#print axioms paper_condition_implies_new
#print axioms upsilon_admissible
-- admissibility of the improved parameters
#print axioms key_asymp
#print axioms Params.eventually_one_le_logA
#print axioms Params.eventually_interval_budget
#print axioms Params.eventually_threshold
#print axioms Params.window_scale
#print axioms Params.W_div_V
#print axioms Params.lemma4_bound
#print axioms Params.eventually_logΦ_le
#print axioms Params.eventually_VW_le
#print axioms Params.eventually_log_2WlogY_le
#print axioms Params.eventually_overlap
#print axioms Params.eventually_pigeonhole
#print axioms Params.eventually_sizes
#print axioms Params.eventually_theorem4_hyps
#print axioms Params.eventually_final_count
-- the improved theorem and the comparison with Larsen's Theorem 1
#print axioms Params.window_bounds
#print axioms improved_theorem
#print axioms larsen_theorem1_of_improved
#print axioms larsen_theorem1
#print axioms interval_ratio_tendsto_zero
#print axioms count_ratio_tendsto_top
