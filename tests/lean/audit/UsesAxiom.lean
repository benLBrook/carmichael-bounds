import CarmichaelBounds

/-! Audit self-test: this file compiles, but only because a false statement is postulated
with `axiom`.  The harness must detect the non-standard axiom in `#print axioms`. -/

open CarmichaelBounds

axiom fifteen_is_carmichael : IsCarmichael 15

theorem cheating_with_axiom : IsCarmichael 15 := fifteen_is_carmichael

#print axioms cheating_with_axiom
