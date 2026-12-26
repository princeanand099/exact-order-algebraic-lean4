import Solution

/-!
# Axiom Audit

Verifies that both headline theorems (`theorem_1_1` and `theorem_1_2`) and both
foundational pillars (Schmidt's Subspace Theorem and Beresnevich's regular system
theorem) depend exclusively on the three standard Lean 4 axioms
`propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms ExactOrderAlgebraic.theorem_1_1
#print axioms ExactOrderAlgebraic.theorem_1_2
#print axioms ExactOrderAlgebraic.Schmidt.schmidt_subspace_theorem_unconditional
#print axioms ExactOrderAlgebraic.Schmidt.schmidt_linear_form_unconditional
#print axioms ExactOrderAlgebraic.Schmidt.schmidt_algebraic_approx_unconditional
#print axioms ExactOrderAlgebraic.Beresnevich.beresnevich_regular_system_unconditional
#print axioms ExactOrderAlgebraic.Beresnevich.corollary_2_3_unconditional
