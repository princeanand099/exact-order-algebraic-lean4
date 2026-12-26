# External Axioms

`ExactOrderAlgebraic` introduces no custom axioms and relies on no external literature hypotheses.

The audit script `ExactOrderAlgebraic/AuditAxioms.lean` runs `#print axioms` on the following seven declarations:

- `ExactOrderAlgebraic.theorem_1_1`
- `ExactOrderAlgebraic.theorem_1_2`
- `ExactOrderAlgebraic.Schmidt.schmidt_subspace_theorem_unconditional`
- `ExactOrderAlgebraic.Schmidt.schmidt_linear_form_unconditional`
- `ExactOrderAlgebraic.Schmidt.schmidt_algebraic_approx_unconditional`
- `ExactOrderAlgebraic.Beresnevich.beresnevich_regular_system_unconditional`
- `ExactOrderAlgebraic.Beresnevich.corollary_2_3_unconditional`

Each declaration depends exclusively on Lean 4's three standard axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

Verify locally with:

```bash
sha256sum -c statement_lock.sha256
lake env lean ExactOrderAlgebraic/AuditAxioms.lean
lake comparator
```
