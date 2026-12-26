# Proof Architecture

This document traces the dependency chain from the locked public definitions in `comparator/ChallengeDefs.lean` through the core modules and both classical pillars to the headline theorems in `ExactOrderAlgebraic.lean` and `comparator/Solution.lean`.

## 1. Locked Public Definitions and Basic Theory

- **`comparator/ChallengeDefs.lean`**: Defines `IsMinimalIntPoly`, `polyHeight`, `naiveHeight`, `AlgebraicOfDegLe`, `WStar`, `EStar`, `EStarUniform`, `psiPow`, `EStarPow`, `EStarPowUniform`, `IsApproxFunc`, `HasDoubling`, `HasGeomTailDecay`, `lowerOrder`, and `dimFormula`.
- **`comparator/Challenge.lean`**: States the locked theorem signatures `ExactOrderAlgebraic.theorem_1_1` and `ExactOrderAlgebraic.theorem_1_2` (protected by `statement_lock.sha256` alongside `comparator/ChallengeDefs.lean` and `comparator.json`).
- **`ExactOrderAlgebraic/SanityChecks.lean`**: Non-vacuity checks confirming `isMinimalIntPoly_I` ($`i`$ has minimal polynomial $`X^2 + 1 \in \mathbb{Z}[X]`$) and that `psiPow n τ` satisfies `IsApproxFunc`, `HasDoubling`, and `HasGeomTailDecay n` for all $`n \ge 1`$, $`\tau > 1`$.
- **`ExactOrderAlgebraic/AlgebraicBasics.lean`**: Foundational algebraic number theory, local polynomial/root counting, and complex root separation.
- **`ExactOrderAlgebraic/ApproxFunctions.lean`**: Analytic estimates for approximation functions under `(D)` and `(T)`, including `lemma_2_6_i_lowerOrder_ge`, `lemma_2_6_i_lowerOrder_gt`, and `psiPow_lowerOrder`.

## 2. Pillar I: Schmidt's Subspace Theorem (`ExactOrderAlgebraic/Schmidt/`)

Provides the unconditional algebraic approximation corollary required to avoid too-close algebraic approximants of degree at most $`n`$ (in all dimensions $`m \ge 2`$).

1. **Reduction and geometry of numbers**
   - `Schmidt.DefsAndReduction`: Basic minimal-polynomial estimates and reduction of algebraic approximation to linear forms (`schmidt_algebraic_approx_of_linear_form`).
   - `Schmidt.GeometryOfNumbers`: `mahler_lower_bound` and `minkowski_first_theorem_parallelepiped`.
   - `Schmidt.MinkowskiSecond`: `minkowski_second_theorem_parallelepiped`, `mahler_upper_bound`, `davenport_pivot_lower_bound`, and `davenport_lemma`.
   - `Schmidt.SiegelLemma`: `siegel_lemma_int` and `siegel_lemma_int_of_bound`.
   - `Schmidt.CompoundBody` and `Schmidt.CompoundDescent`: Compound matrices (`compoundMatrix_*`), Sylvester–Franke determinant (`det_compoundMatrix_eq_det_pow`), Hodge–star duality (`compoundMatrix_hodge_eq_dualMatrix`), and `succMin_dual_le_compoundFirstMin`.
2. **Auxiliary polynomials, Hasse derivatives, and Roth's lemma**
   - `Schmidt.RothsLemma` and `Schmidt.RothsLemmaFull`: Multivariate Hasse derivatives, generalized Wronskian vanishing criterion, and `roths_lemma`.
   - `Schmidt.RothTheorem`: Unconditional proof of Roth's theorem (`roth_theorem_unconditional`).
   - `Schmidt.IndexTheorem`, `Schmidt.MultiBlockIndex`, and `Schmidt.MultiBlockRothsLemma`: Multi-block auxiliary polynomials, index vanishing, and `multi_block_roths_lemma` / `multi_block_roths_lemma_prod`.
   - `Schmidt.SchmidtAuxPoly` and `Schmidt.SchmidtHasseIndex`: Balanced multi-block auxiliary polynomial construction, explicit Siegel height bounds, and hyperplane divisibility (`eval_blockHasseDeriv_balanced_eq_zero`).
   - `Schmidt.HyperplaneRothsLemma` and `Schmidt.HyperplaneRothsLemmaAllM`: Hyperplane index theory and product-of-hyperplanes Roth's lemma for all $`m`$ and $`p \ge 1`$.
3. **Penultimate minimum theorem and closure for all $`m \ge 2`$**
   - `Schmidt.PenultimateMin`, `Schmidt.PenultimateLowerBound`, `Schmidt.PenultimateTheorem`, `Schmidt.PenultimateFinite`, and `Schmidt.PenultimateUnconditional`: Penultimate minimum dichotomy, Liouville lower bounds, unconditional $`m = 2`$ Subspace Theorem (`schmidt_subspace_theorem_dim2`), grid vanishing on products of hyperplanes, and `penultimate_min_finite_hyperplanes_nonvanishing`.
   - `Schmidt.DavenportAndDescent`: Exact Davenport lemma (`davenport_lemma_exact`) and compound-body descent.
   - `Schmidt.SubspaceReduction`, `Schmidt.SubspaceTheorem`, `Schmidt.SubspaceFinal`, `Schmidt.SubspaceComplete`, and `Schmidt.SubspaceUnconditional`: Reduction chain from the Subspace Theorem to the Linear Form Theorem (`schmidt_linear_form_of_subspace_theorem`) and penultimate-gap finiteness (`penultimate_min_finite_hyperplanes_uncond`).
   - `Schmidt.SubspaceCompleteUncond`: Closes compound-body descent (`h_norm_dual_ge3_unconditional`) and exports:
     - `ExactOrderAlgebraic.Schmidt.schmidt_subspace_theorem_unconditional`
     - `ExactOrderAlgebraic.Schmidt.schmidt_linear_form_unconditional`
     - `ExactOrderAlgebraic.Schmidt.schmidt_algebraic_approx_unconditional`

## 3. Pillar II: Beresnevich (1999) Regular System Theorem (`ExactOrderAlgebraic/Beresnevich/`)

Provides the unconditional regular system theorem (Beresnevich 1999, Theorem 2.1 / Corollary 2.3) supplying dense well-spaced algebraic numbers of degree at most $`n`$ for all $`n \ge 1`$.

1. **Elementary foundations and $`n = 1`$**
   - `Beresnevich.HeightAndPoly`: `polyHeight`, `IsMinimalIntPoly`, and `naiveHeight` helpers.
   - `Beresnevich.Gelfond`: Landau's inequality and Gelfond's inequality via finite roots of unity.
   - `Beresnevich.MinkowskiAndProp1` and `Beresnevich.Proposition1`: `minkowski_poly_deriv` and the measure bound on $`B_{n,I}(Q, \varepsilon)`$.
   - `Beresnevich.SmallDeriv` and `Beresnevich.DyadicBand`: Small-derivative band estimates and dyadic cover (`measure_deriv_dyadic_le`).
   - `Beresnevich.CaseOne`: Elementary proof for $`n = 1`$ (`beresnevich_regular_system_one`).
   - `Beresnevich.Reduction`: Reduction to $`[-1/2, 1/2]`$ (`beresnevich_regular_system_of_unit_interval`) and derivation of Corollary 2.3 (`corollary_2_3_of_regular_system`).
   - `ExactOrderAlgebraic/BeresnevichRegularSystem.lean`: Top-level regular system interface (`beresnevich_regular_system_of_very_small_deriv`, `corollary_2_3_of_very_small_deriv`).
2. **Sprindžuk measure bounds for $`n = 2`$, $`n = 3`$, and general $`n \ge 3`$**
   - `Beresnevich.VerySmallDeriv`, `Beresnevich.VerySmallDerivGeneral`, `Beresnevich.VerySmallDerivAllN`, and `Beresnevich.VerySmallDerivUnconditional`: Very-small-derivative infrastructure and unconditional $`n = 2`$ closure (`measure_very_small_deriv_two_unconditional`, `beresnevich_regular_system_two_unconditional`, `corollary_2_3_two_unconditional`).
   - `Beresnevich.SprindzukDomains`, `Beresnevich.SprindzukEssential`, `Beresnevich.SprindzukReducibleAndInessential`, `Beresnevich.SprindzukReduciblePow`, `Beresnevich.SprindzukInessential`, and `Beresnevich.SprindzukFinal`: Root separation, essential/inessential domain decomposition, and power-law bounds for reducible polynomials.
   - `Beresnevich.SprindzukIrred`, `Beresnevich.SprindzukPrimIrred`, `Beresnevich.SprindzukNondeg`, `Beresnevich.SprindzukElimination`, `Beresnevich.SprindzukNearMult`, `Beresnevich.SprindzukRootClusters`, and `Beresnevich.SprindzukClusterClosure`: Primitive irreducible bounds, non-degenerate case, leading-coefficient elimination, near-multiple-root dyadic covers, and ordered root-cluster bounds.
   - `Beresnevich.SprindzukClosure`, `Beresnevich.SprindzukDegThree`, `Beresnevich.SprindzukTightCluster`, and `Beresnevich.SprindzukAllNResultant`: Unconditional $`n = 2`$ and tight-cluster closures plus general degree-$`n`$ resultant/discriminant separation (`deg_n_resultant_upper_bound`, `deg_n_discriminant_k2_lower_bound`).
   - `Beresnevich.BeresnevichUnconditional`: Closes the very-small-derivative bound for all $`n \ge 2`$ and exports:
     - `ExactOrderAlgebraic.Beresnevich.measure_very_small_deriv_all_n_unconditional`
     - `ExactOrderAlgebraic.Beresnevich.beresnevich_regular_system_unconditional`
     - `ExactOrderAlgebraic.Beresnevich.corollary_2_3_unconditional`

## 4. Cantor Construction and Final Assembly

- **`ExactOrderAlgebraic/InductivePruning.lean`**: Acyclic parameter selection, forbidden balls around algebraic numbers of lower height, and inductive child-interval selection (`proposition_3_1_inductive_child_selection`).
- **`ExactOrderAlgebraic/UpperBoundAndMDP.lean`**: Upper bound on Hausdorff dimension (`proposition_5_1_upper_bound`), compactness and non-emptiness of the Cantor set (`cantorSet_isCompact`, `cantorSet_nonempty`), and mass distribution principle lower bound (`proposition_5_2_cantor_dimH_ge`).
- **`ExactOrderAlgebraic/CantorAssembly.lean`**: Recursive Cantor tree assembly (`cantor_exists_and_dimH`), conditional assembly of Theorem 1.2 from both pillars (`theorem_1_2_of_pillars`), and specialization to Theorem 1.1 (`theorem_1_1_of_theorem_1_2`).
- **`ExactOrderAlgebraic.lean`**: Imports `CantorAssembly`, `Schmidt.SubspaceCompleteUncond`, and `Beresnevich.BeresnevichUnconditional`, instantiating `theorem_1_2` and `theorem_1_1` unconditionally.
- **`comparator/Solution.lean`**: Re-exports `ExactOrderAlgebraic.theorem_1_1` and `ExactOrderAlgebraic.theorem_1_2` for `lake comparator` verification against `comparator/Challenge.lean`.
