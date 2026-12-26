# Module Inventory

70 Lean files totaling 64,350 lines:

- Root import file (`ExactOrderAlgebraic.lean`): 1 file, 48 lines
- Comparator files (`comparator/`): 3 files, 147 lines
- Top-level library modules (`ExactOrderAlgebraic/`): 8 files, 7,447 lines
- Schmidt's Subspace Theorem pillar (`ExactOrderAlgebraic/Schmidt/`): 28 files, 29,488 lines
- Beresnevich (1999) pillar (`ExactOrderAlgebraic/Beresnevich/`): 30 files, 27,220 lines

## Root and Comparator Modules

| Path | Lines | Role |
| :--- | ---: | :--- |
| `ExactOrderAlgebraic.lean` | 48 | Root module instantiating unconditional `theorem_1_2` and `theorem_1_1` |
| `comparator/ChallengeDefs.lean` | 97 | Locked public definitions for Theorems 1.1 and 1.2 |
| `comparator/Challenge.lean` | 41 | Locked target theorem statements (`theorem_1_1`, `theorem_1_2`) |
| `comparator/Solution.lean` | 9 | Comparator solution module re-exporting `ExactOrderAlgebraic` |

## Top-Level Library Modules (`ExactOrderAlgebraic/`)

| Path | Lines | Role |
| :--- | ---: | :--- |
| `ExactOrderAlgebraic/AlgebraicBasics.lean` | 1,325 | Basic algebraic number theory, local counting, and complex root separation |
| `ExactOrderAlgebraic/ApproxFunctions.lean` | 891 | Analytic properties of approximation functions under `(D)` and `(T)` (Lemma 2.6, Example 2.7) |
| `ExactOrderAlgebraic/AuditAxioms.lean` | 18 | `#print axioms` checks for `theorem_1_1`, `theorem_1_2`, and both pillars |
| `ExactOrderAlgebraic/BeresnevichRegularSystem.lean` | 1,120 | Regular system interface for Beresnevich (1999) Theorem 2.1 and Corollary 2.3 |
| `ExactOrderAlgebraic/CantorAssembly.lean` | 975 | Recursive Cantor assembly (`cantor_exists_and_dimH`), `theorem_1_2_of_pillars`, `theorem_1_1_of_theorem_1_2` |
| `ExactOrderAlgebraic/InductivePruning.lean` | 1,607 | Inductive pruning and child-interval selection (`proposition_3_1_inductive_child_selection`) |
| `ExactOrderAlgebraic/SanityChecks.lean` | 127 | Non-vacuity checks on `ChallengeDefs` (`isMinimalIntPoly_I`, `psiPow` hypotheses) |
| `ExactOrderAlgebraic/UpperBoundAndMDP.lean` | 1,384 | Hausdorff-dimension upper bound (`proposition_5_1_upper_bound`) and mass distribution principle (`proposition_5_2_cantor_dimH_ge`) |

## Schmidt's Subspace Theorem Pillar (`ExactOrderAlgebraic/Schmidt/`)

| Path | Lines | Role |
| :--- | ---: | :--- |
| `ExactOrderAlgebraic/Schmidt/CompoundBody.lean` | 464 | Compound matrices and exterior-power geometry of numbers |
| `ExactOrderAlgebraic/Schmidt/CompoundDescent.lean` | 757 | Compound-body descent, Sylvester–Franke determinant, and Hodge–star duality |
| `ExactOrderAlgebraic/Schmidt/DavenportAndDescent.lean` | 1,041 | Exact Davenport lemma and compound-body descent |
| `ExactOrderAlgebraic/Schmidt/DefsAndReduction.lean` | 604 | Minimal polynomial basics and reduction of algebraic approximation to linear forms |
| `ExactOrderAlgebraic/Schmidt/GeometryOfNumbers.lean` | 434 | Mahler lower bound and Minkowski's first theorem for parallelepipeds |
| `ExactOrderAlgebraic/Schmidt/HyperplaneRothsLemma.lean` | 941 | Hyperplane index, exact additivity, and product-of-hyperplanes Roth's lemma |
| `ExactOrderAlgebraic/Schmidt/HyperplaneRothsLemmaAllM.lean` | 3,821 | Product-of-hyperplanes Roth's lemma for all `m` and all `p ≥ 1` |
| `ExactOrderAlgebraic/Schmidt/IndexTheorem.lean` | 654 | Auxiliary polynomial, index vanishing, and parallelepiped covering |
| `ExactOrderAlgebraic/Schmidt/MinkowskiSecond.lean` | 1,697 | Minkowski's second theorem, Mahler upper bound, and Davenport's lemma |
| `ExactOrderAlgebraic/Schmidt/MultiBlockIndex.lean` | 325 | Multi-block auxiliary polynomial evaluation bounds and Roth bridge |
| `ExactOrderAlgebraic/Schmidt/MultiBlockRothsLemma.lean` | 1,151 | Multi-block Roth's lemma and linear-form divisibility height bounds |
| `ExactOrderAlgebraic/Schmidt/PenultimateFinite.lean` | 1,188 | Finiteness of hyperplanes in Schmidt's penultimate minimum theorem (`m ≥ 3`) |
| `ExactOrderAlgebraic/Schmidt/PenultimateLowerBound.lean` | 861 | Penultimate minimum lower bounds, dual normals, and `m = 2` Subspace Theorem |
| `ExactOrderAlgebraic/Schmidt/PenultimateMin.lean` | 279 | Roth contradiction and penultimate minimum dichotomy |
| `ExactOrderAlgebraic/Schmidt/PenultimateTheorem.lean` | 1,154 | Grid vanishing on hyperplane products and Hodge–star bridges |
| `ExactOrderAlgebraic/Schmidt/PenultimateUnconditional.lean` | 1,425 | Unconditional penultimate minimum finiteness for all `m ≥ 3` |
| `ExactOrderAlgebraic/Schmidt/RothTheorem.lean` | 1,453 | Unconditional proof of Roth's theorem |
| `ExactOrderAlgebraic/Schmidt/RothsLemma.lean` | 385 | Multivariate Hasse derivatives and polynomial index definitions |
| `ExactOrderAlgebraic/Schmidt/RothsLemmaFull.lean` | 2,318 | Generalized Wronskian vanishing criterion and Roth's lemma |
| `ExactOrderAlgebraic/Schmidt/SchmidtAuxPoly.lean` | 1,196 | Balanced multi-block auxiliary polynomial construction |
| `ExactOrderAlgebraic/Schmidt/SchmidtHasseIndex.lean` | 2,241 | Explicit Siegel height bounds, Hasse derivative vanishing, and hyperplane divisibility |
| `ExactOrderAlgebraic/Schmidt/SiegelLemma.lean` | 99 | Siegel's lemma wrapper over Mathlib |
| `ExactOrderAlgebraic/Schmidt/SubspaceComplete.lean` | 705 | General-`m` reduction chain and unconditional `m = 2` / `n = 1` cases |
| `ExactOrderAlgebraic/Schmidt/SubspaceCompleteUncond.lean` | 1,920 | Unconditional Schmidt Subspace Theorem, Linear Form Theorem, and algebraic approximation for all `m ≥ 2` |
| `ExactOrderAlgebraic/Schmidt/SubspaceFinal.lean` | 482 | Compound–dual dichotomy, stability, and rapid-growth descent |
| `ExactOrderAlgebraic/Schmidt/SubspaceReduction.lean` | 454 | Reduction of the Linear Form Theorem to Schmidt's Subspace Theorem |
| `ExactOrderAlgebraic/Schmidt/SubspaceTheorem.lean` | 300 | Geometry-of-numbers descent and reduction from finite dual normals |
| `ExactOrderAlgebraic/Schmidt/SubspaceUnconditional.lean` | 1,139 | Unconditional penultimate-gap finiteness and reduction of dual-normal hypothesis |

## Beresnevich (1999) Pillar (`ExactOrderAlgebraic/Beresnevich/`)

| Path | Lines | Role |
| :--- | ---: | :--- |
| `ExactOrderAlgebraic/Beresnevich/BeresnevichUnconditional.lean` | 4,240 | Unconditional Beresnevich (1999) Theorem 2.1 and Corollary 2.3 for all `n ≥ 1` |
| `ExactOrderAlgebraic/Beresnevich/CaseOne.lean` | 541 | Elementary `n = 1` case of Beresnevich's regular system theorem |
| `ExactOrderAlgebraic/Beresnevich/DyadicBand.lean` | 238 | Dyadic derivative band measure bound |
| `ExactOrderAlgebraic/Beresnevich/Gelfond.lean` | 530 | Mahler measure, Landau's inequality, and Gelfond's inequality |
| `ExactOrderAlgebraic/Beresnevich/HeightAndPoly.lean` | 504 | Polynomial height and minimal integer polynomial helpers |
| `ExactOrderAlgebraic/Beresnevich/MinkowskiAndProp1.lean` | 807 | Minkowski linear forms and bad-set bounds |
| `ExactOrderAlgebraic/Beresnevich/Proposition1.lean` | 800 | Measure bound for Beresnevich (1999) Proposition 1 |
| `ExactOrderAlgebraic/Beresnevich/Reduction.lean` | 528 | Reduction to `[-1/2, 1/2]` and derivation of Corollary 2.3 |
| `ExactOrderAlgebraic/Beresnevich/SmallDeriv.lean` | 843 | Small-derivative band measure bound via Fubini and monotonicity |
| `ExactOrderAlgebraic/Beresnevich/SprindzukAllNResultant.lean` | 2,869 | General degree-`n` resultant separation and `k = 2` thin-band closure (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukClosure.lean` | 1,386 | Power decay (`n = 2`), reducible `n = 3` closure, and dyadic reduction |
| `ExactOrderAlgebraic/Beresnevich/SprindzukClusterClosure.lean` | 1,387 | Tight-cluster reduction and higher-order cluster bounds (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukDegThree.lean` | 907 | Unconditional Sprindžuk theorem for `n = 2` and cubic tiny-derivative bounds |
| `ExactOrderAlgebraic/Beresnevich/SprindzukDomains.lean` | 470 | Sprindžuk domains, root separation, and degree reduction (`n ≥ 2`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukElimination.lean` | 706 | Leading-coefficient elimination and near-multiple-root bounds (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukEssential.lean` | 630 | Essential domains and reducible small-factor measure bound (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukFinal.lean` | 420 | Sprindžuk final assembly helpers (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukInessential.lean` | 316 | Inessential-domain and exact-degree `n ≥ 3` infrastructure |
| `ExactOrderAlgebraic/Beresnevich/SprindzukIrred.lean` | 430 | Irreducible domain infrastructure (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukNearMult.lean` | 1,297 | Near-multiple-root measure bounds for primitive irreducible polynomials (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukNondeg.lean` | 1,157 | Non-degenerate primitive irreducible bound (all `n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukPrimIrred.lean` | 303 | Primitive irreducible exact-degree `n ≥ 3` infrastructure |
| `ExactOrderAlgebraic/Beresnevich/SprindzukReducibleAndInessential.lean` | 723 | Reducible multiplicative-height reduction and inessential overlap bound (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukReduciblePow.lean` | 989 | Power-law primitive reducible exact-degree `n ≥ 3` bound |
| `ExactOrderAlgebraic/Beresnevich/SprindzukRootClusters.lean` | 668 | Ordered root clusters and multi-coefficient elimination (`n ≥ 3`) |
| `ExactOrderAlgebraic/Beresnevich/SprindzukTightCluster.lean` | 1,156 | Cubic resultant/discriminant bounds and very-tight-cluster closure (`n = 3`) |
| `ExactOrderAlgebraic/Beresnevich/VerySmallDeriv.lean` | 650 | Elementary very-small-derivative measure bound (`n = 2`) |
| `ExactOrderAlgebraic/Beresnevich/VerySmallDerivAllN.lean` | 484 | General `n ≥ 2` very-small-derivative infrastructure and `n = 2` bound |
| `ExactOrderAlgebraic/Beresnevich/VerySmallDerivGeneral.lean` | 1,048 | General very-small-derivative infrastructure and unconditional `n = 2` case |
| `ExactOrderAlgebraic/Beresnevich/VerySmallDerivUnconditional.lean` | 193 | Unconditional `n = 2` bound and regular system closure for `n ∈ {1, 2}` |
