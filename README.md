# Hausdorff Dimension and Exact Approximation Order by Algebraic Numbers

Prince Anand · December 2026

This repository contains the Lean 4 formalization of Prince Anand's manuscript *Hausdorff Dimension and Exact Approximation Order by Algebraic Numbers*, resolving Bugeaud's Problem 9.11.

For an integer $`n \ge 1`$, let $`\mathcal{A}_n`$ denote the set of complex algebraic numbers of degree at most $`n`$ over $`\mathbb{Q}`$, and for $`\alpha \in \mathcal{A}_n`$ let $`H(\alpha)`$ denote its naive height (the maximum absolute value of the coefficients of its primitive irreducible defining polynomial in $`\mathbb{Z}[X]`$ with positive leading coefficient). Given a non-increasing function $`\Psi : [1, \infty) \to (0, \infty)`$, define

$$
W_n^*(\Psi) = \bigl\{\xi \in \mathbb{R} : |\xi - \alpha| \le \Psi(H(\alpha)) \text{ for infinitely many } \alpha \in \mathcal{A}_n\bigr\},
$$

the exact approximation set

$$
\mathcal{E}_n^*(\Psi) = \bigl\{\xi \in W_n^*(\Psi) : \exists\, c > 0,\ \forall\, \alpha \in \mathcal{A}_n,\ |\xi - \alpha| \ge c\,\Psi(H(\alpha))\bigr\},
$$

and its uniform subset

$$
\mathcal{E}_n^*(\Psi; c) = \bigl\{\xi \in \mathcal{E}_n^*(\Psi) : \forall\, \alpha \in \mathcal{A}_n,\ |\xi - \alpha| \ge c\,\Psi(H(\alpha))\bigr\}.
$$

## Main Theorems

### Theorem 1.1 (Resolution of Bugeaud's Problem 9.11)

For $`n \ge 1`$ and $`\tau > 1`$, put $`\Psi_\tau(H) = H^{-\tau(n+1)}`$, $`\mathcal{E}_n^*(\tau) = \mathcal{E}_n^*(\Psi_\tau)`$, and $`\mathcal{E}_n^*(\tau; c) = \mathcal{E}_n^*(\Psi_\tau; c)`$. Then there exists $`c_* = c_*(n, \tau) > 0`$ such that

$$
\dim_{\mathrm{H}} \mathcal{E}_n^*(\tau; c_*) = \dim_{\mathrm{H}} \mathcal{E}_n^*(\tau) = \frac{1}{\tau}.
$$

In particular, $`\mathcal{E}_n^*(\tau)`$ is non-empty and every element of $`\mathcal{E}_n^*(\tau)`$ is transcendental over $`\mathbb{Q}`$.

### Theorem 1.2 (General Approximation Functions)

Let $`n \ge 1`$ be an integer and let $`\Psi : [1, \infty) \to (0, \infty)`$ be non-increasing and satisfy:

- **Doubling** $`\mathrm{(D)}`$: there exists $`D \ge 1`$ such that $`\Psi(H/2) \le D\,\Psi(H)`$ for all $`H \ge 2`$.
- **Uniform geometric tail decay** $`\mathrm{(T)}`$: there exists $`A > 0`$ such that for all $`H \ge 1`$,

$$
\sum_{r=0}^{\infty} 2^{r(n+1)} \Psi(2^r H) \le A\,\Psi(H).
$$

Let the lower order at infinity of $`1/\Psi`$ be

$$
\lambda(\Psi) = \liminf_{H \to \infty} \frac{-\log \Psi(H)}{\log H} \in [-\infty, +\infty],
$$

with the convention $`(n + 1) / \infty = 0`$. Then there exists $`c_* = c_*(n, \Psi) > 0`$ such that $`\mathcal{E}_n^*(\Psi; c_*)`$ is non-empty, every element of $`\mathcal{E}_n^*(\Psi)`$ is transcendental over $`\mathbb{Q}`$, and

$$
\dim_{\mathrm{H}} \mathcal{E}_n^*(\Psi; c_*) = \dim_{\mathrm{H}} \mathcal{E}_n^*(\Psi) = \frac{n + 1}{\lambda(\Psi)}.
$$

## Lean Formalization

The Lean 4 development is pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned to `v4.35.0` in `lakefile.toml`. Both headline theorems are proved unconditionally using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Public definitions ($`\mathcal{A}_n`$, $`H(\alpha)`$, $`W_n^*(\Psi)`$, $`\mathcal{E}_n^*(\Psi)`$, $`\mathrm{(D)}`$, $`\mathrm{(T)}`$, $`\lambda(\Psi)`$) | `IsMinimalIntPoly`, `naiveHeight`, `AlgebraicOfDegLe`, `WStar`, `EStar`, `EStarUniform`, `HasDoubling`, `HasGeomTailDecay`, `lowerOrder`, `dimFormula` | `comparator/ChallengeDefs.lean` |
| Theorem 1.1 | `ExactOrderAlgebraic.theorem_1_1` | `ExactOrderAlgebraic.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean` |
| Theorem 1.2 | `ExactOrderAlgebraic.theorem_1_2` | `ExactOrderAlgebraic.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean` |
| Schmidt's Subspace Theorem ($`m \ge 2`$) | `ExactOrderAlgebraic.Schmidt.schmidt_subspace_theorem_unconditional`, `schmidt_linear_form_unconditional`, `schmidt_algebraic_approx_unconditional` | `ExactOrderAlgebraic/Schmidt/SubspaceCompleteUncond.lean` |
| Beresnevich (1999) Theorem 2.1 & Corollary 2.3 ($`n \ge 1`$) | `ExactOrderAlgebraic.Beresnevich.beresnevich_regular_system_unconditional`, `corollary_2_3_unconditional` | `ExactOrderAlgebraic/Beresnevich/BeresnevichUnconditional.lean` |
| Core Cantor construction & dimension bounds | `proposition_3_1_inductive_child_selection`, `proposition_5_1_upper_bound`, `proposition_5_2_cantor_dimH_ge`, `cantor_exists_and_dimH` | `ExactOrderAlgebraic/InductivePruning.lean`, `UpperBoundAndMDP.lean`, `CantorAssembly.lean` |

### Architecture Overview

The repository contains 70 Lean files totaling 64,350 lines:

1. **Core Cantor and Hausdorff-dimension construction** (`ExactOrderAlgebraic/`, 8 top-level files including `AuditAxioms.lean` and `SanityChecks.lean`): algebraic-number basics and complex root separation (`AlgebraicBasics.lean`), analytic properties of approximation functions (`ApproxFunctions.lean`), the regular-system interface (`BeresnevichRegularSystem.lean`), inductive child-interval selection and pruning (`InductivePruning.lean`), Hausdorff-dimension upper bound and mass distribution principle (`UpperBoundAndMDP.lean`), and recursive Cantor assembly proving Theorems 1.2 and 1.1 from the two pillars (`CantorAssembly.lean`).
2. **Schmidt's Subspace Theorem pillar** (`ExactOrderAlgebraic/Schmidt/`, 28 files): geometry of numbers (Minkowski's first and second theorems, Mahler bounds, Davenport's lemma), Siegel's lemma, multivariate Hasse derivatives and index theory, Roth's lemma and Roth's theorem, compound bodies and Hodge–star duality, the penultimate minimum theorem, and the unconditional Subspace Theorem, Linear Form Theorem, and algebraic approximation corollary for all $`m \ge 2`$.
3. **Beresnevich (1999) pillar** (`ExactOrderAlgebraic/Beresnevich/`, 30 files): polynomial height and minimal integer polynomials, Mahler measure and Gelfond's inequality, Minkowski linear forms and Proposition 1, small-derivative and dyadic-band measure bounds, elementary $`n = 1`$ closure, Sprindžuk's theorem for $`n = 2`$, $`n = 3`$, and general $`n \ge 3`$ (reducible, inessential, non-degenerate irreducible, near-multiple-root, and resultant/cluster bounds), establishing Beresnevich (1999) Theorem 2.1 and Corollary 2.3 unconditionally for all $`n \ge 1`$.

## Verification and Build

To build the library, verify statement locks, audit axioms, and run `comparator`:

```bash
sha256sum -c statement_lock.sha256
lake build ChallengeDefs Challenge ExactOrderAlgebraic Solution
lake env lean ExactOrderAlgebraic/AuditAxioms.lean
lake comparator
```

To run `comparator` with NanoDa enabled:

```bash
python3 -c 'import json; cfg = json.load(open("comparator.json")); cfg["enable_nanoda"] = True; json.dump(cfg, open("/tmp/comparator_nanoda.json", "w"), indent=2)'
lake comparator --config /tmp/comparator_nanoda.json
```

For full multi-kernel verification in GitHub Actions, trigger the `Lean Action CI` workflow with `full_verify: true` (and optionally `paranoid: true`).

## License

Apache License 2.0. See `LICENSE`.
