import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Public Definitions for Exact Approximation Order by Algebraic Numbers

Formalization of the public definitions from Prince Anand,
*Hausdorff Dimension and Exact Approximation Order by Algebraic Numbers* (Sections 1.1 and 2).
-/

open scoped Polynomial ENNReal

namespace ExactOrderAlgebraic

/-- `IsMinimalIntPoly α P` asserts that `P ∈ ℤ[X]` is the minimal defining polynomial of
`α ∈ ℂ` over `ℤ`: primitive (coprime coefficients), irreducible over `ℤ`, positive leading
coefficient, and vanishing at `α`. -/
def IsMinimalIntPoly (α : ℂ) (P : ℤ[X]) : Prop :=
  P.IsPrimitive ∧ Irreducible P ∧ 0 < P.leadingCoeff ∧ Polynomial.aeval α P = 0

/-- The naive height `H(P) := max_j |a_j|` of an integer polynomial `P ∈ ℤ[X]`. -/
def polyHeight (P : ℤ[X]) : ℕ :=
  P.support.sup fun j => (P.coeff j).natAbs

/-- The naive height `H(α)` of an algebraic number `α ∈ ℂ`, defined as the maximum of the
absolute values of the coefficients of its minimal defining polynomial over `ℤ` with coprime
coefficients and positive leading term. Returns `0` if `α` is transcendental; always guard
with `IsAlgebraic ℚ α`. -/
noncomputable def naiveHeight (α : ℂ) : ℕ := by
  classical
  exact if h : ∃ P : ℤ[X], IsMinimalIntPoly α P then polyHeight h.choose else 0

/-- The set of complex algebraic numbers `α ∈ ℚ̄ ⊂ ℂ` of degree at most `n` over `ℚ`. -/
def AlgebraicOfDegLe (n : ℕ) : Set ℂ :=
  {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n}

/-- The set `W_n^*(Ψ)` of real numbers `ξ` for which `|ξ - α| ≤ Ψ(H(α))` admits infinitely
many solutions in algebraic numbers `α ∈ ℚ̄` of degree at most `n`. -/
def WStar (n : ℕ) (Ψ : ℝ → ℝ) : Set ℝ :=
  {ξ : ℝ | Set.Infinite {α ∈ AlgebraicOfDegLe n | ‖(ξ : ℂ) - α‖ ≤ Ψ (naiveHeight α)}}

/-- The set `ℰ_n^*(Ψ)` (eq. (1.2)) of real numbers of exact approximation order `Ψ`
(up to a multiplicative constant) by algebraic numbers of degree at most `n`. -/
def EStar (n : ℕ) (Ψ : ℝ → ℝ) : Set ℝ :=
  {ξ : ℝ | ξ ∈ WStar n Ψ ∧
    ∃ c : ℝ, 0 < c ∧ ∀ α ∈ AlgebraicOfDegLe n, c * Ψ (naiveHeight α) ≤ ‖(ξ : ℂ) - α‖}

/-- The uniform subset `ℰ_n^*(Ψ; c)` with a fixed lower-bound constant `c > 0`. -/
def EStarUniform (n : ℕ) (Ψ : ℝ → ℝ) (c : ℝ) : Set ℝ :=
  {ξ ∈ EStar n Ψ | ∀ α ∈ AlgebraicOfDegLe n, c * Ψ (naiveHeight α) ≤ ‖(ξ : ℂ) - α‖}

/-- The power approximation function `Ψ_τ(H) = H^{-τ(n+1)}`. -/
noncomputable def psiPow (n : ℕ) (τ : ℝ) (H : ℝ) : ℝ :=
  H ^ (-(τ * ((n : ℝ) + 1)))

/-- Abbreviation `ℰ_n^*(τ) := ℰ_n^*(Ψ_τ)`. -/
def EStarPow (n : ℕ) (τ : ℝ) : Set ℝ :=
  EStar n (psiPow n τ)

/-- Abbreviation `ℰ_n^*(τ; c) := ℰ_n^*(Ψ_τ; c)`. -/
def EStarPowUniform (n : ℕ) (τ : ℝ) (c : ℝ) : Set ℝ :=
  EStarUniform n (psiPow n τ) c

/-- Regularity hypothesis: `Ψ : [1, ∞) → (0, ∞)` is positive and non-increasing on `[1, ∞)`. -/
def IsApproxFunc (Ψ : ℝ → ℝ) : Prop :=
  (∀ H : ℝ, 1 ≤ H → 0 < Ψ H) ∧ AntitoneOn Ψ (Set.Ici 1)

/-- Condition `(D)` (Doubling): there exists `D ≥ 1` such that `Ψ(H / 2) ≤ D * Ψ(H)` for
all `H ≥ 2`. -/
def HasDoubling (Ψ : ℝ → ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ H : ℝ, 2 ≤ H → Ψ (H / 2) ≤ D * Ψ H

/-- Condition `(T)` (Uniform geometric tail decay, eq. (1.3)): there exists `A > 0` such that
`∑_{r=0}^∞ 2^{r(n+1)} Ψ(2^r H) ≤ A * Ψ(H)` for all `H ≥ 1`. -/
def HasGeomTailDecay (n : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ H : ℝ, 1 ≤ H →
    Summable (fun r : ℕ => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ∧
    (∑' r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ≤ A * Ψ H

/-- The lower order at infinity of `1 / Ψ`:
`λ(Ψ) := liminf_{H → ∞} (-log Ψ(H) / log H) ∈ EReal`. -/
noncomputable def lowerOrder (Ψ : ℝ → ℝ) : EReal :=
  Filter.liminf (fun H : ℝ => ((-Real.log (Ψ H) / Real.log H : ℝ) : EReal)) Filter.atTop

/-- The Hausdorff dimension formula `(n + 1) / λ(Ψ) ∈ ℝ≥0∞`, obeying `(n + 1) / ∞ = 0`. -/
noncomputable def dimFormula (n : ℕ) (Ψ : ℝ → ℝ) : ℝ≥0∞ :=
  ((n + 1 : ℕ) : ℝ≥0∞) / (lowerOrder Ψ).toENNReal

end ExactOrderAlgebraic
