import ChallengeDefs

/-!
# Headline Theorems 1.1 and 1.2

Locked statements of Theorems 1.1 and 1.2 from Prince Anand,
*Hausdorff Dimension and Exact Approximation Order by Algebraic Numbers*.
-/

open scoped ENNReal

namespace ExactOrderAlgebraic

/-- **Theorem 1.1** (Resolution of Bugeaud's Problem 9.11):
Let `n ≥ 1` be an integer and let `τ > 1` be a real number. Then there exists a constant
`c_* = c_*(n, τ) > 0` such that
`dim_H ℰ_n^*(τ; c_*) = dim_H ℰ_n^*(τ) = 1 / τ`.
In particular, `ℰ_n^*(τ)` is non-empty and consists entirely of transcendental numbers. -/
theorem theorem_1_1 (n : ℕ) (hn : 1 ≤ n) (τ : ℝ) (hτ : 1 < τ) :
    ∃ c_star : ℝ, 0 < c_star ∧
      dimH (EStarPowUniform n τ c_star) = ENNReal.ofReal (1 / τ) ∧
      dimH (EStarPow n τ) = ENNReal.ofReal (1 / τ) ∧
      (EStarPow n τ).Nonempty ∧
      ∀ ξ ∈ EStarPow n τ, Transcendental ℚ ξ := by
  sorry

/-- **Theorem 1.2** (General approximation functions):
Let `n ≥ 1` be an integer and let `Ψ : [1, ∞) → (0, ∞)` be a non-increasing function
satisfying `(D)` and `(T)`. Then there exists a constant `c_* = c_*(n, Ψ) > 0` such that
`ℰ_n^*(Ψ; c_*)` is non-empty, every element of `ℰ_n^*(Ψ)` is transcendental, and
`dim_H ℰ_n^*(Ψ; c_*) = dim_H ℰ_n^*(Ψ) = (n + 1) / λ(Ψ)`. -/
theorem theorem_1_2 (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ → ℝ)
    (hΨ : IsApproxFunc Ψ) (hD : HasDoubling Ψ) (hT : HasGeomTailDecay n Ψ) :
    ∃ c_star : ℝ, 0 < c_star ∧
      (EStarUniform n Ψ c_star).Nonempty ∧
      (∀ ξ ∈ EStar n Ψ, Transcendental ℚ ξ) ∧
      dimH (EStarUniform n Ψ c_star) = dimFormula n Ψ ∧
      dimH (EStar n Ψ) = dimFormula n Ψ := by
  sorry

end ExactOrderAlgebraic
