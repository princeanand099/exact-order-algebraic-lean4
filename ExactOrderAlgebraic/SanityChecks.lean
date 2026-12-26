import ChallengeDefs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-Vacuity Sanity Checks

Verifies that the locked definitions in `ChallengeDefs.lean` are non-vacuous and behave
as expected on concrete nontrivial witnesses:
1. `Complex.I` has minimal defining polynomial `X^2 + 1 ∈ ℤ[X]`.
2. `psiPow n τ` satisfies `IsApproxFunc`, `HasDoubling`, and `HasGeomTailDecay n`
   for every `n ≥ 1` and `τ > 1`.
-/

open scoped Polynomial

namespace ExactOrderAlgebraic

lemma isApproxFunc_psiPow (n : ℕ) (τ : ℝ) (hτ : 1 < τ) :
    IsApproxFunc (psiPow n τ) := by
  have hexp : 0 < τ * ((n : ℝ) + 1) := by positivity
  refine ⟨fun H hH => Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  intro x hx y hy hxy
  simp only [psiPow]
  exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by linarith)

lemma hasDoubling_psiPow (n : ℕ) (τ : ℝ) (hτ : 1 < τ) :
    HasDoubling (psiPow n τ) := by
  have hexp : 0 < τ * ((n : ℝ) + 1) := by positivity
  refine ⟨(2 : ℝ) ^ (τ * ((n : ℝ) + 1)), ?_, ?_⟩
  · exact Real.one_le_rpow (by norm_num) (le_of_lt hexp)
  · intro H hH
    simp only [psiPow]
    rw [Real.div_rpow (by linarith) (by norm_num),
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]

lemma hasGeomTailDecay_psiPow (n : ℕ) (τ : ℝ) (hτ : 1 < τ) :
    HasGeomTailDecay n (psiPow n τ) := by
  let q : ℝ := (2 : ℝ) ^ (-((τ - 1) * ((n : ℝ) + 1)))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt_one : q < 1 := by
    have hneg : -((τ - 1) * ((n : ℝ) + 1)) < 0 := by nlinarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
  have hA_pos : 0 < (1 - q)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨(1 - q)⁻¹, hA_pos, fun H hH => ?_⟩
  have hterm : ∀ r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * psiPow n τ ((2 : ℝ) ^ r * H) =
      psiPow n τ H * q ^ r := by
    intro r
    simp only [psiPow, q]
    rw [Real.mul_rpow (by positivity) (by linarith),
        ← Real.rpow_natCast (2 : ℝ) (r * (n + 1)),
        ← Real.rpow_natCast (2 : ℝ) r,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-((τ - 1) * ((n : ℝ) + 1)))) r,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (_ ^ _) (H ^ _)]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  refine ⟨(summable_geometric_of_lt_one (le_of_lt hq_pos) hq_lt_one).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hq_pos) hq_lt_one, mul_comm]

lemma isMinimalIntPoly_I : IsMinimalIntPoly Complex.I (Polynomial.X ^ 2 + 1) := by
  have hdeg : (Polynomial.X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
    compute_degree!
  have hlc : (Polynomial.X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_one]
    simp
  have hmonic : (Polynomial.X ^ 2 + 1 : ℤ[X]).Monic := hlc
  have hne0 : (Polynomial.X ^ 2 + 1 : ℤ[X]) ≠ 0 := hmonic.ne_zero
  refine ⟨hmonic.isPrimitive, ?_, by rw [hlc]; norm_num, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hne0 hab
      have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hne0 hab
      have hdeg_ab : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have hlc_ab : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hlc]
      rcases Nat.lt_trichotomy a.natDegree 1 with ha | ha | ha
      · left
        have ha0' : a.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0'] at hlc_ab ⊢
        simp only [Polynomial.leadingCoeff_C] at hlc_ab
        exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C b.leadingCoeff, by
          rw [← Polynomial.C_mul, hlc_ab, map_one]⟩
      · exfalso
        have hlc_u : a.leadingCoeff = 1 ∨ a.leadingCoeff = -1 :=
          Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc_ab |>.imp And.left And.left
        have h1 : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            simp [Polynomial.leadingCoeff, ha]
          · have hk : a.natDegree < k + 2 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, Polynomial.coeff_add,
                Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            simp
        let r : ℤ := -(a.leadingCoeff * a.coeff 0)
        have har : a.eval r = 0 := by
          rw [h1]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          rcases hlc_u with h | h <;> rw [h] <;> ring
        have hr2 : r ^ 2 + 1 = 0 := by
          have := congrArg (Polynomial.eval r) hab
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_mul, har, zero_mul] at this
          exact this
        nlinarith [sq_nonneg r]
      · right
        have hb0' : b.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0'] at hlc_ab ⊢
        simp only [Polynomial.leadingCoeff_C] at hlc_ab
        exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C a.leadingCoeff, by
          rw [← Polynomial.C_mul, mul_comm, hlc_ab, map_one]⟩
  · simp [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one, Complex.I_sq]

end ExactOrderAlgebraic
