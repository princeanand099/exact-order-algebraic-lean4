import ExactOrderAlgebraic.Beresnevich.SprindzukClosure
import ExactOrderAlgebraic.BeresnevichRegularSystem
import Mathlib.Tactic

/-!
# Unconditional Very-Small-Derivative Bound (`n = 2`) & Regular System Closure (`n ∈ {1, 2}`)

This module imports the already-built `ExactOrderAlgebraic.Beresnevich.SprindzukClosure` and
`ExactOrderAlgebraic.BeresnevichRegularSystem` and proves:

1. **`measure_very_small_deriv_of_pow_le_eta`**: converts any power-law bound
   `≤ ENNReal.ofReal (C * Q ^ (-δ))` (`δ > 0`) into `≤ ENNReal.ofReal η` for all `Q ≥ Q₀`.
2. **`measure_very_small_deriv_two_unconditional`**: the exact target power-law theorem at `n = 2`
   (with explicit `δ = 1 / 2`), completely unconditional (and valid for all `a < b`).
3. **`beresnevich_regular_system_two_unconditional`**: **Theorem 2.1 (Beresnevich 1999, Theorem 3)**
   for `n = 2`, completely unconditional (0 hypotheses, 0 `sorry`, 0 custom axioms).
4. **`corollary_2_3_two_unconditional`**: **Corollary 2.3** for `n = 2`, completely unconditional.
5. **`beresnevich_regular_system_unconditional_le_two`** and
   **`corollary_2_3_unconditional_le_two`**: unified unconditional statements for all `1 ≤ n ≤ 2`.
6. **`beresnevich_regular_system_of_pow_decay`** and **`corollary_2_3_of_pow_decay`**: direct
   plug-in wrappers turning any `n ≥ 2` power-law very-small-derivative bound into Theorem 2.1 and
   Corollary 2.3.

## Status for `n ≥ 3`
The remaining open analytic ingredient for arbitrary `n ≥ 3` is the **primitive irreducible
exact-degree `n` inessential-domain power-law measure bound** (the full Sprindžuk 1969 /
Bernik 1989 / Beresnevich 1999 Proposition 2 estimate for `n ≥ 3`). The essential-domain packing
bound, automatic `‖P'(α₁)‖ < 2 * m₀` bound, and degree-`< n` power-law reduction are proved
unconditionally in `ExactOrderAlgebraic.Beresnevich.SprindzukIrred`.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Generic power-law to `≤ η` conversion & regular-system plug-ins -/

/-- Any power-law decay `≤ ENNReal.ofReal (C * Q ^ (-δ))` (`δ > 0`) implies `≤ ENNReal.ofReal η`
for all sufficiently large `Q`. -/
lemma measure_very_small_deriv_of_pow_le_eta {n : ℕ}
    {a b Cε m₀ δ C η : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hη : 0 < η)
    {Q₁ : ℕ}
    (hpow : ∀ Q : ℕ, Q₁ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ))) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal η := by
  refine ⟨max Q₁ (Nat.ceil ((C / η) ^ (1 / δ)) + 2), fun Q hQ => ?_⟩
  have hQ₁ : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ₂ : Nat.ceil ((C / η) ^ (1 / δ)) + 2 ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  refine (hpow Q hQ₁).trans (ENNReal.ofReal_le_ofReal ?_)
  have hle : (C / η) ^ (1 / δ) ≤ (Q : ℝ) := by
    have := Nat.le_ceil ((C / η) ^ (1 / δ))
    have hq : (Nat.ceil ((C / η) ^ (1 / δ)) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : _ ≤ Q)
    linarith
  have hQδ : C / η ≤ (Q : ℝ) ^ δ := by
    calc C / η = ((C / η) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by positivity : 0 ≤ C / η), one_div_mul_cancel hδ.ne',
                Real.rpow_one]
      _ ≤ (Q : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hle hδ.le
  rw [Real.rpow_neg hQ_pos.le,
      show C * ((Q : ℝ) ^ δ)⁻¹ = C / (Q : ℝ) ^ δ from (div_eq_mul_inv _ _).symm]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos δ)).mpr <| by
    have := (div_le_iff₀ hη).mp hQδ; linarith

/-- Plug any power-law very-small-derivative bound (for all `a < b`) directly into
`beresnevich_regular_system_of_very_small_deriv`. -/
theorem beresnevich_regular_system_of_pow_decay (n : ℕ) (hn : 2 ≤ n)
    (hpow : ∀ {a b Cε m₀ : ℝ}, a < b → 0 < Cε → 0 < m₀ →
      ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
          ENNReal.ofReal (C * (Q : ℝ) ^ (-δ))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ) := by
  refine beresnevich_regular_system_of_very_small_deriv n hn ?_
  intro a b Cε m₀ hab hCε hm₀
  obtain ⟨δ, C, Q₁, hδ, hC, hQ₁⟩ := hpow hab hCε hm₀
  exact measure_very_small_deriv_of_pow_le_eta hδ hC (by linarith : 0 < (b - a) / 8) hQ₁

/-- Plug any power-law very-small-derivative bound (for all `a < b`) directly into
`corollary_2_3_of_very_small_deriv`. -/
theorem corollary_2_3_of_pow_decay (n : ℕ) (hn : 2 ≤ n)
    (hpow : ∀ {a b Cε m₀ : ℝ}, a < b → 0 < Cε → 0 < m₀ →
      ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
          ENNReal.ofReal (C * (Q : ℝ) ^ (-δ))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (2 : ℝ) ^ (n * (n + 1)) * H ^ (-((n : ℝ) + 1)) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-(n * (n + 1) : ℝ))) * H ^ (n + 1) * (b - a) ≤ (R.card : ℝ) := by
  refine corollary_2_3_of_very_small_deriv n hn ?_
  intro a b Cε m₀ hab hCε hm₀
  obtain ⟨δ, C, Q₁, hδ, hC, hQ₁⟩ := hpow hab hCε hm₀
  exact measure_very_small_deriv_of_pow_le_eta hδ hC (by linarith : 0 < (b - a) / 8) hQ₁

/-! ### 2. Unconditional `n = 2` power-law bound & regular system closure (`n ∈ {1, 2}`) -/

/-- Exact power-law target statement for `n = 2`, unconditional (valid for all `a < b`). -/
theorem measure_very_small_deriv_two_unconditional
    {a b Cε m₀ : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
  obtain ⟨C, Q₀, hC_pos, hC⟩ := measure_very_small_deriv_two_pow hab hCε hm₀
  refine ⟨1 / 2, C, max 1 Q₀, by norm_num, hC_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  refine (hC Q ((le_max_right _ _).trans hQ)).trans_eq ?_
  congr 2
  rw [Real.inv_rpow hQ_pos.le, Real.rpow_neg hQ_pos.le]

/-- **Theorem 2.1 (Beresnevich 1999, Theorem 3) for `n = 2`**, completely unconditional. -/
theorem beresnevich_regular_system_two_unconditional :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = 2 ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ 2) ^ (2 + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ) :=
  beresnevich_regular_system_of_pow_decay 2 le_rfl (fun hab hCε hm₀ =>
    measure_very_small_deriv_two_unconditional hab hCε hm₀)

/-- **Corollary 2.3 for `n = 2`**, completely unconditional. -/
theorem corollary_2_3_two_unconditional :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ 2 * (T : ℝ) ^ ((1 : ℝ) / (((2 : ℕ) : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = 2 ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β →
              (2 : ℝ) ^ (2 * (2 + 1)) * H ^ (-((((2 : ℕ) : ℝ) + 1))) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-((((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1))))) * H ^ (2 + 1) * (b - a) ≤
              (R.card : ℝ) :=
  corollary_2_3_of_pow_decay 2 le_rfl (fun hab hCε hm₀ =>
    measure_very_small_deriv_two_unconditional hab hCε hm₀)

/-- **Theorem 2.1 (Beresnevich 1999, Theorem 3)** unconditionally for all `1 ≤ n ≤ 2`. -/
theorem beresnevich_regular_system_unconditional_le_two (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ) := by
  interval_cases n
  · exact beresnevich_regular_system_one_main
  · exact beresnevich_regular_system_two_unconditional

/-- **Corollary 2.3** unconditionally for all `1 ≤ n ≤ 2`. -/
theorem corollary_2_3_unconditional_le_two (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β →
              (2 : ℝ) ^ (n * (n + 1)) * H ^ (-((n : ℝ) + 1)) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 1)))) * H ^ (n + 1) * (b - a) ≤ (R.card : ℝ) := by
  interval_cases n
  · exact corollary_2_3_one
  · exact corollary_2_3_two_unconditional

end ExactOrderAlgebraic.Beresnevich
