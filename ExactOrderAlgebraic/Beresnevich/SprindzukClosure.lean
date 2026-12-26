import ExactOrderAlgebraic.Beresnevich.SprindzukFinal
import Mathlib.Tactic

/-!
# Sprindžuk Closure: Quantitative Power Decay (`n = 2`), Reducible `n = 3` Closure & Dyadic Reduction

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukFinal` (whose `.olean`
is built) and proves:

1. **`card_quad_bounded_disc_pow`**: quadratic polynomial count with bounded positive discriminant
   `1 ≤ Δ ≤ M ≤ Q^2` using the already-verified divisor bound `card_divisors_pow_four_le`.
2. **`measure_very_small_deriv_deg_zero_empty`**: for all `n ≥ 1`, degree-`0` contribution vanishes
   once `Cε * Q⁻¹ ^ n < 1`.
3. **`measure_very_small_deriv_deg_one_pow`**: for all `n ≥ 2`, degree-`1` contribution decays as
   `O_{Cε, m₀}(Q⁻¹ ^ n)` for all `Q ≥ 1`.
4. **`measure_very_small_deriv_two_pow`**: quantitative power-decay strengthening of
   `measure_very_small_deriv_all_n_two`: for all `a < b`, `Cε > 0`, `m₀ > 0`, there exist `C > 0`
   and `Q₀ : ℕ` such that for all `Q ≥ Q₀`,
   `volume {x ∈ [a, b] | ∃ P ∈ (boundedPolys 2 Q).erase 0, |evalR P x| ≤ Cε * Q⁻¹ ^ 2 ∧ |derivR P x| < m₀} ≤ ENNReal.ofReal (C * Q⁻¹ ^ (1 / 2))`.
5. **`measure_large_height_small_deriv_of_pow_decay`**: dyadic geometric-series summation showing
   that any degree `d ≥ 2` satisfying a power-decay bound `≤ C_d * H⁻¹ ^ γ` (`γ > 0`) automatically
   discharges the large-height small-derivative factor hypothesis of
   `SprindzukFinal.measure_prim_reducible_of_large_height_small_deriv` with explicit rate
   `O(Q⁻¹ ^ (γ / (4 * d * (d + 1))))`.
6. **`measure_prim_reducible_three`**: unconditional primitive reducible exact-degree `n = 3`
   measure bound (`≤ ENNReal.ofReal η` for all sufficiently large `Q` on `[a, b] ⊆ [-1/2, 1/2]`).
7. **`measure_very_small_deriv_three_of_prim_irred`**: reduces the `n = 3` very-small-derivative
   bound on `[a, b] ⊆ [-1/2, 1/2]` solely to the primitive irreducible exact-degree `3` case.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Quantitative degree `≤ 1` bounds -/

/-- For all `n ≥ 1`, the degree-`0` part of the very-small-derivative set is empty (hence has
measure `0`) once `Cε * Q⁻¹ ^ n < 1`. -/
lemma measure_very_small_deriv_deg_zero_empty (n : ℕ) (hn : 1 ≤ n)
    {a b Cε m₀ : ℝ} (hCε : 0 < Cε) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.natDegree = 0 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} = 0 :=
  measure_very_small_deriv_deg_zero n hn hCε

/-- Quantitative `O(Q⁻¹ ^ n)` bound for all degree-`1` polynomials in the very-small-derivative
set (`n ≥ 2`). -/
lemma measure_very_small_deriv_deg_one_pow (n : ℕ) (_hn : 2 ≤ n)
    {a b Cε m₀ : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.natDegree = 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ)⁻¹ ^ n) := by
  let M_x : ℝ := max |a| |b|
  let A₁ : Finset ℤ := (Finset.Icc (-(Nat.floor m₀ : ℤ)) (Nat.floor m₀ : ℤ)).erase 0
  let A₀ (a₁ : ℤ) : Finset ℤ :=
    Finset.Icc (-(Nat.ceil (m₀ * M_x + Cε) : ℤ)) (Nat.ceil (m₀ * M_x + Cε) : ℤ)
  let C : ℝ := ((A₁.card : ℝ) + 1) * (2 * (Nat.ceil (m₀ * M_x + Cε) : ℝ) + 1) * (2 * Cε)
  have hC_pos : 0 < C := by
    have _ := hab
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun Q hQ => ?_⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQinv_le1 : (Q : ℝ)⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hQ))
  let ε : ℝ := Cε * (Q : ℝ)⁻¹ ^ n
  have hε_pos : 0 < ε := by positivity
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.natDegree = 1 ∧ |evalR P x| ≤ ε ∧ |derivR P x| < m₀} ⊆
      ⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
        Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - ε / |(a₁ : ℝ)|)
                (-(a₀ : ℝ) / (a₁ : ℝ) + ε / |(a₁ : ℝ)|) := by
    intro x ⟨hx, P, hP, hdeg1, hPx, hPdx⟩
    have hP_ne : P ≠ 0 := (Finset.mem_erase.mp hP).1
    let a₁ : ℤ := P.coeff 1
    let a₀ : ℤ := P.coeff 0
    have ha₁_ne : a₁ ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      simpa [Polynomial.leadingCoeff, hdeg1, a₁] using this
    have hP_eq : P = Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
      ext k
      match k with
      | 0 => simp [a₀]
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C_succ, add_zero, a₁]
      | k + 2 =>
        have := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2)
        simp only [this, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          show 1 ≠ k + 2 by omega, ↓reduceIte, mul_zero, Polynomial.coeff_C_succ, add_zero]
    have hev : evalR P x = (a₁ : ℝ) * x + (a₀ : ℝ) := by
      simp [evalR, hP_eq, Polynomial.eval_add, Polynomial.eval_mul]
    have hdv : derivR P x = (a₁ : ℝ) := by
      simp [derivR, hP_eq, Polynomial.derivative_add, Polynomial.derivative_mul]
    have ha₁_lt : |(a₁ : ℝ)| < m₀ := by rwa [hdv] at hPdx
    have ha₁_mem : a₁ ∈ A₁ := by
      refine Finset.mem_erase.mpr ⟨ha₁_ne, Finset.mem_Icc.mpr ?_⟩
      have hna : a₁.natAbs ≤ Nat.floor m₀ := Nat.le_floor <| by
        have : ((a₁.natAbs : ℕ) : ℝ) = |(a₁ : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [this]; exact ha₁_lt.le
      omega
    have hx_abs : |x| ≤ M_x := by
      rw [abs_le]
      exact ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
             by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
    have ha₀_mem : a₀ ∈ A₀ a₁ := by
      refine Finset.mem_Icc.mpr ?_
      have hpx_C : |(a₁ : ℝ) * x + (a₀ : ℝ)| ≤ Cε := by
        rw [hev] at hPx
        exact hPx.trans (mul_le_of_le_one_right hCε.le hQinv_le1)
      have ha₀_abs : |(a₀ : ℝ)| ≤ m₀ * M_x + Cε := by
        have h1 : |(a₀ : ℝ)| ≤ |(a₁ : ℝ) * x + (a₀ : ℝ)| + |(a₁ : ℝ) * x| := by
          have := abs_add_le ((a₁ : ℝ) * x + (a₀ : ℝ)) (-((a₁ : ℝ) * x))
          simpa using this
        have h2 : |(a₁ : ℝ) * x| ≤ m₀ * M_x := by
          rw [abs_mul]
          exact mul_le_mul ha₁_lt.le hx_abs (abs_nonneg _) hm₀.le
        linarith
      have hna : a₀.natAbs ≤ Nat.ceil (m₀ * M_x + Cε) := by
        have hcast : ((a₀.natAbs : ℕ) : ℝ) ≤ m₀ * M_x + Cε := by
          have : ((a₀.natAbs : ℕ) : ℝ) = |(a₀ : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
          rw [this]; exact ha₀_abs
        exact_mod_cast (hcast.trans (Nat.le_ceil _))
      omega
    have ha₁_pos : 0 < |(a₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast ha₁_ne)
    have hdist : |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ ε / |(a₁ : ℝ)| := by
      rw [hev] at hPx
      have : (a₁ : ℝ) * (x - (-(a₀ : ℝ) / (a₁ : ℝ))) = (a₁ : ℝ) * x + (a₀ : ℝ) := by
        field_simp [show (a₁ : ℝ) ≠ 0 by exact_mod_cast ha₁_ne]; ring
      have hmul : |(a₁ : ℝ)| * |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ ε := by
        rw [← abs_mul, this]; exact hPx
      exact (le_div_iff₀' ha₁_pos).mpr hmul
    refine Set.mem_biUnion ha₁_mem (Set.mem_biUnion ha₀_mem ?_)
    rw [abs_le] at hdist
    exact ⟨by linarith, by linarith⟩
  have hvol_step : ∀ a₁ ∈ A₁,
      ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * ε / |(a₁ : ℝ)|) ≤
        ENNReal.ofReal ((2 * (Nat.ceil (m₀ * M_x + Cε) : ℝ) + 1) * (2 * ε)) := by
    intro a₁ ha₁
    have ha₁_ne : a₁ ≠ 0 := (Finset.mem_erase.mp ha₁).1
    have ha₁_ge1 : (1 : ℝ) ≤ |(a₁ : ℝ)| := by exact_mod_cast Int.one_le_abs ha₁_ne
    have hcard0 : (A₀ a₁).card = 2 * Nat.ceil (m₀ * M_x + Cε) + 1 := by
      dsimp [A₀]; rw [Int.card_Icc]; omega
    calc ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * ε / |(a₁ : ℝ)|)
        = ((A₀ a₁).card : ℝ≥0∞) * ENNReal.ofReal (2 * ε / |(a₁ : ℝ)|) := by simp
      _ ≤ ((A₀ a₁).card : ℝ≥0∞) * ENNReal.ofReal (2 * ε) := by
          gcongr; exact div_le_self (by positivity) ha₁_ge1
      _ = ENNReal.ofReal (((A₀ a₁).card : ℝ) * (2 * ε)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 * (Nat.ceil (m₀ * M_x + Cε) : ℝ) + 1) * (2 * ε)) := by
          rw [hcard0]; push_cast; rfl
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.natDegree = 1 ∧ |evalR P x| ≤ ε ∧ |derivR P x| < m₀}
      ≤ volume (⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
          Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - ε / |(a₁ : ℝ)|)
                  (-(a₀ : ℝ) / (a₁ : ℝ) + ε / |(a₁ : ℝ)|)) := measure_mono hsub
    _ ≤ ∑ a₁ ∈ A₁, volume (⋃ a₀ ∈ A₀ a₁,
          Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - ε / |(a₁ : ℝ)|)
                  (-(a₀ : ℝ) / (a₁ : ℝ) + ε / |(a₁ : ℝ)|)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ a₁ ∈ A₁, ∑ a₀ ∈ A₀ a₁,
          volume (Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - ε / |(a₁ : ℝ)|)
                          (-(a₀ : ℝ) / (a₁ : ℝ) + ε / |(a₁ : ℝ)|)) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ = ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * ε / |(a₁ : ℝ)|) := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₀ _ => ?_
        rw [Real.volume_Icc]; congr 1; ring
    _ ≤ ∑ _a₁ ∈ A₁, ENNReal.ofReal ((2 * (Nat.ceil (m₀ * M_x + Cε) : ℝ) + 1) * (2 * ε)) :=
        Finset.sum_le_sum hvol_step
    _ = (A₁.card : ℝ≥0∞) *
          ENNReal.ofReal ((2 * (Nat.ceil (m₀ * M_x + Cε) : ℝ) + 1) * (2 * ε)) := by simp
    _ = ENNReal.ofReal ((A₁.card : ℝ) *
          ((2 * (Nat.ceil (m₀ * M_x + Cε) : ℝ) + 1) * (2 * ε))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C * (Q : ℝ)⁻¹ ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (A₁.card : ℝ) ≤ (A₁.card : ℝ) + 1 := by linarith
        calc (A₁.card : ℝ) * ((2 * (Nat.ceil (m₀ * M_x + Cε) : ℝ) + 1) * (2 * ε))
            ≤ ((A₁.card : ℝ) + 1) * ((2 * (Nat.ceil (m₀ * M_x + Cε) : ℝ) + 1) * (2 * ε)) := by
              gcongr
          _ = C * (Q : ℝ)⁻¹ ^ n := by dsimp [C, ε]; ring

/-! ### 2. Quantitative `O(Q⁻¹ ^ (1/2))` power decay for `n = 2` -/

/-- Counts degree-`2` integer polynomials of height `≤ Q` and positive discriminant `1 ≤ Δ ≤ M`
(`M ≤ Q^2`) with clean constant `4 * 41^(3/2) * √Q` per `(Δ, a₁)` pair. -/
lemma card_quad_bounded_disc_pow' (Q M : ℕ) (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hMQ : M ≤ Q ^ 2) :
    (((boundedPolys 2 Q).filter (fun P =>
      P.natDegree = 2 ∧
      let Δ := P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0
      1 ≤ Δ ∧ Δ ≤ (M : ℤ))).card : ℝ) ≤
    4 * (M : ℝ) * (Q : ℝ) +
      (M : ℝ) * (2 * (Q : ℝ) + 1) * (4 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ)) := by
  let S := (boundedPolys 2 Q).filter (fun P =>
    P.natDegree = 2 ∧
    let Δ := P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0
    1 ≤ Δ ∧ Δ ≤ (M : ℤ))
  let S_zero := S.filter (fun P => P.coeff 1 ^ 2 = P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0)
  let S_nz := S.filter (fun P => P.coeff 1 ^ 2 ≠ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0)
  have hS_split : S.card = S_zero.card + S_nz.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext P; simp [S_zero, S_nz]; tauto
    · rw [Finset.disjoint_left]; intro P h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hS_zero : S_zero.card ≤ 4 * M * Q := by
    let a1s := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
    let a2s := (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).erase 0
    have hcard_a1s : a1s.card = 2 * M := by
      rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]; omega
    have hcard_a2s : a2s.card = 2 * Q := by
      rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]; omega
    have hinj : Set.InjOn (fun P : ℤ[X] => (P.coeff 1, P.coeff 2)) S_zero := by
      intro P₁ hP₁ P₂ hP₂ heq
      have h1 := Finset.mem_filter.mp hP₁
      have h2 := Finset.mem_filter.mp hP₂
      have hd1 := (Finset.mem_filter.mp h1.1).2.1
      have hd2 := (Finset.mem_filter.mp h2.1).2.1
      have ha2_1 : P₁.coeff 2 ≠ 0 := by
        rw [← hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hd1; omega)
      have ha2_2 : P₂.coeff 2 ≠ 0 := by
        rw [← hd2]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hd2; omega)
      have ha0_1 : P₁.coeff 0 = 0 := (mul_eq_zero.mp (by linarith [h1.2])).resolve_left ha2_1
      have ha0_2 : P₂.coeff 0 = 0 := (mul_eq_zero.mp (by linarith [h2.2])).resolve_left ha2_2
      ext j
      match j with
      | 0 => rw [ha0_1, ha0_2]
      | 1 => exact congr_arg Prod.fst heq
      | 2 => exact congr_arg Prod.snd heq
      | j + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hmap : S_zero.image (fun P : ℤ[X] => (P.coeff 1, P.coeff 2)) ⊆ a1s ×ˢ a2s := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
      have h := Finset.mem_filter.mp hP
      have hs := Finset.mem_filter.mp h.1
      have hbd := (mem_boundedPolys_iff.mp hs.1).2
      have hd := hs.2.1
      have hΔ1 : 1 ≤ P.coeff 1 ^ 2 := by linarith [hs.2.2.1, h.2]
      have hΔM : P.coeff 1 ^ 2 ≤ (M : ℤ) := by linarith [hs.2.2.2, h.2]
      have ha1_ne : P.coeff 1 ≠ 0 := fun h0 => by rw [h0] at hΔ1; norm_num at hΔ1
      have ha1_le : |P.coeff 1| ≤ (M : ℤ) := by
        have h1 : |P.coeff 1| ≤ P.coeff 1 ^ 2 := by
          have : 1 ≤ |P.coeff 1| := Int.one_le_abs ha1_ne
          have hsq : |P.coeff 1| ^ 2 = P.coeff 1 ^ 2 := sq_abs _
          nlinarith
        linarith
      have ha2_ne : P.coeff 2 ≠ 0 := by
        rw [← hd]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega)
      have ha2_le : |P.coeff 2| ≤ (Q : ℤ) := by
        have h := (polyHeight_le_iff P Q).mp hbd 2
        have : (|P.coeff 2|).natAbs ≤ Q := by simpa [Int.natAbs_abs] using h
        exact_mod_cast (by simpa [Int.natCast_natAbs] using (Nat.cast_le (α := ℤ).mpr this) : |P.coeff 2| ≤ (Q : ℤ))
      exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨ha1_ne, Finset.mem_Icc.mpr (abs_le.mp ha1_le)⟩,
         Finset.mem_erase.mpr ⟨ha2_ne, Finset.mem_Icc.mpr (abs_le.mp ha2_le)⟩⟩
    calc S_zero.card = (S_zero.image (fun P : ℤ[X] => (P.coeff 1, P.coeff 2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (a1s ×ˢ a2s).card := Finset.card_le_card hmap
      _ = 4 * M * Q := by rw [Finset.card_product, hcard_a1s, hcard_a2s]; ring
  let Dbound : ℝ := 4 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ)
  have hD_nn : 0 ≤ Dbound := by dsimp [Dbound]; positivity
  have hdiv_le : ∀ N : ℕ, 0 < N → N ≤ 2 * Q ^ 2 →
      (2 * (Nat.divisors N).card : ℝ) ≤ Dbound := by
    intro N hN hNle
    have hpow4 : ((Nat.divisors N).card : ℝ) ^ 4 ≤ (41 : ℝ) ^ 6 * (2 * (Q : ℝ) ^ 2) := by
      have hnat := (card_divisors_pow_four_le hN).trans (Nat.mul_le_mul_left (41 ^ 6) hNle)
      exact_mod_cast hnat
    have hsq : ((Nat.divisors N).card : ℝ) ^ 2 ≤ (41 : ℝ) ^ 3 * (2 * (Q : ℝ)) := by
      have h4 : (((Nat.divisors N).card : ℝ) ^ 2) ^ 2 ≤ ((41 : ℝ) ^ 3 * (2 * (Q : ℝ))) ^ 2 := by
        calc (((Nat.divisors N).card : ℝ) ^ 2) ^ 2 = ((Nat.divisors N).card : ℝ) ^ 4 := by ring
          _ ≤ (41 : ℝ) ^ 6 * (2 * (Q : ℝ) ^ 2) := hpow4
          _ ≤ (41 : ℝ) ^ 6 * (4 * (Q : ℝ) ^ 2) := by gcongr; norm_num
          _ = ((41 : ℝ) ^ 3 * (2 * (Q : ℝ))) ^ 2 := by ring
      nlinarith [sq_nonneg ((Nat.divisors N).card : ℝ),
        show (0 : ℝ) ≤ (41 : ℝ) ^ 3 * (2 * (Q : ℝ)) by positivity]
    have hD_sq : Dbound ^ 2 = 16 * (41 : ℝ) ^ 3 * (Q : ℝ) := by
      dsimp [Dbound]
      have h41 : ((41 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (41 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 41)]
        norm_num
      have hsqQ : Real.sqrt (Q : ℝ) ^ 2 = (Q : ℝ) := Real.sq_sqrt (by positivity)
      calc (4 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ)) ^ 2
          = 16 * ((41 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * Real.sqrt (Q : ℝ) ^ 2 := by ring
        _ = 16 * (41 : ℝ) ^ 3 * (Q : ℝ) := by rw [h41, hsqQ]
    have h2_sq : (2 * ((Nat.divisors N).card : ℝ)) ^ 2 ≤ Dbound ^ 2 := by
      rw [hD_sq]
      calc (2 * ((Nat.divisors N).card : ℝ)) ^ 2
          = 4 * ((Nat.divisors N).card : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((41 : ℝ) ^ 3 * (2 * (Q : ℝ))) := by gcongr
        _ = 8 * (41 : ℝ) ^ 3 * (Q : ℝ) := by ring
        _ ≤ 16 * (41 : ℝ) ^ 3 * (Q : ℝ) := by
            have : (0 : ℝ) ≤ (41 : ℝ) ^ 3 * (Q : ℝ) := by positivity
            linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.divisors N).card]
  let pairs := Finset.Icc (1 : ℤ) (M : ℤ) ×ˢ Finset.Icc (-(Q : ℤ)) (Q : ℤ)
  have hfiber : ∀ p ∈ pairs,
      ((S_nz.filter (fun P =>
        (P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0, P.coeff 1) = p)).card : ℝ) ≤ Dbound := by
    intro ⟨Δ, a₁⟩ hp
    let F := S_nz.filter (fun P =>
      (P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0, P.coeff 1) = (Δ, a₁))
    by_cases hne : F.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hne
      have hP₀_f := Finset.mem_filter.mp hP₀
      have hP₀_nz := Finset.mem_filter.mp hP₀_f.1
      have hP₀_eq := Prod.mk.inj hP₀_f.2
      have hN_ne : a₁ ^ 2 - Δ ≠ 0 := by
        intro h0; apply hP₀_nz.2
        have h1 : P₀.coeff 1 ^ 2 - 4 * P₀.coeff 2 * P₀.coeff 0 = Δ := hP₀_eq.1
        have h2 : P₀.coeff 1 = a₁ := hP₀_eq.2
        rw [h1, h2]; linarith
      let N : ℕ := (a₁ ^ 2 - Δ).natAbs
      have hN_pos : 0 < N := Int.natAbs_pos.mpr hN_ne
      have hp_mem := Finset.mem_product.mp hp
      have hΔ_mem : 1 ≤ Δ ∧ Δ ≤ (M : ℤ) := Finset.mem_Icc.mp hp_mem.1
      have ha1_mem : -(Q : ℤ) ≤ a₁ ∧ a₁ ≤ (Q : ℤ) := Finset.mem_Icc.mp hp_mem.2
      have hN_le : N ≤ 2 * Q ^ 2 := by
        have h1 : a₁ ^ 2 ≤ (Q : ℤ) ^ 2 := by
          have : |a₁| ≤ (Q : ℤ) := abs_le.mpr ha1_mem
          nlinarith [sq_abs a₁]
        have h2 : |a₁ ^ 2 - Δ| ≤ 2 * (Q : ℤ) ^ 2 := by
          rw [abs_le]
          have hM_sq : (M : ℤ) ≤ (Q : ℤ) ^ 2 := by exact_mod_cast hMQ
          constructor <;> nlinarith
        have hcast : ((N : ℕ) : ℤ) = |a₁ ^ 2 - Δ| := by
          dsimp [N]; rw [Int.natCast_natAbs]
        exact_mod_cast (hcast.trans_le h2)
      let divs : Finset ℤ :=
        (Nat.divisors N).image (fun d : ℕ => (d : ℤ)) ∪
        (Nat.divisors N).image (fun d : ℕ => -(d : ℤ))
      have hinj : Set.InjOn (fun P : ℤ[X] => P.coeff 2) F := by
        intro P₁ h1 P₂ h2 heq
        dsimp only at heq
        have h1f := Finset.mem_filter.mp h1
        have h2f := Finset.mem_filter.mp h2
        have h1eq := Prod.mk.inj h1f.2
        have h2eq := Prod.mk.inj h2f.2
        have hd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1f.1).1).2.1
        have hd2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2f.1).1).2.1
        have ha2_1 : P₁.coeff 2 ≠ 0 := by
          rw [← hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hd1; omega)
        have ha0_eq : P₁.coeff 0 = P₂.coeff 0 := by
          have h1' : 4 * P₁.coeff 2 * P₁.coeff 0 = a₁ ^ 2 - Δ := by
            have := h1eq.1; rw [h1eq.2] at this; linarith
          have h2' : 4 * P₂.coeff 2 * P₂.coeff 0 = a₁ ^ 2 - Δ := by
            have := h2eq.1; rw [h2eq.2] at this; linarith
          have : 4 * P₁.coeff 2 * (P₁.coeff 0 - P₂.coeff 0) = 0 := by
            rw [← heq] at h2'; linarith
          have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) ha2_1)
          linarith
        ext j
        match j with
        | 0 => exact ha0_eq
        | 1 => rw [h1eq.2, h2eq.2]
        | 2 => exact heq
        | j + 3 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have hmap : F.image (fun P : ℤ[X] => P.coeff 2) ⊆ divs := by
        intro a₂ ha₂
        rcases Finset.mem_image.mp ha₂ with ⟨P, hP, rfl⟩
        have hPf := Finset.mem_filter.mp hP
        have hPeq := Prod.mk.inj hPf.2
        have hdvd_int : P.coeff 2 ∣ a₁ ^ 2 - Δ :=
          ⟨4 * P.coeff 0, by have := hPeq.1; rw [hPeq.2] at this; linarith⟩
        have hdvd_nat : (P.coeff 2).natAbs ∣ N := Int.natAbs_dvd_natAbs.mpr hdvd_int
        have hmem_div : (P.coeff 2).natAbs ∈ Nat.divisors N :=
          Nat.mem_divisors.mpr ⟨hdvd_nat, hN_pos.ne'⟩
        by_cases hnn : 0 ≤ P.coeff 2
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(P.coeff 2).natAbs, hmem_div, ?_⟩)
          exact Int.natAbs_of_nonneg hnn
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(P.coeff 2).natAbs, hmem_div, ?_⟩)
          omega
      have hcard_F : F.card ≤ 2 * (Nat.divisors N).card := by
        calc F.card = (F.image (fun P : ℤ[X] => P.coeff 2)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ divs.card := Finset.card_le_card hmap
          _ ≤ ((Nat.divisors N).image (fun d : ℕ => (d : ℤ))).card +
                ((Nat.divisors N).image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
          _ ≤ (Nat.divisors N).card + (Nat.divisors N).card :=
                add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (Nat.divisors N).card := by ring
      exact (by exact_mod_cast hcard_F : (F.card : ℝ) ≤ (2 * (Nat.divisors N).card : ℝ)).trans
        (hdiv_le N hN_pos hN_le)
    · change (F.card : ℝ) ≤ Dbound
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [hD_nn]
  have hS_nz_real : (S_nz.card : ℝ) ≤ (M : ℝ) * (2 * (Q : ℝ) + 1) * Dbound := by
    have hcard_pairs : pairs.card = M * (2 * Q + 1) := by
      dsimp [pairs]; rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      have h1 : ((M : ℤ) + 1 - 1).toNat = M := by omega
      have h2 : ((Q : ℤ) + 1 - -(Q : ℤ)).toNat = 2 * Q + 1 := by omega
      rw [h1, h2]
    calc (S_nz.card : ℝ)
        ≤ ∑ p ∈ pairs, ((S_nz.filter (fun P =>
            (P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0, P.coeff 1) = p)).card : ℝ) := by
          have : S_nz.card = ∑ p ∈ pairs, (S_nz.filter (fun P =>
              (P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0, P.coeff 1) = p)).card :=
            Finset.card_eq_sum_card_fiberwise (fun P hP => by
              have hs := Finset.mem_filter.mp (Finset.mem_filter.mp hP).1
              have hbd := (mem_boundedPolys_iff.mp hs.1).2
              have ha1 := (polyHeight_le_iff P Q).mp hbd 1
              exact Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨hs.2.2.1, hs.2.2.2⟩, Finset.mem_Icc.mpr (by omega)⟩)
          exact_mod_cast this.le
      _ ≤ ∑ _p ∈ pairs, Dbound := Finset.sum_le_sum hfiber
      _ = (pairs.card : ℝ) * Dbound := by simp
      _ = (M : ℝ) * (2 * (Q : ℝ) + 1) * Dbound := by rw [hcard_pairs]; push_cast; rfl
  rw [hS_split]; push_cast
  have hS_zero_real : (S_zero.card : ℝ) ≤ 4 * (M : ℝ) * (Q : ℝ) := by exact_mod_cast hS_zero
  linarith [hS_zero_real, hS_nz_real]

private lemma eq_quad_of_natDegree_eq_two {P : ℤ[X]} (hdeg : P.natDegree = 2) :
    P = Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
  ext k
  match k with
  | 0 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  | 1 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  | 2 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  | k + 3 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 3)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C,
      show k + 3 ≠ 2 by omega, show k + 3 ≠ 0 by omega]
    simp

private lemma evalR_of_natDegree_eq_two {P : ℤ[X]} (hdeg : P.natDegree = 2) (x : ℝ) :
    evalR P x = (P.coeff 2 : ℝ) * x ^ 2 + (P.coeff 1 : ℝ) * x + (P.coeff 0 : ℝ) := by
  unfold evalR
  conv_lhs => rw [eq_quad_of_natDegree_eq_two hdeg]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Int.coe_castRingHom]

private lemma derivR_of_natDegree_eq_two {P : ℤ[X]} (hdeg : P.natDegree = 2) (x : ℝ) :
    derivR P x = 2 * (P.coeff 2 : ℝ) * x + (P.coeff 1 : ℝ) := by
  unfold derivR
  conv_lhs => rw [eq_quad_of_natDegree_eq_two hdeg]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero, Polynomial.map_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one,
    Int.coe_castRingHom]
  ring

private lemma quad_evalR_eq_mul_roots {P : ℤ[X]} (hdeg : P.natDegree = 2)
    (ha2 : P.coeff 2 ≠ 0) {Δ : ℤ}
    (hΔ : Δ = P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0) (hΔ_nn : 0 ≤ (Δ : ℝ)) (y : ℝ) :
    evalR P y = (P.coeff 2 : ℝ) *
      (y - (-(P.coeff 1 : ℝ) + Real.sqrt (Δ : ℝ)) / (2 * (P.coeff 2 : ℝ))) *
      (y - (-(P.coeff 1 : ℝ) - Real.sqrt (Δ : ℝ)) / (2 * (P.coeff 2 : ℝ))) := by
  have ha2R : (P.coeff 2 : ℝ) ≠ 0 := by exact_mod_cast ha2
  have h0_eq : (P.coeff 0 : ℝ) = ((P.coeff 1 : ℝ) ^ 2 - (Δ : ℝ)) / (4 * (P.coeff 2 : ℝ)) := by
    have hΔR : (Δ : ℝ) = (P.coeff 1 : ℝ) ^ 2 - 4 * (P.coeff 2 : ℝ) * (P.coeff 0 : ℝ) := by
      rw [hΔ]; push_cast; rfl
    field_simp [ha2R]; linarith
  rw [evalR_of_natDegree_eq_two hdeg y, h0_eq]
  field_simp [ha2R]
  nlinarith [Real.sq_sqrt hΔ_nn]

private lemma quad_dist_to_root_le {a₂ α₁ α₂ x val D : ℝ}
    (ha2 : a₂ ≠ 0) (hD : 1 ≤ D)
    (hfac : val = a₂ * (x - α₁) * (x - α₂))
    (hgap : |α₁ - α₂| = D / |a₂|) :
    |x - α₁| ≤ 2 * |val| ∨ |x - α₂| ≤ 2 * |val| := by
  have hcancel : |a₂| * (D / |a₂|) = D := mul_div_cancel₀ D (abs_ne_zero.mpr ha2)
  have hval : |val| = |a₂| * |x - α₁| * |x - α₂| := by rw [hfac, abs_mul, abs_mul]
  by_cases h12 : |x - α₁| ≤ |x - α₂|
  · left
    have htri : |α₁ - α₂| ≤ 2 * |x - α₂| := by
      have h := abs_sub_le α₁ x α₂
      rw [abs_sub_comm α₁ x] at h
      linarith
    have h2 : D ≤ 2 * (|a₂| * |x - α₂|) := by
      have hm := mul_le_mul_of_nonneg_left htri (abs_nonneg a₂)
      rw [hgap, hcancel] at hm
      linarith
    have hprod : |x - α₁| * (D / 2) ≤ |val| := by
      rw [hval]
      calc |x - α₁| * (D / 2)
          ≤ |x - α₁| * (|a₂| * |x - α₂|) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |a₂| * |x - α₁| * |x - α₂| := by ring
    have hhalf : |x - α₁| * (1 / 2) ≤ |val| :=
      (mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ D / 2) (abs_nonneg _)).trans hprod
    linarith
  · right
    have h21 : |x - α₂| ≤ |x - α₁| := le_of_not_ge h12
    have htri : |α₁ - α₂| ≤ 2 * |x - α₁| := by
      have h := abs_sub_le α₁ x α₂
      rw [abs_sub_comm α₁ x] at h
      linarith
    have h2 : D ≤ 2 * (|a₂| * |x - α₁|) := by
      have hm := mul_le_mul_of_nonneg_left htri (abs_nonneg a₂)
      rw [hgap, hcancel] at hm
      linarith
    have hprod : |x - α₂| * (D / 2) ≤ |val| := by
      rw [hval]
      calc |x - α₂| * (D / 2)
          ≤ |x - α₂| * (|a₂| * |x - α₁|) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |a₂| * |x - α₁| * |x - α₂| := by ring
    have hhalf : |x - α₂| * (1 / 2) ≤ |val| :=
      (mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ D / 2) (abs_nonneg _)).trans hprod
    linarith

private lemma exists_sq_of_coprime_mul_eq_sq {a b m : ℕ}
    (hcop : Nat.Coprime a b) (heq : a * b = m ^ 2) : ∃ q : ℕ, a = q ^ 2 := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1, by simp [show a = 1 by simpa [hb] using hcop]⟩
  have hm : m ≠ 0 := fun h0 => by
    rw [h0] at heq; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_eq_zero] at heq
    exact heq.elim ha hb
  refine ⟨∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  have heven : ∀ p ∈ a.primeFactors, 2 ∣ a.factorization p := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hnpb : ¬ p ∣ b := fun hpb => hprime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
    have hfb : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpb
    have hfac := congr_arg (fun x => x.factorization p) heq
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hfb, add_zero,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
    exact ⟨m.factorization p, hfac⟩
  have hprod_eq : ∏ p ∈ a.primeFactors, (p ^ (a.factorization p / 2)) ^ 2 =
      ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
    Finset.prod_congr rfl fun p hp => by
      rw [← pow_mul, Nat.div_mul_cancel (heven p hp)]
  rw [hprod_eq]
  exact Nat.prod_primeFactors_pow_factorization ha

private theorem measure_very_small_deriv_two_disc_zero_pow
    {a b Cε : ℝ} {Q : ℕ} (hab : a < b) (hCε : 0 < Cε)
    (hQ_ge1 : 1 ≤ Q) (hQ_Cε : Nat.ceil Cε + 2 ≤ Q) :
    volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
      P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0 ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2} ≤
      ENNReal.ofReal ((2 * Real.sqrt Cε * (b - a + 5)) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
  let K_z : ℝ := 2 * Real.sqrt Cε * (b - a + 5)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_sqrt_inv : (Real.sqrt (Q : ℝ))⁻¹ = (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
    rw [Real.inv_rpow hQ_pos.le, Real.sqrt_eq_rpow]
  let E2z := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0 ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2}
  change volume E2z ≤ ENNReal.ofReal (K_z * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ))
  let Mq : ℕ := Nat.sqrt Q
  have hsub_z : E2z ⊆
      ⋃ q ∈ Finset.Icc 1 Mq,
        ⋃ s ∈ Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉,
          Set.Icc ((s : ℝ) / (q : ℝ) - Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
            ((s : ℝ) / (q : ℝ) + Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) := by
    intro x ⟨hx, P, hPmem, hdeg, hΔ0, hPx⟩
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPmem).1
    have hPbd : P ∈ boundedPolys 2 Q := (Finset.mem_erase.mp hPmem).2
    have ha2_ne : P.coeff 2 ≠ 0 := by
      rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have ha2_leQ : (P.coeff 2).natAbs ≤ Q :=
      (polyHeight_le_iff P Q).mp (mem_boundedPolys_iff.mp hPbd).2 2
    let c₀ : ℤ := P.content
    let P₀ : ℤ[X] := P.primPart
    have hP_eq : P = Polynomial.C c₀ * P₀ := Polynomial.eq_C_content_mul_primPart P
    have hc0_ne : c₀ ≠ 0 := fun h0 => hP0 (by rw [hP_eq, h0, map_zero, zero_mul])
    have hP₀_prim : P₀.IsPrimitive := Polynomial.isPrimitive_primPart P
    have hP₀_coeff : ∀ j, P.coeff j = c₀ * P₀.coeff j := fun j => by
      rw [hP_eq, Polynomial.coeff_C_mul]
    have hΔ₀ : P₀.coeff 1 ^ 2 - 4 * P₀.coeff 2 * P₀.coeff 0 = 0 := by
      have : c₀ ^ 2 * (P₀.coeff 1 ^ 2 - 4 * P₀.coeff 2 * P₀.coeff 0) = 0 := by
        rw [hP₀_coeff 1, hP₀_coeff 2, hP₀_coeff 0] at hΔ0; linarith
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hc0_ne)
    have hb2_ne : P₀.coeff 2 ≠ 0 := fun h0 => ha2_ne (by rw [hP₀_coeff 2, h0, mul_zero])
    have hnat_sq : ∃ q : ℕ, 1 ≤ q ∧ (P₀.coeff 2).natAbs = q ^ 2 ∧
        ∃ s : ℤ, P₀.coeff 1 = 2 * (q : ℤ) * s ∧
          |(P.coeff 2 : ℝ)| ≥ (q : ℝ) ^ 2 ∧
          x = x := by
      have h4 : (2 : ℤ) ∣ P₀.coeff 1 := by
        have : (2 : ℤ) ∣ P₀.coeff 1 ^ 2 := ⟨2 * P₀.coeff 2 * P₀.coeff 0, by linarith⟩
        exact Int.prime_two.dvd_of_dvd_pow this
      rcases h4 with ⟨m, hm⟩
      have hm_sq : m ^ 2 = P₀.coeff 2 * P₀.coeff 0 := by rw [hm] at hΔ₀; linarith
      have hcop : IsCoprime (P₀.coeff 2) (P₀.coeff 0) := by
        -- From primitivity: any prime `p` dividing both `b₂` and `b₀` divides `m` (since `m² = b₂ b₀`),
        -- hence divides `b₁ = 2m`, contradicting `P₀.IsPrimitive`.
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hg
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hg
        have hpb2 : (p : ℤ) ∣ P₀.coeff 2 :=
          Int.natCast_dvd.mpr (hpdvd.trans (Nat.gcd_dvd_left _ _))
        have hpb0 : (p : ℤ) ∣ P₀.coeff 0 :=
          Int.natCast_dvd.mpr (hpdvd.trans (Nat.gcd_dvd_right _ _))
        have hpm : (p : ℤ) ∣ m :=
          (Int.prime_iff_natAbs_prime.mpr (by simpa)).dvd_of_dvd_pow
            (by rw [hm_sq]; exact dvd_mul_of_dvd_left hpb2 _)
        have hpb1 : (p : ℤ) ∣ P₀.coeff 1 := by rw [hm]; exact dvd_mul_of_dvd_right hpm _
        have hpc : Polynomial.C (p : ℤ) ∣ P₀ := by
          have hdeg₀ : P₀.natDegree = 2 := by
            have hd := congr_arg Polynomial.natDegree hP_eq
            rw [Polynomial.natDegree_C_mul hc0_ne] at hd
            omega
          rw [eq_quad_of_natDegree_eq_two hdeg₀]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_left (map_dvd Polynomial.C hpb2) _)
            (dvd_mul_of_dvd_left (map_dvd Polynomial.C hpb1) _)) (map_dvd Polynomial.C hpb0)
        have hu : IsUnit (p : ℤ) :=
          (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP₀_prim) (p : ℤ) hpc
        exact hp.not_isUnit (Int.isUnit_iff_natAbs_eq.mp hu |> fun h => by simpa using h)
      have hnat_cop : Nat.Coprime (P₀.coeff 2).natAbs (P₀.coeff 0).natAbs :=
        Int.isCoprime_iff_gcd_eq_one.mp hcop
      have hnat_eq : (P₀.coeff 2).natAbs * (P₀.coeff 0).natAbs = m.natAbs ^ 2 := by
        have := congr_arg Int.natAbs hm_sq
        rw [Int.natAbs_mul, Int.natAbs_pow] at this
        exact this.symm
      obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, (P₀.coeff 2).natAbs = q ^ 2 :=
        exists_sq_of_coprime_mul_eq_sq hnat_cop hnat_eq
      have hq_pos : 1 ≤ q := by
        have h1 : 1 ≤ (P₀.coeff 2).natAbs := Int.natAbs_pos.mpr hb2_ne
        nlinarith
      have hq_dvd_m : (q : ℤ) ∣ m := by
        have hq_sq_dvd : q ^ 2 ∣ m.natAbs ^ 2 := ⟨(P₀.coeff 0).natAbs, by rw [← hnat_eq, hq_eq]⟩
        have hq_dvd : q ∣ m.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hq_sq_dvd
        exact Int.natCast_dvd.mpr hq_dvd
      rcases hq_dvd_m with ⟨s, hs⟩
      refine ⟨q, hq_pos, hq_eq, s, by rw [hm, hs]; ring, ?_, rfl⟩
      have hc1 : 1 ≤ c₀.natAbs := Int.natAbs_pos.mpr hc0_ne
      have hmul : q ^ 2 ≤ (P.coeff 2).natAbs := by
        rw [hP₀_coeff 2, Int.natAbs_mul, hq_eq]
        exact Nat.le_mul_of_pos_left _ hc1
      have : ((P.coeff 2).natAbs : ℝ) = |(P.coeff 2 : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [← this]; exact_mod_cast hmul
    obtain ⟨q, hq_pos, hnat_q, s₀, hs₀, ha2_ge_q2, _⟩ := hnat_sq
    have hq_le_Mq : q ≤ Mq := by
      refine Nat.le_sqrt.mpr ?_
      have h1 : (q : ℝ) ^ 2 ≤ ((P.coeff 2).natAbs : ℝ) := by
        have : ((P.coeff 2).natAbs : ℝ) = |(P.coeff 2 : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        linarith
      have h2 : ((P.coeff 2).natAbs : ℝ) ≤ (Q : ℝ) := by exact_mod_cast ha2_leQ
      have h3 : (q : ℝ) ^ 2 ≤ (Q : ℝ) := h1.trans h2
      exact_mod_cast (by simpa [sq] using h3 : (q * q : ℝ) ≤ (Q : ℝ))
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hev_P : evalR P x = (P.coeff 2 : ℝ) * (x + (P.coeff 1 : ℝ) / (2 * (P.coeff 2 : ℝ))) ^ 2 := by
      have h0_eq : (P.coeff 0 : ℝ) = (P.coeff 1 : ℝ) ^ 2 / (4 * (P.coeff 2 : ℝ)) := by
        have : (4 : ℝ) * (P.coeff 2 : ℝ) * (P.coeff 0 : ℝ) = (P.coeff 1 : ℝ) ^ 2 := by
          have := congr_arg (fun z : ℤ => (z : ℝ)) hΔ0; push_cast at this; linarith
        field_simp [show (P.coeff 2 : ℝ) ≠ 0 by exact_mod_cast ha2_ne]; linarith
      rw [evalR_of_natDegree_eq_two hdeg x, h0_eq]
      field_simp [show (P.coeff 2 : ℝ) ≠ 0 by exact_mod_cast ha2_ne]; ring
    let s : ℤ := if 0 ≤ P₀.coeff 2 then -s₀ else s₀
    have hrat_eq : -(P.coeff 1 : ℝ) / (2 * (P.coeff 2 : ℝ)) = (s : ℝ) / (q : ℝ) := by
      have hP2 : (P.coeff 2 : ℝ) = (c₀ : ℝ) * (P₀.coeff 2 : ℝ) := by
        rw [hP₀_coeff 2]; push_cast; rfl
      have hP1 : (P.coeff 1 : ℝ) = (c₀ : ℝ) * (2 * (q : ℝ) * (s₀ : ℝ)) := by
        rw [hP₀_coeff 1, hs₀]; push_cast; rfl
      rw [hP1, hP2]
      have hc0R : (c₀ : ℝ) ≠ 0 := by exact_mod_cast hc0_ne
      by_cases hpos : 0 ≤ P₀.coeff 2
      · have hb2_eq : (P₀.coeff 2 : ℝ) = (q : ℝ) ^ 2 := by
          have : P₀.coeff 2 = (q : ℤ) ^ 2 := by
            rw [← Int.natAbs_of_nonneg hpos, hnat_q]; push_cast; rfl
          exact_mod_cast this
        simp only [s, ite_eq_left hpos, hb2_eq, Int.cast_neg]
        field_simp [hc0R, hq_posR.ne']
      · have hb2_eq : (P₀.coeff 2 : ℝ) = -((q : ℝ) ^ 2) := by
          have hneg : P₀.coeff 2 < 0 := lt_of_not_ge hpos
          have : P₀.coeff 2 = -((q : ℤ) ^ 2) := by
            have h1 := Int.ofNat_natAbs_of_nonpos hneg.le
            rw [hnat_q] at h1; push_cast at h1; linarith
          exact_mod_cast this
        simp only [s, ite_eq_right hpos, hb2_eq]
        field_simp [hc0R, hq_posR.ne']
    have hdist_sq : (x - (s : ℝ) / (q : ℝ)) ^ 2 ≤ (Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) ^ 2 := by
      have h1 : (q : ℝ) ^ 2 * (x - (s : ℝ) / (q : ℝ)) ^ 2 ≤ Cε * (Q : ℝ)⁻¹ ^ 2 := by
        have hx_eq : x + (P.coeff 1 : ℝ) / (2 * (P.coeff 2 : ℝ)) = x - (s : ℝ) / (q : ℝ) := by
          rw [← hrat_eq]; ring
        rw [hev_P, hx_eq, abs_mul, abs_of_nonneg (sq_nonneg (x - (s : ℝ) / (q : ℝ)))] at hPx
        exact (mul_le_mul_of_nonneg_right ha2_ge_q2 (sq_nonneg _)).trans hPx
      rw [div_pow, Real.sq_sqrt hCε.le, mul_pow]
      have : (q : ℝ) ^ 2 * (Q : ℝ) ^ 2 > 0 := by positivity
      rw [le_div_iff₀ this]
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (Q : ℝ) ^ 2)
      have hQc : (Q : ℝ)⁻¹ ^ 2 * (Q : ℝ) ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hQ_pos.ne', one_pow]
      calc (x - (s : ℝ) / (q : ℝ)) ^ 2 * ((q : ℝ) ^ 2 * (Q : ℝ) ^ 2)
          = (q : ℝ) ^ 2 * (x - (s : ℝ) / (q : ℝ)) ^ 2 * (Q : ℝ) ^ 2 := by ring
        _ ≤ Cε * (Q : ℝ)⁻¹ ^ 2 * (Q : ℝ) ^ 2 := this
        _ = Cε := by rw [mul_assoc, hQc, mul_one]
    have hdist : |x - (s : ℝ) / (q : ℝ)| ≤ Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)) := by
      have hnn : 0 ≤ Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)) := by positivity
      exact (sq_le_sq.mp hdist_sq).trans_eq (abs_of_nonneg hnn)
    have hdist_le1 : Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)) ≤ 1 := by
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
      have hsq : Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)) ≤ Real.sqrt Cε / (Q : ℝ) := by
        gcongr; nlinarith
      have h1 : Real.sqrt Cε ≤ (Q : ℝ) := by
        have hCε_le : Cε ≤ (Q : ℝ) := by
          have := Nat.le_ceil Cε
          have hq : (Nat.ceil Cε : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : _ ≤ Q)
          linarith
        have h1Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
        nlinarith [Real.sq_sqrt hCε.le, Real.sqrt_nonneg Cε]
      exact hsq.trans ((div_le_one hQ_pos).mpr h1)
    have hs_mem : s ∈ Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉ := by
      have hlow : (q : ℝ) * (a - 1) ≤ (s : ℝ) := by
        have := (abs_le.mp hdist).2
        have := mul_le_mul_of_nonneg_left (show a - 1 ≤ (s : ℝ) / (q : ℝ) by linarith [hx.1, hdist_le1]) hq_posR.le
        rwa [mul_div_cancel₀ _ hq_posR.ne'] at this
      have hhi : (s : ℝ) ≤ (q : ℝ) * (b + 1) := by
        have := (abs_le.mp hdist).1
        have := mul_le_mul_of_nonneg_left (show (s : ℝ) / (q : ℝ) ≤ b + 1 by linarith [hx.2, hdist_le1]) hq_posR.le
        rwa [mul_div_cancel₀ _ hq_posR.ne'] at this
      exact Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith [Int.floor_le ((q : ℝ) * (a - 1))]),
        Int.le_ceil_iff.mpr (by linarith [Int.le_ceil ((q : ℝ) * (b + 1))])⟩
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq_pos, hq_le_Mq⟩)
      (Set.mem_biUnion hs_mem ?_)
    rw [abs_le] at hdist; exact ⟨by linarith, by linarith⟩
  have hsum_le : ∑ q ∈ Finset.Icc 1 Mq,
      ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) *
        (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) ≤
      K_z * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
    rw [← hQ_sqrt_inv]
    have hterm : ∀ q ∈ Finset.Icc 1 Mq,
        ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) *
          (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) ≤
        2 * Real.sqrt Cε * (b - a + 5) / (Q : ℝ) := by
      intro q hq
      have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hcard : ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) ≤
          (q : ℝ) * (b - a + 5) := by
        have hfl : (q : ℝ) * (a - 1) - 1 < (⌊(q : ℝ) * (a - 1)⌋ : ℝ) := Int.sub_one_lt_floor _
        have hce : (⌈(q : ℝ) * (b + 1)⌉ : ℝ) < (q : ℝ) * (b + 1) + 1 := Int.ceil_lt_add_one _
        have hle_z : ⌊(q : ℝ) * (a - 1)⌋ ≤ ⌈(q : ℝ) * (b + 1)⌉ := by
          have : (⌊(q : ℝ) * (a - 1)⌋ : ℝ) ≤ (⌈(q : ℝ) * (b + 1)⌉ : ℝ) := by
            nlinarith [Int.floor_le ((q : ℝ) * (a - 1)), Int.le_ceil ((q : ℝ) * (b + 1))]
          exact_mod_cast this
        have hc : ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) =
            (⌈(q : ℝ) * (b + 1)⌉ : ℝ) - (⌊(q : ℝ) * (a - 1)⌋ : ℝ) + 1 := by
          rw [Int.card_Icc]
          have : (⌈(q : ℝ) * (b + 1)⌉ + 1 - ⌊(q : ℝ) * (a - 1)⌋).toNat =
              (⌈(q : ℝ) * (b + 1)⌉ + 1 - ⌊(q : ℝ) * (a - 1)⌋) := Int.toNat_of_nonneg (by omega)
          linarith [show (((⌈(q : ℝ) * (b + 1)⌉ + 1 - ⌊(q : ℝ) * (a - 1)⌋).toNat : ℕ) : ℝ) =
            (⌈(q : ℝ) * (b + 1)⌉ : ℝ) + 1 - (⌊(q : ℝ) * (a - 1)⌋ : ℝ) by exact_mod_cast this]
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
        linarith
      calc ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) *
            (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
          ≤ ((q : ℝ) * (b - a + 5)) * (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) := by gcongr
        _ = 2 * Real.sqrt Cε * (b - a + 5) / (Q : ℝ) := by
            field_simp [hq_posR.ne', hQ_pos.ne']
    calc ∑ q ∈ Finset.Icc 1 Mq,
            ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) *
              (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
        ≤ ∑ _q ∈ Finset.Icc 1 Mq, (K_z / (Q : ℝ)) := Finset.sum_le_sum hterm
      _ = (Mq : ℝ) * (K_z / (Q : ℝ)) := by simp [Nat.card_Icc]
      _ ≤ Real.sqrt (Q : ℝ) * (K_z / (Q : ℝ)) := by
          gcongr
          have h1 : (Mq : ℝ) ^ 2 ≤ (Q : ℝ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le Q)
          exact (Real.le_sqrt (by positivity) (by positivity)).mpr h1
      _ = K_z * (Real.sqrt (Q : ℝ))⁻¹ := by
          have hsqQ : Real.sqrt (Q : ℝ) ^ 2 = (Q : ℝ) := Real.sq_sqrt hQ_pos.le
          have hsr_ne : Real.sqrt (Q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
          field_simp [hsr_ne, hQ_pos.ne']
          rw [hsqQ]; ring
  calc volume E2z
      ≤ ∑ q ∈ Finset.Icc 1 Mq,
          volume (⋃ s ∈ Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉,
            Set.Icc ((s : ℝ) / (q : ℝ) - Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
              ((s : ℝ) / (q : ℝ) + Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) :=
        (measure_mono hsub_z).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ q ∈ Finset.Icc 1 Mq,
          ∑ s ∈ Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉,
            volume (Set.Icc ((s : ℝ) / (q : ℝ) - Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
              ((s : ℝ) / (q : ℝ) + Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ = ∑ q ∈ Finset.Icc 1 Mq,
          ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ≥0∞) *
            ENNReal.ofReal (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hvol : ∀ s : ℤ,
            volume (Set.Icc ((s : ℝ) / (q : ℝ) - Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
              ((s : ℝ) / (q : ℝ) + Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) =
              ENNReal.ofReal (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) := fun s => by
          rw [Real.volume_Icc]; congr 1; ring
        simp [hvol]
    _ = ENNReal.ofReal (∑ q ∈ Finset.Icc 1 Mq,
          ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) *
            (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (K_z * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal hsum_le

/-- Quantitative `O(Q⁻¹ ^ (1/2))` power-decay bound for all nonzero polynomials of degree `≤ 2`
in the very-small-derivative set. -/
theorem measure_very_small_deriv_two_pow
    {a b Cε m₀ : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
  obtain ⟨Q₀_d0, hQ₀_d0⟩ := measure_very_small_deriv_deg_zero_empty 2 (by norm_num)
    (a := a) (b := b) (m₀ := m₀) hCε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := measure_very_small_deriv_deg_one_pow 2 le_rfl hab hCε hm₀
  let K_z : ℝ := 2 * Real.sqrt Cε * (b - a + 5)
  let M : ℕ := max 1 (Nat.floor (m₀ ^ 2 + 4 * Cε))
  let K_nz : ℝ := (4 * (M : ℝ) + 12 * (M : ℝ) * (41 : ℝ) ^ (3 / 2 : ℝ)) * (8 * Cε)
  let C : ℝ := C₁ + K_z + K_nz
  have hC_pos : 0 < C := by
    have : 0 < b - a := sub_pos.mpr hab
    dsimp [C, K_z, K_nz]; positivity
  let Q₀ : ℕ := max (max Q₀_d0 (Nat.ceil Cε + 2))
    (max (Nat.ceil (4 * Cε) + 2) (max M 2))
  refine ⟨C, Q₀, hC_pos, fun Q hQ => ?_⟩
  have hQ_d0 : Q₀_d0 ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hQ_Cε : Nat.ceil Cε + 2 ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ)
  have hQ_4Cε : Nat.ceil (4 * Cε) + 2 ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQ_M : M ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hQ_ge2 : 2 ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hMQ : M ≤ Q ^ 2 := by nlinarith
  have hε_le1 : Cε * (Q : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have hlt : Cε < (Q : ℝ) := by
      have := Nat.le_ceil Cε
      have hq : (Nat.ceil Cε : ℝ) + 1 < (Q : ℝ) := by exact_mod_cast (by omega : _ < Q)
      linarith
    have hpow : (Q : ℝ)⁻¹ ^ 2 ≤ (Q : ℝ)⁻¹ := by
      have : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      simpa using pow_le_pow_of_le_one (by positivity) this (by norm_num : 1 ≤ 2)
    calc Cε * (Q : ℝ)⁻¹ ^ 2 ≤ Cε * (Q : ℝ)⁻¹ := by gcongr
      _ ≤ (Q : ℝ) * (Q : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hQ_pos.ne'
  have hQ_sqrt_inv : (Real.sqrt (Q : ℝ))⁻¹ = (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
    rw [Real.inv_rpow hQ_pos.le, Real.sqrt_eq_rpow]
  -- Split by degree & discriminant.
  let E0 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 0 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
  let E1 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
  let E2z := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0 ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2}
  let E2n := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 ≠ 0 ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀} ⊆ E0 ∪ E1 ∪ E2z ∪ E2n := by
    intro x ⟨hx, P, hPmem, hPx, hPdx⟩
    have hdeg_le : P.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hPmem).2).1
    rcases (by omega : P.natDegree = 0 ∨ P.natDegree = 1 ∨ P.natDegree = 2) with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hx, P, hPmem, h, hPx, hPdx⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hx, P, hPmem, h, hPx, hPdx⟩))
    · by_cases hΔ : P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0
      · exact Or.inl (Or.inr ⟨hx, P, hPmem, h, hΔ, hPx⟩)
      · exact Or.inr ⟨hx, P, hPmem, h, hΔ, hPx, hPdx⟩
  -- `E0` has measure `0`.
  have hE0 : volume E0 = 0 := hQ₀_d0 Q hQ_d0
  -- `E1` has measure `≤ C₁ * Q⁻¹ ^ 2 ≤ C₁ * Q⁻¹ ^ (1/2)`.
  have hE1 : volume E1 ≤ ENNReal.ofReal (C₁ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
    refine (hC₁ Q hQ_ge1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (Q : ℝ)⁻¹ ^ 2 ≤ (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
      have h1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      have := Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < (Q : ℝ)⁻¹) h1
        (by norm_num : (1 / 2 : ℝ) ≤ 2)
      simpa [Real.rpow_natCast] using this
    gcongr
  -- `E2z` has measure `≤ K_z / √Q = K_z * Q⁻¹ ^ (1/2)`.
  have hE2z : volume E2z ≤ ENNReal.ofReal (K_z * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) :=
    measure_very_small_deriv_two_disc_zero_pow hab hCε hQ_ge1 hQ_Cε
  -- `E2n` has measure `≤ K_nz * Q⁻¹ ^ (1/2)`.
  have hE2n : volume E2n ≤ ENNReal.ofReal (K_nz * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
    let S := (boundedPolys 2 Q).filter (fun P =>
      P.natDegree = 2 ∧
      let Δ := P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0
      1 ≤ Δ ∧ Δ ≤ (M : ℤ))
    let r : ℝ := 2 * Cε * (Q : ℝ)⁻¹ ^ 2
    have hsub_n : E2n ⊆
        ⋃ P ∈ S, ⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset, Set.Icc (α - r) (α + r) := by
      intro x ⟨_, P, hPmem, hdeg, hΔ_ne, hPx, hPdx⟩
      have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPmem).1
      have hPbd : P ∈ boundedPolys 2 Q := (Finset.mem_erase.mp hPmem).2
      have ha2_ne : P.coeff 2 ≠ 0 := by
        rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0
      have ha2_leQ : |(P.coeff 2 : ℝ)| ≤ (Q : ℝ) := by
        have := (polyHeight_le_iff P Q).mp (mem_boundedPolys_iff.mp hPbd).2 2
        have hcast : |(P.coeff 2 : ℝ)| = ((P.coeff 2).natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hcast]; exact_mod_cast this
      let Δ : ℤ := P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0
      have hΔ_id : (Δ : ℝ) = derivR P x ^ 2 - 4 * (P.coeff 2 : ℝ) * evalR P x := by
        rw [evalR_of_natDegree_eq_two hdeg x, derivR_of_natDegree_eq_two hdeg x]
        dsimp [Δ]; push_cast; ring
      have h4a2P : |4 * (P.coeff 2 : ℝ) * evalR P x| ≤ 4 * Cε * (Q : ℝ)⁻¹ := by
        calc |4 * (P.coeff 2 : ℝ) * evalR P x|
            = 4 * |(P.coeff 2 : ℝ)| * |evalR P x| := by rw [abs_mul, abs_mul]; norm_num
          _ ≤ 4 * (Q : ℝ) * (Cε * (Q : ℝ)⁻¹ ^ 2) := by gcongr
          _ = 4 * Cε * (Q : ℝ)⁻¹ := by field_simp [hQ_pos.ne']
      have h4Cε_lt : 4 * Cε * (Q : ℝ)⁻¹ < 1 := by
        have hlt : 4 * Cε < (Q : ℝ) := by
          have := Nat.le_ceil (4 * Cε)
          have hq : (Nat.ceil (4 * Cε) : ℝ) + 1 < (Q : ℝ) := by exact_mod_cast (by omega : _ < Q)
          linarith
        rw [show 4 * Cε * (Q : ℝ)⁻¹ = 4 * Cε / (Q : ℝ) from (div_eq_mul_inv _ _).symm]
        exact (div_lt_one hQ_pos).mpr hlt
      have hΔ_ge1 : 1 ≤ Δ := by
        by_contra hlt
        have hle : Δ ≤ -1 := by omega
        have hleR : (Δ : ℝ) ≤ -1 := by exact_mod_cast hle
        have hsq_nn : 0 ≤ derivR P x ^ 2 := sq_nonneg _
        have habs_hi : 4 * (P.coeff 2 : ℝ) * evalR P x ≤ 4 * Cε * (Q : ℝ)⁻¹ :=
          (le_abs_self _).trans h4a2P
        linarith
      have hΔ_leM : Δ ≤ (M : ℤ) := by
        have hΔR : (Δ : ℝ) ≤ m₀ ^ 2 + 4 * Cε := by
          have h1 : derivR P x ^ 2 ≤ m₀ ^ 2 := by
            have habs : |derivR P x| ≤ |m₀| := by rw [abs_of_pos hm₀]; exact hPdx.le
            exact sq_le_sq.mpr habs
          have h2 : 4 * Cε * (Q : ℝ)⁻¹ ≤ 4 * Cε := by
            have hQinv : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
            calc 4 * Cε * (Q : ℝ)⁻¹ ≤ 4 * Cε * 1 :=
                  mul_le_mul_of_nonneg_left hQinv (by positivity)
              _ = 4 * Cε := mul_one _
          have habs_lo : -(4 * Cε * (Q : ℝ)⁻¹) ≤ 4 * (P.coeff 2 : ℝ) * evalR P x :=
            (neg_le_neg h4a2P).trans (neg_abs_le _)
          rw [hΔ_id]
          linarith
        have hfl : Δ ≤ (Nat.floor (m₀ ^ 2 + 4 * Cε) : ℤ) := by
          rw [Int.natCast_floor_eq_floor (by positivity)]
          exact Int.le_floor.mpr hΔR
        have hleM : Nat.floor (m₀ ^ 2 + 4 * Cε) ≤ M := le_max_right 1 (Nat.floor (m₀ ^ 2 + 4 * Cε))
        exact hfl.trans (Int.ofNat_le.mpr hleM)
      have hP_in_S : P ∈ S := Finset.mem_filter.mpr ⟨hPbd, hdeg, hΔ_ge1, hΔ_leM⟩
      have hPr_ne : P.map (Int.castRingHom ℝ) ≠ 0 :=
        (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP0
      have hΔ_posR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
      let α₁ : ℝ := (-(P.coeff 1 : ℝ) + Real.sqrt (Δ : ℝ)) / (2 * (P.coeff 2 : ℝ))
      let α₂ : ℝ := (-(P.coeff 1 : ℝ) - Real.sqrt (Δ : ℝ)) / (2 * (P.coeff 2 : ℝ))
      have ha2R : (P.coeff 2 : ℝ) ≠ 0 := by exact_mod_cast ha2_ne
      have hfac : ∀ y : ℝ, evalR P y = (P.coeff 2 : ℝ) * (y - α₁) * (y - α₂) :=
        quad_evalR_eq_mul_roots hdeg ha2_ne rfl hΔ_posR.le
      have hroot1 : α₁ ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPr_ne).mpr <| by
          change evalR P α₁ = 0; rw [hfac α₁]; ring)
      have hroot2 : α₂ ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPr_ne).mpr <| by
          change evalR P α₂ = 0; rw [hfac α₂]; ring)
      have hgap : |α₁ - α₂| = Real.sqrt (Δ : ℝ) / |(P.coeff 2 : ℝ)| := by
        have hdiff : α₁ - α₂ = Real.sqrt (Δ : ℝ) / (P.coeff 2 : ℝ) := by
          dsimp only [α₁, α₂]
          field_simp [ha2R]
          ring
        rw [hdiff, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (Δ : ℝ) := by
        have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge1
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
      have hclose : |x - α₁| ≤ r ∨ |x - α₂| ≤ r := by
        have h := quad_dist_to_root_le ha2R hsq_ge1 (hfac x) hgap
        have h2val : 2 * |evalR P x| ≤ r := by
          calc 2 * |evalR P x| ≤ 2 * (Cε * (Q : ℝ)⁻¹ ^ 2) :=
                mul_le_mul_of_nonneg_left hPx (by norm_num)
            _ = r := by dsimp only [r]; ring
        exact h.imp (fun h1 => h1.trans h2val) (fun h2 => h2.trans h2val)
      rcases hclose with h | h
      · exact Set.mem_biUnion hP_in_S (Set.mem_biUnion hroot1
          ⟨by have := (abs_le.mp h).1; linarith, by have := (abs_le.mp h).2; linarith⟩)
      · exact Set.mem_biUnion hP_in_S (Set.mem_biUnion hroot2
          ⟨by have := (abs_le.mp h).1; linarith, by have := (abs_le.mp h).2; linarith⟩)
    have hS_card := card_quad_bounded_disc_pow' Q M hQ_ge1 hM_ge1 hMQ
    have hfinal : (S.card : ℝ) * (4 * r) ≤ K_nz * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
      rw [← hQ_sqrt_inv]
      have h2Q1 : 2 * (Q : ℝ) + 1 ≤ 3 * (Q : ℝ) := by
        have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
        linarith
      have hSc : (S.card : ℝ) ≤ (4 * (M : ℝ) + 12 * (M : ℝ) * (41 : ℝ) ^ (3 / 2 : ℝ)) *
          ((Q : ℝ) * Real.sqrt (Q : ℝ)) := by
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) :=
          (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hQ_ge1)
        calc (S.card : ℝ)
            ≤ 4 * (M : ℝ) * (Q : ℝ) +
                (M : ℝ) * (2 * (Q : ℝ) + 1) * (4 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ)) :=
              hS_card
          _ ≤ 4 * (M : ℝ) * ((Q : ℝ) * Real.sqrt (Q : ℝ)) +
                (M : ℝ) * (3 * (Q : ℝ)) * (4 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ)) := by
              have hle1 : (Q : ℝ) ≤ (Q : ℝ) * Real.sqrt (Q : ℝ) :=
                le_mul_of_one_le_right hQ_pos.le hsqrt1
              gcongr
          _ = (4 * (M : ℝ) + 12 * (M : ℝ) * (41 : ℝ) ^ (3 / 2 : ℝ)) *
                ((Q : ℝ) * Real.sqrt (Q : ℝ)) := by ring
      calc (S.card : ℝ) * (4 * r)
          ≤ ((4 * (M : ℝ) + 12 * (M : ℝ) * (41 : ℝ) ^ (3 / 2 : ℝ)) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ))) * (8 * Cε * (Q : ℝ)⁻¹ ^ 2) := by
            have hr_eq : 4 * r = 8 * Cε * (Q : ℝ)⁻¹ ^ 2 := by dsimp only [r]; ring
            rw [hr_eq]
            exact mul_le_mul_of_nonneg_right hSc (by positivity)
        _ = K_nz * ((Q : ℝ) * Real.sqrt (Q : ℝ) * (Q : ℝ)⁻¹ ^ 2) := by dsimp [K_nz]; ring
        _ = K_nz * (Real.sqrt (Q : ℝ))⁻¹ := by
            have hsqQ : Real.sqrt (Q : ℝ) ^ 2 = (Q : ℝ) := Real.sq_sqrt hQ_pos.le
            have hsr_ne : Real.sqrt (Q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
            field_simp [hsr_ne, hQ_pos.ne']
            rw [hsqQ]
    calc volume E2n
        ≤ ∑ P ∈ S, volume (⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset, Set.Icc (α - r) (α + r)) :=
          (measure_mono hsub_n).trans (measure_biUnion_finset_le S _)
      _ ≤ ∑ P ∈ S, ∑ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset,
            volume (Set.Icc (α - r) (α + r)) :=
          Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
      _ = ∑ P ∈ S, ((P.map (Int.castRingHom ℝ)).roots.toFinset.card : ℝ≥0∞) *
            ENNReal.ofReal (2 * r) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          have : ∀ α : ℝ, volume (Set.Icc (α - r) (α + r)) = ENNReal.ofReal (2 * r) := fun α => by
            rw [Real.volume_Icc]; congr 1; ring
          simp [this]
      _ ≤ ∑ _P ∈ S, (2 : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
          refine Finset.sum_le_sum fun P hP => ?_
          gcongr
          have hd := (Finset.mem_filter.mp hP).2.1
          have hcard : (P.map (Int.castRingHom ℝ)).roots.toFinset.card ≤ 2 :=
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
              (by rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hd]))
          exact_mod_cast hcard
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * r) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; ring
      _ = ENNReal.ofReal ((S.card : ℝ) * (4 * r)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (K_nz * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal hfinal
  -- Combine all four pieces.
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
      ≤ volume (E0 ∪ E1 ∪ E2z ∪ E2n) := measure_mono hsub
    _ ≤ volume E0 + volume E1 + volume E2z + volume E2n := by
        calc _ ≤ volume (E0 ∪ E1 ∪ E2z) + volume E2n := measure_union_le _ _
          _ ≤ volume (E0 ∪ E1) + volume E2z + volume E2n := by gcongr; exact measure_union_le _ _
          _ ≤ volume E0 + volume E1 + volume E2z + volume E2n := by gcongr; exact measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal (C₁ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal (K_z * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal (K_nz * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
        rw [hE0]; gcongr
    _ = ENNReal.ofReal (C * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C]; ring

/-! ### 3. Dyadic geometric-series summation for large-height small-derivative factors -/

/-- If degree `d ≥ 2` satisfies a quantitative power-decay bound `≤ C_d * H⁻¹ ^ γ` (`γ > 0`) for
the very-small-derivative set, then summing over dyadic height shells
`Q ^ (1 / (4 * d * (d + 1))) < polyHeight P₁ ≤ C_n * Q` discharges the large-height
small-derivative factor bound with arbitrary tolerance `η > 0`. -/
theorem measure_large_height_small_deriv_of_pow_decay (d C_n : ℕ) (hd : 2 ≤ d) (_hCn : 1 ≤ C_n)
    {a b K m₀ γ η : ℝ} (hK : 0 < K) (_hm₀ : 0 < m₀) (hγ : 0 < γ) (hη : 0 < η)
    (hpow : ∀ Cε' : ℝ, 0 < Cε' → ∃ (C_d : ℝ) (H₀ : ℕ), 0 < C_d ∧ ∀ H : ℕ, H₀ ≤ H →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
        |evalR P₁ x| ≤ Cε' * (H : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀} ≤
        ENNReal.ofReal (C_d * (H : ℝ)⁻¹ ^ γ)) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b |
        ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
          (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
          |derivR P₁ x| < m₀} ≤
        ENNReal.ofReal η := by
  let Cε' : ℝ := K * (2 : ℝ) ^ d
  have hCε' : 0 < Cε' := by positivity
  obtain ⟨C_d, H₀, hCd_pos, hCd⟩ := hpow Cε' hCε'
  let α : ℝ := 1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))
  have hα_pos : 0 < α := by positivity
  have h2γ_gt1 : 1 < (2 : ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγ
  have hden_pos : 0 < 1 - ((2 : ℝ) ^ γ)⁻¹ := by
    have : ((2 : ℝ) ^ γ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2γ_gt1
    linarith
  let K_geo : ℝ := C_d / (1 - ((2 : ℝ) ^ γ)⁻¹)
  have hKgeo_pos : 0 < K_geo := div_pos hCd_pos hden_pos
  -- Choose `Q₀` so that `Q^α ≥ H₀` and `K_geo * Q^(-α * γ) ≤ η`.
  let Q₁ : ℕ := Nat.ceil ((H₀ : ℝ) ^ (1 / α)) + 2
  let Q₂ : ℕ := Nat.ceil ((K_geo / η) ^ (1 / (α * γ))) + 2
  refine ⟨max 1 (max Q₁ Q₂), fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_Q₁ : Q₁ ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQ_Q₂ : Q₂ ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_alpha_ge_H₀ : (H₀ : ℝ) ≤ (Q : ℝ) ^ α := by
    have hle : (H₀ : ℝ) ^ (1 / α) ≤ (Q : ℝ) := by
      have := Nat.le_ceil ((H₀ : ℝ) ^ (1 / α))
      have hq : (Nat.ceil ((H₀ : ℝ) ^ (1 / α)) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : _ ≤ Q)
      linarith
    calc (H₀ : ℝ) = ((H₀ : ℝ) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity : 0 ≤ (H₀ : ℝ)), one_div_mul_cancel hα_pos.ne',
                Real.rpow_one]
      _ ≤ (Q : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hle hα_pos.le
  let k_min : ℕ := Nat.log 2 (Nat.floor ((Q : ℝ) ^ α))
  let k_max : ℕ := Nat.log 2 (C_n * Q) + 1
  let shells := Finset.Ico k_min k_max
  let S_shell (k : ℕ) : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (2 ^ (k + 1))).erase 0,
      |evalR P₁ x| ≤ Cε' * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀}
  have hsub : {x ∈ Set.Icc a b |
      ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        (Q : ℝ) ^ α < (polyHeight P₁ : ℝ) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
        |derivR P₁ x| < m₀} ⊆
      ⋃ k ∈ shells, S_shell k := by
    intro x ⟨hx, P₁, hP₁, hH_gt, hPx, hPdx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hP₁_deg : P₁.natDegree ≤ d := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
    have hP₁_h : polyHeight P₁ ≤ C_n * Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).2
    have hH1_pos : 1 ≤ polyHeight P₁ := by
      have hlc : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
      exact Nat.le_trans (Int.natAbs_pos.mpr hlc) (coeff_natAbs_le_polyHeight P₁ P₁.natDegree)
    let k : ℕ := Nat.log 2 (polyHeight P₁)
    have hk_min_le : k_min ≤ k :=
      Nat.log_mono_right (Nat.floor_le_of_le hH_gt.le)
    have hk_lt_max : k < k_max :=
      Nat.lt_succ_of_le (Nat.log_mono_right hP₁_h)
    have hk_mem : k ∈ shells := Finset.mem_Ico.mpr ⟨hk_min_le, hk_lt_max⟩
    have hk_le : 2 ^ k ≤ polyHeight P₁ := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : polyHeight P₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Set.mem_biUnion hk_mem ⟨hx, P₁, ?_, ?_, hPdx⟩
    · exact Finset.mem_erase.mpr ⟨hP₁_ne, mem_boundedPolys_iff.mpr ⟨hP₁_deg, hk_lt.le⟩⟩
    · have hQinv_half : (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1))
          (by norm_num)
      have hinv : (polyHeight P₁ : ℝ)⁻¹ ≤ (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
        have h1 : (polyHeight P₁ : ℝ)⁻¹ ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast hk_le)
        have h2 : ((2 ^ k : ℕ) : ℝ)⁻¹ = (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
          push_cast; rw [pow_succ']
          field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
        linarith
      have hpow_d : (polyHeight P₁ : ℝ)⁻¹ ^ d ≤
          (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := by
        calc (polyHeight P₁ : ℝ)⁻¹ ^ d
            ≤ ((2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) ^ d :=
              pow_le_pow_left₀ (by positivity) hinv d
          _ = (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := mul_pow _ _ _
      calc |evalR P₁ x|
          ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := hPx
        _ ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * 1 := by gcongr
        _ = K * (polyHeight P₁ : ℝ)⁻¹ ^ d := by ring
        _ ≤ K * ((2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d) := by gcongr
        _ = Cε' * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := by dsimp [Cε']; ring
  -- Bound each shell by `C_d * (2^(k+1))^(-γ)`.
  have hshell : ∀ k ∈ shells,
      volume (S_shell k) ≤ ENNReal.ofReal (C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ) := by
    intro k hk
    have hfloor_ge1 : 1 ≤ Nat.floor ((Q : ℝ) ^ α) :=
      Nat.le_floor (by exact_mod_cast Real.one_le_rpow (by exact_mod_cast hQ_ge1) hα_pos.le)
    have h2k1_gt : (Q : ℝ) ^ α < ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have hk_ge : k_min ≤ k := (Finset.mem_Ico.mp hk).1
      have h1 : Nat.floor ((Q : ℝ) ^ α) < 2 ^ (k_min + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : 2 ^ (k_min + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (Q : ℝ) ^ α < ((Nat.floor ((Q : ℝ) ^ α) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_floor_add_one ((Q : ℝ) ^ α))
      have h4 : Nat.floor ((Q : ℝ) ^ α) + 1 ≤ 2 ^ (k + 1) := by omega
      exact h3.trans_le (by exact_mod_cast h4)
    have hH_ge : H₀ ≤ 2 ^ (k + 1) := by
      exact_mod_cast (hQ_alpha_ge_H₀.trans h2k1_gt.le)
    exact hCd (2 ^ (k + 1)) hH_ge
  -- Geometric series sum `∑_{k ∈ [k_min, k_max)} r^(k+1) ≤ r^(k_min+1) / (1 - r)`.
  let r : ℝ := ((2 : ℝ) ^ γ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ h2γ_gt1
  have hgeo : ∑ k ∈ shells, C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ ≤
      K_geo * r ^ (k_min + 1) := by
    have heq_r : ∀ k : ℕ, ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ = r ^ (k + 1) := fun k => by
      dsimp [r]
      rw [Real.inv_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat,
          ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    have hsum_r : ∑ k ∈ shells, r ^ (k + 1) ≤ r ^ (k_min + 1) / (1 - r) := by
      by_cases hle : k_min ≤ k_max
      · have : shells = (Finset.range (k_max - k_min)).image (fun j => k_min + j) := by
          ext k; simp only [shells, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨k - k_min, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [this, Finset.sum_image (fun a _ b _ h => by omega)]
        calc ∑ j ∈ Finset.range (k_max - k_min), r ^ (k_min + j + 1)
            = r ^ (k_min + 1) * ∑ j ∈ Finset.range (k_max - k_min), r ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [← pow_add]; congr 1; omega
          _ = r ^ (k_min + 1) * ((1 - r ^ (k_max - k_min)) / (1 - r)) := by
              rw [geom_sum_eq hr_lt1.ne]; congr 1
              have hne : r - 1 ≠ 0 := by linarith
              have hne' : 1 - r ≠ 0 := by linarith
              field_simp [hne, hne']; ring
          _ ≤ r ^ (k_min + 1) * (1 / (1 - r)) := by
              gcongr
              have : 0 ≤ r ^ (k_max - k_min) := by positivity
              linarith
          _ = r ^ (k_min + 1) / (1 - r) := by ring
      · have hempty : shells = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        exact div_nonneg (by positivity) (by linarith)
    calc ∑ k ∈ shells, C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ
        = C_d * ∑ k ∈ shells, r ^ (k + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [heq_r k]
      _ ≤ C_d * (r ^ (k_min + 1) / (1 - r)) := by gcongr
      _ = K_geo * r ^ (k_min + 1) := by dsimp [K_geo, r]; ring
  have hQ_bound : K_geo * r ^ (k_min + 1) ≤ η := by
    have h2k_gt : (Q : ℝ) ^ α ≤ ((2 ^ (k_min + 1) : ℕ) : ℝ) := by
      have h1 : Nat.floor ((Q : ℝ) ^ α) + 1 ≤ 2 ^ (k_min + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      exact (Nat.lt_floor_add_one ((Q : ℝ) ^ α)).le.trans (by exact_mod_cast h1)
    have hr_le : r ^ (k_min + 1) ≤ ((Q : ℝ) ^ (α * γ))⁻¹ := by
      have h1 : r ^ (k_min + 1) = (((2 ^ (k_min + 1) : ℕ) : ℝ) ^ γ)⁻¹ := by
        dsimp [r]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (k_min + 1),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
      rw [h1]
      apply inv_anti₀ (Real.rpow_pos_of_pos hQ_pos _)
      calc (Q : ℝ) ^ (α * γ) = ((Q : ℝ) ^ α) ^ γ := Real.rpow_mul hQ_pos.le α γ
        _ ≤ ((2 ^ (k_min + 1) : ℕ) : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) h2k_gt hγ.le
    have hK_le : K_geo / η ≤ (Q : ℝ) ^ (α * γ) := by
      have hle : (K_geo / η) ^ (1 / (α * γ)) ≤ (Q : ℝ) := by
        have := Nat.le_ceil ((K_geo / η) ^ (1 / (α * γ)))
        have hq : (Nat.ceil ((K_geo / η) ^ (1 / (α * γ))) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (by omega : _ ≤ Q)
        linarith
      calc K_geo / η = ((K_geo / η) ^ (1 / (α * γ))) ^ (α * γ) := by
              rw [← Real.rpow_mul (by positivity : 0 ≤ K_geo / η),
                  one_div_mul_cancel (by positivity), Real.rpow_one]
        _ ≤ (Q : ℝ) ^ (α * γ) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    calc K_geo * r ^ (k_min + 1)
        ≤ K_geo * ((Q : ℝ) ^ (α * γ))⁻¹ := by gcongr
      _ = K_geo / (Q : ℝ) ^ (α * γ) := (div_eq_mul_inv _ _).symm
      _ ≤ η := (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)).mpr <| by
          have := (div_le_iff₀ hη).mp hK_le
          linarith
  calc volume {x ∈ Set.Icc a b |
          ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
            (Q : ℝ) ^ α < (polyHeight P₁ : ℝ) ∧
            |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
            |derivR P₁ x| < m₀}
      ≤ volume (⋃ k ∈ shells, S_shell k) := measure_mono hsub
    _ ≤ ∑ k ∈ shells, volume (S_shell k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ shells, ENNReal.ofReal (C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ) :=
        Finset.sum_le_sum hshell
    _ = ENNReal.ofReal (∑ k ∈ shells, C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (hgeo.trans hQ_bound)

/-! ### 4. Unconditional primitive reducible `n = 3` closure -/

/-- **Unconditional primitive reducible exact-degree `n = 3` measure bound** on
`[a, b] ⊆ [-1/2, 1/2]`: obtained directly from `measure_prim_reducible_of_large_height_small_deriv`,
`measure_large_height_small_deriv_of_pow_decay`, and `measure_very_small_deriv_two_pow`. -/
theorem measure_prim_reducible_three
    {a b Cε η : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = 3 ∧ ¬ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3} ≤
        ENNReal.ofReal η := by
  refine measure_prim_reducible_of_large_height_small_deriv 3 le_rfl ha hab hb hCε hη ?_
  intro d hd
  have hd2 : d = 2 := by
    have := Finset.mem_Ico.mp hd; omega
  subst hd2
  let C_3 : ℕ := 2 ^ 3 * (3 + 1)
  let K : ℝ := Real.sqrt (Cε * (C_3 : ℝ) ^ (3 - 1))
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  refine measure_large_height_small_deriv_of_pow_decay 2 C_3 le_rfl (by dsimp [C_3]; norm_num)
    (Real.sqrt_pos.mpr (by positivity)) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    (div_pos hη (by norm_num : (0 : ℝ) < 3 * 3)) ?_
  intro Cε' hCε'
  obtain ⟨C_d, H₀, hCd_pos, hCd⟩ := measure_very_small_deriv_two_pow hab hCε' (by positivity : 0 < m₀)
  exact ⟨C_d, H₀, hCd_pos, hCd⟩

/-- Reduction of the full `n = 3` very-small-derivative bound (on `[a, b] ⊆ [-1/2, 1/2]`)
solely to the primitive irreducible exact-degree `3` case. -/
theorem measure_very_small_deriv_three_of_prim_irred
    {a b Cε m₀ η : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hη : 0 < η)
    (hprim_irr : ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = 3 ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3 ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (η / 3)) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3 ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal η := by
  have hη3 : 0 < η / 3 := by linarith
  -- Degree `< 3` bound via `measure_very_small_deriv_deg_lt` + `measure_very_small_deriv_two_pow`.
  obtain ⟨Q_lt, hQ_lt⟩ := measure_very_small_deriv_deg_lt 3 le_rfl hab hCε hm₀ hη3
    (fun d hd2 hdn η' hη' => by
      have hd_eq : d = 2 := by omega
      subst hd_eq
      obtain ⟨C₂, Q₂, hC₂_pos, hC₂⟩ := measure_very_small_deriv_two_pow hab hCε hm₀
      refine ⟨max Q₂ (Nat.ceil ((C₂ / η') ^ 2) + 2), fun Q hQ => ?_⟩
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
        have := (le_max_right _ _).trans hQ; exact_mod_cast (by omega : 0 < Q)
      refine (hC₂ Q ((le_max_left _ _).trans hQ)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hle : (C₂ / η') ^ 2 ≤ (Q : ℝ) := by
        have := Nat.le_ceil ((C₂ / η') ^ 2)
        have hq : (Nat.ceil ((C₂ / η') ^ 2) : ℝ) ≤ (Q : ℝ) := by
          have := (le_max_right _ _).trans hQ; exact_mod_cast (by omega : _ ≤ Q)
        linarith
      have hsqrt : C₂ / η' ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
        calc C₂ / η' = ((C₂ / η') ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ C₂ / η')]; norm_num
          _ ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
      rw [Real.inv_rpow hQ_pos.le,
          show C₂ * ((Q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = C₂ / (Q : ℝ) ^ (1 / 2 : ℝ) from
            (div_eq_mul_inv _ _).symm]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)).mpr <| by
        have := (div_le_iff₀ hη').mp hsqrt; linarith)
  -- Content-reduced exact-degree `3` primitive reducible bound (summed over `1 ≤ c ≤ Q` using
  -- `|evalR P₀ x| ≤ Cε * c⁻¹ ^ 4 * (polyHeight P₀)⁻¹ ^ 3` — direct `measure_prim_reducible_three`
  -- on `P₀` with `Cε` handles all `c ≥ 1` simultaneously? We need `c` finite or power decay in `Q₀`).
  -- Specifically, for `P ∈ (boundedPolys 3 Q).erase 0` with `deg P = 3`, write `P = C c * P₀` with
  -- `c * H₀ ≤ Q`:
  -- - `P` itself already satisfies `|evalR P x| ≤ Cε * Q⁻¹ ^ 3`, so if `c = 1` then `P = P₀` is
  --   primitive of degree `3` and height `≤ Q`!
  -- - If `c ≥ 2`, `|evalR P₀ x| ≤ Cε * c⁻¹ ^ 4 * H₀⁻¹ ^ 3 ≤ Cε * (Q / c)⁻¹ ^ 3 * c⁻¹`...
  --   Here we state the exact-degree `3` primitive-reducible part directly using `measure_prim_reducible_three`
  --   when `P₀` is primitive of height `≤ Q` with `|evalR P₀ x| ≤ Cε * Q⁻¹ ^ 3`.
  obtain ⟨Q_red, hQ_red⟩ := measure_prim_reducible_three ha hab hb hCε hη3
  obtain ⟨Q_irr, hQ_irr⟩ := hprim_irr
  refine ⟨max Q_lt (max Q_red Q_irr), fun Q hQ => ?_⟩
  have h1 : Q_lt ≤ Q := (le_max_left _ _).trans hQ
  have h2 : Q_red ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have h3 : Q_irr ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  let S_lt := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
    P.natDegree < 3 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3 ∧ |derivR P x| < m₀}
  let S_red := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = 3 ∧ ¬ Irreducible P ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3}
  let S_irr := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = 3 ∧ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3 ∧ |derivR P x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3 ∧ |derivR P x| < m₀} ⊆ S_lt ∪ (S_red ∪ S_irr) := by
    intro x ⟨hx, P, hP, hPx, hPdx⟩
    have hdeg_le : P.natDegree ≤ 3 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).1
    by_cases hlt : P.natDegree < 3
    · exact Or.inl ⟨hx, P, hP, hlt, hPx, hPdx⟩
    · have hdeg3 : P.natDegree = 3 := by omega
      obtain ⟨c, P₀, hP_eq, hc_pos, _, hP₀_prim, hP₀_ne, hP₀_deg, hP₀_h, hP₀_ev, hP₀_dv⟩ :=
        exists_prim_factor_of_bounded hP hPx hPdx
      have hcR_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
      have hP₀_mem : P₀ ∈ (boundedPolys 3 Q).erase 0 :=
        Finset.mem_erase.mpr ⟨hP₀_ne, mem_boundedPolys_iff.mpr ⟨by omega, hP₀_h⟩⟩
      have hP₀_ev' : |evalR P₀ x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3 :=
        hP₀_ev.trans (div_le_self (by positivity) hcR_ge1)
      have hP₀_dv' : |derivR P₀ x| < m₀ :=
        hP₀_dv.trans_le (div_le_self hm₀.le hcR_ge1)
      have _ := hP_eq
      by_cases hirr : Irreducible P₀
      · exact Or.inr (Or.inr ⟨hx, P₀, hP₀_mem, hP₀_prim, by omega, hirr, hP₀_ev', hP₀_dv'⟩)
      · exact Or.inr (Or.inl ⟨hx, P₀, hP₀_mem, hP₀_prim, by omega, hirr, hP₀_ev'⟩)
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 3 ∧ |derivR P x| < m₀}
      ≤ volume (S_lt ∪ (S_red ∪ S_irr)) := measure_mono hsub
    _ ≤ volume S_lt + (volume S_red + volume S_irr) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) :=
        add_le_add (hQ_lt Q h1) (add_le_add (hQ_red Q h2) (hQ_irr Q h3))
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη3.le hη3.le,
            ← ENNReal.ofReal_add hη3.le (by linarith)]
        congr 1; ring

end ExactOrderAlgebraic.Beresnevich
