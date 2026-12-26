import ExactOrderAlgebraic.Beresnevich.SprindzukInessential
import Mathlib.Tactic

/-!
# Power-Law Primitive Reducible Exact-Degree `n ≥ 3` Bound

This module strengthens `SprindzukInessential.measure_prim_reducible_all_n_eta` from an `≤ η`
bound to an explicit **power-law decay** bound `≤ ENNReal.ofReal (C * (Q : ℝ) ^ (-δ))` (`δ > 0`)
for all primitive reducible exact-degree `n ≥ 3` polynomials on `[a, b] ⊆ [-1/2, 1/2]`, assuming
the power-law very-small-derivative bound for all `2 ≤ d < n`.

All results build directly on `ExactOrderAlgebraic.Beresnevich.SprindzukInessential` without
editing any existing `.lean` files.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Power-law small-height factor bound -/

/-- Power-law version of `SprindzukFinal.measure_small_height_factor_le` with explicit exponent
`δ = 1 / (4 * d)`. -/
theorem measure_small_height_factor_pow (d : ℕ) (hd : 1 ≤ d)
    {K : ℝ} (hK : 0 < K) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
        (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(1 / (4 * (d : ℝ))))) := by
  let K_tot : ℝ := (3 : ℝ) ^ (d + 1) * (2 * (d : ℝ) * K ^ (1 / (d : ℝ)))
  have hK_tot_pos : 0 < K_tot := by positivity
  let Q_deg0 : ℕ := Nat.ceil (K ^ 2) + 2
  refine ⟨K_tot, max 1 Q_deg0, hK_tot_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_deg0 : Q_deg0 ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let H_s : ℕ := Nat.floor ((Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))))
  have hH_s_ge1 : 1 ≤ H_s := Nat.le_floor <| by
    exact_mod_cast Real.one_le_rpow (by exact_mod_cast hQ_ge1) (by positivity)
  let r : ℝ := K ^ (1 / (d : ℝ)) * (Q : ℝ)⁻¹ ^ (1 / (2 * (d : ℝ)))
  have hr_pos : 0 < r := by positivity
  have hK_lt : K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) < 1 := by
    have hle : K ^ 2 < (Q : ℝ) := by
      have := Nat.le_ceil (K ^ 2)
      have hq : (Nat.ceil (K ^ 2) : ℝ) + 1 < (Q : ℝ) := by
        exact_mod_cast (by dsimp [Q_deg0] at hQ_deg0; omega : Nat.ceil (K ^ 2) + 1 < Q)
      linarith
    have hsqrt : K < (Q : ℝ) ^ (1 / 2 : ℝ) := by
      calc K = (K ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ K)]
              norm_num
        _ < (Q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (by positivity) hle (by norm_num)
    rw [Real.inv_rpow hQ_pos.le,
        show K * ((Q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = K / (Q : ℝ) ^ (1 / 2 : ℝ) from
          (div_eq_mul_inv _ _).symm]
    exact (div_lt_one (Real.rpow_pos_of_pos hQ_pos _)).mpr hsqrt
  have hsub : {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
      (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)} ⊆
      ⋃ P₁ ∈ (boundedPolys d H_s).erase 0,
        {x : ℝ | ∃ α : ℂ, Polynomial.aeval α P₁ = 0 ∧ ‖(x : ℂ) - α‖ ≤ r} := by
    intro x ⟨P₁, hP₁, hHs_le, hPx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hP₁_deg : P₁.natDegree ≤ d := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
    have hP₁_h_s : polyHeight P₁ ≤ H_s := Nat.le_floor hHs_le
    have hP₁_mem : P₁ ∈ (boundedPolys d H_s).erase 0 :=
      Finset.mem_erase.mpr ⟨hP₁_ne, mem_boundedPolys_iff.mpr ⟨hP₁_deg, hP₁_h_s⟩⟩
    have hH1_ge1 : (1 : ℝ) ≤ (polyHeight P₁ : ℝ) := by
      have hlc : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
      have h1 : 1 ≤ (P₁.coeff P₁.natDegree).natAbs := Int.natAbs_pos.mpr hlc
      exact_mod_cast h1.trans (coeff_natAbs_le_polyHeight P₁ P₁.natDegree)
    have hPx_simple : |evalR P₁ x| ≤ K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
      have hinv1 : (polyHeight P₁ : ℝ)⁻¹ ^ d ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hH1_ge1)
      exact hPx.trans <| by
        calc K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)
            ≤ K * 1 * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by gcongr
          _ = K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by ring
    have hdeg_ge1 : 1 ≤ P₁.natDegree := by
      by_contra h0
      have hd0 : P₁.natDegree = 0 := by omega
      have hC : P₁ = Polynomial.C (P₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc_ne : P₁.coeff 0 ≠ 0 := fun h => hP₁_ne (by rw [hC, h, map_zero])
      have hev1 : (1 : ℝ) ≤ |evalR P₁ x| := by
        have : evalR P₁ x = (P₁.coeff 0 : ℝ) := by rw [hC]; simp [evalR]
        rw [this]; exact_mod_cast Int.one_le_abs hc_ne
      linarith
    obtain ⟨α, hα_root, hα_dist⟩ := exists_close_complex_root hP₁_ne hdeg_ge1 x
    have hlc_ge1 : (1 : ℝ) ≤ |(P₁.leadingCoeff : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne)
    have hpow_le : ‖(x : ℂ) - α‖ ^ P₁.natDegree ≤ K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) :=
      hα_dist.trans <| (div_le_self (abs_nonneg _) hlc_ge1).trans hPx_simple
    have hdist_r : ‖(x : ℂ) - α‖ ≤ r := by
      have hmin_le : ‖(x : ℂ) - α‖ ^ d ≤ K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
        by_cases hlt1 : ‖(x : ℂ) - α‖ ≤ 1
        · exact (pow_le_pow_of_le_one (norm_nonneg _) hlt1 hP₁_deg).trans hpow_le
        · have h1 : ‖(x : ℂ) - α‖ ^ P₁.natDegree ≥ 1 := one_le_pow₀ (le_of_not_ge hlt1)
          linarith
      have hr_pow : r ^ d = K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
        dsimp [r]
        rw [mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK.le,
            one_div_mul_cancel hd_pos.ne', Real.rpow_one,
            ← Real.rpow_natCast ((Q : ℝ)⁻¹ ^ _), ← Real.rpow_mul (by positivity : 0 ≤ (Q : ℝ)⁻¹)]
        congr 2; field_simp [hd_pos.ne']
      exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) hr_pos.le (by rw [hr_pow]; exact hmin_le)
    exact Set.mem_biUnion hP₁_mem ⟨α, hα_root, hdist_r⟩
  calc volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
          (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)}
      ≤ volume (⋃ P₁ ∈ (boundedPolys d H_s).erase 0,
          {x : ℝ | ∃ α : ℂ, Polynomial.aeval α P₁ = 0 ∧ ‖(x : ℂ) - α‖ ≤ r}) :=
        measure_mono hsub
    _ ≤ ∑ P₁ ∈ (boundedPolys d H_s).erase 0,
          volume {x : ℝ | ∃ α : ℂ, Polynomial.aeval α P₁ = 0 ∧ ‖(x : ℂ) - α‖ ≤ r} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _P₁ ∈ (boundedPolys d H_s).erase 0, ENNReal.ofReal (2 * (d : ℝ) * r) := by
        refine Finset.sum_le_sum fun P₁ hP₁ => ?_
        have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
        have hP₁_deg : P₁.natDegree ≤ d := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
        refine (measure_close_complex_roots_le hP₁_ne hr_pos).trans ?_
        apply ENNReal.ofReal_le_ofReal; gcongr
    _ = (((boundedPolys d H_s).erase 0).card : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * r) := by simp
    _ ≤ ((boundedPolys d H_s).card : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * r) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) zero_le
    _ = ENNReal.ofReal (((boundedPolys d H_s).card : ℝ) * (2 * (d : ℝ) * r)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (K_tot * (Q : ℝ) ^ (-(1 / (4 * (d : ℝ))))) := by
        apply ENNReal.ofReal_le_ofReal
        have hcard : ((boundedPolys d H_s).card : ℝ) ≤
            (3 : ℝ) ^ (d + 1) * (Q : ℝ) ^ (1 / (4 * (d : ℝ))) := by
          have hc := card_boundedPolys_le d H_s
          have h2H1 : ((2 * H_s + 1 : ℕ) : ℝ) ≤ 3 * (H_s : ℝ) := by
            have : (1 : ℝ) ≤ (H_s : ℝ) := by exact_mod_cast hH_s_ge1
            push_cast; linarith
          have hHs_r : (H_s : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) :=
            Nat.floor_le (by positivity)
          have hpow : ((Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)))) ^ (d + 1) =
              (Q : ℝ) ^ (1 / (4 * (d : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]
            congr 1; have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hd_pos.ne', hd1_ne]
          calc ((boundedPolys d H_s).card : ℝ)
              ≤ ((2 * H_s + 1 : ℕ) : ℝ) ^ (d + 1) := by exact_mod_cast hc
            _ ≤ (3 * (H_s : ℝ)) ^ (d + 1) := pow_le_pow_left₀ (by positivity) h2H1 (d + 1)
            _ = (3 : ℝ) ^ (d + 1) * (H_s : ℝ) ^ (d + 1) := mul_pow _ _ _
            _ ≤ (3 : ℝ) ^ (d + 1) *
                  ((Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)))) ^ (d + 1) := by gcongr
            _ = (3 : ℝ) ^ (d + 1) * (Q : ℝ) ^ (1 / (4 * (d : ℝ))) := by rw [hpow]
        have hQ_cancel : (Q : ℝ) ^ (1 / (4 * (d : ℝ))) * (Q : ℝ)⁻¹ ^ (1 / (2 * (d : ℝ))) =
            (Q : ℝ) ^ (-(1 / (4 * (d : ℝ)))) := by
          rw [Real.inv_rpow hQ_pos.le, Real.rpow_neg hQ_pos.le,
              show (1 / (2 * (d : ℝ))) = 1 / (4 * (d : ℝ)) + 1 / (4 * (d : ℝ)) by
                field_simp [hd_pos.ne']; ring,
              Real.rpow_add hQ_pos, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos hQ_pos _).ne', one_mul]
        calc ((boundedPolys d H_s).card : ℝ) * (2 * (d : ℝ) * r)
            ≤ ((3 : ℝ) ^ (d + 1) * (Q : ℝ) ^ (1 / (4 * (d : ℝ)))) * (2 * (d : ℝ) * r) := by
              gcongr
          _ = K_tot * ((Q : ℝ) ^ (1 / (4 * (d : ℝ))) * (Q : ℝ)⁻¹ ^ (1 / (2 * (d : ℝ)))) := by
              dsimp [K_tot, r]; ring
          _ = K_tot * (Q : ℝ) ^ (-(1 / (4 * (d : ℝ)))) := by rw [hQ_cancel]

/-! ### 2. Power-law large-derivative dyadic factor bound -/

/-- Power-law version of `SprindzukReducibleAndInessential.measure_dyadic_large_deriv_factor_le`
with explicit exponent `δ = 1 / 4`. -/
theorem measure_dyadic_large_deriv_factor_pow (d C_n : ℕ) (hd : 1 ≤ d) (hCn : 1 ≤ C_n)
    {a b K : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hK : 0 < K) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
        2 * (b - a)⁻¹ ≤ |derivR P₁ x|} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
  let K_shell : ℝ := (4 + 32 * (d : ℝ) * (3 : ℝ) ^ d) * (b - a) * (2 : ℝ) ^ d * K
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hK_shell_pos : 0 < K_shell := by positivity
  let K_small : ℝ := 4 * (d : ℝ) ^ 4 * (b - a) ^ 2 * (2 : ℝ) ^ d * K
  let Q_small : ℕ := Nat.ceil (K_small ^ 2) + 2
  let K_tot : ℝ := 8 * (C_n : ℝ) ^ (1 / 4 : ℝ) * K_shell
  have hK_tot_pos : 0 < K_tot := by positivity
  have hlog_le : ∀ m : ℕ, 1 ≤ m →
      ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 8 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    intro m hm
    let k : ℕ := Nat.log 2 m
    have hpow : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hk_le : (k + 1 : ℝ) ≤ 8 * ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := by
      have hnat : (k + 1) ^ 4 ≤ 8 ^ 4 * 2 ^ k := by
        induction k with
        | zero => norm_num
        | succ j ih =>
          by_cases hj : j ≤ 15
          · interval_cases j <;> norm_num
          · have h1 : (j + 2) ^ 4 ≤ 2 * (j + 1) ^ 4 := by
              obtain ⟨t, rfl⟩ : ∃ t, j = t + 16 := ⟨j - 16, by omega⟩
              have hdiff : (0 : ℤ) ≤ 2 * ((t : ℤ) + 17) ^ 4 - ((t : ℤ) + 18) ^ 4 := by
                have heq : 2 * ((t : ℤ) + 17) ^ 4 - ((t : ℤ) + 18) ^ 4 =
                    (t : ℤ) ^ 4 + 64 * (t : ℤ) ^ 3 + 1524 * (t : ℤ) ^ 2 + 15976 * (t : ℤ) + 62066 := by
                  ring
                rw [heq]; positivity
              have hle : ((t + 16 + 2 : ℕ) : ℤ) ^ 4 ≤ 2 * ((t + 16 + 1 : ℕ) : ℤ) ^ 4 := by
                push_cast; linarith
              exact_mod_cast hle
            calc (j + 1 + 1) ^ 4 = (j + 2) ^ 4 := by ring
              _ ≤ 2 * (j + 1) ^ 4 := h1
              _ ≤ 2 * (8 ^ 4 * 2 ^ j) := Nat.mul_le_mul_left 2 ih
              _ = 8 ^ 4 * 2 ^ (j + 1) := by ring
      have h1 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ (8 : ℝ) ^ 4 * (2 : ℝ) ^ k := by exact_mod_cast hnat
      have h2 : (((k + 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤
          ((8 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hl : (((k + 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (k + 1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        norm_num
      have hr : ((8 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) =
          8 * ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (8 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num
      linarith
    have hmono : ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) (by norm_num)
    exact (by exact_mod_cast hk_le : ((k + 1 : ℕ) : ℝ) ≤ 8 * ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)).trans
      (by gcongr)
  refine ⟨K_tot, max 1 Q_small, hK_tot_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_small : Q_small ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let S_shell (k : ℕ) : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (2 ^ (k + 1))).erase 0,
      |evalR P₁ x| ≤ (2 : ℝ) ^ d * K * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
      2 * (b - a)⁻¹ ≤ |derivR P₁ x|}
  have hsub : {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
      2 * (b - a)⁻¹ ≤ |derivR P₁ x|} ⊆
      ⋃ k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1), S_shell k := by
    intro x ⟨hx, P₁, hP₁, hPx, hPdx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hP₁_deg : P₁.natDegree ≤ d := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
    have hP₁_h : polyHeight P₁ ≤ C_n * Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).2
    have hH1_pos : 1 ≤ polyHeight P₁ := by
      have hlc : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
      exact Nat.le_trans (Int.natAbs_pos.mpr hlc) (coeff_natAbs_le_polyHeight P₁ P₁.natDegree)
    let k : ℕ := Nat.log 2 (polyHeight P₁)
    have hk_mem : k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hP₁_h))
    have hk_le : 2 ^ k ≤ polyHeight P₁ := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : polyHeight P₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Set.mem_biUnion hk_mem ⟨hx, P₁,
      Finset.mem_erase.mpr ⟨hP₁_ne, mem_boundedPolys_iff.mpr ⟨hP₁_deg, hk_lt.le⟩⟩, ?_, hPdx⟩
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
      _ ≤ K * ((2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by gcongr
      _ = (2 : ℝ) ^ d * K * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by ring
  have hshell_le : ∀ k : ℕ,
      volume (S_shell k) ≤ ENNReal.ofReal (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
    intro k
    let H : ℕ := 2 ^ (k + 1)
    have hH_ge1 : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    let ε : ℝ := (2 : ℝ) ^ d * K * (H : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)
    have hε_pos : 0 < ε := by positivity
    have hsmall_B1 : 4 * (d : ℝ) ^ 4 * (H : ℝ) * (b - a) ^ 2 * ε ≤ 1 := by
      have hH_cancel : (H : ℝ) * (H : ℝ)⁻¹ ^ d = (H : ℝ)⁻¹ ^ (d - 1) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd_eq, pow_succ']
        rw [← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
      have hH_inv_le1 : (H : ℝ)⁻¹ ^ (d - 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hH_ge1))
      have hK_le : K_small * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 := by
        have hle : K_small ^ 2 ≤ (Q : ℝ) := by
          have := Nat.le_ceil (K_small ^ 2)
          have hq : (Nat.ceil (K_small ^ 2) : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast (by dsimp [Q_small] at hQ_small; omega : Nat.ceil (K_small ^ 2) ≤ Q)
          linarith
        have hsqrt : K_small ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
          calc K_small = (K_small ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ K_small)]
                  norm_num
            _ ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        rw [Real.inv_rpow hQ_pos.le,
            show K_small * ((Q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = K_small / (Q : ℝ) ^ (1 / 2 : ℝ) from
              (div_eq_mul_inv _ _).symm]
        exact (div_le_one (Real.rpow_pos_of_pos hQ_pos _)).mpr hsqrt
      calc 4 * (d : ℝ) ^ 4 * (H : ℝ) * (b - a) ^ 2 * ε
          = K_small * ((H : ℝ) * (H : ℝ)⁻¹ ^ d) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
              dsimp [K_small, ε]; ring
        _ = K_small * (H : ℝ)⁻¹ ^ (d - 1) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by rw [hH_cancel]
        _ ≤ K_small * 1 * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by gcongr
        _ = K_small * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by ring
        _ ≤ 1 := hK_le
    refine (measure_B1_le hd ha hab hb hε_pos hsmall_B1).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h2H1 : ((2 * H + 1 : ℕ) : ℝ) ≤ 3 * (H : ℝ) := by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
      push_cast; linarith
    have hpow_cancel : ((2 * H + 1 : ℕ) : ℝ) ^ d * (H : ℝ)⁻¹ ^ d ≤ (3 : ℝ) ^ d := by
      calc ((2 * H + 1 : ℕ) : ℝ) ^ d * (H : ℝ)⁻¹ ^ d
          ≤ (3 * (H : ℝ)) ^ d * (H : ℝ)⁻¹ ^ d := by gcongr
        _ = (3 : ℝ) ^ d * ((H : ℝ) * (H : ℝ)⁻¹) ^ d := by rw [mul_pow, mul_pow]; ring
        _ = (3 : ℝ) ^ d := by rw [mul_inv_cancel₀ hH_pos.ne', one_pow, mul_one]
    have hinv_d : (H : ℝ)⁻¹ ^ d ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hH_ge1))
    calc (4 + 32 * (d : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ d) * ε * (b - a)
        = (4 * (H : ℝ)⁻¹ ^ d + 32 * (d : ℝ) * (((2 * H + 1 : ℕ) : ℝ) ^ d * (H : ℝ)⁻¹ ^ d)) *
            (b - a) * (2 : ℝ) ^ d * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by dsimp [ε]; ring
      _ ≤ (4 * 1 + 32 * (d : ℝ) * (3 : ℝ) ^ d) *
            (b - a) * (2 : ℝ) ^ d * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by gcongr
      _ = K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by dsimp [K_shell]; ring
  calc volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
          2 * (b - a)⁻¹ ≤ |derivR P₁ x|}
      ≤ volume (⋃ k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1), S_shell k) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1), volume (S_shell k) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1),
          ENNReal.ofReal (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun k _ => hshell_le k
    _ = ((Nat.log 2 (C_n * Q) + 1 : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by simp
    _ = ENNReal.ofReal (((Nat.log 2 (C_n * Q) + 1 : ℕ) : ℝ) *
          (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (K_tot * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have hm1 : 1 ≤ C_n * Q := Nat.mul_pos hCn hQ_ge1
        have hlg := hlog_le (C_n * Q) hm1
        have hrp_mul : ((C_n * Q : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
            (C_n : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) := by
          push_cast; exact Real.mul_rpow (by positivity) (by positivity)
        have hQ_cancel : (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) =
            (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.inv_rpow hQ_pos.le, Real.rpow_neg hQ_pos.le,
              show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num,
              Real.rpow_add hQ_pos, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos hQ_pos _).ne', one_mul]
        calc ((Nat.log 2 (C_n * Q) + 1 : ℕ) : ℝ) * (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ))
            ≤ (8 * ((C_n * Q : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = K_tot * ((Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
              rw [hrp_mul]; dsimp [K_tot]; ring
          _ = K_tot * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hQ_cancel]

/-! ### 3. Power-law degree-`1` factor bound -/

/-- Power-law version of `SprindzukReducibleAndInessential.measure_small_factor_deg_one_le`
with explicit exponent `δ = 1 / 4`. -/
theorem measure_small_factor_deg_one_pow (C_n : ℕ) (hCn : 1 ≤ C_n)
    {a b K : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hK : 0 < K) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hm₀ : 0 < m₀ := by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  obtain ⟨C_lg, Q_lg, hClg_pos, hQ_lg⟩ :=
    measure_dyadic_large_deriv_factor_pow 1 C_n le_rfl hCn ha hab hb hK
  let A₁ : Finset ℤ := (Finset.Icc (-(Nat.floor m₀ : ℤ)) (Nat.floor m₀ : ℤ)).erase 0
  let M_const : ℝ := (A₁.card : ℝ) * (2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K)
  let Q_sm : ℕ := Nat.ceil (K ^ 2) + 2
  refine ⟨C_lg + M_const, max 1 (max Q_lg Q_sm), by
    have hM_nn : 0 ≤ M_const := by positivity
    linarith, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_lg : Q_lg ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge_sm : Q_sm ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  have hQinv_half : (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hQ_ge1R) (by norm_num)
  let S_lg := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ 1 * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
    m₀ ≤ |derivR P₁ x|}
  let S_sm0 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    P₁.natDegree = 0 ∧ |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)}
  let S_sm1 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    P₁.natDegree = 1 ∧ |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
    |derivR P₁ x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)} ⊆
      S_lg ∪ (S_sm0 ∪ S_sm1) := by
    intro x ⟨hx, P₁, hP₁, hPx⟩
    by_cases hdv : m₀ ≤ |derivR P₁ x|
    · exact Or.inl ⟨hx, P₁, hP₁, by simpa using hPx, hdv⟩
    · have hdeg : P₁.natDegree ≤ 1 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
      rcases (by omega : P₁.natDegree = 0 ∨ P₁.natDegree = 1) with hd0 | hd1
      · exact Or.inr (Or.inl ⟨hx, P₁, hP₁, hd0, hPx⟩)
      · exact Or.inr (Or.inr ⟨hx, P₁, hP₁, hd1, hPx, lt_of_not_ge hdv⟩)
  have hS_sm0 : S_sm0 = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, P₁, hP₁, hd0, hPx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hC : P₁ = Polynomial.C (P₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc_ne : P₁.coeff 0 ≠ 0 := fun h0 => hP₁_ne (by rw [hC, h0, map_zero])
    have hev : (1 : ℝ) ≤ |evalR P₁ x| := by
      have : evalR P₁ x = (P₁.coeff 0 : ℝ) := by rw [hC]; simp [evalR]
      rw [this]; exact_mod_cast Int.one_le_abs hc_ne
    have hH1 : (1 : ℝ) ≤ (polyHeight P₁ : ℝ) := by
      have h1 : 1 ≤ (P₁.coeff 0).natAbs := Int.natAbs_pos.mpr hc_ne
      exact_mod_cast h1.trans (coeff_natAbs_le_polyHeight P₁ 0)
    have hK_lt : K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) < 1 := by
      have hle : K ^ 2 < (Q : ℝ) := by
        have := Nat.le_ceil (K ^ 2)
        have hq : (Nat.ceil (K ^ 2) : ℝ) + 1 < (Q : ℝ) := by
          exact_mod_cast (by dsimp [Q_sm] at hQ_ge_sm; omega : Nat.ceil (K ^ 2) + 1 < Q)
        linarith
      have hsqrt : K < (Q : ℝ) ^ (1 / 2 : ℝ) := by
        calc K = (K ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ K)]
                norm_num
          _ < (Q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (by positivity) hle (by norm_num)
      rw [Real.inv_rpow hQ_pos.le,
          show K * ((Q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = K / (Q : ℝ) ^ (1 / 2 : ℝ) from
            (div_eq_mul_inv _ _).symm]
      exact (div_lt_one (Real.rpow_pos_of_pos hQ_pos _)).mpr hsqrt
    have hinv_le : (polyHeight P₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH1
    have hle1 : |evalR P₁ x| ≤ K * 1 * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := hPx.trans (by gcongr)
    linarith
  have hS_sm1 : volume S_sm1 ≤ ENNReal.ofReal (M_const * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
    let A₀ (a₁ : ℤ) : Finset ℤ :=
      Finset.Icc (-(Nat.ceil (2 * (|a₁| : ℝ) + K) : ℤ))
                 (Nat.ceil (2 * (|a₁| : ℝ) + K) : ℤ)
    have hsub1 : S_sm1 ⊆ ⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
        Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)
                (-(a₀ : ℝ) / (a₁ : ℝ) + K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|) := by
      intro x ⟨hx, P₁, hP₁, hdeg1, hPx, hPdx⟩
      have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
      let a₁ : ℤ := P₁.coeff 1
      let a₀ : ℤ := P₁.coeff 0
      have ha₁_ne : a₁ ≠ 0 := by
        have := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
        simpa [Polynomial.leadingCoeff, hdeg1, a₁] using this
      have hP₁_eq : P₁ = Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
        ext k
        match k with
        | 0 => simp [a₀]
        | 1 =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one, Polynomial.coeff_C_succ, add_zero, a₁]
        | k + 2 =>
          have := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₁.natDegree < k + 2)
          simp only [this, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            show 1 ≠ k + 2 by omega, ↓reduceIte, mul_zero, Polynomial.coeff_C_succ, add_zero]
      have hev : evalR P₁ x = (a₁ : ℝ) * x + (a₀ : ℝ) := by
        simp [evalR, hP₁_eq, Polynomial.eval_add, Polynomial.eval_mul]
      have hdv : derivR P₁ x = (a₁ : ℝ) := by
        simp [derivR, hP₁_eq, Polynomial.derivative_add, Polynomial.derivative_mul]
      have ha₁_lt : |(a₁ : ℝ)| < m₀ := by rwa [hdv] at hPdx
      have ha₁_mem : a₁ ∈ A₁ := by
        refine Finset.mem_erase.mpr ⟨ha₁_ne, Finset.mem_Icc.mpr ?_⟩
        have hna : a₁.natAbs ≤ Nat.floor m₀ := Nat.le_floor <| by
          have : ((a₁.natAbs : ℕ) : ℝ) = |(a₁ : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
          rw [this]; exact ha₁_lt.le
        omega
      have hx_abs : |x| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hH1 : (1 : ℝ) ≤ (polyHeight P₁ : ℝ) := by
        have h1 : 1 ≤ a₁.natAbs := Int.natAbs_pos.mpr ha₁_ne
        exact_mod_cast h1.trans (coeff_natAbs_le_polyHeight P₁ 1)
      have hPx' : |(a₁ : ℝ) * x + (a₀ : ℝ)| ≤ K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
        rw [hev] at hPx
        have hinv1 : (polyHeight P₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH1
        exact hPx.trans (by
          calc K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)
              ≤ K * 1 * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by gcongr
            _ = K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by ring)
      have ha₀_mem : a₀ ∈ A₀ a₁ := by
        refine Finset.mem_Icc.mpr ?_
        have hpxK : |(a₁ : ℝ) * x + (a₀ : ℝ)| ≤ K :=
          hPx'.trans (mul_le_of_le_one_right hK.le hQinv_half)
        have ha₀_abs : |(a₀ : ℝ)| ≤ 2 * |(a₁ : ℝ)| + K := by
          have h1 : |(a₀ : ℝ)| ≤ |(a₁ : ℝ) * x + (a₀ : ℝ)| + |(a₁ : ℝ) * x| := by
            have := abs_add_le ((a₁ : ℝ) * x + (a₀ : ℝ)) (-((a₁ : ℝ) * x))
            simpa using this
          have h2 : |(a₁ : ℝ) * x| ≤ |(a₁ : ℝ)| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx_abs
          linarith [abs_nonneg (a₁ : ℝ)]
        have hna : a₀.natAbs ≤ Nat.ceil (2 * (|a₁| : ℝ) + K) := by
          have hcast : ((a₀.natAbs : ℕ) : ℝ) ≤ 2 * (|a₁| : ℝ) + K := by
            have : ((a₀.natAbs : ℕ) : ℝ) = |(a₀ : ℝ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
            rw [this]; exact_mod_cast ha₀_abs
          exact_mod_cast (hcast.trans (Nat.le_ceil _))
        omega
      have ha₁_pos : 0 < |(a₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast ha₁_ne)
      have hdist : |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)| := by
        have : (a₁ : ℝ) * (x - (-(a₀ : ℝ) / (a₁ : ℝ))) = (a₁ : ℝ) * x + (a₀ : ℝ) := by
          field_simp [show (a₁ : ℝ) ≠ 0 by exact_mod_cast ha₁_ne]; ring
        have hmul : |(a₁ : ℝ)| * |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
          rw [← abs_mul, this]; exact hPx'
        exact (le_div_iff₀' ha₁_pos).mpr hmul
      refine Set.mem_biUnion ha₁_mem (Set.mem_biUnion ha₀_mem ?_)
      rw [abs_le] at hdist
      exact ⟨by linarith, by linarith⟩
    have hvol_le : volume S_sm1 ≤
        ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|) := by
      calc volume S_sm1
          ≤ volume (⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
              Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)
                      (-(a₀ : ℝ) / (a₁ : ℝ) + K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)) :=
            measure_mono hsub1
        _ ≤ ∑ a₁ ∈ A₁, volume (⋃ a₀ ∈ A₀ a₁,
              Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)
                      (-(a₀ : ℝ) / (a₁ : ℝ) + K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ a₁ ∈ A₁, ∑ a₀ ∈ A₀ a₁,
              volume (Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)
                              (-(a₀ : ℝ) / (a₁ : ℝ) + K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)) :=
            Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
        _ = ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁,
              ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|) := by
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₀ _ => ?_
            rw [Real.volume_Icc]; congr 1; ring
    have hstep : ∀ a₁ ∈ A₁,
        ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|) ≤
          ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
            (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
      intro a₁ ha₁
      have ha₁_ne : a₁ ≠ 0 := (Finset.mem_erase.mp ha₁).1
      have ha₁_ge1 : (1 : ℝ) ≤ |(a₁ : ℝ)| := by exact_mod_cast Int.one_le_abs ha₁_ne
      have ha₁_le_m0 : (|a₁| : ℝ) ≤ m₀ := by
        have hmem := Finset.mem_Icc.mp (Finset.mem_erase.mp ha₁).2
        have hna : a₁.natAbs ≤ Nat.floor m₀ := by omega
        have hcast : ((a₁.natAbs : ℕ) : ℝ) = (|a₁| : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [← hcast]
        exact (by exact_mod_cast hna : ((a₁.natAbs : ℕ) : ℝ) ≤ (Nat.floor m₀ : ℝ)).trans
          (Nat.floor_le hm₀.le)
      have hcard_le : ((A₀ a₁).card : ℝ) ≤ 2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1 := by
        have hceil_le : Nat.ceil (2 * (|a₁| : ℝ) + K) ≤ Nat.ceil (2 * m₀ + K) :=
          Nat.ceil_mono (by linarith)
        have hcard : (A₀ a₁).card = 2 * Nat.ceil (2 * (|a₁| : ℝ) + K) + 1 := by
          dsimp [A₀]; rw [Int.card_Icc]; omega
        rw [hcard]; exact_mod_cast (by omega : 2 * Nat.ceil (2 * (|a₁| : ℝ) + K) + 1 ≤
          2 * Nat.ceil (2 * m₀ + K) + 1)
      have hdiv_le : 2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)| ≤
          2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := div_le_self (by positivity) ha₁_ge1
      calc ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)
          = ((A₀ a₁).card : ℝ≥0∞) * ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|) := by
            simp
        _ = ENNReal.ofReal (((A₀ a₁).card : ℝ) * (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
              (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            calc ((A₀ a₁).card : ℝ) * (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)
                ≤ (2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
                  gcongr
              _ = (2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
                  ring
    have hpow_le : (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.inv_rpow hQ_pos.le, ← Real.rpow_neg hQ_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by norm_num)
    calc volume S_sm1
        ≤ ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁,
            ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|) := hvol_le
      _ ≤ ∑ _a₁ ∈ A₁, ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
            (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := Finset.sum_le_sum hstep
      _ = (A₁.card : ℝ≥0∞) * ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
            (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by simp
      _ = ENNReal.ofReal (M_const * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [M_const]; ring
      _ ≤ ENNReal.ofReal (M_const * (Q : ℝ) ^ (-(1 / 4 : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  calc volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)}
      ≤ volume (S_lg ∪ (S_sm0 ∪ S_sm1)) := measure_mono hsub
    _ ≤ volume S_lg + (volume S_sm0 + volume S_sm1) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ = volume S_lg + volume S_sm1 := by rw [hS_sm0, measure_empty, zero_add]
    _ ≤ ENNReal.ofReal (C_lg * (Q : ℝ) ^ (-(1 / 4 : ℝ))) +
          ENNReal.ofReal (M_const * (Q : ℝ) ^ (-(1 / 4 : ℝ))) :=
        add_le_add (hQ_lg Q hQ_ge_lg) hS_sm1
    _ = ENNReal.ofReal ((C_lg + M_const) * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### 4. Power-law large-height small-derivative factor bound -/

/-- Power-law version of `SprindzukClosure.measure_large_height_small_deriv_of_pow_decay`
with explicit exponent `δ = γ / (4 * d * (d + 1))`. -/
theorem measure_large_height_small_deriv_pow (d C_n : ℕ) (hd : 2 ≤ d) (_hCn : 1 ≤ C_n)
    {a b K m₀ γ : ℝ} (hK : 0 < K) (_hm₀ : 0 < m₀) (hγ : 0 < γ)
    (hpow : ∀ Cε' : ℝ, 0 < Cε' → ∃ (C_d : ℝ) (H₀ : ℕ), 0 < C_d ∧ ∀ H : ℕ, H₀ ≤ H →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
        |evalR P₁ x| ≤ Cε' * (H : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀} ≤
        ENNReal.ofReal (C_d * (H : ℝ)⁻¹ ^ γ)) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b |
        ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
          (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
          |derivR P₁ x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(γ / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))))) := by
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
  let Q₁ : ℕ := Nat.ceil ((H₀ : ℝ) ^ (1 / α)) + 2
  refine ⟨K_geo, max 1 Q₁, hKgeo_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_Q₁ : Q₁ ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_alpha_ge_H₀ : (H₀ : ℝ) ≤ (Q : ℝ) ^ α := by
    have hle : (H₀ : ℝ) ^ (1 / α) ≤ (Q : ℝ) := by
      have := Nat.le_ceil ((H₀ : ℝ) ^ (1 / α))
      have hq : (Nat.ceil ((H₀ : ℝ) ^ (1 / α)) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (by dsimp [Q₁] at hQ_Q₁; omega : Nat.ceil ((H₀ : ℝ) ^ (1 / α)) ≤ Q)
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
    have hk_min_le : k_min ≤ k := Nat.log_mono_right (Nat.floor_le_of_le hH_gt.le)
    have hk_lt_max : k < k_max := Nat.lt_succ_of_le (Nat.log_mono_right hP₁_h)
    have hk_mem : k ∈ shells := Finset.mem_Ico.mpr ⟨hk_min_le, hk_lt_max⟩
    have hk_le : 2 ^ k ≤ polyHeight P₁ := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : polyHeight P₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Set.mem_biUnion hk_mem ⟨hx, P₁,
      Finset.mem_erase.mpr ⟨hP₁_ne, mem_boundedPolys_iff.mpr ⟨hP₁_deg, hk_lt.le⟩⟩, ?_, hPdx⟩
    have hQinv_half : (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 :=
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
  have hshell : ∀ k ∈ shells,
      volume (S_shell k) ≤ ENNReal.ofReal (C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ) := by
    intro k hk
    have h2k1_gt : (Q : ℝ) ^ α < ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have hk_ge : k_min ≤ k := (Finset.mem_Ico.mp hk).1
      have h1 : Nat.floor ((Q : ℝ) ^ α) < 2 ^ (k_min + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : 2 ^ (k_min + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (Q : ℝ) ^ α < ((Nat.floor ((Q : ℝ) ^ α) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_floor_add_one ((Q : ℝ) ^ α))
      have h4 : Nat.floor ((Q : ℝ) ^ α) + 1 ≤ 2 ^ (k + 1) := by omega
      exact h3.trans_le (by exact_mod_cast h4)
    have hH_ge : H₀ ≤ 2 ^ (k + 1) := by exact_mod_cast (hQ_alpha_ge_H₀.trans h2k1_gt.le)
    exact hCd (2 ^ (k + 1)) hH_ge
  let r : ℝ := ((2 : ℝ) ^ γ)⁻¹
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ h2γ_gt1
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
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
  have hr_le : r ^ (k_min + 1) ≤ (Q : ℝ) ^ (-(γ / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)))) := by
    have h2k_gt : (Q : ℝ) ^ α ≤ ((2 ^ (k_min + 1) : ℕ) : ℝ) := by
      have h1 : Nat.floor ((Q : ℝ) ^ α) + 1 ≤ 2 ^ (k_min + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      exact (Nat.lt_floor_add_one ((Q : ℝ) ^ α)).le.trans (by exact_mod_cast h1)
    have h1 : r ^ (k_min + 1) = (((2 ^ (k_min + 1) : ℕ) : ℝ) ^ γ)⁻¹ := by
      dsimp [r]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (k_min + 1),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    have hexp : α * γ = γ / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by dsimp [α]; ring
    rw [h1, Real.rpow_neg hQ_pos.le, ← hexp]
    apply inv_anti₀ (Real.rpow_pos_of_pos hQ_pos _)
    calc (Q : ℝ) ^ (α * γ) = ((Q : ℝ) ^ α) ^ γ := Real.rpow_mul hQ_pos.le α γ
      _ ≤ ((2 ^ (k_min + 1) : ℕ) : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) h2k_gt hγ.le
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
    _ ≤ ENNReal.ofReal (K_geo * (Q : ℝ) ^ (-(γ / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))))) :=
        ENNReal.ofReal_le_ofReal (hgeo.trans (mul_le_mul_of_nonneg_left hr_le hKgeo_pos.le))

/-! ### 5. Power-law primitive reducible exact-degree `n ≥ 3` theorem -/

/-- **Power-law strengthening of `SprindzukInessential.measure_prim_reducible_all_n_eta`**:
for all `n ≥ 3` and `[a, b] ⊆ [-1/2, 1/2]`, assuming the power-law very-small-derivative bound
for every `2 ≤ d < n` (and all `Cε', m₀' > 0`), the primitive reducible exact-degree `n` set has
measure at most `ENNReal.ofReal (C * (Q : ℝ) ^ (-δ))` for all `Q ≥ Q₀` with explicit `δ > 0`. -/
theorem measure_prim_reducible_all_n_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε)
    (hIH : ∀ d : ℕ, 2 ≤ d → d < n →
      ∃ δd : ℝ, 0 < δd ∧ ∀ {Cε' m₀' : ℝ}, 0 < Cε' → 0 < m₀' →
        ∃ (Cd : ℝ) (Qd : ℕ), 0 < Cd ∧ ∀ H : ℕ, Qd ≤ H →
          volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
            |evalR P₁ x| ≤ Cε' * (H : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀'} ≤
            ENNReal.ofReal (Cd * (H : ℝ)⁻¹ ^ δd)) :
    ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
  let C_n : ℕ := 2 ^ n * (n + 1)
  have hCn_ge1 : 1 ≤ C_n := Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.succ_pos n)
  let K : ℝ := Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1))
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hm₀_pos : 0 < m₀ := by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  obtain ⟨C_d1, Q_d1, hCd1_pos, hQ_d1⟩ :=
    measure_small_factor_deg_one_pow C_n hCn_ge1 ha hab hb hK
  have hstep_lg : ∀ d ∈ Finset.Ico 2 n, ∃ (Cd : ℝ) (Qd : ℕ), 0 < Cd ∧ ∀ Q : ℕ, Qd ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
        m₀ ≤ |derivR P₁ x|} ≤ ENNReal.ofReal (Cd * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := fun d hd =>
    measure_dyadic_large_deriv_factor_pow d C_n
      (by have := (Finset.mem_Ico.mp hd).1; omega) hCn_ge1 ha hab hb hK
  have hstep_sh : ∀ d ∈ Finset.Ico 2 n, ∃ (Cd : ℝ) (Qd : ℕ), 0 < Cd ∧ ∀ Q : ℕ, Qd ≤ Q →
      volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
        (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)} ≤
        ENNReal.ofReal (Cd * (Q : ℝ) ^ (-(1 / (4 * (d : ℝ))))) := fun d hd =>
    measure_small_height_factor_pow d (by have := (Finset.mem_Ico.mp hd).1; omega) hK
  have hstep_ls : ∀ d ∈ Finset.Ico 2 n,
      ∃ (δd Cd : ℝ) (Qd : ℕ), 0 < δd ∧ 0 < Cd ∧ ∀ Q : ℕ, Qd ≤ Q →
        volume {x ∈ Set.Icc a b |
          ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
            (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
            |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
            |derivR P₁ x| < m₀} ≤
          ENNReal.ofReal (Cd * (Q : ℝ) ^ (-δd)) := fun d hd => by
    have hd2 : 2 ≤ d := (Finset.mem_Ico.mp hd).1
    have hdn : d < n := (Finset.mem_Ico.mp hd).2
    obtain ⟨γ, hγ_pos, hγ⟩ := hIH d hd2 hdn
    obtain ⟨Cd, Qd, hCd_pos, hQd⟩ :=
      measure_large_height_small_deriv_pow d C_n hd2 hCn_ge1 hK hm₀_pos hγ_pos
        (fun Cε' hCε' => hγ hCε' hm₀_pos)
    exact ⟨γ / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)), Cd, Qd, by positivity, hCd_pos, hQd⟩
  choose Clg Qlg hClg_pos hQlg using hstep_lg
  choose Csh Qsh hCsh_pos hQsh using hstep_sh
  choose δls Cls Qls hδls_pos hCls_pos hQls using hstep_ls
  have hne : (Finset.Ico 2 n).attach.Nonempty :=
    ⟨⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩, Finset.mem_attach _ _⟩
  let δ_sh : ℝ := 1 / (4 * (n : ℝ))
  let δ_ls_min : ℝ := (Finset.Ico 2 n).attach.inf' hne (fun d => δls d.1 d.2)
  have hδ_ls_pos : 0 < δ_ls_min := by
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_inf' hne (fun d => δls d.1 d.2)
    rw [show δ_ls_min = δls d.1 d.2 from hd]; exact hδls_pos d.1 d.2
  let δ : ℝ := min (1 / 4 : ℝ) (min δ_sh δ_ls_min)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) hδ_ls_pos)
  let C : ℝ := C_d1 + ∑ d ∈ (Finset.Ico 2 n).attach, (Clg d.1 d.2 + (Csh d.1 d.2 + Cls d.1 d.2))
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ d ∈ (Finset.Ico 2 n).attach, (Clg d.1 d.2 + (Csh d.1 d.2 + Cls d.1 d.2)) :=
      Finset.sum_nonneg fun d _ => by
        have := hClg_pos d.1 d.2; have := hCsh_pos d.1 d.2; have := hCls_pos d.1 d.2; linarith
    linarith
  let Q₀ : ℕ := max 1 (max Q_d1
    (max ((Finset.Ico 2 n).attach.sup fun d => Qlg d.1 d.2)
         (max ((Finset.Ico 2 n).attach.sup fun d => Qsh d.1 d.2)
              ((Finset.Ico 2 n).attach.sup fun d => Qls d.1 d.2))))
  refine ⟨δ, C, Q₀, hδ_pos, hC_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  have hQ_ge_d1 : Q_d1 ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge_sup := (le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  let S1 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)}
  let Slg (d : ℕ) := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
    m₀ ≤ |derivR P₁ x|}
  let Ssh (d : ℕ) := {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
    (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)}
  let Sls (d : ℕ) := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
    (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
    |derivR P₁ x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n} ⊆
      S1 ∪ ⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d)) := by
    intro x ⟨hx, P, hP, hP_prim, hP_deg, hP_ni, hPx⟩
    have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
    obtain ⟨P₁, _, h1_deg1, h1_degn, _, h1_h, h1_ev⟩ :=
      exists_small_factor_of_prim_not_irred hn hQ_ge1 hCε hP_prim hP_deg hP_ni hP_h hPx
    have h1_ne : P₁ ≠ 0 := fun h0 => by rw [h0] at h1_deg1; simp at h1_deg1
    by_cases hd1 : P₁.natDegree = 1
    · refine Or.inl ⟨hx, P₁,
        Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨hd1.le, h1_h⟩⟩, ?_⟩
      simpa [hd1, K, C_n] using h1_ev
    · let d : ℕ := P₁.natDegree
      have hd_mem : d ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hP1_mem : P₁ ∈ (boundedPolys d (C_n * Q)).erase 0 :=
        Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨le_rfl, h1_h⟩⟩
      refine Or.inr (Set.mem_biUnion hd_mem ?_)
      by_cases hdv : m₀ ≤ |derivR P₁ x|
      · exact Or.inl ⟨hx, P₁, hP1_mem, h1_ev, hdv⟩
      · by_cases hsm : (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)))
        · have hleQ : polyHeight P₁ ≤ Q := by
            have h1 : (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ≤ (Q : ℝ) := by
              have hexp : 1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤ 1 :=
                div_le_one_of_le₀ (by
                  have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
                  push_cast; nlinarith) (by positivity)
              simpa using Real.rpow_le_rpow_of_exponent_le hQ_ge1R hexp
            exact_mod_cast hsm.trans h1
          exact Or.inr (Or.inl ⟨P₁,
            Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨le_rfl, hleQ⟩⟩, hsm, h1_ev⟩)
        · exact Or.inr (Or.inr ⟨hx, P₁, hP1_mem, lt_of_not_ge hsm, h1_ev, lt_of_not_ge hdv⟩)
  have hS1 : volume S1 ≤ ENNReal.ofReal (C_d1 * (Q : ℝ) ^ (-δ)) :=
    (hQ_d1 Q hQ_ge_d1).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_left (1 / 4 : ℝ) (min δ_sh δ_ls_min)]))
        hCd1_pos.le)
  have hsum_d : volume (⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d))) ≤
      ENNReal.ofReal ((∑ d ∈ (Finset.Ico 2 n).attach,
        (Clg d.1 d.2 + (Csh d.1 d.2 + Cls d.1 d.2))) * (Q : ℝ) ^ (-δ)) := by
    calc volume (⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d)))
        ≤ ∑ d ∈ Finset.Ico 2 n, volume (Slg d ∪ (Ssh d ∪ Sls d)) := measure_biUnion_finset_le _ _
      _ = ∑ d ∈ (Finset.Ico 2 n).attach, volume (Slg d.1 ∪ (Ssh d.1 ∪ Sls d.1)) :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ d ∈ (Finset.Ico 2 n).attach,
            ENNReal.ofReal ((Clg d.1 d.2 + (Csh d.1 d.2 + Cls d.1 d.2)) * (Q : ℝ) ^ (-δ)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have h1 : Qlg d.1 d.2 ≤ Q :=
            (Finset.le_sup (f := fun x => Qlg x.1 x.2) (Finset.mem_attach _ d)).trans
              ((le_max_left _ _).trans hQ_ge_sup)
          have h2 : Qsh d.1 d.2 ≤ Q :=
            (Finset.le_sup (f := fun x => Qsh x.1 x.2) (Finset.mem_attach _ d)).trans
              (((le_max_left _ _).trans (le_max_right _ _)).trans hQ_ge_sup)
          have h3 : Qls d.1 d.2 ≤ Q :=
            (Finset.le_sup (f := fun x => Qls x.1 x.2) (Finset.mem_attach _ d)).trans
              (((le_max_right _ _).trans (le_max_right _ _)).trans hQ_ge_sup)
          have hblg : volume (Slg d.1) ≤ ENNReal.ofReal (Clg d.1 d.2 * (Q : ℝ) ^ (-δ)) :=
            (hQlg d.1 d.2 Q h1).trans (ENNReal.ofReal_le_ofReal <|
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hQ_ge1R
                  (by linarith [min_le_left (1 / 4 : ℝ) (min δ_sh δ_ls_min)]))
                (hClg_pos d.1 d.2).le)
          have hδ_le_sh : δ ≤ 1 / (4 * (d.1 : ℝ)) := by
            have hdn : (d.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp d.2).2.le
            have hd_pos : (0 : ℝ) < (d.1 : ℝ) := by
              exact_mod_cast (by have := (Finset.mem_Ico.mp d.2).1; omega : 0 < d.1)
            have hdiv : δ_sh ≤ 1 / (4 * (d.1 : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans hdiv
          have hbsh : volume (Ssh d.1) ≤ ENNReal.ofReal (Csh d.1 d.2 * (Q : ℝ) ^ (-δ)) :=
            (hQsh d.1 d.2 Q h2).trans (ENNReal.ofReal_le_ofReal <|
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith))
                (hCsh_pos d.1 d.2).le)
          have hδ_le_ls : δ ≤ δls d.1 d.2 :=
            ((min_le_right _ _).trans (min_le_right _ _)).trans
              (Finset.inf'_le (f := fun x => δls x.1 x.2) (Finset.mem_attach _ d))
          have hbls : volume (Sls d.1) ≤ ENNReal.ofReal (Cls d.1 d.2 * (Q : ℝ) ^ (-δ)) :=
            (hQls d.1 d.2 Q h3).trans (ENNReal.ofReal_le_ofReal <|
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith))
                (hCls_pos d.1 d.2).le)
          calc volume (Slg d.1 ∪ (Ssh d.1 ∪ Sls d.1))
              ≤ volume (Slg d.1) + (volume (Ssh d.1) + volume (Sls d.1)) :=
                (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
            _ ≤ ENNReal.ofReal (Clg d.1 d.2 * (Q : ℝ) ^ (-δ)) +
                  (ENNReal.ofReal (Csh d.1 d.2 * (Q : ℝ) ^ (-δ)) +
                   ENNReal.ofReal (Cls d.1 d.2 * (Q : ℝ) ^ (-δ))) :=
                add_le_add hblg (add_le_add hbsh hbls)
            _ = ENNReal.ofReal ((Clg d.1 d.2 + (Csh d.1 d.2 + Cls d.1 d.2)) * (Q : ℝ) ^ (-δ)) := by
                rw [← ENNReal.ofReal_add (mul_nonneg (hCsh_pos d.1 d.2).le (by positivity))
                      (mul_nonneg (hCls_pos d.1 d.2).le (by positivity)),
                    ← ENNReal.ofReal_add (mul_nonneg (hClg_pos d.1 d.2).le (by positivity))
                      (add_nonneg (mul_nonneg (hCsh_pos d.1 d.2).le (by positivity))
                                  (mul_nonneg (hCls_pos d.1 d.2).le (by positivity)))]
                congr 1; ring
      _ = ENNReal.ofReal (∑ d ∈ (Finset.Ico 2 n).attach,
            (Clg d.1 d.2 + (Csh d.1 d.2 + Cls d.1 d.2)) * (Q : ℝ) ^ (-δ)) :=
          (ENNReal.ofReal_sum_of_nonneg fun d _ => by
            have := hClg_pos d.1 d.2; have := hCsh_pos d.1 d.2; have := hCls_pos d.1 d.2
            positivity).symm
      _ = ENNReal.ofReal ((∑ d ∈ (Finset.Ico 2 n).attach,
            (Clg d.1 d.2 + (Csh d.1 d.2 + Cls d.1 d.2))) * (Q : ℝ) ^ (-δ)) := by
          rw [Finset.sum_mul]
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n}
      ≤ volume (S1 ∪ ⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d))) := measure_mono hsub
    _ ≤ volume S1 + volume (⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d))) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (C_d1 * (Q : ℝ) ^ (-δ)) +
          ENNReal.ofReal ((∑ d ∈ (Finset.Ico 2 n).attach,
            (Clg d.1 d.2 + (Csh d.1 d.2 + Cls d.1 d.2))) * (Q : ℝ) ^ (-δ)) :=
        add_le_add hS1 hsum_d
    _ = ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
        rw [← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (Finset.sum_nonneg fun d _ => by
            have := hClg_pos d.1 d.2; have := hCsh_pos d.1 d.2; have := hCls_pos d.1 d.2; linarith)
            (by positivity))]
        congr 1; dsimp [C]; ring

end ExactOrderAlgebraic.Beresnevich
