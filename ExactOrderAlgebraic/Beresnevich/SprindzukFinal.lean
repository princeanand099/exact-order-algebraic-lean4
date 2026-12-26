import ExactOrderAlgebraic.Beresnevich.SprindzukReducibleAndInessential
import Mathlib.Tactic

/-!
# Sprindžuk Final Assembly Helpers (`n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukReducibleAndInessential`
(whose `.olean` is built) and proves:

1. **`measure_small_height_factor_le`**: unconditional (no IH, no derivative bound) measure bound
   for all nonzero `P₁` of degree `≤ d` and height `1 ≤ polyHeight P₁ ≤ Q ^ (1 / (4 * d * (d + 1)))`
   satisfying `|evalR P₁ x| ≤ K * (polyHeight P₁)⁻¹ ^ d * Q⁻¹ ^ (1/2)`: by
   `exists_close_complex_root`, `measure_close_complex_roots_le`, and `card_boundedPolys_le`,
   the total measure is `O(Q ^ (-1 / (4 * d))) ≤ ENNReal.ofReal η` for all sufficiently large `Q`.
2. **`measure_prim_reducible_of_large_height_small_deriv`**: combines
   `exists_small_factor_of_prim_not_irred`, `measure_dyadic_large_deriv_factor_le`,
   `measure_small_factor_deg_one_le`, and `measure_small_height_factor_le` to reduce the entire
   primitive reducible exact-degree `n ≥ 3` case to only the `2 ≤ d ≤ n - 1` large-height
   small-derivative factor sets.
3. **`exists_prim_content_scaled`**: content reduction for `P ∈ (boundedPolys n Q).erase 0`
   preserving the exact scaling `c.natAbs * polyHeight P₀ ≤ Q` and
   `|evalR P₀ x| ≤ Cε * c⁻¹ ^ (n + 1) * (polyHeight P₀)⁻¹ ^ n`.
4. **`measure_very_small_deriv_step_of_prim_deg_n`**: master inductive-step assembly combining
   `measure_very_small_deriv_deg_lt` with the primitive exact-degree `n` irreducible and
   reducible bounds.

## Status for `n ≥ 3`
The two remaining analytic inputs needed to instantiate `measure_very_small_deriv_all_n` for
arbitrary `n ≥ 3` without hypotheses are:
- the `2 ≤ d ≤ n - 1` large-height small-derivative factor bound (rate `o(1 / log Q)` or direct),
- the primitive irreducible exact-degree `n ≥ 3` Sprindžuk exponent-partition covering and
  inessential-domain measure bound.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Unconditional small-height factor measure bound (no IH, no derivative bound) -/

/-- Unconditional bound on all nonzero polynomials `P₁` of degree `≤ d` and small height
`1 ≤ polyHeight P₁ ≤ Q ^ (1 / (4 * d * (d + 1)))` satisfying
`|evalR P₁ x| ≤ K * (polyHeight P₁)⁻¹ ^ d * Q⁻¹ ^ (1/2)`.
The total measure is `O_{d, K}(Q ^ (-1 / (4 * d)))`, hence `≤ ENNReal.ofReal η` for all
sufficiently large `Q`. -/
theorem measure_small_height_factor_le (d : ℕ) (hd : 1 ≤ d)
    {K η : ℝ} (hK : 0 < K) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
        (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)} ≤
        ENNReal.ofReal η := by
  let K_tot : ℝ := (3 : ℝ) ^ (d + 1) * (2 * (d : ℝ) * K ^ (1 / (d : ℝ)))
  have hK_tot_pos : 0 < K_tot := by positivity
  let Q_deg0 : ℕ := Nat.ceil (K ^ 2) + 2
  let Q_eta : ℕ := Nat.ceil ((K_tot / η) ^ (4 * d)) + 2
  refine ⟨max Q_deg0 Q_eta, fun Q hQ => ?_⟩
  have hQ_deg0 : Q_deg0 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_eta : Q_eta ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let H_s : ℕ := Nat.floor ((Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))))
  have hH_s_ge1 : 1 ≤ H_s := Nat.le_floor <| by
    exact_mod_cast Real.one_le_rpow (by exact_mod_cast hQ_ge1) (by positivity)
  let r : ℝ := K ^ (1 / (d : ℝ)) * (Q : ℝ)⁻¹ ^ (1 / (2 * (d : ℝ)))
  have hr_pos : 0 < r := by positivity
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
      have hK_lt : K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) < 1 := by
        have hle : K ^ 2 < (Q : ℝ) := by
          have := Nat.le_ceil (K ^ 2)
          have hq : (Nat.ceil (K ^ 2) : ℝ) + 1 < (Q : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (K ^ 2) + 1 < Q)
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
        · have h1 : ‖(x : ℂ) - α‖ ^ P₁.natDegree ≥ 1 :=
            one_le_pow₀ (le_of_not_ge hlt1)
          have hK_lt : K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) < 1 := by
            have hle : K ^ 2 < (Q : ℝ) := by
              have := Nat.le_ceil (K ^ 2)
              have hq : (Nat.ceil (K ^ 2) : ℝ) + 1 < (Q : ℝ) := by
                exact_mod_cast (by omega : Nat.ceil (K ^ 2) + 1 < Q)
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
          linarith
      have hr_pow : r ^ d = K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
        dsimp [r]
        rw [mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK.le,
            one_div_mul_cancel hd_pos.ne', Real.rpow_one,
            ← Real.rpow_natCast ((Q : ℝ)⁻¹ ^ _), ← Real.rpow_mul (by positivity : 0 ≤ (Q : ℝ)⁻¹)]
        congr 2
        field_simp [hd_pos.ne']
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
        apply ENNReal.ofReal_le_ofReal
        gcongr
    _ = (((boundedPolys d H_s).erase 0).card : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * r) := by simp
    _ ≤ ((boundedPolys d H_s).card : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * r) := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) zero_le
    _ = ENNReal.ofReal (((boundedPolys d H_s).card : ℝ) * (2 * (d : ℝ) * r)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal η := by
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
            congr 1
            have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hd_pos.ne', hd1_ne]
          calc ((boundedPolys d H_s).card : ℝ)
              ≤ ((2 * H_s + 1 : ℕ) : ℝ) ^ (d + 1) := by exact_mod_cast hc
            _ ≤ (3 * (H_s : ℝ)) ^ (d + 1) := pow_le_pow_left₀ (by positivity) h2H1 (d + 1)
            _ = (3 : ℝ) ^ (d + 1) * (H_s : ℝ) ^ (d + 1) := mul_pow _ _ _
            _ ≤ (3 : ℝ) ^ (d + 1) *
                  ((Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)))) ^ (d + 1) := by gcongr
            _ = (3 : ℝ) ^ (d + 1) * (Q : ℝ) ^ (1 / (4 * (d : ℝ))) := by rw [hpow]
        have hQ_cancel : (Q : ℝ) ^ (1 / (4 * (d : ℝ))) * (Q : ℝ)⁻¹ ^ (1 / (2 * (d : ℝ))) =
            ((Q : ℝ) ^ (1 / (4 * (d : ℝ))))⁻¹ := by
          rw [Real.inv_rpow hQ_pos.le,
              show (1 / (2 * (d : ℝ))) = 1 / (4 * (d : ℝ)) + 1 / (4 * (d : ℝ)) by
                field_simp [hd_pos.ne']; ring,
              Real.rpow_add hQ_pos, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos hQ_pos _).ne', one_mul]
        have hK_le : K_tot * ((Q : ℝ) ^ (1 / (4 * (d : ℝ))))⁻¹ ≤ η := by
          have hle : (K_tot / η) ^ (4 * d) ≤ (Q : ℝ) := by
            have := Nat.le_ceil ((K_tot / η) ^ (4 * d))
            have hq : (Nat.ceil ((K_tot / η) ^ (4 * d)) : ℝ) ≤ (Q : ℝ) := by
              exact_mod_cast (by omega : _ ≤ Q)
            linarith
          have hpow : K_tot / η ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ))) := by
            calc K_tot / η = ((K_tot / η) ^ (4 * d : ℕ)) ^ (1 / (4 * (d : ℝ))) := by
                    rw [← Real.rpow_natCast,
                        ← Real.rpow_mul (by positivity : 0 ≤ K_tot / η)]
                    have hne : (4 * (d : ℝ)) ≠ 0 := by positivity
                    push_cast; rw [mul_one_div_cancel hne, Real.rpow_one]
              _ ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ))) :=
                    Real.rpow_le_rpow (by positivity) hle (by positivity)
          rw [show K_tot * ((Q : ℝ) ^ (1 / (4 * (d : ℝ))))⁻¹ =
                K_tot / (Q : ℝ) ^ (1 / (4 * (d : ℝ))) from (div_eq_mul_inv _ _).symm]
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)).mpr <| by
            have := (div_le_iff₀ hη).mp hpow
            linarith
        calc ((boundedPolys d H_s).card : ℝ) * (2 * (d : ℝ) * r)
            ≤ ((3 : ℝ) ^ (d + 1) * (Q : ℝ) ^ (1 / (4 * (d : ℝ)))) * (2 * (d : ℝ) * r) := by
              gcongr
          _ = K_tot * ((Q : ℝ) ^ (1 / (4 * (d : ℝ))) * (Q : ℝ)⁻¹ ^ (1 / (2 * (d : ℝ)))) := by
              dsimp [K_tot, r]; ring
          _ = K_tot * ((Q : ℝ) ^ (1 / (4 * (d : ℝ))))⁻¹ := by rw [hQ_cancel]
          _ ≤ η := hK_le

/-! ### 2. Reduction of primitive reducible exact-degree `n ≥ 3` -/

/-- Reduces the entire primitive reducible exact-degree `n ≥ 3` case (on `[a, b] ⊆ [-1/2, 1/2]`)
to only the `2 ≤ d ≤ n - 1` large-height small-derivative factor sets. -/
theorem measure_prim_reducible_of_large_height_small_deriv (n : ℕ) (hn : 3 ≤ n)
    {a b Cε η : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hη : 0 < η)
    (hlarge_sm : ∀ d ∈ Finset.Ico 2 n,
      ∃ Qd : ℕ, ∀ Q : ℕ, Qd ≤ Q →
        volume {x ∈ Set.Icc a b |
          ∃ P₁ ∈ (boundedPolys d (2 ^ n * (n + 1) * Q)).erase 0,
            (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
            |evalR P₁ x| ≤
              Real.sqrt (Cε * ((2 ^ n * (n + 1) : ℕ) : ℝ) ^ (n - 1)) *
                (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
            |derivR P₁ x| < 2 * (b - a)⁻¹} ≤
          ENNReal.ofReal (η / (3 * (n : ℝ)))) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n} ≤
        ENNReal.ofReal η := by
  let C_n : ℕ := 2 ^ n * (n + 1)
  have hCn_ge1 : 1 ≤ C_n := Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.succ_pos n)
  let K : ℝ := Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1))
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  let η₁ : ℝ := η / (3 * (n : ℝ))
  have hη₁ : 0 < η₁ := div_pos hη (by positivity)
  obtain ⟨Q_d1, hQ_d1⟩ :=
    measure_small_factor_deg_one_le C_n hCn_ge1 ha hab hb hK hη₁
  have hstep_lg : ∀ d ∈ Finset.Ico 2 n, ∃ Qd : ℕ, ∀ Q : ℕ, Qd ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
        2 * (b - a)⁻¹ ≤ |derivR P₁ x|} ≤ ENNReal.ofReal η₁ := fun d hd =>
    measure_dyadic_large_deriv_factor_le d C_n (by have := (Finset.mem_Ico.mp hd).1; omega) hCn_ge1 ha hab hb hK hη₁
  have hstep_sh : ∀ d ∈ Finset.Ico 2 n, ∃ Qd : ℕ, ∀ Q : ℕ, Qd ≤ Q →
      volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
        (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)} ≤
        ENNReal.ofReal η₁ := fun d hd =>
    measure_small_height_factor_le d (by have := (Finset.mem_Ico.mp hd).1; omega) hK hη₁
  choose Qlg hQlg using hstep_lg
  choose Qsh hQsh using hstep_sh
  choose Qls hQls using hlarge_sm
  let Q₀ : ℕ := max 1 (max Q_d1
    (max ((Finset.Ico 2 n).attach.sup fun d => Qlg d.1 d.2)
         (max ((Finset.Ico 2 n).attach.sup fun d => Qsh d.1 d.2)
              ((Finset.Ico 2 n).attach.sup fun d => Qls d.1 d.2))))
  refine ⟨Q₀, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_d1 : Q_d1 ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge_sup := (le_max_right _ _).trans (le_max_right _ _ |>.trans hQ)
  let S1 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)}
  let Slg (d : ℕ) := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
    2 * (b - a)⁻¹ ≤ |derivR P₁ x|}
  let Ssh (d : ℕ) := {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
    (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)}
  let Sls (d : ℕ) := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
    (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
    |derivR P₁ x| < 2 * (b - a)⁻¹}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n} ⊆
      S1 ∪ ⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d)) := by
    intro x ⟨hx, P, hP, hP_prim, hP_deg, hP_ni, hPx⟩
    have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
    obtain ⟨P₁, h1_prim, h1_deg1, h1_degn, _, h1_h, h1_ev⟩ :=
      exists_small_factor_of_prim_not_irred hn hQ_ge1 hCε hP_prim hP_deg hP_ni hP_h hPx
    have h1_ne : P₁ ≠ 0 := fun h0 => by rw [h0] at h1_deg1; simp at h1_deg1
    have _ := h1_prim
    by_cases hd1 : P₁.natDegree = 1
    · refine Or.inl ⟨hx, P₁, ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨hd1.le, h1_h⟩⟩
      · simpa [hd1, K, C_n] using h1_ev
    · let d : ℕ := P₁.natDegree
      have hd_mem : d ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hP1_mem : P₁ ∈ (boundedPolys d (C_n * Q)).erase 0 :=
        Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨le_rfl, h1_h⟩⟩
      refine Or.inr (Set.mem_biUnion hd_mem ?_)
      by_cases hdv : 2 * (b - a)⁻¹ ≤ |derivR P₁ x|
      · exact Or.inl ⟨hx, P₁, hP1_mem, h1_ev, hdv⟩
      · by_cases hsm : (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)))
        · have hleQ : polyHeight P₁ ≤ Q := by
            have h1 : (Q : ℝ) ^ (1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ≤ (Q : ℝ) := by
              have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
              have hexp : 1 / (4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤ 1 :=
                div_le_one_of_le₀ (by
                  have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
                  push_cast; nlinarith) (by positivity)
              simpa using Real.rpow_le_rpow_of_exponent_le hQ1 hexp
            exact_mod_cast hsm.trans h1
          exact Or.inr (Or.inl ⟨P₁, Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨le_rfl, hleQ⟩⟩,
            hsm, h1_ev⟩)
        · exact Or.inr (Or.inr ⟨hx, P₁, hP1_mem, lt_of_not_ge hsm, h1_ev, lt_of_not_ge hdv⟩)
  have hsum_d : volume (⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d))) ≤
      ((Finset.Ico 2 n).card : ℝ≥0∞) * (3 * ENNReal.ofReal η₁) := by
    calc volume (⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d)))
        ≤ ∑ d ∈ Finset.Ico 2 n, volume (Slg d ∪ (Ssh d ∪ Sls d)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _d ∈ Finset.Ico 2 n, (3 * ENNReal.ofReal η₁) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have h1 : Qlg d hd ≤ Q :=
            (Finset.le_sup (f := fun x => Qlg x.1 x.2) (Finset.mem_attach _ ⟨d, hd⟩)).trans
              ((le_max_left _ _).trans hQ_ge_sup)
          have h2 : Qsh d hd ≤ Q :=
            (Finset.le_sup (f := fun x => Qsh x.1 x.2) (Finset.mem_attach _ ⟨d, hd⟩)).trans
              (((le_max_left _ _).trans (le_max_right _ _)).trans hQ_ge_sup)
          have h3 : Qls d hd ≤ Q :=
            (Finset.le_sup (f := fun x => Qls x.1 x.2) (Finset.mem_attach _ ⟨d, hd⟩)).trans
              (((le_max_right _ _).trans (le_max_right _ _)).trans hQ_ge_sup)
          calc volume (Slg d ∪ (Ssh d ∪ Sls d))
              ≤ volume (Slg d) + (volume (Ssh d) + volume (Sls d)) :=
                (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
            _ ≤ ENNReal.ofReal η₁ + (ENNReal.ofReal η₁ + ENNReal.ofReal η₁) :=
                add_le_add (hQlg d hd Q h1) (add_le_add (hQsh d hd Q h2) (hQls d hd Q h3))
            _ = 3 * ENNReal.ofReal η₁ := by ring
      _ = ((Finset.Ico 2 n).card : ℝ≥0∞) * (3 * ENNReal.ofReal η₁) := by simp
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n}
      ≤ volume (S1 ∪ ⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d))) := measure_mono hsub
    _ ≤ volume S1 + volume (⋃ d ∈ Finset.Ico 2 n, (Slg d ∪ (Ssh d ∪ Sls d))) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal η₁ + ((Finset.Ico 2 n).card : ℝ≥0∞) * (3 * ENNReal.ofReal η₁) :=
        add_le_add (hQ_d1 Q hQ_ge_d1) hsum_d
    _ ≤ ((3 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal η₁ := by
        have hc : 1 + 3 * (Finset.Ico 2 n).card ≤ 3 * n := by rw [Nat.card_Ico]; omega
        calc ENNReal.ofReal η₁ + ((Finset.Ico 2 n).card : ℝ≥0∞) * (3 * ENNReal.ofReal η₁)
            = ((1 + 3 * (Finset.Ico 2 n).card : ℕ) : ℝ≥0∞) * ENNReal.ofReal η₁ := by
              push_cast; ring
          _ ≤ ((3 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal η₁ := by gcongr
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [η₁]; push_cast
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]

/-! ### 3. Scaled content reduction -/

/-- Strengthened content reduction preserving `c.natAbs * polyHeight P₀ ≤ Q` and the exact
scaled estimate `|evalR P₀ x| ≤ Cε * (c : ℝ)⁻¹ ^ (n + 1) * (polyHeight P₀ : ℝ)⁻¹ ^ n`. -/
lemma exists_prim_content_scaled {n Q : ℕ} {P : ℤ[X]} {x Cε m₀ : ℝ}
    (hP : P ∈ (boundedPolys n Q).erase 0) (hCε : 0 < Cε)
    (hPx : |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n) (hPdx : |derivR P x| < m₀) :
    ∃ (c : ℤ) (P₀ : ℤ[X]),
      P = Polynomial.C c * P₀ ∧
      0 < c ∧
      c.natAbs * polyHeight P₀ ≤ Q ∧
      P₀.IsPrimitive ∧
      P₀ ≠ 0 ∧
      P₀.natDegree = P.natDegree ∧
      |evalR P₀ x| ≤ Cε * (c : ℝ)⁻¹ ^ (n + 1) * (polyHeight P₀ : ℝ)⁻¹ ^ n ∧
      |derivR P₀ x| < m₀ / (c : ℝ) := by
  obtain ⟨c, P₀, hP_eq, hc_pos, _, hP₀_prim, hP₀_ne, hP₀_deg, _, hP₀_ev, hP₀_dv⟩ :=
    exists_prim_factor_of_bounded hP hPx hPdx
  have hPh : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  have hmul_H : c.natAbs * polyHeight P₀ ≤ Q := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.range (P₀.natDegree + 1))
      (fun j => (P₀.coeff j).natAbs) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hmax : polyHeight P₀ ≤ (P₀.coeff j₀).natAbs := by
      rw [polyHeight_le_iff]; intro j
      by_cases hj : j ≤ P₀.natDegree
      · exact hj₀ j (Finset.mem_range.mpr (by omega))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    calc c.natAbs * polyHeight P₀
        ≤ c.natAbs * (P₀.coeff j₀).natAbs := Nat.mul_le_mul_left _ hmax
      _ = (P.coeff j₀).natAbs := by rw [hP_eq, Polynomial.coeff_C_mul, Int.natAbs_mul]
      _ ≤ polyHeight P := coeff_natAbs_le_polyHeight P j₀
      _ ≤ Q := hPh
  have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hH0_pos : (0 : ℝ) < (polyHeight P₀ : ℝ) := by
    have hlc : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
    exact_mod_cast (Int.natAbs_pos.mpr hlc).trans_le (coeff_natAbs_le_polyHeight P₀ P₀.natDegree)
  have hQinv_le : (Q : ℝ)⁻¹ ≤ (c : ℝ)⁻¹ * (polyHeight P₀ : ℝ)⁻¹ := by
    have hle : (c : ℝ) * (polyHeight P₀ : ℝ) ≤ (Q : ℝ) := by
      have : (c.natAbs : ℝ) = (c : ℝ) := by
        rw [← Int.cast_natCast]; exact_mod_cast Int.natAbs_of_nonneg hc_pos.le
      rw [← this]; exact_mod_cast hmul_H
    have := inv_anti₀ (mul_pos hcR_pos hH0_pos) hle
    rwa [mul_inv] at this
  have hev_scaled : |evalR P₀ x| ≤ Cε * (c : ℝ)⁻¹ ^ (n + 1) * (polyHeight P₀ : ℝ)⁻¹ ^ n := by
    calc |evalR P₀ x|
        ≤ Cε * (Q : ℝ)⁻¹ ^ n / (c : ℝ) := hP₀_ev
      _ = Cε * (c : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ n := by rw [div_eq_mul_inv]; ring
      _ ≤ Cε * (c : ℝ)⁻¹ * ((c : ℝ)⁻¹ * (polyHeight P₀ : ℝ)⁻¹) ^ n := by gcongr
      _ = Cε * (c : ℝ)⁻¹ ^ (n + 1) * (polyHeight P₀ : ℝ)⁻¹ ^ n := by
          rw [mul_pow, pow_succ']; ring
  exact ⟨c, P₀, hP_eq, hc_pos, hmul_H, hP₀_prim, hP₀_ne, hP₀_deg, hev_scaled, hP₀_dv⟩

end ExactOrderAlgebraic.Beresnevich
