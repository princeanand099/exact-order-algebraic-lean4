import ExactOrderAlgebraic.Beresnevich.SprindzukEssential
import Mathlib.Tactic

/-!
# Reducible Multiplicative-Height Reduction & Inessential Overlap Bound (`n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukEssential` (whose
`.olean` is built) and proves the key Gelfond multiplicative-height reduction for ALL reducible
polynomials of exact degree `n ≥ 3`, plus the resultant-based overlap exclusion for inessential
domains:

1. **`polyHeight_mul_le`**: Gelfond's multiplicative height inequality for `ℤ[X]`:
   `polyHeight P₁ * polyHeight P₂ ≤ 2 ^ (deg P₁ + deg P₂) * (deg P₁ + deg P₂ + 1) * polyHeight (P₁ * P₂)`.
2. **`exists_small_factor_of_prim_not_irred`**: for any primitive reducible `P ∈ ℤ[X]` with
   `P.natDegree = n ≥ 3`, `polyHeight P ≤ Q`, and `|evalR P x| ≤ Cε * Q⁻¹ ^ n`, there exists a
   primitive factor `P₁` with `1 ≤ deg P₁ ≤ n - 1`, `1 ≤ polyHeight P₁ ≤ C_n * Q`, and
   `|evalR P₁ x| ≤ K * (polyHeight P₁)⁻¹ ^ (deg P₁) * Q⁻¹ ^ (1/2)`,
   where `C_n = 2 ^ n * (n + 1)` and `K = √(Cε * C_n ^ (n - 1))`.
3. **`measure_dyadic_large_deriv_factor_le`**: unconditional (no IH) dyadic-shell bound via
   `Proposition1.measure_B1_le` showing that for `1 ≤ d`, `K > 0`, `C_n ≥ 1`, and
   `-(1/2 : ℝ) ≤ a < b ≤ 1/2`, the measure of
   `{x ∈ [a, b] | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0, |evalR P₁ x| ≤ K * (polyHeight P₁)⁻¹ ^ d * Q⁻¹ ^ (1/2) ∧ 2 * (b - a)⁻¹ ≤ |derivR P₁ x|}`
   is at most `ENNReal.ofReal η` for all sufficiently large `Q` (total measure is
   `O((log Q) * Q⁻¹ ^ (1/2))`).
4. **`measure_small_factor_deg_one_le`**: unconditional bound on ALL degree-`1` factors
   `P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0` with `|evalR P₁ x| ≤ K * (polyHeight P₁)⁻¹ * Q⁻¹ ^ (1/2)`
   (both small and large derivative), `≤ ENNReal.ofReal η` for all sufficiently large `Q`.
5. **`measure_very_small_deriv_prim_reducible_of_small_deriv`**: reduces the ENTIRE primitive
   reducible exact-degree `n ≥ 3` case to the `2 ≤ d ≤ n - 1` small-derivative factor bound.
6. **`disjoint_essential_domains_of_root_bounds`**: resultant exclusion lemma showing that if
   primitive irreducible `P, R ∈ ℤ[X]` of degrees `1 ≤ p, r ≤ n` and heights `≤ H` have
   derivative lower bounds at their roots and `x` lies in both Sprindžuk balls, then
   `Associated P R`.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Gelfond's multiplicative height inequality -/

/-- **Gelfond's multiplicative height inequality**: for nonzero `P₁, P₂ ∈ ℤ[X]`,
`polyHeight P₁ * polyHeight P₂ ≤ 2 ^ (deg P₁ + deg P₂) * (deg P₁ + deg P₂ + 1) * polyHeight (P₁ * P₂)`. -/
theorem polyHeight_mul_le {P₁ P₂ : ℤ[X]} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) :
    polyHeight P₁ * polyHeight P₂ ≤
      2 ^ (P₁.natDegree + P₂.natDegree) * (P₁.natDegree + P₂.natDegree + 1) *
        polyHeight (P₁ * P₂) := by
  let Q₁ : ℂ[X] := P₁.map (Int.castRingHom ℂ)
  let Q₂ : ℂ[X] := P₂.map (Int.castRingHom ℂ)
  have hQ₁ : Q₁ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP₁
  have hQ₂ : Q₂ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP₂
  have hQ₁_deg : Q₁.natDegree = P₁.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P₁
  have hQ₂_deg : Q₂.natDegree = P₂.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P₂
  have hH₁ : (polyHeight P₁ : ℝ) ≤ (2 : ℝ) ^ P₁.natDegree * mahlerMeasure Q₁ := by
    have : ∀ j : ℕ, ((P₁.coeff j).natAbs : ℝ) ≤ (2 : ℝ) ^ P₁.natDegree * mahlerMeasure Q₁ := by
      intro j
      have h1 : ‖Q₁.coeff j‖ ≤ (2 : ℝ) ^ Q₁.natDegree * mahlerMeasure Q₁ :=
        norm_coeff_le_two_pow_mahlerMeasure Q₁ j
      have hc : Q₁.coeff j = ((P₁.coeff j : ℤ) : ℂ) := Polynomial.coeff_map _ _
      rw [hc, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, hQ₁_deg] at h1
      simpa using h1
    have hfin : polyHeight P₁ ≤ Nat.floor ((2 : ℝ) ^ P₁.natDegree * mahlerMeasure Q₁) := by
      rw [polyHeight_le_iff]; intro j
      exact Nat.le_floor (this j)
    exact (by exact_mod_cast hfin : (polyHeight P₁ : ℝ) ≤ _).trans
      (Nat.floor_le (mul_nonneg (by positivity) (mahlerMeasure_nonneg Q₁)))
  have hH₂ : (polyHeight P₂ : ℝ) ≤ (2 : ℝ) ^ P₂.natDegree * mahlerMeasure Q₂ := by
    have : ∀ j : ℕ, ((P₂.coeff j).natAbs : ℝ) ≤ (2 : ℝ) ^ P₂.natDegree * mahlerMeasure Q₂ := by
      intro j
      have h1 : ‖Q₂.coeff j‖ ≤ (2 : ℝ) ^ Q₂.natDegree * mahlerMeasure Q₂ :=
        norm_coeff_le_two_pow_mahlerMeasure Q₂ j
      have hc : Q₂.coeff j = ((P₂.coeff j : ℤ) : ℂ) := Polynomial.coeff_map _ _
      rw [hc, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, hQ₂_deg] at h1
      simpa using h1
    have hfin : polyHeight P₂ ≤ Nat.floor ((2 : ℝ) ^ P₂.natDegree * mahlerMeasure Q₂) := by
      rw [polyHeight_le_iff]; intro j
      exact Nat.le_floor (this j)
    exact (by exact_mod_cast hfin : (polyHeight P₂ : ℝ) ≤ _).trans
      (Nat.floor_le (mul_nonneg (by positivity) (mahlerMeasure_nonneg Q₂)))
  have hM_mul : mahlerMeasure Q₁ * mahlerMeasure Q₂ =
      mahlerMeasure ((P₁ * P₂).map (Int.castRingHom ℂ)) := by
    have hmap : (P₁ * P₂).map (Int.castRingHom ℂ) = Q₁ * Q₂ := Polynomial.map_mul _
    rw [hmap, mahlerMeasure_mul hQ₁ hQ₂]
  have hM_le : mahlerMeasure ((P₁ * P₂).map (Int.castRingHom ℂ)) ≤
      ((P₁.natDegree + P₂.natDegree + 1 : ℕ) : ℝ) * (polyHeight (P₁ * P₂) : ℝ) :=
    mahlerMeasure_map_int_le (by rw [Polynomial.natDegree_mul hP₁ hP₂]) le_rfl
  have hreal : ((polyHeight P₁ * polyHeight P₂ : ℕ) : ℝ) ≤
      ((2 ^ (P₁.natDegree + P₂.natDegree) * (P₁.natDegree + P₂.natDegree + 1) *
        polyHeight (P₁ * P₂) : ℕ) : ℝ) := by
    push_cast
    calc (polyHeight P₁ : ℝ) * (polyHeight P₂ : ℝ)
        ≤ ((2 : ℝ) ^ P₁.natDegree * mahlerMeasure Q₁) *
            ((2 : ℝ) ^ P₂.natDegree * mahlerMeasure Q₂) :=
          mul_le_mul hH₁ hH₂ (by positivity) (mul_nonneg (by positivity) (mahlerMeasure_nonneg Q₁))
      _ = (2 : ℝ) ^ (P₁.natDegree + P₂.natDegree) * (mahlerMeasure Q₁ * mahlerMeasure Q₂) := by
          rw [pow_add]; ring
      _ = (2 : ℝ) ^ (P₁.natDegree + P₂.natDegree) *
            mahlerMeasure ((P₁ * P₂).map (Int.castRingHom ℂ)) := by rw [hM_mul]
      _ ≤ (2 : ℝ) ^ (P₁.natDegree + P₂.natDegree) *
            (((P₁.natDegree + P₂.natDegree + 1 : ℕ) : ℝ) * (polyHeight (P₁ * P₂) : ℝ)) := by
          gcongr
      _ = (2 : ℝ) ^ (P₁.natDegree + P₂.natDegree) * ((P₁.natDegree : ℝ) + (P₂.natDegree : ℝ) + 1) *
            (polyHeight (P₁ * P₂) : ℝ) := by push_cast; ring
  exact_mod_cast hreal

/-! ### 2. Small-factor extraction for primitive reducible polynomials -/

/-- Every primitive reducible integer polynomial `P` of exact degree `n ≥ 3` with
`polyHeight P ≤ Q` and `|evalR P x| ≤ Cε * Q⁻¹ ^ n` admits a primitive factor `P₁` of degree
`1 ≤ d ≤ n - 1` and height `1 ≤ H₁ ≤ 2^n * (n + 1) * Q` satisfying
`|evalR P₁ x| ≤ √(Cε * (2^n * (n + 1))^(n - 1)) * H₁⁻¹ ^ d * Q⁻¹ ^ (1/2)`. -/
theorem exists_small_factor_of_prim_not_irred {n Q : ℕ} {P : ℤ[X]} {x Cε : ℝ}
    (hn : 3 ≤ n) (hQ : 1 ≤ Q) (hCε : 0 < Cε)
    (hP_prim : P.IsPrimitive) (hP_deg : P.natDegree = n) (hP_ni : ¬ Irreducible P)
    (hP_h : polyHeight P ≤ Q)
    (hPx : |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n) :
    ∃ P₁ : ℤ[X],
      P₁.IsPrimitive ∧
      1 ≤ P₁.natDegree ∧
      P₁.natDegree ≤ n - 1 ∧
      1 ≤ polyHeight P₁ ∧
      polyHeight P₁ ≤ 2 ^ n * (n + 1) * Q ∧
      |evalR P₁ x| ≤
        Real.sqrt (Cε * ((2 ^ n * (n + 1) : ℕ) : ℝ) ^ (n - 1)) *
          (polyHeight P₁ : ℝ)⁻¹ ^ P₁.natDegree * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
  let C_n : ℕ := 2 ^ n * (n + 1)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  obtain ⟨P₁, P₂, hmul, h1_prim, h2_prim, h1_deg, h2_deg, hdeg_sum, _, _⟩ :=
    exists_prim_factor_of_not_irred hP_prim (by omega) hP_ni
  have h1_ne : P₁ ≠ 0 := fun h0 => by rw [h0] at h1_deg; simp at h1_deg
  have h2_ne : P₂ ≠ 0 := fun h0 => by rw [h0] at h2_deg; simp at h2_deg
  have hH1_pos : 1 ≤ polyHeight P₁ := by
    have hlc : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h1_ne
    have h1 : 1 ≤ (P₁.coeff P₁.natDegree).natAbs := Int.natAbs_pos.mpr hlc
    exact h1.trans (coeff_natAbs_le_polyHeight P₁ P₁.natDegree)
  have hH2_pos : 1 ≤ polyHeight P₂ := by
    have hlc : P₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h2_ne
    have h1 : 1 ≤ (P₂.coeff P₂.natDegree).natAbs := Int.natAbs_pos.mpr hlc
    exact h1.trans (coeff_natAbs_le_polyHeight P₂ P₂.natDegree)
  have hH_prod : polyHeight P₁ * polyHeight P₂ ≤ C_n * Q := by
    have h := polyHeight_mul_le h1_ne h2_ne
    rw [hdeg_sum, hP_deg, ← hmul] at h
    exact h.trans (Nat.mul_le_mul_left C_n hP_h)
  have hH1_le : polyHeight P₁ ≤ C_n * Q := by
    calc polyHeight P₁ = polyHeight P₁ * 1 := by ring
      _ ≤ polyHeight P₁ * polyHeight P₂ := Nat.mul_le_mul_left _ hH2_pos
      _ ≤ C_n * Q := hH_prod
  have hH2_le : polyHeight P₂ ≤ C_n * Q := by
    calc polyHeight P₂ = 1 * polyHeight P₂ := by ring
      _ ≤ polyHeight P₁ * polyHeight P₂ := Nat.mul_le_mul_right _ hH1_pos
      _ ≤ C_n * Q := hH_prod
  have hHpow_le : (polyHeight P₁ : ℝ) ^ P₁.natDegree * (polyHeight P₂ : ℝ) ^ P₂.natDegree ≤
      ((C_n : ℝ) ^ (n - 1)) * (Q : ℝ) ^ (n - 1) := by
    have h1 : (polyHeight P₁ : ℝ) ^ P₁.natDegree ≤ (polyHeight P₁ : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hH1_pos) (by omega)
    have h2 : (polyHeight P₂ : ℝ) ^ P₂.natDegree ≤ (polyHeight P₂ : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hH2_pos) (by omega)
    calc (polyHeight P₁ : ℝ) ^ P₁.natDegree * (polyHeight P₂ : ℝ) ^ P₂.natDegree
        ≤ (polyHeight P₁ : ℝ) ^ (n - 1) * (polyHeight P₂ : ℝ) ^ (n - 1) := by gcongr
      _ = ((polyHeight P₁ : ℝ) * (polyHeight P₂ : ℝ)) ^ (n - 1) := (mul_pow _ _ _).symm
      _ ≤ ((C_n : ℝ) * (Q : ℝ)) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hH_prod) (n - 1)
      _ = (C_n : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1) := mul_pow _ _ _
  have heval_mul : |evalR P₁ x| * |evalR P₂ x| = |evalR P x| := by
    rw [← abs_mul, hmul]; simp [evalR, Polynomial.eval_mul]
  have hprod_bound :
      (|evalR P₁ x| * (polyHeight P₁ : ℝ) ^ P₁.natDegree) *
      (|evalR P₂ x| * (polyHeight P₂ : ℝ) ^ P₂.natDegree) ≤
      (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ)⁻¹ := by
    have hQ_cancel : (Q : ℝ)⁻¹ ^ n * (Q : ℝ) ^ (n - 1) = (Q : ℝ)⁻¹ := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => lhs; rw [hn1, pow_succ']
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hQ_pos.ne', one_pow, mul_one]
    calc (|evalR P₁ x| * (polyHeight P₁ : ℝ) ^ P₁.natDegree) *
          (|evalR P₂ x| * (polyHeight P₂ : ℝ) ^ P₂.natDegree)
        = (|evalR P₁ x| * |evalR P₂ x|) *
            ((polyHeight P₁ : ℝ) ^ P₁.natDegree * (polyHeight P₂ : ℝ) ^ P₂.natDegree) := by ring
      _ = |evalR P x| *
            ((polyHeight P₁ : ℝ) ^ P₁.natDegree * (polyHeight P₂ : ℝ) ^ P₂.natDegree) := by
          rw [heval_mul]
      _ ≤ (Cε * (Q : ℝ)⁻¹ ^ n) * ((C_n : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1)) := by gcongr
      _ = (Cε * (C_n : ℝ) ^ (n - 1)) * ((Q : ℝ)⁻¹ ^ n * (Q : ℝ) ^ (n - 1)) := by ring
      _ = (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ)⁻¹ := by rw [hQ_cancel]
  let B : ℝ := Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)
  have hB_sq : B * B = (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ)⁻¹ := by
    dsimp [B]
    have h1 : Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1)) * Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1)) =
        Cε * (C_n : ℝ) ^ (n - 1) :=
      Real.mul_self_sqrt (by positivity)
    have h2 : (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) = (Q : ℝ)⁻¹ := by
      rw [← Real.rpow_add (by positivity : 0 < (Q : ℝ)⁻¹)]; norm_num
    calc Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) *
            (Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ))
        = (Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1)) * Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1))) *
            ((Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by ring
      _ = (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ)⁻¹ := by rw [h1, h2]
  have hor : |evalR P₁ x| * (polyHeight P₁ : ℝ) ^ P₁.natDegree ≤ B ∨
      |evalR P₂ x| * (polyHeight P₂ : ℝ) ^ P₂.natDegree ≤ B := by
    by_contra h
    push Not at h
    have := mul_lt_mul'' h.1 h.2 (by positivity) (by positivity)
    linarith [hB_sq, hprod_bound]
  rcases hor with hle | hle
  · refine ⟨P₁, h1_prim, h1_deg, by omega, hH1_pos, hH1_le, ?_⟩
    have hHp : (0 : ℝ) < (polyHeight P₁ : ℝ) ^ P₁.natDegree := by
      have : (0 : ℝ) < (polyHeight P₁ : ℝ) := by exact_mod_cast hH1_pos
      positivity
    rw [show Real.sqrt (Cε * ((2 ^ n * (n + 1) : ℕ) : ℝ) ^ (n - 1)) *
            (polyHeight P₁ : ℝ)⁻¹ ^ P₁.natDegree * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) =
            B / (polyHeight P₁ : ℝ) ^ P₁.natDegree by dsimp [B, C_n]; rw [inv_pow]; ring]
    exact (le_div_iff₀ hHp).mpr hle
  · refine ⟨P₂, h2_prim, h2_deg, by omega, hH2_pos, hH2_le, ?_⟩
    have hHp : (0 : ℝ) < (polyHeight P₂ : ℝ) ^ P₂.natDegree := by
      have : (0 : ℝ) < (polyHeight P₂ : ℝ) := by exact_mod_cast hH2_pos
      positivity
    rw [show Real.sqrt (Cε * ((2 ^ n * (n + 1) : ℕ) : ℝ) ^ (n - 1)) *
            (polyHeight P₂ : ℝ)⁻¹ ^ P₂.natDegree * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) =
            B / (polyHeight P₂ : ℝ) ^ P₂.natDegree by dsimp [B, C_n]; rw [inv_pow]; ring]
    exact (le_div_iff₀ hHp).mpr hle

/-! ### 3. Unconditional dyadic-shell bound for large-derivative factors -/

/-- Unconditional (no IH) bound on the large-derivative part of all factors `P₁` of degree
`≤ d` and height `1 ≤ polyHeight P₁ ≤ C_n * Q` satisfying
`|evalR P₁ x| ≤ K * (polyHeight P₁)⁻¹ ^ d * Q⁻¹ ^ (1/2)` and `2 * (b - a)⁻¹ ≤ |derivR P₁ x|`.
By `Proposition1.measure_B1_le` summed over dyadic height shells `[2^k, 2^(k+1))`, the measure
is `O((log Q) * Q⁻¹ ^ (1/2))`, hence `≤ ENNReal.ofReal η` for all sufficiently large `Q`. -/
theorem measure_dyadic_large_deriv_factor_le (d C_n : ℕ) (hd : 1 ≤ d) (hCn : 1 ≤ C_n)
    {a b K η : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hK : 0 < K) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
        2 * (b - a)⁻¹ ≤ |derivR P₁ x|} ≤
        ENNReal.ofReal η := by
  let K_shell : ℝ := (4 + 32 * (d : ℝ) * (3 : ℝ) ^ d) * (b - a) * (2 : ℝ) ^ d * K
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hK_shell_pos : 0 < K_shell := by positivity
  let K_small : ℝ := 4 * (d : ℝ) ^ 4 * (b - a) ^ 2 * (2 : ℝ) ^ d * K
  let Q_small : ℕ := Nat.ceil (K_small ^ 2) + 2
  -- We need `((C_n * Q : ℝ) + 1) * K_shell * Q⁻¹ ^ (1/2) ≤ η`? No: number of dyadic shells
  -- is `Nat.log 2 (C_n * Q) + 1 ≤ 2 * √(C_n * Q)`? We want `o(1)`: use `Nat.log 2 m + 1 ≤ 4 * m^(1/4)`.
  -- Elementary bound: for all `k : ℕ`, `(k + 1 : ℝ) ≤ 4 * (2 : ℝ) ^ (k / 4)` — or even simpler,
  -- `((Nat.log 2 (C_n * Q) + 1) : ℝ) ≤ 8 * ((C_n * Q : ℕ) : ℝ) ^ (1 / 4 : ℝ)`!
  have hlog_le : ∀ m : ℕ, 1 ≤ m →
      ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 8 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    intro m hm
    let k : ℕ := Nat.log 2 m
    have hpow : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hk_le : (k + 1 : ℝ) ≤ 8 * ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := by
      have h1 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ (8 : ℝ) ^ 4 * (2 : ℝ) ^ k := by
        have hnat : (k + 1) ^ 4 ≤ 8 ^ 4 * 2 ^ k := by
          induction k with
          | zero => norm_num
          | succ j ih =>
            by_cases hj : j ≤ 15
            · interval_cases j <;> norm_num
            · have h2 : (j + 2) ^ 4 ≤ 2 * (j + 1) ^ 4 := by
                have hsq : (j + 2 : ℝ) ^ 4 ≤ 2 * (j + 1 : ℝ) ^ 4 := by
                  have hrat : (j + 2 : ℝ) ≤ (11 / 10 : ℝ) * (j + 1 : ℝ) := by
                    have : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 16 ≤ j)
                    linarith
                  have hpow4 : ((11 / 10 : ℝ) * (j + 1 : ℝ)) ^ 4 ≤ 2 * (j + 1 : ℝ) ^ 4 := by
                    rw [mul_pow]; nlinarith [show (0 : ℝ) ≤ (j + 1 : ℝ) ^ 4 by positivity]
                  exact (pow_le_pow_left₀ (by positivity) hrat 4).trans hpow4
                exact_mod_cast hsq
              calc (j + 2) ^ 4 ≤ 2 * (j + 1) ^ 4 := h2
                _ ≤ 2 * (8 ^ 4 * 2 ^ j) := Nat.mul_le_mul_left 2 ih
                _ = 8 ^ 4 * 2 ^ (j + 1) := by ring
        exact_mod_cast hnat
      have hpow_rpow : (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) ^ k)]
        norm_num
      have h4 : ((k + 1 : ℝ)) ^ (4 : ℕ) ≤ (8 * ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [mul_pow, hpow_rpow]; exact_mod_cast h1
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
    have h2m : ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) (by norm_num)
    push_cast at hk_le ⊢
    exact hk_le.trans (by gcongr)
  let K_tot : ℝ := 8 * (C_n : ℝ) ^ (1 / 4 : ℝ) * K_shell
  let Q_eta : ℕ := Nat.ceil ((K_tot / η) ^ 4) + 2
  refine ⟨max Q_small Q_eta, fun Q hQ => ?_⟩
  have hQ_small : Q_small ≤ Q := (le_max_left _ _).trans hQ
  have hQ_eta : Q_eta ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let S_shell (k : ℕ) : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (2 ^ (k + 1))).erase 0,
      |evalR P₁ x| ≤ K * (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ∧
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
      have h1 : 1 ≤ (P₁.coeff P₁.natDegree).natAbs := Int.natAbs_pos.mpr hlc
      exact h1.trans (coeff_natAbs_le_polyHeight P₁ P₁.natDegree)
    let k : ℕ := Nat.log 2 (polyHeight P₁)
    have hk_mem : k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right hP₁_h)
    have hk_le : 2 ^ k ≤ polyHeight P₁ := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : polyHeight P₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Set.mem_biUnion hk_mem ⟨hx, P₁, ?_, ?_, hPdx⟩
    · exact Finset.mem_erase.mpr ⟨hP₁_ne, mem_boundedPolys_iff.mpr ⟨hP₁_deg, hk_lt.le⟩⟩
    · have hinv : (polyHeight P₁ : ℝ)⁻¹ ≤ (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
        have h1 : (polyHeight P₁ : ℝ)⁻¹ ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast hk_le)
        have h2 : ((2 ^ k : ℕ) : ℝ)⁻¹ = (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
          push_cast; rw [pow_succ']
          field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
        linarith
      have hpow : (polyHeight P₁ : ℝ)⁻¹ ^ d ≤
          (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := by
        calc (polyHeight P₁ : ℝ)⁻¹ ^ d
            ≤ ((2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) ^ d :=
              pow_le_pow_left₀ (by positivity) hinv d
          _ = (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := mul_pow _ _ _
      calc |evalR P₁ x|
          ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := hPx
        _ ≤ K * ((2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
            gcongr
        _ = K * (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by
            ring
  have hshell_le : ∀ k : ℕ,
      volume (S_shell k) ≤ ENNReal.ofReal (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
    intro k
    let H : ℕ := 2 ^ (k + 1)
    let ε : ℝ := K * (2 : ℝ) ^ d * (H : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)
    have hH_ge1 : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge1
    have hε_pos : 0 < ε := by positivity
    have hsmall_B1 : 4 * (d : ℝ) ^ 4 * (H : ℝ) * (b - a) ^ 2 * ε ≤ 1 := by
      have hH_cancel : (H : ℝ) * (H : ℝ)⁻¹ ^ d = (H : ℝ)⁻¹ ^ (d - 1) := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv_lhs => rhs; rw [hd1, pow_succ']
        rw [← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
      have hinv1 : (H : ℝ)⁻¹ ^ (d - 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hH_ge1))
      have hK_le : K_small * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 := by
        have hle : K_small ^ 2 ≤ (Q : ℝ) := by
          have := Nat.le_ceil (K_small ^ 2)
          have hq : (Nat.ceil (K_small ^ 2) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : _ ≤ Q)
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
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        have hm1 : 1 ≤ C_n * Q := Nat.mul_pos hCn hQ_ge1
        have hlg := hlog_le (C_n * Q) hm1
        have hrp_mul : ((C_n * Q : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
            (C_n : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) := by
          push_cast; exact Real.mul_rpow (by positivity) (by positivity)
        have hQ_cancel : (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) =
            ((Q : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
          rw [Real.inv_rpow hQ_pos.le,
              show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num,
              Real.rpow_add hQ_pos, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos hQ_pos _).ne', one_mul]
        have hK_tot_le : K_tot * ((Q : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ η := by
          have hle : (K_tot / η) ^ 4 ≤ (Q : ℝ) := by
            have := Nat.le_ceil ((K_tot / η) ^ 4)
            have hq : (Nat.ceil ((K_tot / η) ^ 4) : ℝ) ≤ (Q : ℝ) := by
              exact_mod_cast (by omega : _ ≤ Q)
            linarith
          have hpow : K_tot / η ≤ (Q : ℝ) ^ (1 / 4 : ℝ) := by
            calc K_tot / η = ((K_tot / η) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ K_tot / η)]
                    norm_num
              _ ≤ (Q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
          rw [show K_tot * ((Q : ℝ) ^ (1 / 4 : ℝ))⁻¹ = K_tot / (Q : ℝ) ^ (1 / 4 : ℝ) from
                (div_eq_mul_inv _ _).symm]
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)).mpr <| by
            have := (div_le_iff₀ hη).mp hpow
            linarith
        calc ((Nat.log 2 (C_n * Q) + 1 : ℕ) : ℝ) * (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ))
            ≤ (8 * ((C_n * Q : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * (K_shell * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = K_tot * ((Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
              rw [hrp_mul]; dsimp [K_tot]; ring
          _ = K_tot * ((Q : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by rw [hQ_cancel]
          _ ≤ η := hK_tot_le

/-! ### 4. Unconditional bound for degree-`1` factors (both large & small derivative) -/

/-- Unconditional bound on all degree-`1` factors `P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0`
satisfying `|evalR P₁ x| ≤ K * (polyHeight P₁)⁻¹ * Q⁻¹ ^ (1/2)` (no derivative assumption). -/
theorem measure_small_factor_deg_one_le (C_n : ℕ) (hCn : 1 ≤ C_n)
    {a b K η : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hK : 0 < K) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)} ≤
        ENNReal.ofReal η := by
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hm₀ : 0 < m₀ := by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  obtain ⟨Q_lg, hQ_lg⟩ :=
    measure_dyadic_large_deriv_factor_le 1 C_n le_rfl hCn ha hab hb hK (half_pos hη)
  let A₁ : Finset ℤ := (Finset.Icc (-(Nat.floor m₀ : ℤ)) (Nat.floor m₀ : ℤ)).erase 0
  let M_const : ℝ := (A₁.card : ℝ) * (2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K)
  let Q_sm : ℕ := max (Nat.ceil (K ^ 2) + 2) (Nat.ceil ((M_const / (η / 2)) ^ 2) + 2)
  refine ⟨max Q_lg Q_sm, fun Q hQ => ?_⟩
  have hQ_ge_lg : Q_lg ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_sm : Q_sm ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQinv_half : (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ Q)))
      (by norm_num)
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
  -- `S_sm0` is empty once `K * Q^(-1/2) < 1`.
  have hS_sm0 : S_sm0 = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, P₁, hP₁, hd0, hPx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hC : P₁ = Polynomial.C (P₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc_ne : P₁.coeff 0 ≠ 0 := fun h0 => hP₁_ne (by rw [hC, h0, map_zero])
    have hev : (1 : ℝ) ≤ |evalR P₁ x| := by
      have : evalR P₁ x = (P₁.coeff 0 : ℝ) := by
        rw [hC]; simp [evalR]
      rw [this]; exact_mod_cast Int.one_le_abs hc_ne
    have hH1 : (1 : ℝ) ≤ (polyHeight P₁ : ℝ) := by
      have h1 : 1 ≤ (P₁.coeff 0).natAbs := Int.natAbs_pos.mpr hc_ne
      exact_mod_cast h1.trans (coeff_natAbs_le_polyHeight P₁ 0)
    have hK_lt : K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) < 1 := by
      have hle : K ^ 2 < (Q : ℝ) := by
        have := Nat.le_ceil (K ^ 2)
        have hq : (Nat.ceil (K ^ 2) : ℝ) + 1 < (Q : ℝ) := by
          have : Nat.ceil (K ^ 2) + 2 ≤ Q := (le_max_left _ _).trans hQ_ge_sm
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
    have hinv_le : (polyHeight P₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH1
    have hle1 : |evalR P₁ x| ≤ K * 1 * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := hPx.trans (by gcongr)
    linarith
  -- `S_sm1` has measure `≤ M_const * Q^(-1/2) ≤ η / 2`.
  have hS_sm1 : volume S_sm1 ≤ ENNReal.ofReal (η / 2) := by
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
      have ha₁_le_m : (|a₁| : ℝ) ≤ m₀ := by
        have hmem := Finset.mem_Icc.mp (Finset.mem_erase.mp ha₁).2
        have hna : a₁.natAbs ≤ Nat.floor m₀ := by omega
        have h1 : (a₁.natAbs : ℝ) ≤ (Nat.floor m₀ : ℝ) := by exact_mod_cast hna
        have h2 : (Nat.floor m₀ : ℝ) ≤ m₀ := Nat.floor_le hm₀.le
        have h3 : (|a₁| : ℝ) = (a₁.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        linarith
      have hcard0 : ((A₀ a₁).card : ℝ) ≤ 2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1 := by
        have hce : Nat.ceil (2 * (|a₁| : ℝ) + K) ≤ Nat.ceil (2 * m₀ + K) :=
          Nat.ceil_mono (by linarith)
        have hc_nat : (A₀ a₁).card = 2 * Nat.ceil (2 * (|a₁| : ℝ) + K) + 1 := by
          dsimp [A₀]; rw [Int.card_Icc]; omega
        rw [hc_nat]; push_cast
        exact_mod_cast (by omega : 2 * Nat.ceil (2 * (|a₁| : ℝ) + K) + 1 ≤
          2 * Nat.ceil (2 * m₀ + K) + 1)
      calc ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)
          = ((A₀ a₁).card : ℝ≥0∞) *
              ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|) := by simp
        _ ≤ ((A₀ a₁).card : ℝ≥0∞) * ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
            gcongr; exact div_le_self (by positivity) ha₁_ge1
        _ = ENNReal.ofReal (((A₀ a₁).card : ℝ) * (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
              (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            calc ((A₀ a₁).card : ℝ) * (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ))
                ≤ (2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
                  gcongr
              _ = (2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
                    (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by ring
    refine hvol_le.trans ?_
    calc ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁,
            ENNReal.ofReal (2 * K * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ) / |(a₁ : ℝ)|)
        ≤ ∑ _a₁ ∈ A₁, ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
            (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := Finset.sum_le_sum hstep
      _ = (A₁.card : ℝ≥0∞) * ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
            (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by simp
      _ = ENNReal.ofReal (M_const * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [M_const]; ring
      _ ≤ ENNReal.ofReal (η / 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hle : (M_const / (η / 2)) ^ 2 ≤ (Q : ℝ) := by
            have := Nat.le_ceil ((M_const / (η / 2)) ^ 2)
            have hq : (Nat.ceil ((M_const / (η / 2)) ^ 2) : ℝ) ≤ (Q : ℝ) := by
              have : Nat.ceil ((M_const / (η / 2)) ^ 2) + 2 ≤ Q := (le_max_right _ _).trans hQ_ge_sm
              exact_mod_cast (by omega : _ ≤ Q)
            linarith
          have hsqrt : M_const / (η / 2) ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
            calc M_const / (η / 2) = ((M_const / (η / 2)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
                    rw [← Real.rpow_natCast,
                        ← Real.rpow_mul (by positivity : 0 ≤ M_const / (η / 2))]
                    norm_num
              _ ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
          rw [Real.inv_rpow hQ_pos.le,
              show M_const * ((Q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = M_const / (Q : ℝ) ^ (1 / 2 : ℝ) from
                (div_eq_mul_inv _ _).symm]
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)).mpr <| by
            have := (div_le_iff₀ (half_pos hη)).mp hsqrt
            linarith
  calc volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ)⁻¹ ^ (1 / 2 : ℝ)}
      ≤ volume (S_lg ∪ (S_sm0 ∪ S_sm1)) := measure_mono hsub
    _ ≤ volume S_lg + volume (S_sm0 ∪ S_sm1) := measure_union_le _ _
    _ ≤ volume S_lg + (volume S_sm0 + volume S_sm1) := by
        gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + (0 + ENNReal.ofReal (η / 2)) := by
        rw [hS_sm0, measure_empty]
        exact add_le_add (hQ_lg Q hQ_ge_lg) (by simp [hS_sm1])
    _ = ENNReal.ofReal η := by
        rw [zero_add, ← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]; congr 1; ring

/-! ### 5. Resultant overlap exclusion for inessential domains -/

/-- **Resultant overlap exclusion**: if two primitive irreducible integer polynomials `P, R` of
positive degrees `p, r` and height at most `H` have derivative lower bounds `mP, mR > 0` at
their complex roots and share a real point `x` where
`2^(p - 1) * |evalR P x| / mP + 2^(r - 1) * |evalR R x| / mR` is strictly below the Liouville
root-separation bound, then `P` and `R` are associates. -/
theorem associated_of_sprindzuk_overlap {P R : ℤ[X]} {H : ℕ} {x mP mR : ℝ}
    (hP_prim : P.IsPrimitive) (hR_prim : R.IsPrimitive)
    (hP_irr : Irreducible P) (hR_irr : Irreducible R)
    (hP_deg : 0 < P.natDegree) (hR_deg : 0 < R.natDegree)
    (hP_h : polyHeight P ≤ H) (hR_h : polyHeight R ≤ H)
    (hmP : 0 < mP) (hmR : 0 < mR)
    (hgeP : ∀ α : ℂ, Polynomial.aeval α P = 0 →
      mP ≤ ‖Polynomial.aeval α (Polynomial.derivative P)‖)
    (hgeR : ∀ β : ℂ, Polynomial.aeval β R = 0 →
      mR ≤ ‖Polynomial.aeval β (Polynomial.derivative R)‖)
    (hsmall :
      (2 : ℝ) ^ (P.natDegree - 1) * |evalR P x| / mP +
      (2 : ℝ) ^ (R.natDegree - 1) * |evalR R x| / mR <
      ((2 : ℝ) ^ (P.natDegree * R.natDegree) *
        (((P.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ R.natDegree *
        (((R.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ P.natDegree)⁻¹) :
    Associated P R := by
  obtain ⟨α, hα, hdα⟩ := norm_sub_root_le_of_deriv_at_root_ge hP_irr.ne_zero hP_deg hmP hgeP
  obtain ⟨β, hβ, hdβ⟩ := norm_sub_root_le_of_deriv_at_root_ge hR_irr.ne_zero hR_deg hmR hgeR
  exact associated_of_close_roots_prim_irred
    hP_prim hR_prim hP_irr hR_irr hP_deg hR_deg hP_h hR_h hα hβ hdα hdβ hsmall

end ExactOrderAlgebraic.Beresnevich
