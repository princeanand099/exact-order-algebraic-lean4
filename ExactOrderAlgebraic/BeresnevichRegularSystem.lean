import ExactOrderAlgebraic.Beresnevich.HeightAndPoly
import ExactOrderAlgebraic.Beresnevich.CaseOne
import ExactOrderAlgebraic.Beresnevich.MinkowskiAndProp1
import ExactOrderAlgebraic.Beresnevich.Proposition1
import ExactOrderAlgebraic.Beresnevich.Reduction
import ExactOrderAlgebraic.Beresnevich.Gelfond
import ExactOrderAlgebraic.Beresnevich.SmallDeriv
import ExactOrderAlgebraic.Beresnevich.DyadicBand
import Mathlib.Tactic

/-!
# Beresnevich Regular System (Theorem 2.1 & Corollary 2.3)

Main entry point for the formalization of:
- **Theorem 2.1 (Beresnevich 1999, Theorem 3)**: real algebraic numbers of degree `n` form a
  regular system with height function `N(α) = (H(α) / (1 + |α|)^n)^{n+1}`.
- **Corollary 2.3**: specialized version on `[a, b] ⊆ [0, 1]` with `H(α) ≤ H` and separation
  `2^{n(n+1)} * H^{-(n+1)}`.

## Structure
- **`n = 1`**: proved unconditionally (`beresnevich_regular_system_one`, `corollary_2_3_one`),
  with explicit constant `C₁ = 1 / 16` for Theorem 2.1.
- **`n ≥ 2`**: reduces Theorem 2.1 and Corollary 2.3 (`beresnevich_unit_interval_of_very_small_deriv`,
  `beresnevich_regular_system_of_very_small_deriv`, `corollary_2_3_of_very_small_deriv`) to the
  very-small-derivative measure bound
  `volume {x ∈ [a, b] | ∃ P ∈ (boundedPolys n Q).erase 0, |evalR P x| ≤ Cε * Q⁻¹ ^ n ∧ |derivR P x| < m₀} ≤ (b - a) / 8`
  for sufficiently large `Q`, which is then discharged unconditionally for all `n ≥ 2` in
  `ExactOrderAlgebraic.Beresnevich.BeresnevichUnconditional` (`beresnevich_regular_system_unconditional`,
  `corollary_2_3_unconditional`).
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Helper lemmas relating `P : ℤ[X]` and `minpoly ℚ (α : ℂ)` -/

/-- If `P ∈ ℤ[X]` is primitive and irreducible of degree `n ≥ 1`, and `α : ℝ` is a real root of
`P`, then `α` is algebraic over `ℚ`, `deg (minpoly ℚ (α : ℂ)) = n`, and
`naiveHeight (α : ℂ) ≤ polyHeight P`. -/
private lemma alg_data_of_prim_irred_root {P : ℤ[X]} {n : ℕ} {α : ℝ}
    (hP0 : P ≠ 0) (hdeg : P.natDegree = n) (_hn : 1 ≤ n)
    (hprim : P.IsPrimitive) (hirr : Irreducible P) (hroot : evalR P α = 0) :
    IsAlgebraic ℚ (α : ℂ) ∧
      (minpoly ℚ (α : ℂ)).natDegree = n ∧
      naiveHeight (α : ℂ) ≤ polyHeight P := by
  let sgn : ℤ := if 0 ≤ P.leadingCoeff then 1 else -1
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_abs : sgn.natAbs = 1 := by dsimp [sgn]; split_ifs <;> rfl
  let P' : ℤ[X] := Polynomial.C sgn * P
  have hs2 : Polynomial.C sgn * Polynomial.C sgn = (1 : ℤ[X]) := by
    rw [← map_mul]; dsimp [sgn]; split_ifs <;> simp
  have hP'_prim : P'.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    have : Polynomial.C c ∣ P := by
      rcases hc with ⟨R, hR⟩
      refine ⟨Polynomial.C sgn * R, ?_⟩
      calc P = (Polynomial.C sgn * Polynomial.C sgn) * P := by rw [hs2, one_mul]
        _ = Polynomial.C sgn * P' := by dsimp [P']; ring
        _ = Polynomial.C sgn * (Polynomial.C c * R) := by rw [hR]
        _ = Polynomial.C c * (Polynomial.C sgn * R) := by ring
    exact Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim c this
  have hP'_irr : Irreducible P' := by
    have hunit : IsUnit (Polynomial.C sgn) := by
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C sgn, hs2⟩
    exact (associated_unit_mul_left P (Polynomial.C sgn) hunit).symm.irreducible hirr
  have hP'_lc_pos : 0 < P'.leadingCoeff := by
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlc_eq : P'.leadingCoeff = sgn * P.leadingCoeff := by
      rw [show P' = Polynomial.C sgn * P from rfl,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    rw [hlc_eq]; dsimp [sgn]; split_ifs with h <;> omega
  have haeval_P : Polynomial.aeval (α : ℂ) P = 0 := by
    have h1 : Polynomial.aeval α P = evalR P α := by
      rw [Polynomial.aeval_def, evalR, Polynomial.eval_map]; rfl
    have h2 : Polynomial.aeval (α : ℂ) P = ((Polynomial.aeval α P : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) α P)
    rw [h2, h1, hroot, Complex.ofReal_zero]
  have hP'_eval : Polynomial.aeval (α : ℂ) P' = 0 := by
    simp [P', haeval_P]
  have hmin : IsMinimalIntPoly (α : ℂ) P' := ⟨hP'_prim, hP'_irr, hP'_lc_pos, hP'_eval⟩
  have hP'_deg : P'.natDegree = n := by
    rw [show P' = Polynomial.C sgn * P from rfl,
      Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hsgn_ne) hP0,
      Polynomial.natDegree_C, zero_add, hdeg]
  have hP'_height : polyHeight P' = polyHeight P := by
    apply le_antisymm
    · rw [polyHeight_le_iff]; intro j
      have hc : P'.coeff j = sgn * P.coeff j := by simp [P']
      rw [hc, Int.natAbs_mul, hsgn_abs, one_mul]
      exact coeff_natAbs_le_polyHeight P j
    · rw [polyHeight_le_iff]; intro j
      have hc : P'.coeff j = sgn * P.coeff j := by simp [P']
      have hle := coeff_natAbs_le_polyHeight P' j
      rwa [hc, Int.natAbs_mul, hsgn_abs, one_mul] at hle
  have hα_alg : IsAlgebraic ℚ (α : ℂ) := by
    refine ⟨P'.map (Int.castRingHom ℚ),
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr (isMinimalIntPoly_ne_zero hmin), ?_⟩
    show Polynomial.aeval (α : ℂ) (P'.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap, hP'_eval]
  have hdeg_min : (minpoly ℚ (α : ℂ)).natDegree = n := by
    rw [← natDegree_eq_minpoly_of_isMinimalIntPoly hmin, hP'_deg]
  have hheight : naiveHeight (α : ℂ) ≤ polyHeight P := by
    unfold naiveHeight
    have hex : ∃ Q, IsMinimalIntPoly (α : ℂ) Q := ⟨P', hmin⟩
    rw [dite_eq_left hex, isMinimalIntPoly_unique hex.choose_spec hmin, hP'_height]
  exact ⟨hα_alg, hdeg_min, hheight⟩

/-! ### 2. Unit interval theorem for `n ≥ 2` -/

/-- Explicit-`δ₀` version of `DyadicBand.measure_deriv_dyadic_le`, exposing the `a, b`-independent
constant `δ₀ = 1 / (32 * (40 * (3 * n)^(n - 1) * Cε))`. -/
private lemma measure_deriv_dyadic_le_explicit {n : ℕ} (hn : 1 ≤ n)
    {a b Cε : ℝ} (hab : a < b) (hCε : 0 < Cε) :
    let δ₀ : ℝ := 1 / (32 * (40 * (3 * (n : ℝ)) ^ (n - 1) * Cε))
    ∃ (m₀ : ℝ) (Q₀ : ℕ), 1 ≤ m₀ ∧
      ∀ Q : ℕ, Q₀ ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ m₀ ≤ |derivR P x| ∧ |derivR P x| ≤ δ₀ * (Q : ℝ)}
          ≤ ENNReal.ofReal ((b - a) / 8) := by
  let A : ℝ := (3 * (n : ℝ)) ^ n * (4 * (n : ℝ) + 1) * 6 * Cε
  let B : ℝ := 40 * (3 * (n : ℝ)) ^ (n - 1) * Cε
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let m₀ : ℝ := max 1 (32 * A / (b - a))
  let δ₀ : ℝ := 1 / (32 * B)
  have hm₀_ge1 : 1 ≤ m₀ := le_max_left _ _
  have hm₀_pos : 0 < m₀ := by linarith
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let Q₀ : ℕ := max 1 (max ⌈Cε⌉₊ ⌈m₀ / δ₀⌉₊)
  refine ⟨m₀, Q₀, hm₀_ge1, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge_Cε : Cε ≤ (Q : ℝ) :=
    (Nat.le_ceil Cε).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hQ)))
  have hε_le : Cε * (Q : ℝ)⁻¹ ^ n ≤ 1 := by
    have hpow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ := by
      have : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      simpa using pow_le_pow_of_le_one (by positivity) this hn
    calc Cε * (Q : ℝ)⁻¹ ^ n ≤ Cε * (Q : ℝ)⁻¹ := by gcongr
      _ ≤ (Q : ℝ) * (Q : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hQ_pos.ne'
  have hQ_ge_ratio : m₀ / δ₀ ≤ (Q : ℝ) :=
    (Nat.le_ceil (m₀ / δ₀)).trans
      (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))
  have hm₀_le_δQ : m₀ ≤ δ₀ * (Q : ℝ) := by
    have := (div_le_iff₀ hδ₀_pos).mp hQ_ge_ratio; linarith
  let K : ℕ := Nat.log 2 ⌊δ₀ * (Q : ℝ) / m₀⌋₊
  let mOf : ℕ → ℝ := fun k => (2 : ℝ) ^ k * m₀
  have hcover_K : ∀ t : ℝ, m₀ ≤ t → t ≤ δ₀ * (Q : ℝ) →
      ∃ k ∈ Finset.range (K + 1), mOf k ≤ t ∧ t ≤ 2 * mOf k := by
    intro t ht_lo ht_hi
    have hratio_ge1 : 1 ≤ t / m₀ := (one_le_div hm₀_pos).mpr ht_lo
    let j : ℕ := Nat.log 2 ⌊t / m₀⌋₊
    have hfl_ge1 : 1 ≤ ⌊t / m₀⌋₊ := Nat.le_floor (by simpa using hratio_ge1)
    have hfl_le : ⌊t / m₀⌋₊ ≤ ⌊δ₀ * (Q : ℝ) / m₀⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht_hi hm₀_pos.le)
    have hj_le_K : j ≤ K := Nat.log_mono_right hfl_le
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · have h2j_le : (2 : ℝ) ^ j ≤ (⌊t / m₀⌋₊ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      exact (le_div_iff₀ hm₀_pos).mp (h2j_le.trans (Nat.floor_le (by positivity)))
    · have hlt : ⌊t / m₀⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hle_succ : t / m₀ < (2 : ℝ) ^ (j + 1) :=
        (Nat.lt_floor_add_one (t / m₀)).trans_le (by exact_mod_cast hlt)
      dsimp [mOf]
      have := (div_lt_iff₀ hm₀_pos).mp hle_succ
      rw [pow_succ'] at this; linarith
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ m₀ ≤ |derivR P x| ∧ |derivR P x| ≤ δ₀ * (Q : ℝ)} ⊆
      ⋃ k ∈ Finset.range (K + 1),
        {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ mOf k ≤ |derivR P x| ∧ |derivR P x| ≤ 2 * mOf k} := by
    intro x ⟨hx, P, hP, hPx, hlo, hhi⟩
    obtain ⟨k, hk, hmk_lo, hmk_hi⟩ := hcover_K |derivR P x| hlo hhi
    exact Set.mem_biUnion hk ⟨hx, P, hP, hPx, hmk_lo, hmk_hi⟩
  have hband_each : ∀ k ∈ Finset.range (K + 1),
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ mOf k ≤ |derivR P x| ∧ |derivR P x| ≤ 2 * mOf k} ≤
        ENNReal.ofReal (A / mOf k + B * (mOf k / (Q : ℝ)) * (b - a)) := by
    intro k _
    have hmk_ge1 : 1 ≤ mOf k := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      dsimp [mOf]; nlinarith
    have hmk_pos : 0 < mOf k := by linarith
    set ε : ℝ := Cε * (Q : ℝ)⁻¹ ^ n
    have hε_nn : 0 ≤ ε := by positivity
    have hband := measure_deriv_band_le (n := n) (Q := Q) (M := 2 * mOf k) hn hab hε_nn hmk_pos (by linarith)
    refine hband.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2nQ : ((2 * n * Q + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) * (Q : ℝ) := by
      push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn,
        show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_ge1]
    have hpow_n : ((2 * n * Q + 1 : ℕ) : ℝ) ^ n ≤ (3 * (n : ℝ)) ^ n * (Q : ℝ) ^ n := by
      calc ((2 * n * Q + 1 : ℕ) : ℝ) ^ n
          ≤ (3 * (n : ℝ) * (Q : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) h2nQ n
        _ = (3 * (n : ℝ)) ^ n * (Q : ℝ) ^ n := mul_pow _ _ _
    have hpow_nm1 : ((2 * n * Q + 1 : ℕ) : ℝ) ^ (n - 1) ≤
        (3 * (n : ℝ)) ^ (n - 1) * (Q : ℝ) ^ (n - 1) := by
      calc ((2 * n * Q + 1 : ℕ) : ℝ) ^ (n - 1)
          ≤ (3 * (n : ℝ) * (Q : ℝ)) ^ (n - 1) := pow_le_pow_left₀ (by positivity) h2nQ (n - 1)
        _ = (3 * (n : ℝ)) ^ (n - 1) * (Q : ℝ) ^ (n - 1) := mul_pow _ _ _
    have hQn_cancel : (Q : ℝ) ^ n * (Q : ℝ)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hQ_pos.ne', one_pow]
    have hQnm1_cancel : (Q : ℝ)⁻¹ ^ n * (Q : ℝ) ^ (n - 1) = (Q : ℝ)⁻¹ := by
      have hsplit : (Q : ℝ)⁻¹ ^ n = (Q : ℝ)⁻¹ ^ (n - 1) * (Q : ℝ)⁻¹ := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      rw [hsplit]
      calc (Q : ℝ)⁻¹ ^ (n - 1) * (Q : ℝ)⁻¹ * (Q : ℝ) ^ (n - 1)
          = ((Q : ℝ) ^ (n - 1) * (Q : ℝ)⁻¹ ^ (n - 1)) * (Q : ℝ)⁻¹ := by ring
        _ = 1 * (Q : ℝ)⁻¹ := by rw [← mul_pow, mul_inv_cancel₀ hQ_pos.ne', one_pow]
        _ = (Q : ℝ)⁻¹ := one_mul _
    have hterm1 :
        ((2 * n * Q + 1 : ℕ) : ℝ) ^ n * (4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / mOf k) ≤
          A / mOf k := by
      have h12 : 1 + 2 * ε ≤ 3 := by linarith
      have hQeps : (Q : ℝ) ^ n * ε = Cε := by
        dsimp [ε]; rw [← mul_assoc, mul_comm ((Q : ℝ) ^ n) Cε, mul_assoc, hQn_cancel, mul_one]
      calc ((2 * n * Q + 1 : ℕ) : ℝ) ^ n * (4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / mOf k)
          ≤ ((3 * (n : ℝ)) ^ n * (Q : ℝ) ^ n) * (4 * (n : ℝ) + 1) * 3 * (2 * ε / mOf k) := by
            gcongr
        _ = (3 * (n : ℝ)) ^ n * (4 * (n : ℝ) + 1) * 6 * ((Q : ℝ) ^ n * ε) / mOf k := by ring
        _ = A / mOf k := by dsimp [A]; rw [hQeps]
    have hterm2 :
        4 * ε * (2 * mOf k / mOf k) * ((⌊2 * (2 * mOf k)⌋₊ + 1 : ℕ) : ℝ) *
          ((2 * n * Q + 1 : ℕ) : ℝ) ^ (n - 1) * (b - a) ≤
          B * (mOf k / (Q : ℝ)) * (b - a) := by
      have hMdiv : (2 * mOf k) / mOf k = 2 := by field_simp
      have hfl : ((⌊2 * (2 * mOf k)⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * mOf k := by
        have h1 : (⌊4 * mOf k⌋₊ : ℝ) ≤ 4 * mOf k := Nat.floor_le (by positivity)
        push_cast; rw [show 2 * (2 * mOf k) = 4 * mOf k by ring]; linarith
      have hQeps : ε * (Q : ℝ) ^ (n - 1) = Cε * (Q : ℝ)⁻¹ := by
        dsimp [ε]; rw [mul_assoc, hQnm1_cancel]
      rw [hMdiv]
      calc 4 * ε * 2 * ((⌊2 * (2 * mOf k)⌋₊ + 1 : ℕ) : ℝ) *
              ((2 * n * Q + 1 : ℕ) : ℝ) ^ (n - 1) * (b - a)
          ≤ 4 * ε * 2 * (5 * mOf k) *
              ((3 * (n : ℝ)) ^ (n - 1) * (Q : ℝ) ^ (n - 1)) * (b - a) := by
            gcongr
        _ = 40 * (3 * (n : ℝ)) ^ (n - 1) * (ε * (Q : ℝ) ^ (n - 1)) * mOf k * (b - a) := by ring
        _ = 40 * (3 * (n : ℝ)) ^ (n - 1) * (Cε * (Q : ℝ)⁻¹) * mOf k * (b - a) := by rw [hQeps]
        _ = B * (mOf k / (Q : ℝ)) * (b - a) := by dsimp [B]; ring
    linarith
  have hsum_inv : ∑ k ∈ Finset.range (K + 1), A / mOf k ≤ 2 * A / m₀ := by
    have hgeom : ∑ k ∈ Finset.range (K + 1), ((2 : ℝ)⁻¹) ^ k ≤ 2 := by
      have h : ∑ k ∈ Finset.range (K + 1), ((2 : ℝ)⁻¹) ^ k =
          (((2 : ℝ)⁻¹) ^ (K + 1) - 1) / ((2 : ℝ)⁻¹ - 1) := geom_sum_eq (by norm_num) (K + 1)
      rw [h, show (2 : ℝ)⁻¹ - 1 = -(1 / 2) by norm_num, div_neg]
      have : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (K + 1) := by positivity
      linarith
    have hrew : ∑ k ∈ Finset.range (K + 1), A / mOf k =
        (A / m₀) * ∑ k ∈ Finset.range (K + 1), ((2 : ℝ)⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [mOf]; rw [inv_pow]; ring
    rw [hrew]
    calc (A / m₀) * ∑ k ∈ Finset.range (K + 1), ((2 : ℝ)⁻¹) ^ k
        ≤ (A / m₀) * 2 := by gcongr
      _ = 2 * A / m₀ := by ring
  have hsum_lin : ∑ k ∈ Finset.range (K + 1), B * (mOf k / (Q : ℝ)) * (b - a) ≤
      2 * B * δ₀ * (b - a) := by
    have hmK_le : mOf K ≤ δ₀ * (Q : ℝ) := by
      have hfl_pos : 1 ≤ ⌊δ₀ * (Q : ℝ) / m₀⌋₊ := Nat.le_floor (by
        simpa using (one_le_div hm₀_pos).mpr hm₀_le_δQ)
      have h2K : (2 : ℝ) ^ K ≤ (⌊δ₀ * (Q : ℝ) / m₀⌋₊ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hle : (2 : ℝ) ^ K ≤ δ₀ * (Q : ℝ) / m₀ := h2K.trans (Nat.floor_le (by positivity))
      dsimp [mOf]; exact (le_div_iff₀ hm₀_pos).mp hle
    have hgeom : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ K := by
      have h : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k =
          ((2 : ℝ) ^ (K + 1) - 1) / ((2 : ℝ) - 1) := geom_sum_eq (by norm_num) (K + 1)
      rw [h, pow_succ']; linarith
    have hsum_m : ∑ k ∈ Finset.range (K + 1), mOf k ≤ 2 * δ₀ * (Q : ℝ) := by
      have : ∑ k ∈ Finset.range (K + 1), mOf k = m₀ * ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by dsimp [mOf]; ring
      rw [this]
      calc m₀ * ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k
          ≤ m₀ * (2 * (2 : ℝ) ^ K) := by gcongr
        _ = 2 * mOf K := by dsimp [mOf]; ring
        _ ≤ 2 * (δ₀ * (Q : ℝ)) := by gcongr
        _ = 2 * δ₀ * (Q : ℝ) := by ring
    have hrew : ∑ k ∈ Finset.range (K + 1), B * (mOf k / (Q : ℝ)) * (b - a) =
        B * (b - a) / (Q : ℝ) * ∑ k ∈ Finset.range (K + 1), mOf k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    calc B * (b - a) / (Q : ℝ) * ∑ k ∈ Finset.range (K + 1), mOf k
        ≤ B * (b - a) / (Q : ℝ) * (2 * δ₀ * (Q : ℝ)) := by gcongr
      _ = 2 * B * δ₀ * (b - a) := by field_simp
  have h1 : 2 * A / m₀ ≤ (b - a) / 16 := by
    have hm₀_ge : 32 * A / (b - a) ≤ m₀ := le_max_right _ _
    rw [div_le_div_iff₀ hm₀_pos (by norm_num : (0 : ℝ) < 16)]
    have := (div_le_iff₀ hba_pos).mp hm₀_ge; linarith
  have h2 : 2 * B * δ₀ * (b - a) = (b - a) / 16 := by
    dsimp [δ₀]; field_simp; ring
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ m₀ ≤ |derivR P x| ∧ |derivR P x| ≤ δ₀ * (Q : ℝ)}
      ≤ ∑ k ∈ Finset.range (K + 1),
          volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
            |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ mOf k ≤ |derivR P x| ∧ |derivR P x| ≤ 2 * mOf k} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (A / mOf k + B * (mOf k / (Q : ℝ)) * (b - a)) :=
        Finset.sum_le_sum hband_each
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (K + 1), (A / mOf k + B * (mOf k / (Q : ℝ)) * (b - a))) :=
        (ENNReal.ofReal_sum_of_nonneg (fun k _ => by
          have : 0 < mOf k := by dsimp [mOf]; positivity
          positivity)).symm
    _ ≤ ENNReal.ofReal (2 * A / m₀ + 2 * B * δ₀ * (b - a)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib]; exact add_le_add hsum_inv hsum_lin
    _ ≤ ENNReal.ofReal ((b - a) / 8) := by
        apply ENNReal.ofReal_le_ofReal; linarith

set_option maxHeartbeats 800000 in
/-- **Beresnevich unit-interval theorem for `n ≥ 2`** modulo the very-small-derivative measure
bound `hvsd`. Every other component (Minkowski, Lemma 1, Proposition 1, Dyadic band, Gelfond
height bound for reducible factors, and greedy separated extraction) is proved unconditionally. -/
theorem beresnevich_unit_interval_of_very_small_deriv (n : ℕ) (hn : 2 ≤ n)
    (hvsd : ∀ {a b Cε m₀ : ℝ}, a < b → 0 < Cε → 0 < m₀ →
      ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
          ≤ ENNReal.ofReal ((b - a) / 8)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ 1 ∧
      ∀ (u v : ℝ), -(1 / 2) ≤ u → u < v → v ≤ 1 / 2 →
        ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
          ∃ R : Finset ℝ,
            (∀ β ∈ R, IsAlgebraic ℚ (β : ℂ) ∧ (minpoly ℚ (β : ℂ)).natDegree = n ∧
              β ∈ Set.Icc u v ∧ (naiveHeight (β : ℂ) : ℝ) ≤ (Q : ℝ)) ∧
            (∀ β ∈ R, ∀ γ ∈ R, β ≠ γ → (Q : ℝ)⁻¹ ^ (n + 1) ≤ |β - γ|) ∧
            C₀ * (v - u) * (Q : ℝ) ^ (n + 1) ≤ (R.card : ℝ) := by
  let Cε : ℝ := (2 : ℝ) ^ (n + 1) * (n : ℝ) ^ (2 * (n - 1))
  have hCε_pos : 0 < Cε := by dsimp [Cε]; positivity
  let δ₀ : ℝ := 1 / (32 * (40 * (3 * (n : ℝ)) ^ (n - 1) * Cε))
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  let Ksep : ℝ := 2 * Cε / δ₀
  have hKsep_pos : 0 < Ksep := by dsimp [Ksep]; positivity
  let C₀ : ℝ := min 1 (1 / (16 * (Ksep + 1)))
  have hC₀_pos : 0 < C₀ := lt_min one_pos (by positivity)
  have hC₀_le1 : C₀ ≤ 1 := min_le_left _ _
  refine ⟨C₀, hC₀_pos, hC₀_le1, fun u v hu huv hv => ?_⟩
  classical
  have hlen : 0 < v - u := sub_pos.mpr huv
  -- Apply `measure_deriv_dyadic_le_explicit` on `[u, v]` with `Cε` and exact `δ₀`.
  obtain ⟨m₀, Q₁, hm₀_ge1, hdyadic⟩ :=
    measure_deriv_dyadic_le_explicit (n := n) (by omega) huv hCε_pos
  let δ₁ : ℝ := δ₀
  have hδ₁_pos : 0 < δ₁ := hδ₀_pos
  have hm₀_pos : 0 < m₀ := by linarith
  -- Apply `hvsd` on `[u, v]` with `Cε` and `m₀`.
  obtain ⟨Q₂, hvsd_Q⟩ := hvsd huv hCε_pos hm₀_pos
  let r_factor : ℝ := 2 * Cε / δ₁
  have hr_factor_pos : 0 < r_factor := by dsimp [r_factor]; positivity
  -- Use a uniform lower bound on `Q₀` covering all asymptotic conditions.
  let Q_deg : ℕ := Nat.ceil (4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 +
    32 * (n : ℝ) * (3 : ℝ) ^ n * Cε * 16 + 4)
  let Q_end : ℕ := Nat.ceil (32 * r_factor / (v - u) + 4)
  let Q_red : ℕ := Nat.ceil (16 * (n : ℝ) * ((2 * 2 ^ n * (n + 1) + 1 : ℕ) : ℝ) ^ n *
    (2 * r_factor) / (v - u) + 4)
  let Q_sec : ℕ := Nat.ceil (4 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n * Cε / (δ₁ ^ 2) + 4)
  let Q₀ : ℕ := max (max (max Q₁ Q₂) (max Q_deg Q_end))
    (max (max Q_red Q_sec) (max (2 * n ^ 2 + 2) (Nat.ceil (2 / (δ₁ * (v - u)) + 2))))
  refine ⟨Q₀, fun Q hQ => ?_⟩
  have hQ_2n2 : 2 * n ^ 2 + 2 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₁ : Q₁ ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hQ))
  have hQ₂ : Q₂ ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hQ))
  let ε : ℝ := Cε * (Q : ℝ)⁻¹ ^ n
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let B : ℝ := (Q : ℝ) / (2 * (n : ℝ) ^ 2)
  let M : ℝ := (Q : ℝ) / 2
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hvol_gt1 : 1 < ε * M * B ^ (n - 1) := by
    have hpow : B ^ (n - 1) = (Q : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (2 * (n - 1))) := by
      dsimp [B]
      rw [div_pow, mul_pow, ← pow_mul]
    have hcancel : (Q : ℝ)⁻¹ ^ n * (Q : ℝ) * (Q : ℝ) ^ (n - 1) = 1 := by
      have h1 : (Q : ℝ) * (Q : ℝ) ^ (n - 1) = (Q : ℝ) ^ n := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [mul_assoc, h1, ← mul_pow, inv_mul_cancel₀ hQ_pos.ne', one_pow]
    have h2 : (2 : ℝ) ^ (n + 1) / (2 * (2 : ℝ) ^ (n - 1)) = 2 := by
      have hsp : (2 : ℝ) ^ (n + 1) = 2 * 2 * (2 : ℝ) ^ (n - 1) := by
        have : n + 1 = (n - 1) + 2 := by omega
        rw [this, pow_add]; ring
      rw [hsp]; field_simp
    have hval : ε * M * B ^ (n - 1) = 2 := by
      dsimp [ε, M, Cε]
      rw [hpow]
      have hn_ne : (n : ℝ) ^ (2 * (n - 1)) ≠ 0 := by positivity
      have h2_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      calc (2 : ℝ) ^ (n + 1) * (n : ℝ) ^ (2 * (n - 1)) * (Q : ℝ)⁻¹ ^ n * ((Q : ℝ) / 2) *
              ((Q : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (2 * (n - 1))))
          = ((2 : ℝ) ^ (n + 1) / (2 * (2 : ℝ) ^ (n - 1))) *
              ((Q : ℝ)⁻¹ ^ n * (Q : ℝ) * (Q : ℝ) ^ (n - 1)) *
              ((n : ℝ) ^ (2 * (n - 1)) / (n : ℝ) ^ (2 * (n - 1))) := by ring
        _ = 2 * 1 * 1 := by rw [h2, hcancel, div_self hn_ne]
        _ = 2 := by ring
    linarith
  -- Minkowski gives a nonzero `P ∈ (boundedPolys n Q).erase 0` at every `x ∈ [u, v]`.
  let r : ℝ := r_factor * (Q : ℝ)⁻¹ ^ (n + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  -- Collect all good algebraic roots of degree `n` and height `≤ Q` in `[u, v]`.
  let candSet : Finset ℝ :=
    ((boundedPolys n Q).erase 0).biUnion fun P =>
      ((P.map (Int.castRingHom ℝ)).roots.toFinset.filter fun β =>
        IsAlgebraic ℚ (β : ℂ) ∧ (minpoly ℚ (β : ℂ)).natDegree = n ∧
          β ∈ Set.Icc u v ∧ (naiveHeight (β : ℂ) : ℝ) ≤ (Q : ℝ))
  -- Define bad sets on `[u, v]`.
  let E_dyadic : Set ℝ :=
    {x ∈ Set.Icc u v | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ ε ∧ m₀ ≤ |derivR P x| ∧ |derivR P x| ≤ δ₁ * (Q : ℝ)}
  let E_vsd : Set ℝ :=
    {x ∈ Set.Icc u v | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ ε ∧ |derivR P x| < m₀}
  let E_lowdeg : Set ℝ :=
    {x ∈ Set.Icc u v | ∃ P ∈ (boundedPolys (n - 1) Q).erase 0,
      |evalR P x| ≤ ε ∧ 2 * (v - u)⁻¹ ≤ |derivR P x|}
  let E_end : Set ℝ := Set.Icc u (u + r) ∪ Set.Icc (v - r) v
  let E_red : Set ℝ :=
    ⋃ P ∈ (boundedPolys (n - 1) (2 ^ n * (n + 1) * Q)).erase 0,
      ⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset, Set.Icc (α - r) (α + r)
  let E_good : Set ℝ := ⋃ β ∈ candSet, Set.Icc (β - r) (β + r)
  -- Every `x ∈ [u, v]` lies in `E_good ∪ E_dyadic ∪ E_vsd ∪ E_lowdeg ∪ E_end ∪ E_red`.
  have hcover : Set.Icc u v ⊆ E_good ∪ E_dyadic ∪ E_vsd ∪ E_lowdeg ∪ E_end ∪ E_red := by
    intro x hx
    by_cases hend : x ≤ u + r ∨ v - r ≤ x
    · left; right
      rcases hend with h1 | h2
      · exact Or.inl ⟨hx.1, h1⟩
      · exact Or.inr ⟨h2, hx.2⟩
    push Not at hend
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨P, hP0, hPdeg, hPev, hPdv, hPcoeff⟩ :=
      minkowski_poly_deriv n hn x hε_pos hM_pos hB_pos hvol_gt1
    -- Show `polyHeight P ≤ Q`.
    have hPh : polyHeight P ≤ Q := by
      have hQ_ge_2n2 : (2 : ℝ) * (n : ℝ) ^ 2 ≤ (Q : ℝ) := by
        exact_mod_cast (show 2 * n ^ 2 ≤ Q by omega)
      have hB_le_Q : B ≤ (Q : ℝ) := by
        dsimp [B]; apply div_le_self hQ_pos.le
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      have hcast_abs : ∀ z : ℤ, |(z : ℝ)| ≤ (Q : ℝ) → z.natAbs ≤ Q := by
        intro z hz
        have : (z.natAbs : ℝ) ≤ (Q : ℝ) := by
          have : (z.natAbs : ℝ) = |(z : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
          linarith
        exact_mod_cast this
      rw [polyHeight_le_iff]
      intro j
      by_cases hj2 : 2 ≤ j
      · by_cases hjn : j ≤ n
        · exact hcast_abs _ ((hPcoeff j hj2 hjn).trans hB_le_Q)
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j)]
      · have hsum_hi : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * |(P.coeff k : ℝ)| * |x| ^ (k - 1) ≤ (Q : ℝ) / 2 := by
          have hcard : (Finset.Icc 2 n).card ≤ n := by rw [Nat.card_Icc]; omega
          calc ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * |(P.coeff k : ℝ)| * |x| ^ (k - 1)
              ≤ ∑ _k ∈ Finset.Icc 2 n, (n : ℝ) * B * 1 := by
                apply Finset.sum_le_sum; intro k hk
                have hk2 := (Finset.mem_Icc.mp hk).1
                have hkn := (Finset.mem_Icc.mp hk).2
                have hpow1 : |x| ^ (k - 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
                have hkle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
                exact mul_le_mul (mul_le_mul hkle (hPcoeff k hk2 hkn) (abs_nonneg _) (by positivity))
                  hpow1 (by positivity) (by positivity)
            _ = ((Finset.Icc 2 n).card : ℝ) * ((n : ℝ) * B) := by simp
            _ ≤ (n : ℝ) * ((n : ℝ) * B) := by
                gcongr
            _ = (Q : ℝ) / 2 := by dsimp [B]; field_simp
        have hd_eq : derivR P x = (P.coeff 1 : ℝ) +
            ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * (P.coeff k : ℝ) * x ^ (k - 1) := by
          rw [derivR, Polynomial.eval_eq_sum_range]
          have hdeg' : ((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree ≤ n - 1 := by
            rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
            exact (Polynomial.natDegree_derivative_le P).trans (by omega)
          rw [show ∑ k ∈ Finset.range (((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree + 1),
              (((Polynomial.derivative P).map (Int.castRingHom ℝ)).coeff k) * x ^ k =
            ∑ k ∈ Finset.range n,
              ((Polynomial.derivative P).coeff k : ℝ) * x ^ k from by
            calc _ = ∑ k ∈ Finset.range n,
                (((Polynomial.derivative P).map (Int.castRingHom ℝ)).coeff k) * x ^ k := by
                  apply Finset.sum_subset (Finset.range_mono (by omega))
                  intro k _ hk; simp only [Finset.mem_range, not_lt] at hk
                  simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
                    ((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree < k)]
              _ = _ := by apply Finset.sum_congr rfl; intro k _; simp]
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          rw [Finset.sum_range_succ']
          simp only [zero_add, pow_zero, mul_one, Polynomial.coeff_derivative,
            Int.cast_mul, Nat.cast_zero, add_comm]
          congr 1
          apply Finset.sum_bij (fun k _ => k + 2)
          · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
          · intro a _ b _ h; omega
          · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢
            exact ⟨b - 2, by omega, by omega⟩
          · intro k _
            rw [show k + 2 - 1 = k + 1 by omega, show 1 + (k + 1) = k + 2 by omega]
            push_cast
            ring
        have ha1 : |(P.coeff 1 : ℝ)| ≤ (Q : ℝ) := by
          have htri : |(P.coeff 1 : ℝ)| ≤ |derivR P x| +
              ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * |(P.coeff k : ℝ)| * |x| ^ (k - 1) := by
            have h1 : (P.coeff 1 : ℝ) = derivR P x -
                ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * (P.coeff k : ℝ) * x ^ (k - 1) := by linarith
            rw [h1]
            have hsum_abs : |∑ k ∈ Finset.Icc 2 n, (k : ℝ) * (P.coeff k : ℝ) * x ^ (k - 1)| ≤
                ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * |(P.coeff k : ℝ)| * |x| ^ (k - 1) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (by
                apply Finset.sum_le_sum; intro k _
                have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
                rw [abs_mul, abs_mul, abs_pow, hk_abs])
            linarith [abs_sub (derivR P x)
              (∑ k ∈ Finset.Icc 2 n, (k : ℝ) * (P.coeff k : ℝ) * x ^ (k - 1))]
          have hM_eq : M = (Q : ℝ) / 2 := rfl
          linarith [hPdv, hsum_hi, hM_eq]
        interval_cases j
        · -- `j = 0`: `|a₀| ≤ |P(x)| + |a₁| * (1/2) + ∑_{k≥2} |a_k| * (1/2)^k ≤ Q`.
          have hev_eq : (P.coeff 0 : ℝ) = evalR P x - (P.coeff 1 : ℝ) * x -
              ∑ k ∈ Finset.Icc 2 n, (P.coeff k : ℝ) * x ^ k := by
            rw [evalR, Polynomial.eval_eq_sum_range,
              Polynomial.natDegree_map_eq_of_injective Int.cast_injective P]
            rw [show ∑ k ∈ Finset.range (P.natDegree + 1),
                (P.map (Int.castRingHom ℝ)).coeff k * x ^ k =
              ∑ k ∈ Finset.range (n + 1), (P.coeff k : ℝ) * x ^ k from by
              calc _ = ∑ k ∈ Finset.range (n + 1),
                  (P.map (Int.castRingHom ℝ)).coeff k * x ^ k := by
                    apply Finset.sum_subset (Finset.range_mono (by omega))
                    intro k _ hk; simp only [Finset.mem_range, not_lt] at hk
                    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
                _ = _ := by apply Finset.sum_congr rfl; intro k _; simp]
            rw [Finset.sum_range_succ']
            simp only [pow_zero, mul_one]
            conv_rhs => rw [show n = (n - 1) + 1 by omega]
            rw [Finset.sum_range_succ']
            simp only [zero_add, pow_one]
            have hsum_eq : ∑ k ∈ Finset.range (n - 1), (P.coeff (k + 1 + 1) : ℝ) * x ^ (k + 1 + 1) =
                ∑ k ∈ Finset.Icc 2 n, (P.coeff k : ℝ) * x ^ k := by
              apply Finset.sum_bij (fun k _ => k + 2)
              · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
              · intro a _ b _ h; omega
              · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢
                exact ⟨b - 2, by omega, by omega⟩
              · intro k _; simp
            rw [show (n - 1) + 1 = n by omega]
            linarith
          have hsum0 : ∑ k ∈ Finset.Icc 2 n, |(P.coeff k : ℝ)| * |x| ^ k ≤ (Q : ℝ) / 4 := by
            calc ∑ k ∈ Finset.Icc 2 n, |(P.coeff k : ℝ)| * |x| ^ k
                ≤ ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * |(P.coeff k : ℝ)| * |x| ^ (k - 1) * (1 / 2) := by
                  apply Finset.sum_le_sum; intro k hk
                  have hk2 := (Finset.mem_Icc.mp hk).1
                  have hpow : |x| ^ k = |x| ^ (k - 1) * |x| := by
                    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                  rw [hpow]
                  have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
                  calc |(P.coeff k : ℝ)| * (|x| ^ (k - 1) * |x|)
                      = 1 * |(P.coeff k : ℝ)| * |x| ^ (k - 1) * |x| := by ring
                    _ ≤ (k : ℝ) * |(P.coeff k : ℝ)| * |x| ^ (k - 1) * (1 / 2) := by
                        gcongr
              _ = (∑ k ∈ Finset.Icc 2 n, (k : ℝ) * |(P.coeff k : ℝ)| * |x| ^ (k - 1)) * (1 / 2) := by
                  rw [← Finset.sum_mul]
              _ ≤ (Q : ℝ) / 2 * (1 / 2) := by gcongr
              _ = (Q : ℝ) / 4 := by ring
          have ha0 : |(P.coeff 0 : ℝ)| ≤ (Q : ℝ) := by
            have h1 : |(P.coeff 0 : ℝ)| ≤ |evalR P x| + |(P.coeff 1 : ℝ)| * |x| +
                ∑ k ∈ Finset.Icc 2 n, |(P.coeff k : ℝ)| * |x| ^ k := by
              rw [hev_eq]
              calc |evalR P x - (P.coeff 1 : ℝ) * x -
                    ∑ k ∈ Finset.Icc 2 n, (P.coeff k : ℝ) * x ^ k|
                  ≤ |evalR P x - (P.coeff 1 : ℝ) * x| +
                    |∑ k ∈ Finset.Icc 2 n, (P.coeff k : ℝ) * x ^ k| := abs_sub _ _
                _ ≤ (|evalR P x| + |(P.coeff 1 : ℝ) * x|) +
                    ∑ k ∈ Finset.Icc 2 n, |(P.coeff k : ℝ) * x ^ k| :=
                    add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)
                _ = |evalR P x| + |(P.coeff 1 : ℝ)| * |x| +
                    ∑ k ∈ Finset.Icc 2 n, |(P.coeff k : ℝ)| * |x| ^ k := by
                    simp [abs_mul, abs_pow]
            have hε_le : ε ≤ (Q : ℝ) / 4 := by
              have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
              dsimp [ε]
              have hQn : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ :=
                pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hQ1R) (by omega)
              have hQdeg : 4 * Cε ≤ (Q : ℝ) := by
                have hQd_nat : Q_deg ≤ Q :=
                  (le_max_left Q_deg Q_end).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hQ))
                have hceil := Nat.le_ceil (4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 +
                  32 * (n : ℝ) * (3 : ℝ) ^ n * Cε * 16 + 4)
                have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
                have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
                have hQdR : (Q_deg : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQd_nat
                have hterm_nn : 0 ≤ 4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 := by positivity
                have hbig : 4 * Cε ≤ 32 * (n : ℝ) * (3 : ℝ) ^ n * Cε * 16 := by
                  have h16 : (1 : ℝ) ≤ (n : ℝ) * (3 : ℝ) ^ n := one_le_mul_of_one_le_of_one_le h1n h3
                  nlinarith
                linarith
              calc Cε * (Q : ℝ)⁻¹ ^ n ≤ Cε * (Q : ℝ)⁻¹ := by gcongr
                _ ≤ ((Q : ℝ) / 4) * 1 :=
                    mul_le_mul (by linarith) (inv_le_one_of_one_le₀ hQ1R) (by positivity) (by positivity)
                _ = (Q : ℝ) / 4 := by ring
            have hmid : |(P.coeff 1 : ℝ)| * |x| ≤ (Q : ℝ) / 2 := by
              calc |(P.coeff 1 : ℝ)| * |x| ≤ (Q : ℝ) * (1 / 2) :=
                    mul_le_mul ha1 hx_abs (abs_nonneg _) hQ_pos.le
                _ = (Q : ℝ) / 2 := by ring
            linarith
          exact hcast_abs _ ha0
        · exact hcast_abs _ ha1
    have hPmem : P ∈ (boundedPolys n Q).erase 0 :=
      Finset.mem_erase.mpr ⟨hP0, mem_boundedPolys_iff.mpr ⟨hPdeg, hPh⟩⟩
    -- Now split on `|derivR P x|`.
    by_cases hlt_m0 : |derivR P x| < m₀
    · left; left; left; right
      exact ⟨hx, P, hPmem, hPev, hlt_m0⟩
    push Not at hlt_m0
    by_cases hle_d1 : |derivR P x| ≤ δ₁ * (Q : ℝ)
    · left; left; left; left; right
      exact ⟨hx, P, hPmem, hPev, hlt_m0, hle_d1⟩
    push Not at hle_d1
    -- Here `|derivR P x| > δ₁ * Q`.
    by_cases hdeg_lt : P.natDegree < n
    · left; left; right
      have hPlow : P ∈ (boundedPolys (n - 1) Q).erase 0 :=
        Finset.mem_erase.mpr ⟨hP0, mem_boundedPolys_iff.mpr ⟨by omega, hPh⟩⟩
      have hQ_d : 2 / (δ₁ * (v - u)) ≤ (Q : ℝ) := by
        have h1 : Nat.ceil (2 / (δ₁ * (v - u)) + 2) ≤ Q :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
        linarith [Nat.le_ceil (2 / (δ₁ * (v - u)) + 2), show (Nat.ceil _ : ℝ) ≤ (Q : ℝ) by exact_mod_cast h1]
      have h2inv : 2 * (v - u)⁻¹ ≤ δ₁ * (Q : ℝ) := by
        have := (div_le_iff₀ (by positivity : 0 < δ₁ * (v - u))).mp hQ_d
        rw [mul_inv_le_iff₀ hlen]; linarith
      exact ⟨hx, P, hPlow, hPev, by linarith⟩
    have hPdeg_eq : P.natDegree = n := by omega
    -- Pass to the primitive part `P₀` with positive integer content `c`.
    let c₀ : ℤ := P.content
    let P₁ : ℤ[X] := P.primPart
    have hP_eq₀ : P = Polynomial.C c₀ * P₁ := Polynomial.eq_C_content_mul_primPart P
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hP_eq₀
      exact hP0 hP_eq₀
    obtain ⟨c, P₀, hP_eq, hc_pos, hP₀_prim⟩ :
        ∃ (c : ℤ) (P₀ : ℤ[X]), P = Polynomial.C c * P₀ ∧ 0 < c ∧ P₀.IsPrimitive := by
      by_cases hpos : 0 < c₀
      · exact ⟨c₀, P₁, hP_eq₀, hpos, Polynomial.isPrimitive_primPart P⟩
      · refine ⟨-c₀, -P₁, ?_, by omega, ?_⟩
        · simp [hP_eq₀]
        · rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
          intro r hr
          have : Polynomial.C r ∣ P₁ := by
            have := dvd_neg.mpr hr
            simpa using this
          exact (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp (Polynomial.isPrimitive_primPart P)) r this
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hP₀_ne : P₀ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hP_eq; exact hP0 hP_eq
    have hP₀_deg : P₀.natDegree = n := by
      have hd := congr_arg Polynomial.natDegree hP_eq
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc_ne) hP₀_ne,
        Polynomial.natDegree_C, zero_add, hPdeg_eq] at hd
      exact hd.symm
    have hP₀_h : polyHeight P₀ ≤ Q := by
      rw [polyHeight_le_iff]; intro j
      have : P.coeff j = c * P₀.coeff j := by
        rw [hP_eq, Polynomial.coeff_C_mul]
      have hle := coeff_natAbs_le_polyHeight P j
      rw [this, Int.natAbs_mul] at hle
      have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc_ne
      calc (P₀.coeff j).natAbs = 1 * (P₀.coeff j).natAbs := by ring
        _ ≤ c.natAbs * (P₀.coeff j).natAbs := Nat.mul_le_mul_right _ hc1
        _ ≤ polyHeight P := hle
        _ ≤ Q := hPh
    have hc_le_Q : (c : ℝ) ≤ (Q : ℝ) := by
      have hlead_ne : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
      have hlead_coeff : P.coeff n = c * P₀.coeff n := by
        rw [hP_eq, Polynomial.coeff_C_mul]
      have hP0_n_ne : P₀.coeff n ≠ 0 := by
        rw [← hP₀_deg]; exact hlead_ne
      have hle := coeff_natAbs_le_polyHeight P n
      rw [hlead_coeff, Int.natAbs_mul] at hle
      have h1 : 1 ≤ (P₀.coeff n).natAbs := Int.natAbs_pos.mpr hP0_n_ne
      have hcn : c.natAbs ≤ Q := calc
        c.natAbs = c.natAbs * 1 := by ring
        _ ≤ c.natAbs * (P₀.coeff n).natAbs := Nat.mul_le_mul_left _ h1
        _ ≤ polyHeight P := hle
        _ ≤ Q := hPh
      have : (c.natAbs : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hcn
      have hc_eq : (c.natAbs : ℝ) = (c : ℝ) := by
        rw [show (c.natAbs : ℝ) = ((c.natAbs : ℤ) : ℝ) by rw [Int.cast_natCast],
          Int.natCast_natAbs, abs_of_pos hc_pos]
      linarith
    have hP₀_ev : |evalR P₀ x| ≤ ε / (c : ℝ) := by
      have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      have : evalR P x = (c : ℝ) * evalR P₀ x := by
        rw [hP_eq]; simp [evalR, Polynomial.eval_mul]
      rw [this, abs_mul, abs_of_pos hcR_pos] at hPev
      exact (le_div_iff₀' hcR_pos).mpr hPev
    have hP₀_dv : δ₁ * (Q : ℝ) / (c : ℝ) ≤ |derivR P₀ x| := by
      have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      have : derivR P x = (c : ℝ) * derivR P₀ x := by
        rw [hP_eq]; simp [derivR, Polynomial.eval_mul]
      rw [this, abs_mul, abs_of_pos hcR_pos] at hle_d1
      exact (div_le_iff₀' hcR_pos).mpr hle_d1.le
    have hP₀_dv_pos : 0 < |derivR P₀ x| := by
      have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      linarith [show 0 < δ₁ * (Q : ℝ) / (c : ℝ) by positivity]
    have hδ_le_r : 2 * (ε / (c : ℝ)) / |derivR P₀ x| ≤ r := by
      have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      have : 2 * (ε / (c : ℝ)) / |derivR P₀ x| ≤
          2 * (ε / (c : ℝ)) / (δ₁ * (Q : ℝ) / (c : ℝ)) := by gcongr
      refine this.trans_eq ?_
      dsimp [r, r_factor, ε]
      rw [pow_succ']
      field_simp [hcR_pos.ne', hδ₁_pos.ne', hQ_pos.ne']
    -- Apply `exists_root_near_of_small_eval_large_deriv` to `P₀`.
    let Msec : ℝ := (n : ℝ) ^ 4 * (Q : ℝ)
    have hMsec_nn : 0 ≤ Msec := by dsimp [Msec]; positivity
    have hsec : ∀ y ∈ Set.Icc (x - 2 * (ε / (c : ℝ)) / |derivR P₀ x|)
        (x + 2 * (ε / (c : ℝ)) / |derivR P₀ x|),
        |derivR (Polynomial.derivative P₀) y| ≤ Msec := by
      intro y hy
      have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1, hend.1, hu, hδ_le_r],
        by linarith [hy.2, hend.2, hv, hδ_le_r]⟩
      exact abs_secondDerivR_le P₀ hP₀_deg.le hP₀_h hy_abs
    have hsmall_sec : Msec * (2 * (ε / (c : ℝ)) / |derivR P₀ x|) ≤ |derivR P₀ x| / 2 := by
      have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      have hQsec : 4 * (n : ℝ) ^ 4 * Cε / δ₁ ^ 2 ≤ (Q : ℝ) := by
        have h1 : Q_sec ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hQ))
        have hQ_s : 4 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n * Cε / δ₁ ^ 2 + 4 ≤ (Q : ℝ) := by
          have := Nat.le_ceil (4 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n * Cε / δ₁ ^ 2 + 4)
          have h1R : (Q_sec : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h1
          exact this.trans h1R
        have hn_le : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 * (2 : ℝ) ^ n := by
          have hle : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)
          have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
          calc (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * (n : ℝ) := by ring
            _ ≤ (n : ℝ) ^ 3 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hle hn3
        have hfrac : 4 * (n : ℝ) ^ 4 * Cε / δ₁ ^ 2 ≤ 4 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n * Cε / δ₁ ^ 2 := by
          have h1' : 4 * (n : ℝ) ^ 4 * Cε ≤ 4 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n * Cε := by
            calc 4 * (n : ℝ) ^ 4 * Cε
                = 4 * Cε * (n : ℝ) ^ 4 := by ring
              _ ≤ 4 * Cε * ((n : ℝ) ^ 3 * (2 : ℝ) ^ n) :=
                  mul_le_mul_of_nonneg_left hn_le (by positivity)
              _ = 4 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n * Cε := by ring
          exact div_le_div_of_nonneg_right h1' (by positivity)
        linarith only [hfrac, hQ_s]
      have hlhs : Msec * (2 * (ε / (c : ℝ)) / |derivR P₀ x|) ≤ 2 * (n : ℝ) ^ 4 * ε / δ₁ := by
        have hstep : 2 * (ε / (c : ℝ)) / |derivR P₀ x| ≤
            2 * (ε / (c : ℝ)) / (δ₁ * (Q : ℝ) / (c : ℝ)) := by gcongr
        calc Msec * (2 * (ε / (c : ℝ)) / |derivR P₀ x|)
            ≤ Msec * (2 * (ε / (c : ℝ)) / (δ₁ * (Q : ℝ) / (c : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep hMsec_nn
          _ = 2 * (n : ℝ) ^ 4 * ε / δ₁ := by
              have h1 : (ε / (c : ℝ)) / (δ₁ * (Q : ℝ) / (c : ℝ)) = ε / (δ₁ * (Q : ℝ)) :=
                div_div_div_cancel_right₀ hcR_pos.ne' ε (δ₁ * (Q : ℝ))
              rw [show Msec * (2 * (ε / (c : ℝ)) / (δ₁ * (Q : ℝ) / (c : ℝ))) =
                  (2 * Msec) * ((ε / (c : ℝ)) / (δ₁ * (Q : ℝ) / (c : ℝ))) by ring, h1]
              change (2 * ((n : ℝ) ^ 4 * (Q : ℝ))) * (ε / (δ₁ * (Q : ℝ))) = 2 * (n : ℝ) ^ 4 * ε / δ₁
              rw [← mul_div_assoc,
                show 2 * ((n : ℝ) ^ 4 * (Q : ℝ)) * ε = (2 * (n : ℝ) ^ 4 * ε) * (Q : ℝ) by ring]
              exact mul_div_mul_right (2 * (n : ℝ) ^ 4 * ε) δ₁ hQ_pos.ne'
      have hmid : 2 * (n : ℝ) ^ 4 * ε / δ₁ ≤ δ₁ / 2 := by
        have hQ_inv_nn : 0 ≤ (Q : ℝ)⁻¹ := inv_nonneg.mpr hQ_pos.le
        have hQ_inv_le1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
        have hpow_le : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ := by
          calc (Q : ℝ)⁻¹ ^ n
              ≤ (Q : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one hQ_inv_nn hQ_inv_le1 (by omega)
            _ = (Q : ℝ)⁻¹ := pow_one _
        have hδ1_sq_pos : 0 < δ₁ ^ 2 := pow_pos hδ₁_pos 2
        have hnum : 4 * (n : ℝ) ^ 4 * Cε ≤ δ₁ ^ 2 * (Q : ℝ) := by
          have := (div_le_iff₀ hδ1_sq_pos).mp hQsec
          linarith only [this]
        have hmul : 4 * (n : ℝ) ^ 4 * Cε * (Q : ℝ)⁻¹ ≤ δ₁ ^ 2 := by
          calc 4 * (n : ℝ) ^ 4 * Cε * (Q : ℝ)⁻¹
              ≤ δ₁ ^ 2 * (Q : ℝ) * (Q : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right hnum hQ_inv_nn
            _ = δ₁ ^ 2 := by
                rw [mul_assoc, mul_inv_cancel₀ hQ_pos.ne', mul_one]
        have h4 : 4 * (n : ℝ) ^ 4 * ε ≤ δ₁ ^ 2 := by
          have hcoef_nn : 0 ≤ 4 * (n : ℝ) ^ 4 * Cε :=
            mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg n) 4)) hCε_pos.le
          calc 4 * (n : ℝ) ^ 4 * ε
              = 4 * (n : ℝ) ^ 4 * Cε * (Q : ℝ)⁻¹ ^ n := by dsimp [ε]; ring
            _ ≤ 4 * (n : ℝ) ^ 4 * Cε * (Q : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left hpow_le hcoef_nn
            _ ≤ δ₁ ^ 2 := hmul
        rw [div_le_div_iff₀ hδ₁_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [h4]
      have hrhs : δ₁ / 2 ≤ |derivR P₀ x| / 2 := by
        have h1 : δ₁ ≤ δ₁ * (Q : ℝ) / (c : ℝ) := by
          rw [le_div_iff₀ hcR_pos]
          exact mul_le_mul_of_nonneg_left hc_le_Q hδ₁_pos.le
        linarith
      exact hlhs.trans (hmid.trans hrhs)
    obtain ⟨β, hβ_in, hβ_root, _⟩ :=
      exists_root_near_of_small_eval_large_deriv P₀ (by positivity) hP₀_ev hP₀_dv_pos hMsec_nn hsec hsmall_sec
    have hβ_dist : |x - β| ≤ r := by
      have : |x - β| ≤ 2 * (ε / (c : ℝ)) / |derivR P₀ x| :=
        abs_sub_le_iff.mpr ⟨by linarith [hβ_in.1], by linarith [hβ_in.2]⟩
      exact this.trans hδ_le_r
    have hβ_uv : β ∈ Set.Icc u v :=
      ⟨by linarith [hend.1, (abs_sub_le_iff.mp hβ_dist).1],
       by linarith [hend.2, (abs_sub_le_iff.mp hβ_dist).2]⟩
    by_cases hirr : Irreducible P₀
    · -- Good root `β ∈ candSet`!
      left; left; left; left; left
      obtain ⟨hβ_alg, hβ_deg, hβ_h⟩ :=
        alg_data_of_prim_irred_root hP₀_ne hP₀_deg (by omega) hP₀_prim hirr hβ_root
      have hP₀_mem : P₀ ∈ (boundedPolys n Q).erase 0 :=
        Finset.mem_erase.mpr ⟨hP₀_ne, mem_boundedPolys_iff.mpr ⟨hP₀_deg.le, hP₀_h⟩⟩
      have hβ_mem_cand : β ∈ candSet := by
        refine Finset.mem_biUnion.mpr ⟨P₀, hP₀_mem, Finset.mem_filter.mpr ⟨?_, hβ_alg, hβ_deg, hβ_uv, ?_⟩⟩
        · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
            ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP₀_ne)).mpr hβ_root)
        · exact_mod_cast hβ_h.trans hP₀_h
      exact Set.mem_biUnion hβ_mem_cand (abs_sub_le_iff.mp hβ_dist |> fun h =>
        ⟨by linarith [h.1], by linarith [h.2]⟩)
    · -- Reducible primitive `P₀`: split into a non-unit factor of degree `≤ n - 1` containing `β`.
      right
      have hfac : ∃ D : ℤ[X], D ∣ P₀ ∧ D ≠ 0 ∧ D.natDegree ≤ n - 1 ∧ evalR D β = 0 := by
        have hP₀_nu : ¬ IsUnit P₀ := fun hu => by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨A, Bfac, hAB, hAnu, hBnu⟩ := hirr hP₀_nu
        have hA0 : A ≠ 0 := fun h0 => by rw [h0, zero_mul] at hAB; exact hP₀_ne hAB
        have hB0 : Bfac ≠ 0 := fun h0 => by rw [h0, mul_zero] at hAB; exact hP₀_ne hAB
        have hA_deg_pos : 1 ≤ A.natDegree := by
          by_contra h0; push Not at h0
          have hAconst : A = Polynomial.C (A.coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero (by omega)
          have : IsUnit (A.coeff 0) :=
            Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP₀_prim _ ⟨Bfac, by rwa [← hAconst]⟩
          exact hAnu (hAconst ▸ Polynomial.isUnit_C.mpr this)
        have hB_deg_pos : 1 ≤ Bfac.natDegree := by
          by_contra h0; push Not at h0
          have hBconst : Bfac = Polynomial.C (Bfac.coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero (by omega)
          have : IsUnit (Bfac.coeff 0) :=
            Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP₀_prim _
              ⟨A, by rw [← hBconst, mul_comm]; exact hAB⟩
          exact hBnu (hBconst ▸ Polynomial.isUnit_C.mpr this)
        have hsum_deg : A.natDegree + Bfac.natDegree = n := by
          rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hP₀_deg]
        have hmul0 : evalR A β * evalR Bfac β = 0 := by
          have h1 : evalR (A * Bfac) β = evalR A β * evalR Bfac β := by
            simp [evalR, Polynomial.eval_mul]
          rw [← h1, ← hAB, hβ_root]
        rcases mul_eq_zero.mp hmul0 with hAr | hBr
        · exact ⟨A, ⟨Bfac, hAB⟩, hA0, by omega, hAr⟩
        · exact ⟨Bfac, ⟨A, mul_comm A Bfac ▸ hAB⟩, hB0, by omega, hBr⟩
      obtain ⟨D, hDdvd, hD0, hDdeg, hDroot⟩ := hfac
      have hDh : polyHeight D ≤ 2 ^ n * (n + 1) * Q := by
        calc polyHeight D ≤ 2 ^ D.natDegree * (P₀.natDegree + 1) * polyHeight P₀ :=
              polyHeight_dvd_le hP₀_ne hDdvd
          _ ≤ 2 ^ n * (n + 1) * Q := by
              rw [hP₀_deg]
              exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hP₀_h
      have hDmem : D ∈ (boundedPolys (n - 1) (2 ^ n * (n + 1) * Q)).erase 0 :=
        Finset.mem_erase.mpr ⟨hD0, mem_boundedPolys_iff.mpr ⟨hDdeg, hDh⟩⟩
      refine Set.mem_biUnion hDmem (Set.mem_biUnion (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hD0)).mpr hDroot)) ?_)
      exact abs_sub_le_iff.mp hβ_dist |> fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  -- Bound the measure of `E_good` from below.
  have hE_dyadic : volume E_dyadic ≤ ENNReal.ofReal ((v - u) / 8) := hdyadic Q hQ₁
  have hE_vsd : volume E_vsd ≤ ENNReal.ofReal ((v - u) / 8) := hvsd_Q Q hQ₂
  have hE_lowdeg : volume E_lowdeg ≤ ENNReal.ofReal ((v - u) / 16) := by
    have hsmall : 4 * ((n - 1 : ℕ) : ℝ) ^ 4 * (Q : ℝ) * (v - u) ^ 2 * ε ≤ 1 := by
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hQn : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hQ_pos.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)) hn
      have hQd : 4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 ≤ (Q : ℝ) := by
        have h1 : Q_deg ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hQ))
        have hpos2 : 0 ≤ 32 * (n : ℝ) * (3 : ℝ) ^ n * Cε * 16 := by positivity
        linarith [Nat.le_ceil (4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 +
          32 * (n : ℝ) * (3 : ℝ) ^ n * Cε * 16 + 4),
          show (Q_deg : ℝ) ≤ (Q : ℝ) by exact_mod_cast h1, hpos2]
      calc 4 * ((n - 1 : ℕ) : ℝ) ^ 4 * (Q : ℝ) * (v - u) ^ 2 * ε
          = 4 * ((n - 1 : ℕ) : ℝ) ^ 4 * Cε * (v - u) ^ 2 * ((Q : ℝ) * (Q : ℝ)⁻¹ ^ n) := by
            dsimp [ε]; ring
        _ ≤ 4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 * ((Q : ℝ) * (Q : ℝ)⁻¹ ^ 2) := by
            gcongr
        _ = 4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 * (Q : ℝ)⁻¹ := by field_simp
        _ ≤ (Q : ℝ) * (Q : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hQd (inv_nonneg.mpr hQ_pos.le)
        _ = 1 := mul_inv_cancel₀ hQ_pos.ne'
    have hb1 := measure_B1_le (n := n - 1) (Q := Q) (by omega) hu huv hv hε_pos hsmall
    refine hb1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2Q1 : ((2 * Q + 1 : ℕ) : ℝ) ≤ 3 * (Q : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_ge1]
    have hQd : 32 * (n : ℝ) * (3 : ℝ) ^ n * Cε * 16 ≤ (Q : ℝ) := by
      have h1 : Q_deg ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hQ))
      have hpos1 : 0 ≤ 4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 := by positivity
      linarith [Nat.le_ceil (4 * (n : ℝ) ^ 4 * Cε * (v - u) ^ 2 +
        32 * (n : ℝ) * (3 : ℝ) ^ n * Cε * 16 + 4),
        show (Q_deg : ℝ) ≤ (Q : ℝ) by exact_mod_cast h1, hpos1]
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have h3pow : (3 : ℝ) ^ (n - 1) ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
    have hcancel : (Q : ℝ) ^ (n - 1) * (Q : ℝ)⁻¹ ^ n = (Q : ℝ)⁻¹ := by
      have hsp : (Q : ℝ)⁻¹ ^ n = (Q : ℝ)⁻¹ ^ (n - 1) * (Q : ℝ)⁻¹ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hsp, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hQ_pos.ne', one_pow, one_mul]
    have hterm : (4 + 32 * ((n - 1 : ℕ) : ℝ) * ((2 * Q + 1 : ℕ) : ℝ) ^ (n - 1)) * ε ≤ 1 / 16 := by
      have h4le : (4 : ℝ) ≤ 32 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1) := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h13 : (1 : ℝ) ≤ (3 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
        have h1Q : (1 : ℝ) ≤ (Q : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast hQ_ge1)
        calc (4 : ℝ) ≤ 32 * 1 * 1 * 1 := by norm_num
          _ ≤ 32 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1) := by gcongr
      calc (4 + 32 * ((n - 1 : ℕ) : ℝ) * ((2 * Q + 1 : ℕ) : ℝ) ^ (n - 1)) * ε
          ≤ (4 + 32 * (n : ℝ) * (3 * (Q : ℝ)) ^ (n - 1)) * (Cε * (Q : ℝ)⁻¹ ^ n) := by
            gcongr
        _ ≤ (64 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1)) * (Cε * (Q : ℝ)⁻¹ ^ n) := by
            rw [mul_pow]; gcongr; linarith
        _ = 64 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * Cε * ((Q : ℝ) ^ (n - 1) * (Q : ℝ)⁻¹ ^ n) := by ring
        _ = 64 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹ := by rw [hcancel]
        _ ≤ (32 * (n : ℝ) * (3 : ℝ) ^ n * Cε) * (Q : ℝ)⁻¹ := by
            have h32 : (3 : ℝ) ^ (n - 1) * 2 ≤ (3 : ℝ) ^ n := by
              have hsp : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
                conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
              linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (n - 1) by positivity]
            calc 64 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹
                = 32 * (n : ℝ) * ((3 : ℝ) ^ (n - 1) * 2) * Cε * (Q : ℝ)⁻¹ := by ring
              _ ≤ 32 * (n : ℝ) * (3 : ℝ) ^ n * Cε * (Q : ℝ)⁻¹ := by gcongr
        _ ≤ ((Q : ℝ) / 16) * (Q : ℝ)⁻¹ := by gcongr; linarith
        _ = 1 / 16 := by field_simp
    nlinarith
  have hE_end : volume E_end ≤ ENNReal.ofReal ((v - u) / 16) := by
    calc volume E_end
        ≤ volume (Set.Icc u (u + r)) + volume (Set.Icc (v - r) v) := measure_union_le _ _
      _ = ENNReal.ofReal (2 * r) := by
          rw [Real.volume_Icc, Real.volume_Icc,
            show u + r - u = r by ring, show v - (v - r) = r by ring,
            ← ENNReal.ofReal_add hr_pos.le hr_pos.le]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((v - u) / 16) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : Q_end ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hQ))
          have hQe : 32 * r_factor / (v - u) ≤ (Q : ℝ) := by
            linarith [Nat.le_ceil (32 * r_factor / (v - u) + 4),
              show (Q_end : ℝ) ≤ (Q : ℝ) by exact_mod_cast h1]
          have hQinv : (Q : ℝ)⁻¹ ^ (n + 1) ≤ (Q : ℝ)⁻¹ := by
            simpa using pow_le_pow_of_le_one (inv_nonneg.mpr hQ_pos.le)
              (inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)) (by omega : 1 ≤ n + 1)
          have h2r : 2 * r ≤ 2 * r_factor * (Q : ℝ)⁻¹ := by
            calc 2 * r = 2 * r_factor * (Q : ℝ)⁻¹ ^ (n + 1) := by dsimp [r]; ring
              _ ≤ 2 * r_factor * (Q : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hQinv (by positivity)
          have : 2 * r_factor / (Q : ℝ) ≤ (v - u) / 16 := by
            rw [div_le_div_iff₀ hQ_pos (by norm_num)]
            have := (div_le_iff₀ hlen).mp hQe
            linarith
          linarith [show 2 * r_factor * (Q : ℝ)⁻¹ = 2 * r_factor / (Q : ℝ) by rw [div_eq_mul_inv]]
  have hE_red : volume E_red ≤ ENNReal.ofReal ((v - u) / 16) := by
    have hb4 := measure_B4_le n (2 ^ n * (n + 1) * Q) hr_pos
    refine hb4.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Q_red ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hQ))
    have hQr : 16 * (n : ℝ) * ((2 * 2 ^ n * (n + 1) + 1 : ℕ) : ℝ) ^ n * (2 * r_factor) / (v - u) ≤ (Q : ℝ) := by
      linarith [Nat.le_ceil (16 * (n : ℝ) * ((2 * 2 ^ n * (n + 1) + 1 : ℕ) : ℝ) ^ n * (2 * r_factor) / (v - u) + 4),
        show (Q_red : ℝ) ≤ (Q : ℝ) by exact_mod_cast h1]
    have h2HQ : ((2 * (2 ^ n * (n + 1) * Q) + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ n * (n + 1) + 1 : ℕ) : ℝ) * (Q : ℝ) := by
      push_cast; nlinarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_ge1]
    have hcancel : (Q : ℝ) ^ n * (Q : ℝ)⁻¹ ^ (n + 1) = (Q : ℝ)⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hQ_pos.ne', one_pow, one_mul]
    calc (n : ℝ) * ((2 * (2 ^ n * (n + 1) * Q) + 1 : ℕ) : ℝ) ^ n * (2 * r)
        ≤ (n : ℝ) * (((2 * 2 ^ n * (n + 1) + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ n * (2 * r_factor * (Q : ℝ)⁻¹ ^ (n + 1)) := by
          rw [show 2 * r = 2 * r_factor * (Q : ℝ)⁻¹ ^ (n + 1) by dsimp [r]; ring]
          gcongr
      _ = (n : ℝ) * ((2 * 2 ^ n * (n + 1) + 1 : ℕ) : ℝ) ^ n * (2 * r_factor) *
            ((Q : ℝ) ^ n * (Q : ℝ)⁻¹ ^ (n + 1)) := by rw [mul_pow]; ring
      _ = (n : ℝ) * ((2 * 2 ^ n * (n + 1) + 1 : ℕ) : ℝ) ^ n * (2 * r_factor) / (Q : ℝ) := by
          rw [hcancel, div_eq_mul_inv]
      _ ≤ (v - u) / 16 := by
          rw [div_le_div_iff₀ hQ_pos (by norm_num)]
          have := (div_le_iff₀ hlen).mp hQr
          linarith
  -- Deduce `volume E_good ≥ (v - u) / 2`.
  have hgood_lb : ENNReal.ofReal ((v - u) / 2) ≤ volume E_good := by
    have htot : volume (Set.Icc u v) ≤ volume E_good + ENNReal.ofReal ((v - u) / 2) := by
      calc volume (Set.Icc u v)
          ≤ volume (E_good ∪ E_dyadic ∪ E_vsd ∪ E_lowdeg ∪ E_end ∪ E_red) := measure_mono hcover
        _ ≤ volume E_good + volume E_dyadic + volume E_vsd + volume E_lowdeg + volume E_end + volume E_red := by
            calc _ ≤ volume (E_good ∪ E_dyadic ∪ E_vsd ∪ E_lowdeg ∪ E_end) + volume E_red := measure_union_le _ _
              _ ≤ volume (E_good ∪ E_dyadic ∪ E_vsd ∪ E_lowdeg) + volume E_end + volume E_red := by
                  gcongr; exact measure_union_le _ _
              _ ≤ volume (E_good ∪ E_dyadic ∪ E_vsd) + volume E_lowdeg + volume E_end + volume E_red := by
                  gcongr; exact measure_union_le _ _
              _ ≤ volume (E_good ∪ E_dyadic) + volume E_vsd + volume E_lowdeg + volume E_end + volume E_red := by
                  gcongr; exact measure_union_le _ _
              _ ≤ volume E_good + volume E_dyadic + volume E_vsd + volume E_lowdeg + volume E_end + volume E_red := by
                  gcongr; exact measure_union_le _ _
        _ ≤ volume E_good + ENNReal.ofReal ((v - u) / 8) + ENNReal.ofReal ((v - u) / 8) +
            ENNReal.ofReal ((v - u) / 16) + ENNReal.ofReal ((v - u) / 16) +
            ENNReal.ofReal ((v - u) / 16) := by gcongr
        _ ≤ volume E_good + ENNReal.ofReal ((v - u) / 2) := by
            rw [add_assoc, add_assoc, add_assoc, add_assoc,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            gcongr; linarith
    rw [Real.volume_Icc] at htot
    have hfin : ENNReal.ofReal ((v - u) / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ENNReal.ofReal ((v - u) / 2)
        = ENNReal.ofReal (v - u) - ENNReal.ofReal ((v - u) / 2) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
      _ ≤ (volume E_good + ENNReal.ofReal ((v - u) / 2)) - ENNReal.ofReal ((v - u) / 2) :=
          tsub_le_tsub_right htot _
      _ = volume E_good := ENNReal.add_sub_cancel_right hfin
  -- Extract a `Q^{-(n+1)}`-separated subset `R ⊆ candSet`.
  let δsep : ℝ := (Q : ℝ)⁻¹ ^ (n + 1)
  have hδsep_pos : 0 < δsep := by dsimp [δsep]; positivity
  obtain ⟨R, hRsub, hRsep, hRcov⟩ := exists_maximal_separated_subset candSet hδsep_pos
  have hcov_R : E_good ⊆ ⋃ β ∈ R, Set.Icc (β - (r + δsep)) (β + (r + δsep)) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨γ, hγ, hxγ⟩
    obtain ⟨β, hβR, hdist⟩ := hRcov γ hγ
    refine Set.mem_biUnion hβR ⟨?_, ?_⟩
    · linarith [hxγ.1, (abs_sub_le_iff.mp hdist.le).2]
    · linarith [hxγ.2, (abs_sub_le_iff.mp hdist.le).1]
  have hcard_lb := card_ge_of_subset_iUnion_Icc (by positivity : 0 < r + δsep) hcov_R
  refine ⟨R, ?_, hRsep, ?_⟩
  · intro β hβ
    rcases Finset.mem_biUnion.mp (hRsub hβ) with ⟨_, _, hfilt⟩
    exact (Finset.mem_filter.mp hfilt).2
  · have hvolR : (v - u) / 2 ≤ (volume E_good).toReal := by
      have hfin : volume E_good ≠ ⊤ := by
        have hsum : volume (⋃ β ∈ candSet, Set.Icc (β - r) (β + r)) ≤
            ∑ β ∈ candSet, volume (Set.Icc (β - r) (β + r)) := measure_biUnion_finset_le _ _
        refine ne_top_of_le_ne_top ?_ hsum
        exact (ENNReal.sum_lt_top.mpr fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top).ne
      calc (v - u) / 2 = (ENNReal.ofReal ((v - u) / 2)).toReal :=
            (ENNReal.toReal_ofReal (by positivity)).symm
        _ ≤ (volume E_good).toReal := ENNReal.toReal_mono hfin hgood_lb
    have hrad : r + δsep = (r_factor + 1) * (Q : ℝ)⁻¹ ^ (n + 1) := by dsimp [r, δsep]; ring
    have hC0_le : C₀ ≤ 1 / (4 * (r_factor + 1)) := by
      have hr_eq : r_factor = Ksep := rfl
      rw [hr_eq]
      refine (min_le_right _ _).trans ?_
      have hK1 : 0 < Ksep + 1 := by positivity
      gcongr
      norm_num
    calc C₀ * (v - u) * (Q : ℝ) ^ (n + 1)
        ≤ (1 / (4 * (r_factor + 1))) * (v - u) * (Q : ℝ) ^ (n + 1) := by gcongr
      _ = ((v - u) / 2) / (2 * (r + δsep)) := by
          rw [hrad]; field_simp [hQ_pos.ne']
          rw [one_div, show (Q : ℝ) ^ (n + 1) * 2 ^ 2 * (Q : ℝ)⁻¹ ^ (n + 1) =
              ((Q : ℝ) * (Q : ℝ)⁻¹) ^ (n + 1) * 4 by rw [mul_pow]; ring,
            mul_inv_cancel₀ hQ_pos.ne', one_pow, one_mul]
      _ ≤ (volume E_good).toReal / (2 * (r + δsep)) := by gcongr
      _ ≤ (R.card : ℝ) := hcard_lb

/-! ### 3. Unconditional `n = 1` exports and general `n ≥ 2` reductions -/

/-- **Theorem 2.1 (Beresnevich 1999, Theorem 3)** for `n = 1`, unconditional. -/
theorem beresnevich_regular_system_one_main :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = 1 ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ 1) ^ (1 + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ) :=
  beresnevich_regular_system_one

/-- **Corollary 2.3** for `n = 1`, unconditional. -/
theorem corollary_2_3_one :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ 1 * (T : ℝ) ^ ((1 : ℝ) / (((1 : ℕ) : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = 1 ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (2 : ℝ) ^ (1 * (1 + 1)) * H ^ (-((((1 : ℕ) : ℝ) + 1))) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-((((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1))))) * H ^ (1 + 1) * (b - a) ≤ (R.card : ℝ) :=
  corollary_2_3_of_regular_system 1 le_rfl beresnevich_regular_system_one

/-- **Theorem 2.1 (Beresnevich 1999, Theorem 3)** for `n ≥ 2`, reduced to the very-small-derivative
measure bound `hvsd`. -/
theorem beresnevich_regular_system_of_very_small_deriv (n : ℕ) (hn : 2 ≤ n)
    (hvsd : ∀ {a b Cε m₀ : ℝ}, a < b → 0 < Cε → 0 < m₀ →
      ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
          ≤ ENNReal.ofReal ((b - a) / 8)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ) :=
  beresnevich_regular_system_of_unit_interval n (by omega)
    (beresnevich_unit_interval_of_very_small_deriv n hn hvsd)

/-- **Corollary 2.3** for `n ≥ 2`, reduced to the very-small-derivative measure bound `hvsd`. -/
theorem corollary_2_3_of_very_small_deriv (n : ℕ) (hn : 2 ≤ n)
    (hvsd : ∀ {a b Cε m₀ : ℝ}, a < b → 0 < Cε → 0 < m₀ →
      ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
          ≤ ENNReal.ofReal ((b - a) / 8)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (2 : ℝ) ^ (n * (n + 1)) * H ^ (-((n : ℝ) + 1)) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-(n * (n + 1) : ℝ))) * H ^ (n + 1) * (b - a) ≤ (R.card : ℝ) :=
  corollary_2_3_of_regular_system n (by omega)
    (beresnevich_regular_system_of_very_small_deriv n hn hvsd)

end ExactOrderAlgebraic.Beresnevich
