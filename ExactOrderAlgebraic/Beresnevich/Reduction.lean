import ExactOrderAlgebraic.Beresnevich.HeightAndPoly
import ExactOrderAlgebraic.AlgebraicBasics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Reduction of Theorem 2.1 to `[-1/2, 1/2]` and Derivation of Corollary 2.3

This file provides two self-contained, elementary reductions:
1. `beresnevich_regular_system_of_unit_interval`: given a regular-system bound on every
   subinterval `[u, v] ⊆ [-1/2, 1/2]` with height bound `Q`, separation `Q^{-(n+1)}`, and
   cardinality `≥ C₀ * (v - u) * Q^{n+1}` (with `C₀` depending only on `n`), deduce
   Theorem 2.1 (`beresnevich_regular_system`) on every interval `[a, b] ⊆ ℝ` with a uniform
   constant `C₁` independent of `a` and `b`.
2. `corollary_2_3_of_regular_system`: deduce Corollary 2.3 on `[a, b] ⊆ [0, 1]` directly from
   `beresnevich_regular_system`.
-/

open scoped Polynomial

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Translating and negating a separated algebraic set -/

/-- Translating a real algebraic number of degree `n` by an integer `k` preserves algebraicity
and degree, and scales naive height by at most `(1 + |k|)^n`. -/
private lemma translate_alg_data {n : ℕ} {β : ℝ} (k : ℤ)
    (hβ_alg : IsAlgebraic ℚ (β : ℂ))
    (hβ_deg : (minpoly ℚ (β : ℂ)).natDegree = n) :
    IsAlgebraic ℚ ((β + (k : ℝ) : ℝ) : ℂ) ∧
      (minpoly ℚ ((β + (k : ℝ) : ℝ) : ℂ)).natDegree = n ∧
      naiveHeight ((β + (k : ℝ) : ℝ) : ℂ) ≤
        (n + 1) * (1 + k.natAbs) ^ n * naiveHeight (β : ℂ) := by
  have hP := minDefPoly_spec hβ_alg
  have hPdeg : (minDefPoly (β : ℂ)).natDegree = n := by
    rw [natDegree_eq_minpoly_of_isMinimalIntPoly hP, hβ_deg]
  have hQ : IsMinimalIntPoly ((β + (k : ℝ) : ℝ) : ℂ)
      ((minDefPoly (β : ℂ)).comp (Polynomial.X - Polynomial.C k)) := by
    simpa [Complex.ofReal_add, Complex.ofReal_intCast] using isMinimalIntPoly_translate k hP
  refine ⟨isAlgebraic_of_isMinimalIntPoly hQ, ?_, ?_⟩
  · rw [← natDegree_eq_minpoly_of_isMinimalIntPoly hQ,
      Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, hPdeg]
  · rw [naiveHeight_eq_polyHeight_of_isMinimalIntPoly hQ,
      naiveHeight_eq_polyHeight_of_isMinimalIntPoly hP]
    calc polyHeight ((minDefPoly (β : ℂ)).comp (Polynomial.X - Polynomial.C k))
        ≤ ((minDefPoly (β : ℂ)).natDegree + 1) * polyHeight (minDefPoly (β : ℂ)) *
            (1 + k.natAbs) ^ (minDefPoly (β : ℂ)).natDegree := polyHeight_comp_X_sub_C_le _ k
      _ = (n + 1) * (1 + k.natAbs) ^ n * polyHeight (minDefPoly (β : ℂ)) := by
          rw [hPdeg]; ring

/-- Negating a real algebraic number preserves algebraicity, degree, and naive height. -/
private lemma neg_alg_data {n : ℕ} {β : ℝ}
    (hβ_alg : IsAlgebraic ℚ (β : ℂ))
    (hβ_deg : (minpoly ℚ (β : ℂ)).natDegree = n) :
    IsAlgebraic ℚ ((-β : ℝ) : ℂ) ∧
      (minpoly ℚ ((-β : ℝ) : ℂ)).natDegree = n ∧
      naiveHeight ((-β : ℝ) : ℂ) = naiveHeight (β : ℂ) := by
  have hP := minDefPoly_spec hβ_alg
  have hPdeg : (minDefPoly (β : ℂ)).natDegree = n := by
    rw [natDegree_eq_minpoly_of_isMinimalIntPoly hP, hβ_deg]
  obtain ⟨Q, hQ, hQdeg, hQh⟩ := isMinimalIntPoly_neg_root hP
  have hQ' : IsMinimalIntPoly ((-β : ℝ) : ℂ) Q := by simpa [Complex.ofReal_neg] using hQ
  refine ⟨isAlgebraic_of_isMinimalIntPoly hQ', ?_, ?_⟩
  · rw [← natDegree_eq_minpoly_of_isMinimalIntPoly hQ', hQdeg, hPdeg]
  · rw [naiveHeight_eq_polyHeight_of_isMinimalIntPoly hQ',
      naiveHeight_eq_polyHeight_of_isMinimalIntPoly hP, hQh]

/-! ### 2. Reduction from arbitrary `[a, b]` to `[-1/2, 1/2]` -/

/-- A single translated piece `[u + k, v + k]` for `[u, v] ⊆ [-1/2, 1/2]` and `k : ℕ`. -/
private lemma beresnevich_piece_nonneg {n : ℕ} (hn : 1 ≤ n)
    {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hunit : ∀ (u v : ℝ), -(1 / 2) ≤ u → u < v → v ≤ 1 / 2 →
      ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
        ∃ R : Finset ℝ,
          (∀ β ∈ R, IsAlgebraic ℚ (β : ℂ) ∧ (minpoly ℚ (β : ℂ)).natDegree = n ∧
            β ∈ Set.Icc u v ∧ (naiveHeight (β : ℂ) : ℝ) ≤ (Q : ℝ)) ∧
          (∀ β ∈ R, ∀ γ ∈ R, β ≠ γ → (Q : ℝ)⁻¹ ^ (n + 1) ≤ |β - γ|) ∧
          C₀ * (v - u) * (Q : ℝ) ^ (n + 1) ≤ (R.card : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ)
    (hlo : (k : ℝ) - 1 / 2 ≤ a) (hhi : b ≤ (k : ℝ) + 1 / 2) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ R : Finset ℝ,
        (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
          α ∈ Set.Icc a b ∧
          ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1) ≤ (T : ℝ)) ∧
        (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
        (C₀ * (1 / 2 : ℝ) * (((3 / 4 : ℝ) ^ n / ((n : ℝ) + 1)) ^ (n + 1))) *
          (b - a) * (T : ℝ) ≤ (R.card : ℝ) := by
  let u : ℝ := a - (k : ℝ)
  let v : ℝ := b - (k : ℝ)
  have hu : -(1 / 2) ≤ u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  have hv : v ≤ 1 / 2 := by dsimp [v]; linarith
  obtain ⟨Q₀, hQ₀⟩ := hunit u v hu huv hv
  let c : ℝ := (3 / 4 : ℝ) ^ n / ((n : ℝ) + 1)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity)]
    have h1 : (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  let Q₀' : ℕ := max Q₀ (2 * (n + 1))
  refine ⟨⌈((Q₀' : ℝ) / c) ^ (n + 1)⌉₊ + 1, fun T hT => ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  let r : ℝ := c * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
  have hr_ge : (Q₀' : ℝ) ≤ r := by
    have hT_ge : ((Q₀' : ℝ) / c) ^ (n + 1) ≤ (T : ℝ) := by
      have h1 : ⌈((Q₀' : ℝ) / c) ^ (n + 1)⌉₊ ≤ T := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow : (Q₀' : ℝ) / c ≤ (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
      have hbase_nn : 0 ≤ (Q₀' : ℝ) / c := by positivity
      calc (Q₀' : ℝ) / c
          = (((Q₀' : ℝ) / c) ^ (n + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
            rw [← Real.rpow_natCast ((Q₀' : ℝ) / c) (n + 1), ← Real.rpow_mul hbase_nn]
            have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
            rw [Nat.cast_add, Nat.cast_one, mul_one_div_cancel hne, Real.rpow_one]
        _ ≤ (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) hT_ge (by positivity)
    have := mul_le_mul_of_nonneg_left hpow hc_pos.le
    rw [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at this
    exact this
  let Q : ℕ := ⌊r⌋₊
  have hQ_ge_Q₀' : Q₀' ≤ Q := Nat.le_floor hr_ge
  have hQ_ge_Q₀ : Q₀ ≤ Q := (le_max_left _ _).trans hQ_ge_Q₀'
  have hr_ge_2n : (2 * (n + 1 : ℝ)) ≤ r := by
    have h1 : ((2 * (n + 1) : ℕ) : ℝ) ≤ (Q₀' : ℝ) := by exact_mod_cast (le_max_right Q₀ (2 * (n + 1)))
    have h2 : ((2 * (n + 1) : ℕ) : ℝ) = 2 * (n + 1 : ℝ) := by push_cast; ring
    linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by
      have : 1 ≤ Q₀' := le_trans (by omega : 1 ≤ 2 * (n + 1)) (le_max_right _ _)
      exact_mod_cast (this.trans hQ_ge_Q₀')
    linarith
  have hQ_le_r : (Q : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hQ_pow_le : ((((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * (Q : ℝ)) ^ (n + 1) ≤ (T : ℝ) := by
    have h1 : (((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * (Q : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
      have hmul : (((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * c = 1 := by
        dsimp [c]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn1]
        rw [← mul_pow]; norm_num
      calc (((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * (Q : ℝ)
          ≤ (((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * r := mul_le_mul_of_nonneg_left hQ_le_r (by positivity)
        _ = ((((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * c) * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
            dsimp [r]; ring
        _ = (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by rw [hmul, one_mul]
    calc ((((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * (Q : ℝ)) ^ (n + 1)
        ≤ ((T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) h1 (n + 1)
      _ = (T : ℝ) := by
          rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hT_pos.le]
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          rw [Nat.cast_add, Nat.cast_one, one_div_mul_cancel hne, Real.rpow_one]
  obtain ⟨R₀, hR₀_mem, hR₀_sep, hR₀_card⟩ := hQ₀ Q hQ_ge_Q₀
  let R : Finset ℝ := R₀.image (fun β => β + (k : ℝ))
  refine ⟨R, ?_, ?_, ?_⟩
  · intro α hα
    rw [Finset.mem_image] at hα
    rcases hα with ⟨β, hβ, rfl⟩
    obtain ⟨hβ_alg, hβ_deg, hβ_in, hβ_h⟩ := hR₀_mem β hβ
    obtain ⟨hα_alg, hα_deg, hα_h⟩ := translate_alg_data (k : ℤ) hβ_alg hβ_deg
    have hα_in : β + (k : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [hβ_in.1], by linarith [hβ_in.2]⟩
    have hα_nn : 0 ≤ β + (k : ℝ) := ha.trans hα_in.1
    have hratio : ((1 + (k : ℕ) : ℝ)) ≤ (4 / 3 : ℝ) * (1 + |β + (k : ℝ)|) := by
      rw [abs_of_nonneg hα_nn]
      by_cases hk0 : k = 0
      · subst hk0; simp at hα_nn ⊢; linarith
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        linarith [hβ_in.1]
    have hH_le : (naiveHeight ((β + (k : ℝ) : ℝ) : ℂ) : ℝ) / (1 + |β + (k : ℝ)|) ^ n ≤
        (((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * (Q : ℝ) := by
      have hden_pos : (0 : ℝ) < (1 + |β + (k : ℝ)|) ^ n := by positivity
      rw [div_le_iff₀ hden_pos]
      have h1 : (naiveHeight ((β + (k : ℝ) : ℝ) : ℂ) : ℝ) ≤
          ((n : ℝ) + 1) * (1 + (k : ℝ)) ^ n * (naiveHeight (β : ℂ) : ℝ) := by
        have hnat : naiveHeight ((β + (k : ℝ) : ℝ) : ℂ) ≤
            (n + 1) * (1 + k) ^ n * naiveHeight (β : ℂ) := by
          simpa [Int.natAbs_natCast] using hα_h
        exact_mod_cast hnat
      calc (naiveHeight ((β + (k : ℝ) : ℝ) : ℂ) : ℝ)
          ≤ ((n : ℝ) + 1) * (1 + (k : ℝ)) ^ n * (naiveHeight (β : ℂ) : ℝ) := h1
        _ ≤ ((n : ℝ) + 1) * ((4 / 3 : ℝ) * (1 + |β + (k : ℝ)|)) ^ n * (Q : ℝ) := by
            have hpow := pow_le_pow_left₀ (by positivity) hratio n
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hβ_h
              (by positivity) (by positivity)
        _ = (((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * (Q : ℝ) * (1 + |β + (k : ℝ)|) ^ n := by
            rw [mul_pow]; ring
    exact ⟨by simpa using hα_alg, by simpa using hα_deg, hα_in,
      (pow_le_pow_left₀ (by positivity) hH_le (n + 1)).trans hQ_pow_le⟩
  · intro α₁ hα₁ α₂ hα₂ hne
    rw [Finset.mem_image] at hα₁ hα₂
    rcases hα₁ with ⟨β₁, hβ₁, rfl⟩
    rcases hα₂ with ⟨β₂, hβ₂, rfl⟩
    have hβne : β₁ ≠ β₂ := fun h => hne (by rw [h])
    have hQ_le_T : (Q : ℝ) ^ (n + 1) ≤ (T : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n := by
        have h1a : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h1b : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      calc (Q : ℝ) ^ (n + 1)
          ≤ ((((n : ℝ) + 1) * (4 / 3 : ℝ) ^ n) * (Q : ℝ)) ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left hQ_pos.le h1) (n + 1)
        _ ≤ (T : ℝ) := hQ_pow_le
    calc (T : ℝ)⁻¹ ≤ ((Q : ℝ) ^ (n + 1))⁻¹ :=
          inv_anti₀ (by positivity) hQ_le_T
      _ = (Q : ℝ)⁻¹ ^ (n + 1) := by rw [inv_pow]
      _ ≤ |β₁ - β₂| := hR₀_sep β₁ hβ₁ β₂ hβ₂ hβne
      _ = |(β₁ + (k : ℝ)) - (β₂ + (k : ℝ))| := by ring_nf
  · have hcard_eq : R.card = R₀.card :=
      Finset.card_image_of_injective R₀ (fun x y h => by linarith)
    rw [hcard_eq]
    have hvu : v - u = b - a := by dsimp [u, v]; ring
    have hQ_pow_ge : (1 / 2 : ℝ) * c ^ (n + 1) * (T : ℝ) ≤ (Q : ℝ) ^ (n + 1) := by
      have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (n + 1 : ℝ))) ^ (n + 1) := by
        have hx : -2 ≤ -(1 / (2 * (n + 1 : ℝ))) := by
          have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
          have : 1 / (2 * (n + 1 : ℝ)) ≤ 1 := by
            rw [div_le_one hpos]; linarith
          linarith
        have h := one_add_mul_le_pow hx (n + 1)
        have hsimp : 1 + ((n + 1 : ℕ) : ℝ) * (-(1 / (2 * (n + 1 : ℝ)))) = 1 / 2 := by
          have hne : (n + 1 : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hne]; ring
        have heq : 1 + -(1 / (2 * (n + 1 : ℝ))) = 1 - 1 / (2 * (n + 1 : ℝ)) := by ring
        rw [heq, hsimp] at h
        exact h
      have hQ_ge_r : (1 - 1 / (2 * (n + 1 : ℝ))) * r ≤ (Q : ℝ) := by
        have hlt : r < (Q : ℝ) + 1 := Nat.lt_floor_add_one r
        have h1 : 1 ≤ r / (2 * (n + 1 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hmul : (1 - 1 / (2 * (n + 1 : ℝ))) * r = r - r / (2 * (n + 1 : ℝ)) := by ring
        linarith
      have hr_pow : r ^ (n + 1) = c ^ (n + 1) * (T : ℝ) := by
        dsimp [r]; rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ _) (n + 1), ← Real.rpow_mul hT_pos.le]
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.cast_add, Nat.cast_one, one_div_mul_cancel hne, Real.rpow_one]
      calc (1 / 2 : ℝ) * c ^ (n + 1) * (T : ℝ)
          = (1 / 2 : ℝ) * r ^ (n + 1) := by rw [hr_pow]; ring
        _ ≤ (1 - 1 / (2 * (n + 1 : ℝ))) ^ (n + 1) * r ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hbern (by positivity)
        _ = ((1 - 1 / (2 * (n + 1 : ℝ))) * r) ^ (n + 1) := by rw [← mul_pow]
        _ ≤ (Q : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by
            have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
            have : 1 / (2 * (n + 1 : ℝ)) ≤ 1 := by rw [div_le_one hpos]; linarith
            exact mul_nonneg (by linarith) (by linarith)) hQ_ge_r (n + 1)
    calc (C₀ * (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ n / ((n : ℝ) + 1)) ^ (n + 1)) * (b - a) * (T : ℝ)
        = C₀ * (v - u) * ((1 / 2 : ℝ) * c ^ (n + 1) * (T : ℝ)) := by
          dsimp [c]; rw [hvu]; ring
      _ ≤ C₀ * (v - u) * (Q : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hQ_pow_ge (by positivity)
      _ ≤ (R₀.card : ℝ) := hR₀_card

/-- Cover any `[a, b]` with `0 ≤ a < b` by strictly separated pieces each lying inside some
`[k - 1/2, k + 1/2]`, keeping a uniform `(3/4)` fraction of the total length. -/
private lemma beresnevich_cover_nonneg {n : ℕ} (hn : 1 ≤ n)
    {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hunit : ∀ (u v : ℝ), -(1 / 2) ≤ u → u < v → v ≤ 1 / 2 →
      ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
        ∃ R : Finset ℝ,
          (∀ β ∈ R, IsAlgebraic ℚ (β : ℂ) ∧ (minpoly ℚ (β : ℂ)).natDegree = n ∧
            β ∈ Set.Icc u v ∧ (naiveHeight (β : ℂ) : ℝ) ≤ (Q : ℝ)) ∧
          (∀ β ∈ R, ∀ γ ∈ R, β ≠ γ → (Q : ℝ)⁻¹ ^ (n + 1) ≤ |β - γ|) ∧
          C₀ * (v - u) * (Q : ℝ) ^ (n + 1) ≤ (R.card : ℝ)) :
    ∀ (m : ℕ) {a b : ℝ}, 0 ≤ a → a < b → ⌊b + 1 / 2⌋₊ - ⌊a + 1 / 2⌋₊ = m →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        ∃ R : Finset ℝ,
          (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
            α ∈ Set.Icc a b ∧
            ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1) ≤ (T : ℝ)) ∧
          (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
          ((3 / 4 : ℝ) * (C₀ * (1 / 2 : ℝ) * (((3 / 4 : ℝ) ^ n / ((n : ℝ) + 1)) ^ (n + 1)))) *
            (b - a) * (T : ℝ) ≤ (R.card : ℝ) := by
  let Cp : ℝ := C₀ * (1 / 2 : ℝ) * (((3 / 4 : ℝ) ^ n / ((n : ℝ) + 1)) ^ (n + 1))
  have hCp_pos : 0 < Cp := by dsimp [Cp]; positivity
  intro m
  induction m with
  | zero =>
    intro a b ha hab hm
    let k : ℕ := ⌊a + 1 / 2⌋₊
    have hkb : ⌊b + 1 / 2⌋₊ ≤ k := by omega
    have hk_le : (k : ℝ) ≤ a + 1 / 2 := Nat.floor_le (by linarith)
    have hb_lt : b + 1 / 2 < (k : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (b + 1 / 2)
      have hcast : (⌊b + 1 / 2⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkb
      linarith
    obtain ⟨T₀, hT₀⟩ := beresnevich_piece_nonneg hn hC₀_pos hunit ha hab k
      (by linarith) (by linarith)
    refine ⟨T₀, fun T hT => ?_⟩
    obtain ⟨R, hRm, hRs, hRc⟩ := hT₀ T hT
    refine ⟨R, hRm, hRs, ?_⟩
    have h34 : (3 / 4 : ℝ) * Cp ≤ Cp := by linarith
    dsimp [Cp] at h34 hRc ⊢
    nlinarith
  | succ m ih =>
    intro a b ha hab hm
    let k : ℕ := ⌊a + 1 / 2⌋₊
    let mid : ℝ := (k : ℝ) + 1 / 2
    have hk_le : (k : ℝ) ≤ a + 1 / 2 := Nat.floor_le (by linarith)
    have hk_gt : a + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (a + 1 / 2)
    have ha_lt_mid : a < mid := by dsimp [mid]; linarith
    have hmid_le_b : mid ≤ b := by
      have hkb : k + 1 ≤ ⌊b + 1 / 2⌋₊ := by omega
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ b + 1 / 2 :=
        (by exact_mod_cast hkb : ((k + 1 : ℕ) : ℝ) ≤ _).trans (Nat.floor_le (by linarith))
      push_cast at h1
      dsimp [mid]; linarith
    have hmid_def : mid = (k : ℝ) + 1 / 2 := rfl
    by_cases hmid_eq : mid = b
    · obtain ⟨T₀, hT₀⟩ := beresnevich_piece_nonneg hn hC₀_pos hunit ha hab k
        (by linarith) (by linarith)
      refine ⟨T₀, fun T hT => ?_⟩
      obtain ⟨R, hRm, hRs, hRc⟩ := hT₀ T hT
      refine ⟨R, hRm, hRs, ?_⟩
      have h34 : (3 / 4 : ℝ) * Cp ≤ Cp := by linarith
      dsimp [Cp] at h34 hRc ⊢
      nlinarith
    · have hmid_lt_b : mid < b := lt_of_le_of_ne hmid_le_b hmid_eq
      have hfloor_mid : ⌊mid + 1 / 2⌋₊ = k + 1 := by
        have : mid + 1 / 2 = ((k + 1 : ℕ) : ℝ) := by dsimp [mid]; push_cast; ring
        rw [this, Nat.floor_natCast]
      have hm' : ⌊b + 1 / 2⌋₊ - ⌊mid + 1 / 2⌋₊ = m := by rw [hfloor_mid]; omega
      let q₁ : ℝ := a + (3 / 4 : ℝ) * (mid - a)
      have ha_lt_q₁ : a < q₁ := by dsimp [q₁]; linarith
      have hq₁_lt_mid : q₁ < mid := by dsimp [q₁]; linarith
      obtain ⟨T₁, hT₁⟩ := beresnevich_piece_nonneg hn hC₀_pos hunit ha ha_lt_q₁ k
        (by linarith) (by linarith)
      obtain ⟨T₂, hT₂⟩ := ih (by dsimp [mid]; positivity) hmid_lt_b hm'
      have hgap_pos : 0 < mid - q₁ := sub_pos.mpr hq₁_lt_mid
      classical
      refine ⟨max (max T₁ T₂) (⌈(mid - q₁)⁻¹⌉₊ + 1), fun T hT => ?_⟩
      have hT_ge1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
      have hT_ge2 : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      have hT_gap : (T : ℝ)⁻¹ ≤ mid - q₁ := by
        have h1 : (mid - q₁)⁻¹ ≤ (T : ℝ) := by
          have : ⌈(mid - q₁)⁻¹⌉₊ ≤ T := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hT)
          exact (Nat.le_ceil _).trans (by exact_mod_cast this)
        exact (inv_le_comm₀ hT_pos hgap_pos).mpr h1
      obtain ⟨R₁, hR₁m, hR₁s, hR₁c⟩ := hT₁ T hT_ge1
      obtain ⟨R₂, hR₂m, hR₂s, hR₂c⟩ := hT₂ T hT_ge2
      have hdisj : Disjoint R₁ R₂ := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        linarith [(hR₁m x hx₁).2.2.1.2, (hR₂m x hx₂).2.2.1.1]
      refine ⟨R₁ ∪ R₂, ?_, ?_, ?_⟩
      · intro α hα
        rcases Finset.mem_union.mp hα with h | h
        · obtain ⟨h1, h2, h3, h4⟩ := hR₁m α h
          exact ⟨h1, h2, ⟨h3.1, by linarith [h3.2]⟩, h4⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hR₂m α h
          exact ⟨h1, h2, ⟨by linarith [h3.1], h3.2⟩, h4⟩
      · intro α hα β hβ hne
        rcases Finset.mem_union.mp hα with ha' | ha' <;> rcases Finset.mem_union.mp hβ with hb' | hb'
        · exact hR₁s α ha' β hb' hne
        · have h1 := (hR₁m α ha').2.2.1.2
          have h2 := (hR₂m β hb').2.2.1.1
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 := (hR₂m α ha').2.2.1.1
          have h2 := (hR₁m β hb').2.2.1.2
          rw [abs_of_pos (by linarith)]; linarith
        · exact hR₂s α ha' β hb' hne
      · rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
        have hlen1 : q₁ - a = (3 / 4 : ℝ) * (mid - a) := by dsimp [q₁]; ring
        have hEq : (3 / 4 : ℝ) * Cp * (b - a) * (T : ℝ) =
            Cp * (q₁ - a) * (T : ℝ) + (3 / 4 : ℝ) * Cp * (b - mid) * (T : ℝ) := by
          rw [hlen1]; ring
        rw [hEq]
        exact add_le_add hR₁c hR₂c

/-- Reduce `beresnevich_regular_system` on all intervals `[a, b] ⊆ ℝ` to subintervals of
`[-1/2, 1/2]`. -/
theorem beresnevich_regular_system_of_unit_interval (n : ℕ) (hn : 1 ≤ n)
    (hunit : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ 1 ∧
      ∀ (u v : ℝ), -(1 / 2) ≤ u → u < v → v ≤ 1 / 2 →
        ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
          ∃ R : Finset ℝ,
            (∀ β ∈ R, IsAlgebraic ℚ (β : ℂ) ∧ (minpoly ℚ (β : ℂ)).natDegree = n ∧
              β ∈ Set.Icc u v ∧ (naiveHeight (β : ℂ) : ℝ) ≤ (Q : ℝ)) ∧
            (∀ β ∈ R, ∀ γ ∈ R, β ≠ γ → (Q : ℝ)⁻¹ ^ (n + 1) ≤ |β - γ|) ∧
            C₀ * (v - u) * (Q : ℝ) ^ (n + 1) ≤ (R.card : ℝ)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀_le1, hunit⟩ := hunit
  let Cp : ℝ := C₀ * (1 / 2 : ℝ) * (((3 / 4 : ℝ) ^ n / ((n : ℝ) + 1)) ^ (n + 1))
  let C₁ : ℝ := (3 / 8 : ℝ) * Cp
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, Cp]; positivity
  have hC₁_le1 : C₁ ≤ 1 := by
    dsimp [C₁, Cp]
    have h1 : (((3 / 4 : ℝ) ^ n / ((n : ℝ) + 1)) ^ (n + 1)) ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      rw [div_le_one (by positivity)]
      have h34 : (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  refine ⟨C₁, hC₁_pos, hC₁_le1, fun a b hab => ?_⟩
  by_cases hpos : 0 ≤ (a + b) / 2
  · let a' : ℝ := max a 0
    have hlen : (b - a) / 2 ≤ b - a' := by
      dsimp [a']; rcases max_cases a 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    obtain ⟨T₀, hT₀⟩ := beresnevich_cover_nonneg hn hC₀_pos hunit
      (⌊b + 1 / 2⌋₊ - ⌊a' + 1 / 2⌋₊) (le_max_right a 0) (by linarith) rfl
    refine ⟨T₀, fun T hT => ?_⟩
    obtain ⟨R, hRm, hRs, hRc⟩ := hT₀ T hT
    refine ⟨R, fun α hα => ?_, hRs, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hRm α hα
      exact ⟨h1, h2, ⟨(le_max_left a 0).trans h3.1, h3.2⟩, h4⟩
    · dsimp [C₁, Cp] at hRc ⊢
      nlinarith
  · -- Negative midpoint: reflect to `[max (-b) 0, -a]` and negate the resulting set.
    let a' : ℝ := max (-b) 0
    have hlen : (b - a) / 2 ≤ (-a) - a' := by
      dsimp [a']; rcases max_cases (-b) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    obtain ⟨T₀, hT₀⟩ := beresnevich_cover_nonneg hn hC₀_pos hunit
      (⌊(-a) + 1 / 2⌋₊ - ⌊a' + 1 / 2⌋₊) (le_max_right (-b) 0) (by linarith) rfl
    refine ⟨T₀, fun T hT => ?_⟩
    obtain ⟨R₀, hR₀m, hR₀s, hR₀c⟩ := hT₀ T hT
    let R : Finset ℝ := R₀.image (fun β => -β)
    refine ⟨R, ?_, ?_, ?_⟩
    · intro α hα
      rw [Finset.mem_image] at hα
      rcases hα with ⟨β, hβ, rfl⟩
      obtain ⟨hβ_alg, hβ_deg, hβ_in, hβ_h⟩ := hR₀m β hβ
      obtain ⟨hα_alg, hα_deg, hα_h⟩ := neg_alg_data hβ_alg hβ_deg
      refine ⟨hα_alg, hα_deg, ⟨by linarith [hβ_in.2], by
        have := (le_max_left (-b) 0).trans hβ_in.1; linarith⟩, ?_⟩
      simpa [← Complex.ofReal_neg, hα_h, abs_neg] using hβ_h
    · intro α₁ hα₁ α₂ hα₂ hne
      rw [Finset.mem_image] at hα₁ hα₂
      rcases hα₁ with ⟨β₁, hβ₁, rfl⟩
      rcases hα₂ with ⟨β₂, hβ₂, rfl⟩
      have hβne : β₁ ≠ β₂ := fun h => hne (by rw [h])
      have heq : |(-β₁) - (-β₂)| = |β₁ - β₂| := by
        rw [show (-β₁) - (-β₂) = -(β₁ - β₂) by ring, abs_neg]
      rw [heq]
      exact hR₀s β₁ hβ₁ β₂ hβ₂ hβne
    · have hcard_eq : R.card = R₀.card :=
        Finset.card_image_of_injective R₀ (fun x y h => by linarith)
      rw [hcard_eq]
      dsimp [C₁, Cp] at hR₀c ⊢
      nlinarith

/-- **Corollary 2.3** derived directly from `beresnevich_regular_system`. -/
theorem corollary_2_3_of_regular_system (n : ℕ) (_hn : 1 ≤ n)
    (hreg : ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (2 : ℝ) ^ (n * (n + 1)) * H ^ (-((n : ℝ) + 1)) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-(n * (n + 1) : ℝ))) * H ^ (n + 1) * (b - a) ≤ (R.card : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁_le1, hreg⟩ := hreg
  refine ⟨C₁, hC₁_pos, hC₁_le1, fun a b ha hab hb => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hreg a b hab
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT_ge_T₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  dsimp only
  set H : ℝ := (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
  have hH_pow : H ^ (n + 1) = (2 : ℝ) ^ (n * (n + 1)) * (T : ℝ) := by
    dsimp [H]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hT_pos.le]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, one_div_mul_cancel hne, Real.rpow_one]
  obtain ⟨R, hRm, hRs, hRc⟩ := hT₀ T hT_ge_T₀
  refine ⟨R, fun α hα => ?_, fun α hα β hβ hne => ?_, ?_⟩
  · obtain ⟨halg, hdeg, hmem, hh⟩ := hRm α hα
    have h1a : 1 + |α| ≤ 2 := by
      rw [abs_of_nonneg (ha.trans hmem.1)]; linarith [hmem.2]
    have hdiv : (naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n ≤
        (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
      have hbase_nn : 0 ≤ (naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n := by positivity
      calc (naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n
          = (((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1)) ^
              ((1 : ℝ) / ((n : ℝ) + 1)) := by
            rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hbase_nn]
            have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
            rw [Nat.cast_add, Nat.cast_one, mul_one_div_cancel hne, Real.rpow_one]
        _ ≤ (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) hh (by positivity)
    have hden_pos : (0 : ℝ) < (1 + |α|) ^ n := by positivity
    have hH_le : (naiveHeight (α : ℂ) : ℝ) ≤ H := by
      have := (div_le_iff₀ hden_pos).mp hdiv
      calc (naiveHeight (α : ℂ) : ℝ)
          ≤ (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) * (1 + |α|) ^ n := this
        _ ≤ (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1a n) (by positivity)
        _ = H := by dsimp [H]; ring
    exact ⟨halg, hdeg, hmem, hH_le⟩
  · have hH_rpow : H ^ (-((n : ℝ) + 1)) = (H ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg (by dsimp [H]; positivity), ← Nat.cast_add_one, Real.rpow_natCast]
    have hsep_eq : (2 : ℝ) ^ (n * (n + 1)) * H ^ (-((n : ℝ) + 1)) = (T : ℝ)⁻¹ := by
      rw [hH_rpow, hH_pow, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (n * (n + 1)) ≠ 0), one_mul]
    rw [hsep_eq]
    exact hRs α hα β hβ hne
  · have h2inv : (2 : ℝ) ^ (-(n * (n + 1) : ℝ)) = ((2 : ℝ) ^ (n * (n + 1)))⁻¹ := by
      rw [Real.rpow_neg (by norm_num)]
      have : ((n : ℝ) * ((n : ℝ) + 1)) = ((n * (n + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have hcard_eq : (C₁ * (2 : ℝ) ^ (-(n * (n + 1) : ℝ))) * H ^ (n + 1) * (b - a) =
        C₁ * (b - a) * (T : ℝ) := by
      rw [h2inv, hH_pow]
      have hne : (2 : ℝ) ^ (n * (n + 1)) ≠ 0 := by positivity
      field_simp [hne]
    rw [hcard_eq]
    exact hRc

end ExactOrderAlgebraic.Beresnevich
