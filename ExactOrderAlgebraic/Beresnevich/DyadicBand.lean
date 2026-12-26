import ExactOrderAlgebraic.Beresnevich.SmallDeriv
import Mathlib.Tactic

/-!
# Dyadic Derivative Band Measure Bound

Summing `SmallDeriv.measure_deriv_band_le` over dyadic intervals `[m_k, 2 m_k]`
covering `[m₀, δ₀ * Q]` yields a uniform bound `≤ (b - a) / 8` for all sufficiently
large `Q`, for constants `δ₀ > 0` and `m₀ > 0` depending only on `n`, `b - a`, and `Cε`.
-/

open scoped Polynomial ENNReal
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-- Sum of `measure_deriv_band_le` over the entire dyadic range `[m₀, δ₀ * Q]`. -/
theorem measure_deriv_dyadic_le {n : ℕ} (hn : 1 ≤ n)
    {a b Cε : ℝ} (hab : a < b) (hCε : 0 < Cε) :
    ∃ (δ₀ m₀ : ℝ) (Q₀ : ℕ), 0 < δ₀ ∧ 1 ≤ m₀ ∧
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
  -- Choose `Q₀` large enough that `Cε * Q₀⁻¹ ^ n ≤ 1` and `m₀ ≤ δ₀ * Q₀`.
  let Q₀ : ℕ := max 1 (max ⌈Cε⌉₊ ⌈m₀ / δ₀⌉₊)
  refine ⟨δ₀, m₀, Q₀, hδ₀_pos, hm₀_ge1, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge_Cε : Cε ≤ (Q : ℝ) :=
    (Nat.le_ceil Cε).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hQ)))
  have hε_le : Cε * (Q : ℝ)⁻¹ ^ n ≤ 1 := by
    have hpow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ := by
      have : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      have h1 : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) this hn
      simpa using h1
    calc Cε * (Q : ℝ)⁻¹ ^ n ≤ Cε * (Q : ℝ)⁻¹ := by gcongr
      _ ≤ (Q : ℝ) * (Q : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hQ_pos.ne'
  have hQ_ge_ratio : m₀ / δ₀ ≤ (Q : ℝ) :=
    (Nat.le_ceil (m₀ / δ₀)).trans
      (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))
  have hm₀_le_δQ : m₀ ≤ δ₀ * (Q : ℝ) := by
    have := (div_le_iff₀ hδ₀_pos).mp hQ_ge_ratio
    linarith
  -- Cover `[m₀, δ₀ * Q]` by `K + 1` dyadic intervals `[m_k, 2 * m_k]` where `m_k = 2^k * m₀`,
  -- stopping at the smallest `K` with `δ₀ * Q ≤ 2^(K+1) * m₀`.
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
      have hle_t : (2 : ℝ) ^ j ≤ t / m₀ := h2j_le.trans (Nat.floor_le (by positivity))
      dsimp [mOf]
      exact (le_div_iff₀ hm₀_pos).mp hle_t
    · have hlt : ⌊t / m₀⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hle_succ : t / m₀ < (2 : ℝ) ^ (j + 1) :=
        (Nat.lt_floor_add_one (t / m₀)).trans_le (by exact_mod_cast hlt)
      dsimp [mOf]
      have := (div_lt_iff₀ hm₀_pos).mp hle_succ
      rw [pow_succ'] at this
      linarith
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ m₀ ≤ |derivR P x| ∧ |derivR P x| ≤ δ₀ * (Q : ℝ)} ⊆
      ⋃ k ∈ Finset.range (K + 1),
        {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ mOf k ≤ |derivR P x| ∧ |derivR P x| ≤ 2 * mOf k} := by
    intro x ⟨hx, P, hP, hPx, hlo, hhi⟩
    obtain ⟨k, hk, hmk_lo, hmk_hi⟩ := hcover_K |derivR P x| hlo hhi
    exact Set.mem_biUnion hk ⟨hx, P, hP, hPx, hmk_lo, hmk_hi⟩
  -- Bound each band using `measure_deriv_band_le` with `40` constant for `m ≥ 1`.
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
  -- Geometric series bounds: `∑_{k=0}^K 1/m_k ≤ 2/m₀` and `∑_{k=0}^K m_k ≤ 2 * m_K ≤ 2 * δ₀ * Q`.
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
      dsimp [mOf]
      rw [inv_pow]
      ring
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
      dsimp [mOf]
      exact (le_div_iff₀ hm₀_pos).mp hle
    have hgeom : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ K := by
      have h : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k =
          ((2 : ℝ) ^ (K + 1) - 1) / ((2 : ℝ) - 1) := geom_sum_eq (by norm_num) (K + 1)
      rw [h, pow_succ']
      linarith
    have hsum_m : ∑ k ∈ Finset.range (K + 1), mOf k ≤ 2 * δ₀ * (Q : ℝ) := by
      have : ∑ k ∈ Finset.range (K + 1), mOf k = m₀ * ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by dsimp [mOf]; ring
      rw [this]
      calc m₀ * ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k
          ≤ m₀ * (2 * (2 : ℝ) ^ K) := by gcongr
        _ = 2 * mOf K := by dsimp [mOf]; ring
        _ ≤ 2 * (δ₀ * (Q : ℝ)) := by gcongr
        _ = 2 * δ₀ * (Q : ℝ) := by ring
    have hrew : ∑ k ∈ Finset.range (K + 1), B * (mOf k / (Q : ℝ)) * (b - a) =
        B * (b - a) / (Q : ℝ) * ∑ k ∈ Finset.range (K + 1), mOf k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    calc B * (b - a) / (Q : ℝ) * ∑ k ∈ Finset.range (K + 1), mOf k
        ≤ B * (b - a) / (Q : ℝ) * (2 * δ₀ * (Q : ℝ)) := by gcongr
      _ = 2 * B * δ₀ * (b - a) := by field_simp
  -- Combine.
  have h1 : 2 * A / m₀ ≤ (b - a) / 16 := by
    have hm₀_ge : 32 * A / (b - a) ≤ m₀ := le_max_right _ _
    rw [div_le_div_iff₀ hm₀_pos (by norm_num : (0 : ℝ) < 16)]
    have := (div_le_iff₀ hba_pos).mp hm₀_ge
    linarith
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
        rw [Finset.sum_add_distrib]
        exact add_le_add hsum_inv hsum_lin
    _ ≤ ENNReal.ofReal ((b - a) / 8) := by
        apply ENNReal.ofReal_le_ofReal
        linarith

end ExactOrderAlgebraic.Beresnevich
