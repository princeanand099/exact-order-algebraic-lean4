import ChallengeDefs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Analytic Properties of Approximation Functions

Formalization of Lemma 2.6 and Example 2.7 (plus the power-function specialization used in
Theorem 1.1) from Prince Anand, *Hausdorff Dimension and Exact Approximation Order by Algebraic
Numbers*.
-/

open scoped ENNReal Topology
open Filter

namespace ExactOrderAlgebraic

/-! ### Helper lemmas -/

private lemma rpow_two_pow_mul (r n : ℕ) :
    ((2 : ℝ) ^ r) ^ ((n : ℝ) + 1) = (2 : ℝ) ^ (r * (n + 1)) := by
  rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
  have h : (r : ℝ) * ((n : ℝ) + 1) = ((r * (n + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.rpow_natCast]

private lemma two_pow_floor_log_le {H : ℝ} (hH : 1 ≤ H) :
    (2 : ℝ) ^ (Nat.floor (Real.log H / Real.log 2)) ≤ H := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnn : 0 ≤ Real.log H / Real.log 2 := div_nonneg (Real.log_nonneg hH) hlog2.le
  have hfl : (Nat.floor (Real.log H / Real.log 2) : ℝ) ≤ Real.log H / Real.log 2 :=
    Nat.floor_le hnn
  have hmul : (Nat.floor (Real.log H / Real.log 2) : ℝ) * Real.log 2 ≤ Real.log H :=
    (le_div_iff₀ hlog2).mp hfl
  calc
    (2 : ℝ) ^ (Nat.floor (Real.log H / Real.log 2))
        = Real.exp ((Nat.floor (Real.log H / Real.log 2) : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
    _ ≤ Real.exp (Real.log H) := Real.exp_le_exp.mpr hmul
    _ = H := Real.exp_log (by linarith)

private lemma lt_two_pow_floor_log_succ {H : ℝ} (hH : 1 ≤ H) :
    H < (2 : ℝ) ^ (Nat.floor (Real.log H / Real.log 2) + 1) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log H / Real.log 2 < (Nat.floor (Real.log H / Real.log 2) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : Real.log H < ((Nat.floor (Real.log H / Real.log 2) + 1 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    exact (div_lt_iff₀ hlog2).mp hlt
  calc
    H = Real.exp (Real.log H) := (Real.exp_log (by linarith)).symm
    _ < Real.exp (((Nat.floor (Real.log H / Real.log 2) + 1 : ℕ) : ℝ) * Real.log 2) :=
          Real.exp_lt_exp.mpr hmul
    _ = (2 : ℝ) ^ (Nat.floor (Real.log H / Real.log 2) + 1) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring

private lemma term_nonneg {n : ℕ} {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ) {H : ℝ} (hH : 1 ≤ H)
    (r : ℕ) : 0 ≤ (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H) := by
  have h2H : 1 ≤ (2 : ℝ) ^ r * H := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ r * H := mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hH (by linarith)
          (by positivity)
  exact mul_nonneg (by positivity) (hΨ.1 _ h2H).le

/-! ### 1. Lemma 2.6(i) -/

theorem lemma_2_6_i_A_gt_one {n : ℕ} {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ) {A : ℝ}
    (hA : ∀ H : ℝ, 1 ≤ H →
      Summable (fun r : ℕ => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ∧
      (∑' r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ≤ A * Ψ H) :
    1 < A := by
  obtain ⟨hsum, hle⟩ := hA 1 le_rfl
  have h1 : 0 < Ψ 1 := hΨ.1 1 le_rfl
  have h2 : 0 < Ψ 2 := hΨ.1 2 (by norm_num)
  let f : ℕ → ℝ := fun r => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * 1)
  have hf_nn : ∀ r, 0 ≤ f r := term_nonneg hΨ le_rfl
  have h01 : f 0 + f 1 ≤ ∑' r : ℕ, f r := by
    have hsub : ∑ r ∈ ({0, 1} : Finset ℕ), f r ≤ ∑' r : ℕ, f r :=
      hsum.sum_le_tsum {0, 1} (fun r _ => hf_nn r)
    simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hsub
  have hf0 : f 0 = Ψ 1 := by simp [f]
  have hf1_pos : 0 < f 1 := by
    simp only [f, one_mul, pow_one, mul_one]
    positivity
  have hlt : Ψ 1 < A * Ψ 1 := by linarith
  nlinarith

theorem lemma_2_6_i_bound {n : ℕ} {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ) {A : ℝ}
    (hA : ∀ H : ℝ, 1 ≤ H →
      Summable (fun r : ℕ => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ∧
      (∑' r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ≤ A * Ψ H) :
    ∀ H : ℝ, 1 ≤ H → Ψ H ≤ A * Ψ 1 * (2 : ℝ) ^ (n + 1) * H ^ (-((n : ℝ) + 1)) := by
  intro H hH
  have hH_pos : 0 < H := by linarith
  obtain ⟨hsum, hle⟩ := hA 1 le_rfl
  set r : ℕ := Nat.floor (Real.log H / Real.log 2)
  have h2r_le : (2 : ℝ) ^ r ≤ H := two_pow_floor_log_le hH
  have hlt_2r1 : H < (2 : ℝ) ^ (r + 1) := lt_two_pow_floor_log_succ hH
  have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hΨ_le : Ψ H ≤ Ψ ((2 : ℝ) ^ r) := hΨ.2 h2r_ge1 hH h2r_le
  have hpow_le : H ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r * (n + 1)) := by
    calc
      H ^ (n + 1) ≤ ((2 : ℝ) ^ (r + 1)) ^ (n + 1) := pow_le_pow_left₀ hH_pos.le hlt_2r1.le (n + 1)
      _ = (2 : ℝ) ^ ((r + 1) * (n + 1)) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r * (n + 1)) := by
            rw [← pow_add]; congr 1; ring
  have hterm_le : (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r) ≤ A * Ψ 1 := by
    have h1 : (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * 1) ≤
        ∑' k : ℕ, (2 : ℝ) ^ (k * (n + 1)) * Ψ ((2 : ℝ) ^ k * 1) :=
      hsum.le_tsum r (fun k _ => term_nonneg hΨ le_rfl k)
    simpa only [mul_one] using h1.trans hle
  have hmul_le : H ^ (n + 1) * Ψ H ≤ A * Ψ 1 * (2 : ℝ) ^ (n + 1) := by
    have hΨ_nn : 0 ≤ Ψ H := (hΨ.1 H hH).le
    calc
      H ^ (n + 1) * Ψ H
          ≤ ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r * (n + 1))) * Ψ H :=
            mul_le_mul_of_nonneg_right hpow_le hΨ_nn
      _ ≤ ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r * (n + 1))) * Ψ ((2 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hΨ_le (by positivity)
      _ = (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r)) := by ring
      _ ≤ (2 : ℝ) ^ (n + 1) * (A * Ψ 1) :=
            mul_le_mul_of_nonneg_left hterm_le (by positivity)
      _ = A * Ψ 1 * (2 : ℝ) ^ (n + 1) := by ring
  have hrpow_eq : H ^ (-((n : ℝ) + 1)) = (H ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg hH_pos.le]
    congr 1
    have : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [hrpow_eq, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hH_pos (n + 1))]
  linarith

theorem lemma_2_6_i_tendsto_zero {n : ℕ} {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ)
    (hT : HasGeomTailDecay n Ψ) :
    Filter.Tendsto (fun H : ℝ => H ^ (n + 1) * Ψ H) Filter.atTop (nhds 0) := by
  obtain ⟨A, _, hA⟩ := hT
  obtain ⟨hsum, _⟩ := hA 1 le_rfl
  let f : ℕ → ℝ := fun r => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r)
  have hf_sum : Summable f := by simpa only [f, mul_one] using hsum
  have hf_tend : Tendsto f atTop (nhds 0) := hf_sum.tendsto_atTop_zero
  have hfloor_tend : Tendsto (fun H : ℝ => Nat.floor (Real.log H / Real.log 2)) atTop atTop := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [(Real.tendsto_log_atTop.atTop_div_const hlog2).eventually_ge_atTop (N : ℝ)]
      with H hH
    exact Nat.le_floor hH
  have hupper_tend : Tendsto (fun H : ℝ => (2 : ℝ) ^ (n + 1) * f (Nat.floor (Real.log H / Real.log 2)))
      atTop (nhds 0) := by
    have := (hf_tend.comp hfloor_tend).const_mul ((2 : ℝ) ^ (n + 1))
    simpa only [Function.comp_def, mul_zero] using this
  refine squeeze_zero' ?_ ?_ hupper_tend
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with H hH
    exact mul_nonneg (pow_nonneg (by linarith) (n + 1)) (hΨ.1 H hH).le
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with H hH
    have hH_pos : 0 < H := by linarith
    set r : ℕ := Nat.floor (Real.log H / Real.log 2)
    have h2r_le : (2 : ℝ) ^ r ≤ H := two_pow_floor_log_le hH
    have hlt_2r1 : H < (2 : ℝ) ^ (r + 1) := lt_two_pow_floor_log_succ hH
    have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hΨ_le : Ψ H ≤ Ψ ((2 : ℝ) ^ r) := hΨ.2 h2r_ge1 hH h2r_le
    have hpow_le : H ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r * (n + 1)) := by
      calc
        H ^ (n + 1) ≤ ((2 : ℝ) ^ (r + 1)) ^ (n + 1) := pow_le_pow_left₀ hH_pos.le hlt_2r1.le (n + 1)
        _ = (2 : ℝ) ^ ((r + 1) * (n + 1)) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r * (n + 1)) := by rw [← pow_add]; congr 1; ring
    calc
      H ^ (n + 1) * Ψ H
          ≤ ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r * (n + 1))) * Ψ H :=
            mul_le_mul_of_nonneg_right hpow_le (hΨ.1 H hH).le
      _ ≤ ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r * (n + 1))) * Ψ ((2 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hΨ_le (by positivity)
      _ = (2 : ℝ) ^ (n + 1) * f r := by simp [f]; ring

theorem lemma_2_6_i_lowerOrder_ge {n : ℕ} {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ) {A : ℝ}
    (hA : ∀ H : ℝ, 1 ≤ H →
      Summable (fun r : ℕ => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ∧
      (∑' r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ≤ A * Ψ H) :
    (((n : ℝ) + 1 + Real.log (A / (A - 1)) / Real.log 2 : ℝ) : EReal) ≤ lowerOrder Ψ := by
  have hA1 : 1 < A := lemma_2_6_i_A_gt_one hΨ hA
  have hA_pos : 0 < A := by linarith
  have hA_sub_pos : 0 < A - 1 := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let f : ℕ → ℝ := fun k => (2 : ℝ) ^ (k * (n + 1)) * Ψ ((2 : ℝ) ^ k)
  let S : ℕ → ℝ := fun k => ∑' j : ℕ, f (j + k)
  have hf_sum : Summable f := by
    obtain ⟨hs, _⟩ := hA 1 le_rfl
    simpa only [f, mul_one] using hs
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by
    simpa only [f, mul_one] using term_nonneg hΨ le_rfl k
  have hS_step : ∀ k : ℕ, S (k + 1) ≤ (1 - 1 / A) * S k := by
    intro k
    have hshift : Summable (fun j : ℕ => f (j + k)) :=
      hf_sum.comp_injective (add_left_injective k)
    have hsplit : S k = f k + S (k + 1) := by
      have h0 : (∑' j : ℕ, f (j + k)) = f (0 + k) + ∑' j : ℕ, f (j + 1 + k) :=
        hshift.tsum_eq_zero_add
      have htail : (∑' j : ℕ, f (j + 1 + k)) = ∑' j : ℕ, f (j + (k + 1)) := by
        congr 1; ext j; congr 1; omega
      simpa only [S, zero_add, htail] using h0
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    obtain ⟨_, hAk⟩ := hA ((2 : ℝ) ^ k) h2k_ge1
    have hSk_le : S k ≤ A * f k := by
      have hscaled : (fun j : ℕ => f (j + k)) =
          fun j : ℕ => (2 : ℝ) ^ (k * (n + 1)) * ((2 : ℝ) ^ (j * (n + 1)) * Ψ ((2 : ℝ) ^ j * (2 : ℝ) ^ k)) := by
        ext j
        simp only [f]
        rw [← pow_add, add_mul, pow_add]
        ring
      calc
        S k = ∑' j : ℕ, f (j + k) := rfl
        _ = (2 : ℝ) ^ (k * (n + 1)) *
              ∑' j : ℕ, (2 : ℝ) ^ (j * (n + 1)) * Ψ ((2 : ℝ) ^ j * (2 : ℝ) ^ k) := by
              rw [hscaled, tsum_mul_left]
        _ ≤ (2 : ℝ) ^ (k * (n + 1)) * (A * Ψ ((2 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left hAk (by positivity)
        _ = A * f k := by simp [f]; ring
    have hfk_eq : f k = S k - S (k + 1) := by linarith
    have : A * S (k + 1) ≤ (A - 1) * S k := by
      rw [hfk_eq] at hSk_le
      linarith
    have hdiv : S (k + 1) ≤ ((A - 1) / A) * S k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA_pos]; linarith
    have hfrac : (A - 1) / A = 1 - 1 / A := by field_simp
    rwa [hfrac] at hdiv
  have hS_bound : ∀ k : ℕ, S k ≤ (1 - 1 / A) ^ k * S 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hq_nn : 0 ≤ 1 - 1 / A := by
        have : 1 / A ≤ 1 := (div_le_one hA_pos).mpr hA1.le
        linarith
      calc
        S (k + 1) ≤ (1 - 1 / A) * S k := hS_step k
        _ ≤ (1 - 1 / A) * ((1 - 1 / A) ^ k * S 0) := mul_le_mul_of_nonneg_left ih hq_nn
        _ = (1 - 1 / A) ^ (k + 1) * S 0 := by rw [pow_succ]; ring
  have hS0_pos : 0 < S 0 := by
    have h0 : f 0 ≤ S 0 := by
      have h0s : Summable (fun j : ℕ => f (j + 0)) := by simpa only [add_zero] using hf_sum
      exact h0s.le_tsum 0 (fun j _ => hf_nn _)
    have hf0 : 0 < f 0 := by simp [f]; exact hΨ.1 1 le_rfl
    linarith
  set c : ℝ := (n : ℝ) + 1 + Real.log (A / (A - 1)) / Real.log 2
  have hf_bound : ∀ k : ℕ, Ψ ((2 : ℝ) ^ k) ≤ S 0 * Real.exp (-(k : ℝ) * c * Real.log 2) := by
    intro k
    have hshift : Summable (fun j : ℕ => f (j + k)) :=
      hf_sum.comp_injective (add_left_injective k)
    have hfk_le : f k ≤ S k := by
      simpa only [zero_add] using hshift.le_tsum 0 (fun j _ => hf_nn _)
    have hq_eq : 1 - 1 / A = (A / (A - 1))⁻¹ := by
      field_simp
    have hmul : Ψ ((2 : ℝ) ^ k) ≤ ((2 : ℝ) ^ (k * (n + 1)))⁻¹ * (1 - 1 / A) ^ k * S 0 := by
      have := hfk_le.trans (hS_bound k)
      simp only [f] at this
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k * (n + 1)) := by positivity
      calc
        Ψ ((2 : ℝ) ^ k) = ((2 : ℝ) ^ (k * (n + 1)))⁻¹ * ((2 : ℝ) ^ (k * (n + 1)) * Ψ ((2 : ℝ) ^ k)) := by
          field_simp
        _ ≤ ((2 : ℝ) ^ (k * (n + 1)))⁻¹ * ((1 - 1 / A) ^ k * S 0) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        _ = ((2 : ℝ) ^ (k * (n + 1)))⁻¹ * (1 - 1 / A) ^ k * S 0 := by ring
    have hexp_eq : ((2 : ℝ) ^ (k * (n + 1)))⁻¹ * (1 - 1 / A) ^ k =
        Real.exp (-(k : ℝ) * c * Real.log 2) := by
      have h1 : ((2 : ℝ) ^ (k * (n + 1)))⁻¹ =
          Real.exp (-(k : ℝ) * ((n : ℝ) + 1) * Real.log 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k * (n + 1)),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
        congr 1; push_cast; ring
      have h2 : (1 - 1 / A) ^ k = Real.exp (-(k : ℝ) * Real.log (A / (A - 1))) := by
        rw [hq_eq, inv_pow]
        have hpos : 0 < A / (A - 1) := div_pos hA_pos hA_sub_pos
        calc
          ((A / (A - 1)) ^ k)⁻¹ = (Real.exp (Real.log (A / (A - 1))) ^ k)⁻¹ := by
            rw [Real.exp_log hpos]
          _ = (Real.exp ((k : ℝ) * Real.log (A / (A - 1))))⁻¹ := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(k : ℝ) * Real.log (A / (A - 1))) := by rw [← Real.exp_neg]; congr 1; ring
      rw [h1, h2, ← Real.exp_add]
      congr 1
      simp only [c]
      field_simp
      ring
    rw [hexp_eq] at hmul
    linarith
  have hlow_tend : Tendsto
      (fun H : ℝ => -Real.log (S 0) / Real.log H + c * (1 - Real.log 2 / Real.log H))
      atTop (nhds c) := by
    have h1 : Tendsto (fun H : ℝ => -Real.log (S 0) / Real.log H) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun H : ℝ => Real.log 2 / Real.log H) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h3 : Tendsto (fun H : ℝ => 1 - Real.log 2 / Real.log H) atTop (nhds 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    simpa only [zero_add, mul_one] using h1.add (h3.const_mul c)
  have hc_pos : 0 < c := by
    have hratio : 1 < A / (A - 1) := (one_lt_div hA_sub_pos).mpr (by linarith)
    have hlog_pos : 0 < Real.log (A / (A - 1)) := Real.log_pos hratio
    simp only [c]
    positivity
  have hev_ineq : ∀ᶠ H : ℝ in atTop,
      -Real.log (S 0) / Real.log H + c * (1 - Real.log 2 / Real.log H) ≤
        -Real.log (Ψ H) / Real.log H := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with H hH
    have hlogH : 0 < Real.log H := Real.log_pos hH
    set k : ℕ := Nat.floor (Real.log H / Real.log 2)
    have h2k_le : (2 : ℝ) ^ k ≤ H := two_pow_floor_log_le hH.le
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hΨ_le : Ψ H ≤ S 0 * Real.exp (-(k : ℝ) * c * Real.log 2) :=
      (hΨ.2 h2k_ge1 hH.le h2k_le).trans (hf_bound k)
    have hlog_le : Real.log (Ψ H) ≤ Real.log (S 0) - (k : ℝ) * c * Real.log 2 := by
      calc
        Real.log (Ψ H) ≤ Real.log (S 0 * Real.exp (-(k : ℝ) * c * Real.log 2)) :=
          Real.log_le_log (hΨ.1 H hH.le) hΨ_le
        _ = Real.log (S 0) + Real.log (Real.exp (-(k : ℝ) * c * Real.log 2)) :=
          Real.log_mul hS0_pos.ne' (Real.exp_pos _).ne'
        _ = Real.log (S 0) - (k : ℝ) * c * Real.log 2 := by rw [Real.log_exp]; ring
    have hk_gt : Real.log H - Real.log 2 < (k : ℝ) * Real.log 2 := by
      have := lt_two_pow_floor_log_succ hH.le
      have hlog := Real.log_lt_log (by linarith) this
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hneg_le : -Real.log (S 0) + c * (Real.log H - Real.log 2) ≤ -Real.log (Ψ H) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hneg_le hlogH.le
    calc
      -Real.log (S 0) / Real.log H + c * (1 - Real.log 2 / Real.log H)
          = (-Real.log (S 0) + c * (Real.log H - Real.log 2)) / Real.log H := by field_simp
      _ ≤ -Real.log (Ψ H) / Real.log H := hdiv
  refine le_of_forall_lt fun b hb => ?_
  cases b using EReal.rec with
  | bot =>
    have hne : lowerOrder Ψ ≠ ⊥ := by
      intro hbot
      have : ∀ᶠ H : ℝ in atTop, ((0 : ℝ) : EReal) ≤ ((-Real.log (Ψ H) / Real.log H : ℝ) : EReal) := by
        filter_upwards [hev_ineq, hlow_tend.eventually (lt_mem_nhds hc_pos)] with H h1 h2
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      have h0 : ((0 : ℝ) : EReal) ≤ lowerOrder Ψ :=
        Filter.le_liminf_of_le (by isBoundedDefault) this
      rw [hbot] at h0
      exact not_le_of_gt (EReal.bot_lt_coe 0) h0
    exact lt_of_le_of_ne bot_le hne.symm
  | top => exact (not_top_lt hb).elim
  | coe r =>
    have hr : r < c := EReal.coe_lt_coe_iff.mp hb
    have hmid_lt : (r + c) / 2 < c := by linarith
    have hev : ∀ᶠ H : ℝ in atTop, (((r + c) / 2 : ℝ) : EReal) ≤
        ((-Real.log (Ψ H) / Real.log H : ℝ) : EReal) := by
      filter_upwards [hev_ineq, hlow_tend.eventually (lt_mem_nhds hmid_lt)] with H h1 h2
      exact EReal.coe_le_coe_iff.mpr (h2.le.trans h1)
    have hle : (((r + c) / 2 : ℝ) : EReal) ≤ lowerOrder Ψ :=
      Filter.le_liminf_of_le (by isBoundedDefault) hev
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hle

theorem lemma_2_6_i_lowerOrder_gt {n : ℕ} {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ)
    (hT : HasGeomTailDecay n Ψ) :
    (((n : ℝ) + 1 : ℝ) : EReal) < lowerOrder Ψ := by
  obtain ⟨A, _, hA⟩ := hT
  have hA1 : 1 < A := lemma_2_6_i_A_gt_one hΨ hA
  have hA_sub_pos : 0 < A - 1 := by linarith
  have hratio : 1 < A / (A - 1) := (one_lt_div hA_sub_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.log (A / (A - 1)) / Real.log 2 :=
    div_pos (Real.log_pos hratio) (Real.log_pos (by norm_num))
  have hlt : (((n : ℝ) + 1 : ℝ) : EReal) <
      (((n : ℝ) + 1 + Real.log (A / (A - 1)) / Real.log 2 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  exact lt_of_lt_of_le hlt (lemma_2_6_i_lowerOrder_ge hΨ hA)

/-! ### 2. Lemma 2.6(ii) -/

noncomputable def doublingExp (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / ε) / Real.log 2)

noncomputable def doublingMult (D ε : ℝ) : ℝ :=
  D ^ (doublingExp ε)

lemma doublingMult_ge_one {D : ℝ} (hD : 1 ≤ D) (ε : ℝ) : 1 ≤ doublingMult D ε :=
  one_le_pow₀ hD

private lemma doubling_iter {Ψ : ℝ → ℝ} {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ H : ℝ, 2 ≤ H → Ψ (H / 2) ≤ D * Ψ H) :
    ∀ k : ℕ, ∀ H : ℝ, (2 : ℝ) ^ k ≤ H → Ψ (H / (2 : ℝ) ^ k) ≤ D ^ k * Ψ H := by
  intro k
  induction k with
  | zero =>
    intro H _
    simp
  | succ k ih =>
    intro H hH
    have h2k_le : (2 : ℝ) ^ k ≤ H := by
      have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k)
      exact this.trans hH
    have hstep_arg : 2 ≤ H / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      simpa only [pow_succ', mul_comm] using hH
    have heq : H / (2 : ℝ) ^ (k + 1) = (H / (2 : ℝ) ^ k) / 2 := by
      rw [pow_succ, div_div]
    calc
      Ψ (H / (2 : ℝ) ^ (k + 1)) = Ψ ((H / (2 : ℝ) ^ k) / 2) := by rw [heq]
      _ ≤ D * Ψ (H / (2 : ℝ) ^ k) := hD _ hstep_arg
      _ ≤ D * (D ^ k * Ψ H) := mul_le_mul_of_nonneg_left (ih H h2k_le) (by linarith)
      _ = D ^ (k + 1) * Ψ H := by rw [pow_succ']; ring

theorem lemma_2_6_ii {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ H : ℝ, 2 ≤ H → Ψ (H / 2) ≤ D * Ψ H) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {H : ℝ} (hH : (2 : ℝ) ^ (doublingExp ε) ≤ H) :
    Ψ (ε * H) ≤ doublingMult D ε * Ψ H := by
  have _ := hε1
  set m : ℕ := doublingExp ε
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (1 / ε) / Real.log 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hmul : Real.log (1 / ε) ≤ (m : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hceil
  have hinv_le : 1 / ε ≤ (2 : ℝ) ^ m := by
    calc
      1 / ε = Real.exp (Real.log (1 / ε)) := (Real.exp_log (div_pos one_pos hε0)).symm
      _ ≤ Real.exp ((m : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = (2 : ℝ) ^ m := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
  have hH_div_le : H / (2 : ℝ) ^ m ≤ ε * H := by
    have hH_nn : 0 ≤ H := le_trans (by positivity) hH
    have hinv_le' : ((2 : ℝ) ^ m)⁻¹ ≤ ε := by
      rw [inv_le_comm₀ (by positivity) hε0]
      simpa only [one_div] using hinv_le
    calc
      H / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ * H := by ring
      _ ≤ ε * H := mul_le_mul_of_nonneg_right hinv_le' hH_nn
  have hH_div_ge1 : 1 ≤ H / (2 : ℝ) ^ m := (one_le_div (by positivity)).mpr hH
  have hεH_ge1 : 1 ≤ ε * H := hH_div_ge1.trans hH_div_le
  exact (hΨ.2 hH_div_ge1 hεH_ge1 hH_div_le).trans (doubling_iter hD1 hD m H hH)

/-! ### 3. Lemma 2.6(iii) -/

private lemma exists_seq_tendsto_lowerOrder {Ψ : ℝ → ℝ} (hbot : ⊥ < lowerOrder Ψ) :
    ∃ x : ℕ → ℝ,
      (∀ m, (4 : ℝ) ≤ x m) ∧
      (∀ m, 2 * x m ≤ x (m + 1)) ∧
      Tendsto (fun m => ((-Real.log (Ψ (x m)) / Real.log (x m) : ℝ) : EReal))
        atTop (nhds (lowerOrder Ψ)) := by
  let g : ℝ → ℝ := fun H => -Real.log (Ψ H) / Real.log H
  let f : ℝ → EReal := fun H => (g H : EReal)
  cases hL : lowerOrder Ψ using EReal.rec with
  | bot => exact (lt_irrefl ⊥ (hL ▸ hbot)).elim
  | top =>
    have hfreq : ∀ m : ℕ, ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ (m : ℝ) ≤ g y := by
      intro m B
      have hlt : ((m : ℝ) : EReal) < lowerOrder Ψ := by rw [hL]; exact EReal.coe_lt_top _
      have hev : ∀ᶠ y : ℝ in atTop, ((m : ℝ) : EReal) < f y :=
        Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault)
      obtain ⟨y, hy1, hy2⟩ := (hev.and (Filter.eventually_ge_atTop B)).exists
      exact ⟨y, hy2, (EReal.coe_lt_coe_iff.mp hy1).le⟩
    choose next hnext_ge hnext_g using hfreq
    let x : ℕ → ℝ := Nat.rec (next 0 4) (fun m prev => next (m + 1) (2 * prev))
    refine ⟨x, ?_, ?_, ?_⟩
    · intro m
      induction m with
      | zero => exact hnext_ge 0 4
      | succ m ih =>
        have := hnext_ge (m + 1) (2 * x m)
        change 2 * x m ≤ x (m + 1) at this
        linarith
    · intro m; exact hnext_ge (m + 1) (2 * x m)
    · rw [EReal.tendsto_nhds_top_iff_real]
      intro M
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil M + 1)] with m hm
      have hgm : (m : ℝ) ≤ g (x m) := by
        cases m with
        | zero => exact hnext_g 0 4
        | succ k => exact hnext_g (k + 1) (2 * x k)
      have hM : M < (m : ℝ) := by
        have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
        have h2 : (Nat.ceil M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le hM hgm)
  | coe l =>
    have hstep : ∀ m : ℕ, ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧
        l - 1 / ((m : ℝ) + 1) < g y ∧ g y < l + 1 / ((m : ℝ) + 1) := by
      intro m B
      have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hlt_lo : ((l - 1 / ((m : ℝ) + 1) : ℝ) : EReal) < lowerOrder Ψ := by
        rw [hL]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hlt_hi : lowerOrder Ψ < ((l + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
        rw [hL]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hev_lo : ∀ᶠ y : ℝ in atTop, ((l - 1 / ((m : ℝ) + 1) : ℝ) : EReal) < f y :=
        Filter.eventually_lt_of_lt_liminf hlt_lo (by isBoundedDefault)
      have hfreq_hi : ∃ᶠ y : ℝ in atTop, f y < ((l + 1 / ((m : ℝ) + 1) : ℝ) : EReal) :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_hi
      obtain ⟨y, hy_hi, hy_lo, hyB⟩ :=
        (hfreq_hi.and_eventually (hev_lo.and (Filter.eventually_ge_atTop B))).exists
      exact ⟨y, hyB, EReal.coe_lt_coe_iff.mp hy_lo, EReal.coe_lt_coe_iff.mp hy_hi⟩
    choose next hnext_ge hnext_lo hnext_hi using hstep
    let x : ℕ → ℝ := Nat.rec (next 0 4) (fun m prev => next (m + 1) (2 * prev))
    have hge4 : ∀ m, (4 : ℝ) ≤ x m := by
      intro m
      induction m with
      | zero => exact hnext_ge 0 4
      | succ m ih =>
        have := hnext_ge (m + 1) (2 * x m)
        change 2 * x m ≤ x (m + 1) at this
        linarith
    have hg_tend : Tendsto (fun m => g (x m)) atTop (nhds l) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun m hm => ?_⟩
      have hlo : l - 1 / ((m : ℝ) + 1) < g (x m) := by
        cases m with
        | zero => exact hnext_lo 0 4
        | succ k => exact hnext_lo (k + 1) (2 * x k)
      have hhi : g (x m) < l + 1 / ((m : ℝ) + 1) := by
        cases m with
        | zero => exact hnext_hi 0 4
        | succ k => exact hnext_hi (k + 1) (2 * x k)
      have hinv : 1 / ((m : ℝ) + 1) < ε := by
        have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have : 1 < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)
        nlinarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    refine ⟨x, hge4, fun m => hnext_ge (m + 1) (2 * x m), ?_⟩
    exact EReal.tendsto_coe.mpr hg_tend

theorem lemma_2_6_iii (n : ℕ) (hn : 1 ≤ n) {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ)
    (hD : HasDoubling Ψ) (hT : HasGeomTailDecay n Ψ) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ m, 1 ≤ T m) ∧
      Filter.Tendsto
        (fun m => ((-Real.log (Ψ ((2 : ℝ) ^ n * (T m : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)))) /
          Real.log ((2 : ℝ) ^ n * (T m : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))) : ℝ) : EReal))
        Filter.atTop (nhds (lowerOrder Ψ)) := by
  have _ := hn
  obtain ⟨D, hD1, hD_bound⟩ := hD
  have hgt : (((n : ℝ) + 1 : ℝ) : EReal) < lowerOrder Ψ := lemma_2_6_i_lowerOrder_gt hΨ hT
  have hbot : ⊥ < lowerOrder Ψ := lt_trans (EReal.bot_lt_coe _) hgt
  obtain ⟨x, hx4, hx_dbl, hx_tend⟩ := exists_seq_tendsto_lowerOrder hbot
  have hx_atTop : Tendsto x atTop atTop := by
    have hpow : ∀ m, (2 : ℝ) ^ m * 4 ≤ x m := by
      intro m
      induction m with
      | zero => simpa using hx4 0
      | succ m ih =>
        have h1 := hx_dbl m
        rw [pow_succ']
        linarith
    exact tendsto_atTop_mono hpow ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const (by norm_num))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hx_atTop.eventually_ge_atTop ((2 : ℝ) ^ (n + 1)))
  let y : ℕ → ℝ := fun m => x (m + K)
  have hy_ge_pow : ∀ m, (2 : ℝ) ^ (n + 1) ≤ y m := fun m => hK (m + K) (Nat.le_add_left K m)
  have hy_ge4 : ∀ m, (4 : ℝ) ≤ y m := fun m => hx4 (m + K)
  have hy_dbl : ∀ m, 2 * y m ≤ y (m + 1) := fun m => by
    show 2 * x (m + K) ≤ x (m + 1 + K)
    rw [Nat.add_right_comm]
    exact hx_dbl (m + K)
  have hy_tend : Tendsto (fun m => ((-Real.log (Ψ (y m)) / Real.log (y m) : ℝ) : EReal))
      atTop (nhds (lowerOrder Ψ)) := hx_tend.comp (tendsto_add_atTop_nat K)
  have hy_atTop : Tendsto y atTop atTop := hx_atTop.comp (tendsto_add_atTop_nat K)
  let c_scale : ℝ := ((2 : ℝ) ^ (n * (n + 1)))⁻¹
  have hc_pos : 0 < c_scale := by positivity
  let T : ℕ → ℕ := fun m => Nat.floor (c_scale * (y m) ^ (n + 1))
  have harg_ge2 : ∀ m, (2 : ℝ) ≤ c_scale * (y m) ^ (n + 1) := by
    intro m
    have hpow : ((2 : ℝ) ^ (n + 1)) ^ (n + 1) ≤ (y m) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (hy_ge_pow m) (n + 1)
    have hcalc : c_scale * ((2 : ℝ) ^ (n + 1)) ^ (n + 1) = (2 : ℝ) ^ (n + 1) := by
      simp only [c_scale, ← pow_mul]
      rw [show (n + 1) * (n + 1) = n * (n + 1) + (n + 1) by ring, pow_add]
      field_simp
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos n)
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := h2_le
      _ = c_scale * ((2 : ℝ) ^ (n + 1)) ^ (n + 1) := hcalc.symm
      _ ≤ c_scale * (y m) ^ (n + 1) := mul_le_mul_of_nonneg_left hpow hc_pos.le
  have hT_ge1 : ∀ m, 1 ≤ T m := by
    intro m
    exact Nat.le_floor (by norm_num; linarith [harg_ge2 m])
  have hT_strict : StrictMono T := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    have h1 : 2 * c_scale * (y m) ^ (n + 1) ≤ c_scale * (y (m + 1)) ^ (n + 1) := by
      have hy_pos : 0 < y m := by linarith [hy_ge4 m]
      have h2pow : 2 ≤ (2 : ℝ) ^ (n + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos n)
      calc
        2 * c_scale * (y m) ^ (n + 1)
            = c_scale * (2 * (y m) ^ (n + 1)) := by ring
        _ ≤ c_scale * ((2 : ℝ) ^ (n + 1) * (y m) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h2pow (pow_nonneg hy_pos.le _)) hc_pos.le
        _ = c_scale * (2 * y m) ^ (n + 1) := by rw [mul_pow]
        _ ≤ c_scale * (y (m + 1)) ^ (n + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hy_dbl m) (n + 1)) hc_pos.le
    have hTm_le : (T m : ℝ) ≤ c_scale * (y m) ^ (n + 1) := Nat.floor_le (by linarith [harg_ge2 m])
    have hlt : ((T m + 1 : ℕ) : ℝ) ≤ c_scale * (y (m + 1)) ^ (n + 1) := by
      push_cast; linarith [harg_ge2 m]
    have hnat : T m + 1 ≤ T (m + 1) := Nat.le_floor hlt
    omega
  let H : ℕ → ℝ := fun m => (2 : ℝ) ^ n * (T m : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
  have hH_le : ∀ m, H m ≤ y m := by
    intro m
    have hy_pos : 0 < y m := by linarith [hy_ge4 m]
    have hTm_le : (T m : ℝ) ≤ c_scale * (y m) ^ (n + 1) := Nat.floor_le (by linarith [harg_ge2 m])
    have hTm_nn : (0 : ℝ) ≤ T m := Nat.cast_nonneg _
    have hpow_le : (T m : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
        (c_scale * (y m) ^ (n + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow hTm_nn hTm_le (by positivity)
    have hcalc : (2 : ℝ) ^ n * (c_scale * (y m) ^ (n + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) = y m := by
      have hc_eq : c_scale * (y m) ^ (n + 1) = (y m / (2 : ℝ) ^ n) ^ (n + 1) := by
        rw [div_pow, ← pow_mul]
        simp only [c_scale, div_eq_mul_inv]
        ring
      rw [hc_eq, ← Real.rpow_natCast (y m / (2 : ℝ) ^ n) (n + 1), ← Real.rpow_mul (by positivity)]
      have hexp : ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) = 1 := by push_cast; field_simp
      rw [hexp, Real.rpow_one]
      field_simp
    calc
      H m = (2 : ℝ) ^ n * (T m : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := rfl
      _ ≤ (2 : ℝ) ^ n * (c_scale * (y m) ^ (n + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = y m := hcalc
  have hH_ge : ∀ m, y m / 2 ≤ H m := by
    intro m
    have hy_pos : 0 < y m := by linarith [hy_ge4 m]
    have hTm_gt : c_scale * (y m) ^ (n + 1) - 1 < (T m : ℝ) := Nat.sub_one_lt_floor _
    have hhalf_le : (1 / 2 : ℝ) * (c_scale * (y m) ^ (n + 1)) ≤ (T m : ℝ) := by
      linarith [harg_ge2 m]
    have hpow_ge : ((2 : ℝ) ^ (n + 1))⁻¹ * (c_scale * (y m) ^ (n + 1)) ≤ (T m : ℝ) := by
      have hinv2 : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos n))
      calc
        ((2 : ℝ) ^ (n + 1))⁻¹ * (c_scale * (y m) ^ (n + 1))
            ≤ (1 / 2 : ℝ) * (c_scale * (y m) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right hinv2 (by linarith [harg_ge2 m])
        _ ≤ (T m : ℝ) := hhalf_le
    have hcalc : (2 : ℝ) ^ n *
        (((2 : ℝ) ^ (n + 1))⁻¹ * (c_scale * (y m) ^ (n + 1))) ^ ((1 : ℝ) / ((n : ℝ) + 1)) =
        y m / 2 := by
      have heq : ((2 : ℝ) ^ (n + 1))⁻¹ * (c_scale * (y m) ^ (n + 1)) =
          ((y m / 2) / (2 : ℝ) ^ n) ^ (n + 1) := by
        rw [div_pow, div_pow, ← pow_mul]
        simp only [c_scale, div_eq_mul_inv]
        ring
      rw [heq, ← Real.rpow_natCast ((y m / 2) / (2 : ℝ) ^ n) (n + 1), ← Real.rpow_mul (by positivity)]
      have hexp : ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) = 1 := by push_cast; field_simp
      rw [hexp, Real.rpow_one]
      field_simp
    calc
      y m / 2 = (2 : ℝ) ^ n *
          (((2 : ℝ) ^ (n + 1))⁻¹ * (c_scale * (y m) ^ (n + 1))) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
            hcalc.symm
      _ ≤ (2 : ℝ) ^ n * (T m : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hpow_ge (by positivity)) (by positivity)
      _ = H m := rfl
  have hΨ_tend0 : Tendsto (fun m => Ψ (y m)) atTop (nhds 0) := by
    have h0 := (lemma_2_6_i_tendsto_zero hΨ hT).comp hy_atTop
    refine squeeze_zero' ?_ ?_ h0
    · exact Eventually.of_forall fun m => (hΨ.1 (y m) (by linarith [hy_ge4 m])).le
    · exact Eventually.of_forall fun m => by
        have h1 : (1 : ℝ) ≤ (y m) ^ (n + 1) := one_le_pow₀ (by linarith [hy_ge4 m])
        exact le_mul_of_one_le_left (hΨ.1 (y m) (by linarith [hy_ge4 m])).le h1
  have hΨH_tend0 : Tendsto (fun m => Ψ (H m)) atTop (nhds 0) := by
    have h0 := hΨ_tend0.const_mul D
    rw [mul_zero] at h0
    refine squeeze_zero' ?_ ?_ h0
    · exact Eventually.of_forall fun m => (hΨ.1 (H m) (by linarith [hH_ge m, hy_ge4 m])).le
    · exact Eventually.of_forall fun m => by
        have hy4 : 4 ≤ y m := hy_ge4 m
        have hHm : y m / 2 ≤ H m := hH_ge m
        have h1 : Ψ (H m) ≤ Ψ (y m / 2) :=
          hΨ.2 (show (1 : ℝ) ≤ y m / 2 by linarith) (show (1 : ℝ) ≤ H m by linarith) hHm
        exact h1.trans (hD_bound (y m) (by linarith))
  have hlo_hi : ∀ᶠ m in atTop,
      (-Real.log (Ψ (y m)) - Real.log D) / Real.log (y m) ≤ -Real.log (Ψ (H m)) / Real.log (H m) ∧
      -Real.log (Ψ (H m)) / Real.log (H m) ≤
        -Real.log (Ψ (y m)) / (Real.log (y m) - Real.log 2) := by
    filter_upwards [hΨ_tend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hΨH_tend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hΨ1 hΨH1
    have hy4 : 4 ≤ y m := hy_ge4 m
    have hHy_ge2 : (2 : ℝ) ≤ H m := by linarith [hH_ge m]
    have hy_ge2 : (2 : ℝ) ≤ y m := by linarith
    have hlogH_pos : 0 < Real.log (H m) := Real.log_pos (by linarith)
    have hlogy_pos : 0 < Real.log (y m) := Real.log_pos (by linarith)
    have hlog_sub_pos : 0 < Real.log (y m) - Real.log 2 := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_pos (by linarith)
    have hlogH_ge : Real.log (y m) - Real.log 2 ≤ Real.log (H m) := by
      have := Real.log_le_log (by linarith) (hH_ge m)
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have hlogH_le : Real.log (H m) ≤ Real.log (y m) :=
      Real.log_le_log (by linarith) (hH_le m)
    have hΨ_le_H : Ψ (y m) ≤ Ψ (H m) :=
      hΨ.2 (show (1 : ℝ) ≤ H m by linarith) (show (1 : ℝ) ≤ y m by linarith) (hH_le m)
    have hΨH_le_D : Ψ (H m) ≤ D * Ψ (y m) :=
      (hΨ.2 (show (1 : ℝ) ≤ y m / 2 by linarith) (show (1 : ℝ) ≤ H m by linarith) (hH_ge m)).trans
        (hD_bound (y m) hy_ge2)
    have hneg_ge : -Real.log (Ψ (y m)) - Real.log D ≤ -Real.log (Ψ (H m)) := by
      have := Real.log_le_log (hΨ.1 (H m) (by linarith)) hΨH_le_D
      rw [Real.log_mul (by linarith) (hΨ.1 (y m) (by linarith)).ne'] at this
      linarith
    have hneg_le : -Real.log (Ψ (H m)) ≤ -Real.log (Ψ (y m)) := by
      have := Real.log_le_log (hΨ.1 (y m) (by linarith)) hΨ_le_H
      linarith
    have hnegH_nn : 0 ≤ -Real.log (Ψ (H m)) := neg_nonneg.mpr (Real.log_nonpos (hΨ.1 (H m) (by linarith)).le hΨH1.le)
    have hnegy_nn : 0 ≤ -Real.log (Ψ (y m)) := neg_nonneg.mpr (Real.log_nonpos (hΨ.1 (y m) (by linarith)).le hΨ1.le)
    constructor
    · calc
        (-Real.log (Ψ (y m)) - Real.log D) / Real.log (y m)
            ≤ -Real.log (Ψ (H m)) / Real.log (y m) :=
              div_le_div_of_nonneg_right hneg_ge hlogy_pos.le
        _ ≤ -Real.log (Ψ (H m)) / Real.log (H m) :=
              div_le_div_of_nonneg_left hnegH_nn hlogH_pos hlogH_le
    · calc
        -Real.log (Ψ (H m)) / Real.log (H m)
            ≤ -Real.log (Ψ (y m)) / Real.log (H m) :=
              div_le_div_of_nonneg_right hneg_le hlogH_pos.le
        _ ≤ -Real.log (Ψ (y m)) / (Real.log (y m) - Real.log 2) :=
              div_le_div_of_nonneg_left hnegy_nn hlog_sub_pos hlogH_ge
  refine ⟨T, hT_strict, hT_ge1, ?_⟩
  have hlogy_atTop : Tendsto (fun m => Real.log (y m)) atTop atTop :=
    Real.tendsto_log_atTop.comp hy_atTop
  have hlogD_tend : Tendsto (fun m => Real.log D / Real.log (y m)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogy_atTop
  cases hL : lowerOrder Ψ using EReal.rec with
  | bot => exact (lt_irrefl ⊥ (hL ▸ hbot)).elim
  | top =>
    rw [hL] at hy_tend
    rw [EReal.tendsto_nhds_top_iff_real] at hy_tend ⊢
    intro M
    filter_upwards [hy_tend (M + 1), hlo_hi,
        hlogD_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hgm hbd hDlt
    have hgm' : M + 1 < -Real.log (Ψ (y m)) / Real.log (y m) := EReal.coe_lt_coe_iff.mp hgm
    have hleft : M < (-Real.log (Ψ (y m)) - Real.log D) / Real.log (y m) := by
      rw [sub_div]; linarith
    exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le hleft hbd.1)
  | coe l =>
    rw [hL] at hy_tend
    have hg_tend : Tendsto (fun m => -Real.log (Ψ (y m)) / Real.log (y m)) atTop (nhds l) :=
      EReal.tendsto_coe.mp hy_tend
    have hlo_tend : Tendsto (fun m => (-Real.log (Ψ (y m)) - Real.log D) / Real.log (y m))
        atTop (nhds l) := by
      have : (fun m => (-Real.log (Ψ (y m)) - Real.log D) / Real.log (y m)) =
          fun m => -Real.log (Ψ (y m)) / Real.log (y m) - Real.log D / Real.log (y m) := by
        ext m; rw [sub_div]
      rw [this]
      simpa only [sub_zero] using hg_tend.sub hlogD_tend
    have hratio_tend : Tendsto (fun m => Real.log (y m) / (Real.log (y m) - Real.log 2))
        atTop (nhds 1) := by
      have hsub : Tendsto (fun m => 1 - Real.log 2 / Real.log (y m)) atTop (nhds 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop hlogy_atTop)
      have hinv := hsub.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with m _
      have hlogy_pos : 0 < Real.log (y m) := Real.log_pos (by linarith [hy_ge4 m])
      field_simp
    have hhi_tend : Tendsto (fun m => -Real.log (Ψ (y m)) / (Real.log (y m) - Real.log 2))
        atTop (nhds l) := by
      have hmul := hg_tend.mul hratio_tend
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with m _
      have hlogy_pos : 0 < Real.log (y m) := Real.log_pos (by linarith [hy_ge4 m])
      field_simp
    have hH_tend : Tendsto (fun m => -Real.log (Ψ (H m)) / Real.log (H m)) atTop (nhds l) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
        (hlo_hi.mono fun _ h => h.1) (hlo_hi.mono fun _ h => h.2)
    exact EReal.tendsto_coe.mpr hH_tend

/-! ### 4. Power function `psiPow` & Example 2.7 -/

theorem example_2_7_tail_decay (n : ℕ) (Ψ : ℝ → ℝ) (hΨ : IsApproxFunc Ψ) (δ : ℝ) (hδ : 0 < δ)
    (hmono : AntitoneOn (fun H => H ^ ((n : ℝ) + 1 + δ) * Ψ H) (Set.Ici 1)) :
    HasGeomTailDecay n Ψ := by
  set q : ℝ := (2 : ℝ) ^ (-δ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) (-δ)
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨(1 - q)⁻¹, inv_pos.mpr (by linarith), fun H hH => ?_⟩
  have hH_pos : 0 < H := by linarith
  have hbound : ∀ r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H) ≤ q ^ r * Ψ H := by
    intro r
    have h2rH_ge : H ≤ (2 : ℝ) ^ r * H :=
      le_mul_of_one_le_left hH_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hm := hmono hH (hH.trans h2rH_ge) h2rH_ge
    dsimp only at hm
    have hsplit : ((2 : ℝ) ^ r * H) ^ ((n : ℝ) + 1 + δ) =
        (2 : ℝ) ^ (r * (n + 1)) * ((2 : ℝ) ^ r) ^ δ * H ^ ((n : ℝ) + 1 + δ) := by
      rw [Real.mul_rpow (by positivity) hH_pos.le,
        Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ r), rpow_two_pow_mul]
    rw [hsplit] at hm
    have hHpow_pos : 0 < H ^ ((n : ℝ) + 1 + δ) := Real.rpow_pos_of_pos hH_pos _
    have h2rδ_pos : 0 < ((2 : ℝ) ^ r) ^ δ := Real.rpow_pos_of_pos (by positivity) _
    have hcancel : (2 : ℝ) ^ (r * (n + 1)) * ((2 : ℝ) ^ r) ^ δ * Ψ ((2 : ℝ) ^ r * H) ≤ Ψ H := by
      nlinarith
    have hqpow : (((2 : ℝ) ^ r) ^ δ)⁻¹ = q ^ r := by
      simp only [q]
      rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc
      (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)
          = (((2 : ℝ) ^ r) ^ δ)⁻¹ * ((2 : ℝ) ^ (r * (n + 1)) * ((2 : ℝ) ^ r) ^ δ * Ψ ((2 : ℝ) ^ r * H)) := by
            field_simp
      _ ≤ (((2 : ℝ) ^ r) ^ δ)⁻¹ * Ψ H := mul_le_mul_of_nonneg_left hcancel (by positivity)
      _ = q ^ r * Ψ H := by rw [hqpow]
  have hgeom_sum : Summable (fun r : ℕ => q ^ r * Ψ H) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_right (Ψ H)
  have hsum : Summable (fun r : ℕ => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) :=
    Summable.of_nonneg_of_le (term_nonneg hΨ hH) hbound hgeom_sum
  refine ⟨hsum, ?_⟩
  calc
    (∑' r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H))
        ≤ ∑' r : ℕ, q ^ r * Ψ H := hsum.tsum_le_tsum hbound hgeom_sum
    _ = (∑' r : ℕ, q ^ r) * Ψ H := tsum_mul_right
    _ = (1 - q)⁻¹ * Ψ H := by rw [tsum_geometric_of_lt_one hq_pos.le hq_lt1]

theorem psiPow_isApproxFunc (n : ℕ) (τ : ℝ) (hτ : 1 < τ) : IsApproxFunc (psiPow n τ) := by
  have hexp_neg : -(τ * ((n : ℝ) + 1)) ≤ 0 := by nlinarith
  refine ⟨fun H hH => Real.rpow_pos_of_pos (by linarith) _, fun a ha b _ hab => ?_⟩
  have ha' : (1 : ℝ) ≤ a := ha
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hab hexp_neg

theorem psiPow_hasDoubling (n : ℕ) (τ : ℝ) (hτ : 1 < τ) : HasDoubling (psiPow n τ) := by
  have hexp_nn : 0 ≤ τ * ((n : ℝ) + 1) := by nlinarith
  refine ⟨(2 : ℝ) ^ (τ * ((n : ℝ) + 1)), Real.one_le_rpow (by norm_num) hexp_nn, fun H hH => ?_⟩
  simp only [psiPow]
  rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]

theorem psiPow_hasGeomTailDecay (n : ℕ) (τ : ℝ) (hτ : 1 < τ) : HasGeomTailDecay n (psiPow n τ) := by
  set δ : ℝ := (τ - 1) * ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine example_2_7_tail_decay n (psiPow n τ) (psiPow_isApproxFunc n τ hτ) δ hδ ?_
  intro a ha b hb _
  have ha' : (1 : ℝ) ≤ a := ha
  have hb' : (1 : ℝ) ≤ b := hb
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have heq : ∀ x : ℝ, 0 < x → x ^ ((n : ℝ) + 1 + δ) * psiPow n τ x = 1 := by
    intro x hx
    simp only [psiPow]
    rw [← Real.rpow_add hx]
    have : (n : ℝ) + 1 + δ + -(τ * ((n : ℝ) + 1)) = 0 := by simp [δ]; ring
    rw [this, Real.rpow_zero]
  dsimp only
  rw [heq a ha_pos, heq b hb_pos]

theorem psiPow_lowerOrder (n : ℕ) (τ : ℝ) (hτ : 1 < τ) :
    lowerOrder (psiPow n τ) = ((τ * ((n : ℝ) + 1) : ℝ) : EReal) := by
  have _ := hτ
  unfold lowerOrder
  have hev : (fun H : ℝ => ((-Real.log (psiPow n τ H) / Real.log H : ℝ) : EReal)) =ᶠ[atTop]
      fun _ => ((τ * ((n : ℝ) + 1) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with H hH
    have hlogH : Real.log H ≠ 0 := (Real.log_pos hH).ne'
    congr 1
    simp only [psiPow]
    rw [Real.log_rpow (by linarith)]
    field_simp
  exact (tendsto_const_nhds.congr' hev.symm).liminf_eq

theorem psiPow_dimFormula (n : ℕ) (τ : ℝ) (hτ : 1 < τ) :
    dimFormula n (psiPow n τ) = ENNReal.ofReal (1 / τ) := by
  unfold dimFormula
  rw [psiPow_lowerOrder n τ hτ]
  have hden : ((τ * ((n : ℝ) + 1) : ℝ) : EReal).toENNReal =
      ENNReal.ofReal (τ * ((n : ℝ) + 1)) := by
    rw [EReal.toENNReal]
    simp only [EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
  rw [hden]
  have hτ_pos : 0 < τ := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnum : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast (n + 1)]
    congr 1
    push_cast
    rfl
  rw [hnum, ← ENNReal.ofReal_div_of_pos (mul_pos hτ_pos hn1_pos)]
  congr 1
  field_simp

end ExactOrderAlgebraic
