import ChallengeDefs
import ExactOrderAlgebraic.AlgebraicBasics
import ExactOrderAlgebraic.ApproxFunctions
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hausdorff Dimension Upper Bound and Mass Distribution Principle

Formalization of Section 5 (Proposition 5.1 and Section 5.2 / Proposition 5.2) of Prince Anand,
*Hausdorff Dimension and Exact Approximation Order by Algebraic Numbers*.
-/

open scoped ENNReal NNReal Topology MeasureTheory Polynomial
open Filter MeasureTheory

namespace ExactOrderAlgebraic

/-! ## Section 5.1: Hausdorff Dimension Upper Bound (Proposition 5.1) -/

/-- Any real number `s > 0` with `dimFormula n Ψ < ENNReal.ofReal s` satisfies
`((n + 1) / s : EReal) < lowerOrder Ψ`. -/
private lemma div_lt_lowerOrder_of_dimFormula_lt {n : ℕ} {Ψ : ℝ → ℝ}
    (hΨ : IsApproxFunc Ψ) (hT : HasGeomTailDecay n Ψ)
    {s : ℝ} (hs : 0 < s) (hdim : dimFormula n Ψ < ENNReal.ofReal s) :
    ((((n : ℝ) + 1) / s : ℝ) : EReal) < lowerOrder Ψ := by
  obtain ⟨A, _, hA⟩ := hT
  have hA1 : 1 < A := lemma_2_6_i_A_gt_one hΨ hA
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (A / (A - 1)) / Real.log 2 := by
    apply div_pos _ hlog2
    exact Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hlam_ge : (((n : ℝ) + 1 + Real.log (A / (A - 1)) / Real.log 2 : ℝ) : EReal) ≤
      lowerOrder Ψ := lemma_2_6_i_lowerOrder_ge hΨ hA
  have hlam_pos : (0 : EReal) < lowerOrder Ψ := by
    have : (0 : ℝ) < (n : ℝ) + 1 + Real.log (A / (A - 1)) / Real.log 2 := by positivity
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr this) hlam_ge
  cases h : lowerOrder Ψ with
  | bot =>
    rw [h] at hlam_pos
    exact absurd hlam_pos (not_lt_bot)
  | top =>
    exact EReal.coe_lt_top _
  | coe lam =>
    rw [h] at hlam_pos
    have hlam_rpos : 0 < lam := EReal.coe_lt_coe_iff.mp hlam_pos
    rw [dimFormula, h] at hdim
    have htoE : ((lam : EReal).toENNReal) = ENNReal.ofReal lam := rfl
    rw [htoE] at hdim
    have hnum_eq : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
      have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [← this, ENNReal.ofReal_natCast]
    rw [hnum_eq, ← ENNReal.ofReal_div_of_pos hlam_rpos] at hdim
    have hlt_real : ((n : ℝ) + 1) / lam < s :=
      (ENNReal.ofReal_lt_ofReal_iff hs).mp hdim
    have hlt_div : ((n : ℝ) + 1) / s < lam := by
      rw [div_lt_iff₀ hs]
      have h1 : (n : ℝ) + 1 < s * lam := (div_lt_iff₀ hlam_rpos).mp hlt_real
      linarith
    exact EReal.coe_lt_coe_iff.mpr hlt_div

/-- Only finitely many non-real algebraic numbers of degree at most `n` can satisfy
`‖(ξ : ℂ) - β‖ ≤ Ψ (naiveHeight β)` for some real `ξ`. -/
private lemma finite_nonreal_approximants (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ → ℝ)
    (hΨ : IsApproxFunc Ψ) (hT : HasGeomTailDecay n Ψ) :
    {β ∈ AlgebraicOfDegLe n | β.im ≠ 0 ∧ ∃ ξ : ℝ, ‖(ξ : ℂ) - β‖ ≤ Ψ (naiveHeight β)}.Finite := by
  obtain ⟨A, hA_pos, hA⟩ := hT
  have hΨ1_pos : 0 < Ψ 1 := hΨ.1 1 le_rfl
  set C1 : ℝ := A * Ψ 1 * (2 : ℝ) ^ (n + 1)
  have hC1_pos : 0 < C1 := by positivity
  have hc0_pos : 0 < complexSepConst n := complexSepConst_pos n
  set Hmax : ℝ := Real.sqrt (C1 / complexSepConst n)
  refine (finite_algebraicOfDegLe_height_le n Hmax).subset ?_
  intro β ⟨hβ, him, ξ, happrox⟩
  refine ⟨hβ, ?_⟩
  have hH_nat : 1 ≤ naiveHeight β := naiveHeight_pos hβ.1
  have hH1 : (1 : ℝ) ≤ (naiveHeight β : ℝ) := by exact_mod_cast hH_nat
  have hH_pos : (0 : ℝ) < (naiveHeight β : ℝ) := by linarith
  have hlow := lemma_2_5_complex_root_sep n hn β hβ him ξ
  have hupp := lemma_2_6_i_bound hΨ hA (naiveHeight β : ℝ) hH1
  have hineq : complexSepConst n * (naiveHeight β : ℝ) ^ (-((n : ℝ) - 1)) ≤
      C1 * (naiveHeight β : ℝ) ^ (-((n : ℝ) + 1)) :=
    hlow.trans (happrox.trans hupp)
  have hmul := mul_le_mul_of_nonneg_right hineq (Real.rpow_nonneg hH_pos.le ((n : ℝ) + 1))
  have hlhs : complexSepConst n * (naiveHeight β : ℝ) ^ (-((n : ℝ) - 1)) *
      (naiveHeight β : ℝ) ^ ((n : ℝ) + 1) = complexSepConst n * (naiveHeight β : ℝ) ^ (2 : ℕ) := by
    rw [mul_assoc, ← Real.rpow_add hH_pos]
    have hexp : -((n : ℝ) - 1) + ((n : ℝ) + 1) = (2 : ℝ) := by ring
    rw [hexp, Real.rpow_two]
  have hrhs : C1 * (naiveHeight β : ℝ) ^ (-((n : ℝ) + 1)) *
      (naiveHeight β : ℝ) ^ ((n : ℝ) + 1) = C1 := by
    rw [mul_assoc, ← Real.rpow_add hH_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hlhs, hrhs] at hmul
  have hsq : (naiveHeight β : ℝ) ^ 2 ≤ C1 / complexSepConst n := by
    rw [le_div_iff₀ hc0_pos]; linarith
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hH_pos.le] at this

/-- Every `ξ ∈ WStar n Ψ` lies in the union of closed balls `B(x, Ψ(2^r))` centered at real
algebraic numbers `x ∈ RealAlgDegLeH n (2^(r+1))` for some `r ≥ R`. -/
private lemma wStar_subset_dyadic_cover (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ → ℝ)
    (hΨ : IsApproxFunc Ψ) (hT : HasGeomTailDecay n Ψ) (R : ℕ) :
    WStar n Ψ ⊆ ⋃ (r : {r : ℕ // R ≤ r}) (x : RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))),
      Metric.closedBall x.1 (Ψ ((2 : ℝ) ^ r.1)) := by
  intro ξ hξ
  have hfin_nonreal := finite_nonreal_approximants n hn Ψ hΨ hT
  have hfin_small := finite_algebraicOfDegLe_height_le n ((2 : ℝ) ^ R)
  have hbad_fin : ({β ∈ AlgebraicOfDegLe n | β.im ≠ 0 ∧ ∃ ξ' : ℝ, ‖(ξ' : ℂ) - β‖ ≤ Ψ (naiveHeight β)} ∪
      {α ∈ AlgebraicOfDegLe n | (naiveHeight α : ℝ) ≤ (2 : ℝ) ^ R}).Finite :=
    hfin_nonreal.union hfin_small
  have hinf_good : ({α ∈ AlgebraicOfDegLe n | ‖(ξ : ℂ) - α‖ ≤ Ψ (naiveHeight α)} \
      ({β ∈ AlgebraicOfDegLe n | β.im ≠ 0 ∧ ∃ ξ' : ℝ, ‖(ξ' : ℂ) - β‖ ≤ Ψ (naiveHeight β)} ∪
       {α ∈ AlgebraicOfDegLe n | (naiveHeight α : ℝ) ≤ (2 : ℝ) ^ R})).Infinite :=
    hξ.sdiff hbad_fin
  obtain ⟨α, ⟨hα_alg, hα_app⟩, hα_not⟩ := hinf_good.nonempty
  have hα_im : α.im = 0 := by
    by_contra him
    exact hα_not (Or.inl ⟨hα_alg, him, ξ, hα_app⟩)
  have hH_gt : (2 : ℝ) ^ R < (naiveHeight α : ℝ) := by
    by_contra hle
    exact hα_not (Or.inr ⟨hα_alg, not_lt.mp hle⟩)
  have hH_ge1 : (1 : ℝ) ≤ (naiveHeight α : ℝ) := by exact_mod_cast naiveHeight_pos hα_alg.1
  set r : ℕ := Nat.floor (Real.log (naiveHeight α : ℝ) / Real.log 2)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2r_le : (2 : ℝ) ^ r ≤ (naiveHeight α : ℝ) := by
    have hfl : (r : ℝ) ≤ Real.log (naiveHeight α : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hH_ge1) hlog2.le)
    have h1 : (r : ℝ) * Real.log 2 ≤ Real.log (naiveHeight α : ℝ) :=
      (le_div_iff₀ hlog2).mp hfl
    have h2 : Real.log ((2 : ℝ) ^ r) ≤ Real.log (naiveHeight α : ℝ) := by
      rwa [Real.log_pow]
    exact (Real.log_le_log_iff (by positivity) (by linarith)).mp h2
  have hlt_2r1 : (naiveHeight α : ℝ) < (2 : ℝ) ^ (r + 1) := by
    have hfl : Real.log (naiveHeight α : ℝ) / Real.log 2 < (r : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h1 : Real.log (naiveHeight α : ℝ) < ((r : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp hfl
    have h2 : Real.log (naiveHeight α : ℝ) < Real.log ((2 : ℝ) ^ (r + 1)) := by
      rw [Real.log_pow]; push_cast; exact h1
    exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp h2
  have hR_le_r : R ≤ r := by
    by_contra hlt
    push Not at hlt
    have : r + 1 ≤ R := hlt
    have hpow : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ R :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
    linarith
  have hα_eq : (α.re : ℂ) = α := Complex.ext rfl (by simp [hα_im])
  have hx_mem : α.re ∈ RealAlgDegLeH n ((2 : ℝ) ^ (r + 1)) := by
    refine ⟨?_, ?_⟩
    · show (α.re : ℂ) ∈ AlgebraicOfDegLe n
      rwa [hα_eq]
    · rw [hα_eq]; exact hlt_2r1.le
  refine Set.mem_iUnion.mpr ⟨⟨r, hR_le_r⟩, Set.mem_iUnion.mpr ⟨⟨α.re, hx_mem⟩, ?_⟩⟩
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hnorm_eq : |ξ - α.re| = ‖(ξ : ℂ) - α‖ := by
    have hsub : (ξ : ℂ) - α = ((ξ - α.re : ℝ) : ℂ) := by
      conv_lhs => rw [← hα_eq]
      rw [Complex.ofReal_sub]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact hα_app.trans (hΨ.2 h2r_ge1 hH_ge1 h2r_le)

/-- **Proposition 5.1 (Hausdorff Dimension Upper Bound)** (manuscript p. 17–18):
for every `n ≥ 1` and every approximation function `Ψ` satisfying doubling and uniform geometric
tail decay, `dimH (WStar n Ψ) ≤ dimFormula n Ψ`. -/
theorem proposition_5_1_upper_bound (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ → ℝ)
    (hΨ : IsApproxFunc Ψ) (hD : HasDoubling Ψ) (hT : HasGeomTailDecay n Ψ) :
    dimH (WStar n Ψ) ≤ dimFormula n Ψ := by
  have _ := hD
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  have hs_pos_e : (0 : ℝ≥0∞) < s := lt_of_le_of_lt (bot_le) hs
  by_cases hstop : s = ⊤
  · rw [hstop]; exact le_top
  let s_nn : ℝ≥0 := s.toNNReal
  have hs_eq : (s_nn : ℝ≥0∞) = s := ENNReal.coe_toNNReal hstop
  rw [← hs_eq]
  apply dimH_le_of_hausdorffMeasure_ne_top
  suffices h0 : μH[(s_nn : ℝ)] (WStar n Ψ) = 0 by rw [h0]; exact ENNReal.zero_ne_top
  have hs_rpos : (0 : ℝ) < (s_nn : ℝ) := by
    have : (0 : ℝ≥0) < s_nn := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_zero, hs_eq]; exact hs_pos_e
    exact_mod_cast this
  have hdim_lt : dimFormula n Ψ < ENNReal.ofReal (s_nn : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, hs_eq]; exact hs
  have hdiv_lt : ((((n : ℝ) + 1) / (s_nn : ℝ) : ℝ) : EReal) < lowerOrder Ψ :=
    div_lt_lowerOrder_of_dimFormula_lt hΨ hT hs_rpos hdim_lt
  obtain ⟨t_e, ht_lo, ht_hi⟩ := exists_between hdiv_lt
  cases t_e with
  | bot => exact absurd ht_lo (not_lt_bot)
  | top => exact absurd ht_hi (not_top_lt)
  | coe t =>
    have ht_gt : ((n : ℝ) + 1) / (s_nn : ℝ) < t := EReal.coe_lt_coe_iff.mp ht_lo
    have ht_pos : 0 < t := lt_trans (by positivity) ht_gt
    set ε : ℝ := (s_nn : ℝ) * t - ((n : ℝ) + 1)
    have hε_pos : 0 < ε := by
      have : (n : ℝ) + 1 < t * (s_nn : ℝ) := (div_lt_iff₀ hs_rpos).mp ht_gt
      linarith
    have hev : ∀ᶠ H : ℝ in Filter.atTop,
        (t : EReal) < ((-Real.log (Ψ H) / Real.log H : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf ht_hi
    rw [Filter.eventually_atTop] at hev
    obtain ⟨H0, hH0⟩ := hev
    have hΨ_pow : ∀ H : ℝ, max H0 2 ≤ H → Ψ H ≤ H ^ (-t) := by
      intro H hH
      have hH2 : (2 : ℝ) ≤ H := le_trans (le_max_right _ _) hH
      have hH1 : (1 : ℝ) ≤ H := by linarith
      have hH_pos : 0 < H := by linarith
      have hlogH : 0 < Real.log H := Real.log_pos (by linarith)
      have hlt := EReal.coe_lt_coe_iff.mp (hH0 H (le_trans (le_max_left _ _) hH))
      have h1 : t * Real.log H < -Real.log (Ψ H) := (lt_div_iff₀ hlogH).mp hlt
      have h2 : Real.log (Ψ H) ≤ Real.log (H ^ (-t)) := by
        rw [Real.log_rpow hH_pos]; linarith
      exact (Real.log_le_log_iff (hΨ.1 H hH1) (Real.rpow_pos_of_pos hH_pos _)).mp h2
    obtain ⟨R0, hR0⟩ : ∃ R0 : ℕ, max H0 2 ≤ (2 : ℝ) ^ R0 := by
      have htend : Tendsto (fun R : ℕ => (2 : ℝ) ^ R) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      exact (htend.eventually (Filter.eventually_ge_atTop (max H0 2))).exists
    let ι : ℕ → Type := fun R =>
      Σ r : {r : ℕ // R ≤ r}, RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))
    have : ∀ R, Countable (ι R) := fun R => by
      have : ∀ r : {r : ℕ // R ≤ r}, Finite (RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))) := fun r =>
        Set.Finite.to_subtype <|
          (finite_algebraicOfDegLe_height_le n ((2 : ℝ) ^ (r.1 + 1))).preimage
            Complex.ofReal_injective.injOn
      exact inferInstance
    have hclosedBall_ediam : ∀ (x r : ℝ), 0 ≤ r →
        Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
      intro x r hr
      refine Metric.ediam_le fun y hy z hz => ?_
      rw [Metric.mem_closedBall] at hy hz
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by
        have := dist_triangle_right y z x
        linarith)
    let rad : ℕ → ℝ≥0∞ := fun R => ENNReal.ofReal (2 * ((2 : ℝ) ^ R) ^ (-t))
    have hrad_tendsto : Tendsto rad atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have htend_pow : Tendsto (fun R : ℕ => ((2 : ℝ) ^ R) ^ (-t)) atTop (nhds 0) := by
        have h1 : Tendsto (fun R : ℕ => (2 : ℝ) ^ R) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
        exact (tendsto_rpow_neg_atTop ht_pos).comp h1
      simpa using htend_pow.const_mul 2
    let cover : ∀ R : ℕ, ι R → Set ℝ := fun _ p =>
      Metric.closedBall p.2.1 (Ψ ((2 : ℝ) ^ p.1.1))
    have hdiam : ∀ᶠ R in atTop, ∀ p : ι R, Metric.ediam (cover R p) ≤ rad R := by
      filter_upwards [Filter.eventually_ge_atTop R0] with R hR p
      have h2r_ge : max H0 2 ≤ (2 : ℝ) ^ p.1.1 :=
        hR0.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hR.trans p.1.2))
      have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ p.1.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hΨ_le : Ψ ((2 : ℝ) ^ p.1.1) ≤ ((2 : ℝ) ^ R) ^ (-t) := by
        refine (hΨ_pow _ h2r_ge).trans ?_
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) p.1.2) (by linarith)
      calc Metric.ediam (Metric.closedBall p.2.1 (Ψ ((2 : ℝ) ^ p.1.1)))
          ≤ ENNReal.ofReal (2 * Ψ ((2 : ℝ) ^ p.1.1)) :=
            hclosedBall_ediam _ _ (hΨ.1 _ h2r_ge1).le
        _ ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ R) ^ (-t)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
    have hcov : ∀ᶠ R in atTop, WStar n Ψ ⊆ ⋃ p : ι R, cover R p := by
      filter_upwards with R ξ hξ
      have hmem := wStar_subset_dyadic_cover n hn Ψ hΨ hT R hξ
      rw [Set.mem_iUnion] at hmem
      obtain ⟨r, hmem⟩ := hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨x, hx⟩ := hmem
      exact Set.mem_iUnion.mpr ⟨⟨r, x⟩, hx⟩
    have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (s_nn : ℝ) (WStar n Ψ)
      rad hrad_tendsto cover hdiam hcov
    set C2 : ℝ := (n : ℝ) * (6 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (s_nn : ℝ)
    set q : ℝ := (2 : ℝ) ^ (-ε)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
    have htail_le : ∀ R : ℕ, R0 ≤ R →
        (∑' p : ι R, Metric.ediam (cover R p) ^ (s_nn : ℝ)) ≤
          ENNReal.ofReal (C2 * q ^ R / (1 - q)) := by
      intro R hR
      rw [ENNReal.tsum_sigma']
      have hinner : ∀ r : {r : ℕ // R ≤ r},
          (∑' x : RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1)),
            Metric.ediam (Metric.closedBall x.1 (Ψ ((2 : ℝ) ^ r.1))) ^ (s_nn : ℝ)) ≤
          ENNReal.ofReal (C2 * q ^ r.1) := by
        intro r
        have h2r_ge : max H0 2 ≤ (2 : ℝ) ^ r.1 :=
          hR0.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hR.trans r.2))
        have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have h2r1_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r.1 + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hΨ_le : Ψ ((2 : ℝ) ^ r.1) ≤ ((2 : ℝ) ^ r.1) ^ (-t) := hΨ_pow _ h2r_ge
        have hterm : ∀ x : RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1)),
            Metric.ediam (Metric.closedBall x.1 (Ψ ((2 : ℝ) ^ r.1))) ^ (s_nn : ℝ) ≤
              ENNReal.ofReal ((2 * ((2 : ℝ) ^ r.1) ^ (-t)) ^ (s_nn : ℝ)) := by
          intro x
          have h1 : Metric.ediam (Metric.closedBall x.1 (Ψ ((2 : ℝ) ^ r.1))) ≤
              ENNReal.ofReal (2 * ((2 : ℝ) ^ r.1) ^ (-t)) := by
            calc Metric.ediam (Metric.closedBall x.1 (Ψ ((2 : ℝ) ^ r.1)))
                ≤ ENNReal.ofReal (2 * Ψ ((2 : ℝ) ^ r.1)) :=
                  hclosedBall_ediam _ _ (hΨ.1 _ h2r_ge1).le
              _ ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ r.1) ^ (-t)) :=
                  ENNReal.ofReal_le_ofReal (by linarith)
          calc Metric.ediam (Metric.closedBall x.1 (Ψ ((2 : ℝ) ^ r.1))) ^ (s_nn : ℝ)
              ≤ (ENNReal.ofReal (2 * ((2 : ℝ) ^ r.1) ^ (-t))) ^ (s_nn : ℝ) :=
                ENNReal.rpow_le_rpow h1 hs_rpos.le
            _ = ENNReal.ofReal ((2 * ((2 : ℝ) ^ r.1) ^ (-t)) ^ (s_nn : ℝ)) :=
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hs_rpos.le
        have hfin : (RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))).Finite :=
          (finite_algebraicOfDegLe_height_le n ((2 : ℝ) ^ (r.1 + 1))).preimage
            Complex.ofReal_injective.injOn
        have hcard_le : ((RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))).ncard : ℝ) ≤
            (n : ℝ) * (6 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r.1 * (n + 1)) := by
          have := ncard_realAlgDegLeH_le n hn ((2 : ℝ) ^ (r.1 + 1)) h2r1_ge1
          have h3 : (3 * (2 : ℝ) ^ (r.1 + 1)) ^ (n + 1) =
              (6 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r.1 * (n + 1)) := by
            have : 3 * (2 : ℝ) ^ (r.1 + 1) = 6 * (2 : ℝ) ^ r.1 := by ring
            rw [this, mul_pow, ← pow_mul]
          rw [h3] at this; linarith
        calc (∑' x : RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1)),
                Metric.ediam (Metric.closedBall x.1 (Ψ ((2 : ℝ) ^ r.1))) ^ (s_nn : ℝ))
            ≤ ∑' _ : RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1)),
                ENNReal.ofReal ((2 * ((2 : ℝ) ^ r.1) ^ (-t)) ^ (s_nn : ℝ)) :=
              ENNReal.tsum_le_tsum hterm
          _ = ENNReal.ofReal (((RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))).ncard : ℝ) *
                (2 * ((2 : ℝ) ^ r.1) ^ (-t)) ^ (s_nn : ℝ)) := by
              rw [ENNReal.tsum_const, ENat.card_coe_set_eq]
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
              have hcard_eq : (RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))).encard =
                  ((RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))).ncard : ℕ∞) :=
                (Set.Finite.cast_ncard_eq hfin).symm
              simp [hcard_eq]
          _ ≤ ENNReal.ofReal (C2 * q ^ r.1) := by
              apply ENNReal.ofReal_le_ofReal
              calc ((RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1))).ncard : ℝ) *
                      (2 * ((2 : ℝ) ^ r.1) ^ (-t)) ^ (s_nn : ℝ)
                  ≤ ((n : ℝ) * (6 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (r.1 * (n + 1))) *
                      (2 * ((2 : ℝ) ^ r.1) ^ (-t)) ^ (s_nn : ℝ) :=
                    mul_le_mul_of_nonneg_right hcard_le (by positivity)
                _ = C2 * ((2 : ℝ) ^ (r.1 * (n + 1)) * (((2 : ℝ) ^ r.1) ^ (-t)) ^ (s_nn : ℝ)) := by
                    rw [Real.mul_rpow (by norm_num) (by positivity)]
                    simp only [C2]; ring
                _ = C2 * q ^ r.1 := by
                    congr 1
                    rw [← Real.rpow_natCast (2 : ℝ) (r.1 * (n + 1))]
                    rw [← Real.rpow_natCast (2 : ℝ) r.1]
                    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                    simp only [q, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    congr 1; push_cast; simp only [ε]; ring
      calc (∑' r : {r : ℕ // R ≤ r}, ∑' x : RealAlgDegLeH n ((2 : ℝ) ^ (r.1 + 1)),
              Metric.ediam (Metric.closedBall x.1 (Ψ ((2 : ℝ) ^ r.1))) ^ (s_nn : ℝ))
          ≤ ∑' r : {r : ℕ // R ≤ r}, ENNReal.ofReal (C2 * q ^ r.1) :=
            ENNReal.tsum_le_tsum hinner
        _ = ∑' k : ℕ, ENNReal.ofReal (C2 * q ^ (R + k)) := by
            let e : ℕ ≃ {r : ℕ // R ≤ r} :=
              { toFun := fun k => ⟨R + k, Nat.le_add_right R k⟩
                invFun := fun r => r.1 - R
                left_inv := fun k => Nat.add_sub_cancel_left R k
                right_inv := fun r => Subtype.ext (Nat.add_sub_of_le r.2) }
            exact (e.tsum_eq (fun r => ENNReal.ofReal (C2 * q ^ r.1))).symm
        _ = ENNReal.ofReal (∑' k : ℕ, C2 * q ^ (R + k)) := by
            have hsum : Summable (fun k : ℕ => C2 * q ^ (R + k)) := by
              have : (fun k : ℕ => C2 * q ^ (R + k)) = fun k => (C2 * q ^ R) * q ^ k := by
                ext k; rw [pow_add]; ring
              rw [this]
              exact (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _
            rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
        _ = ENNReal.ofReal (C2 * q ^ R / (1 - q)) := by
            congr 1
            have : (fun k : ℕ => C2 * q ^ (R + k)) = fun k => (C2 * q ^ R) * q ^ k := by
              ext k; rw [pow_add]; ring
            rw [this, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
            ring
    have hlim_zero : Tendsto (fun R : ℕ => ENNReal.ofReal (C2 * q ^ R / (1 - q))) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have : (fun R : ℕ => C2 * q ^ R / (1 - q)) = fun R => (C2 / (1 - q)) * q ^ R := by
        ext R; ring
      rw [this]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul (C2 / (1 - q))
    have hliminf_le : liminf (fun R : ℕ => ∑' p : ι R, Metric.ediam (cover R p) ^ (s_nn : ℝ)) atTop ≤ 0 := by
      calc liminf (fun R : ℕ => ∑' p : ι R, Metric.ediam (cover R p) ^ (s_nn : ℝ)) atTop
          ≤ liminf (fun R : ℕ => ENNReal.ofReal (C2 * q ^ R / (1 - q))) atTop :=
            liminf_le_liminf (by filter_upwards [Filter.eventually_ge_atTop R0] with R hR; exact htail_le R hR)
        _ = 0 := hlim_zero.liminf_eq
    exact le_antisymm (hle.trans hliminf_le) (bot_le)

/-- Immediate corollary of Proposition 5.1: `dimH (EStar n Ψ) ≤ dimFormula n Ψ`. -/
theorem dimH_eStar_le (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ → ℝ)
    (hΨ : IsApproxFunc Ψ) (hD : HasDoubling Ψ) (hT : HasGeomTailDecay n Ψ) :
    dimH (EStar n Ψ) ≤ dimFormula n Ψ :=
  (dimH_mono (fun _ hξ => hξ.1)).trans (proposition_5_1_upper_bound n hn Ψ hΨ hD hT)

/-! ## Section 5.2: Homogeneous Cantor Set & Mass Distribution Principle (Proposition 5.2) -/

/-- A finite path of length `k` through a tree with branching sequence `m : ℕ → ℕ`. -/
abbrev FinPath (m : ℕ → ℕ) (k : ℕ) : Type := ∀ j : Fin k, Fin (m j)

namespace FinPath

/-- Extend a path `p` of length `k` by a single step `i : Fin (m k)`. -/
def snoc {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) (i : Fin (m k)) : FinPath m (k + 1) :=
  fun j => if h : j.1 < k then p ⟨j.1, h⟩ else
    cast (congrArg (fun t => Fin (m t)) (by omega : k = j.1)) i

@[simp]
lemma snoc_castSucc {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) (i : Fin (m k)) (j : Fin k) :
    snoc p i j.castSucc = p j := by
  simp [snoc, j.2]

@[simp]
lemma snoc_last {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) (i : Fin (m k)) :
    snoc p i (Fin.last k) = i := by
  simp [snoc]

/-- Take the length-`k` prefix of an infinite path `α`. -/
def ofInf {m : ℕ → ℕ} (α : ∀ j, Fin (m j)) (k : ℕ) : FinPath m k :=
  fun j => α j.1

@[simp]
lemma snoc_ofInf {m : ℕ → ℕ} (α : ∀ j, Fin (m j)) (k : ℕ) :
    snoc (ofInf α k) (α k) = ofInf α (k + 1) := by
  funext j
  by_cases h : j.1 < k
  · simp [snoc, ofInf, h]
  · have hj_eq : j = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
    subst hj_eq
    simp [snoc, ofInf]

/-- Restrict a path of length `k` to a shorter prefix of length `l ≤ k`. -/
def take {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) (l : ℕ) (hl : l ≤ k) : FinPath m l :=
  fun j => p ⟨j.1, lt_of_lt_of_le j.2 hl⟩

@[simp]
lemma take_self {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) :
    take p k le_rfl = p := rfl

lemma take_snoc_of_le {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) (i : Fin (m k))
    {l : ℕ} (hl : l ≤ k) :
    take (snoc p i) l (hl.trans (Nat.le_succ k)) = take p l hl := by
  funext j
  simp [take, snoc, lt_of_lt_of_le j.2 hl]

lemma take_ofInf {m : ℕ → ℕ} (α : ∀ j, Fin (m j)) {k l : ℕ} (hl : l ≤ k) :
    take (ofInf α k) l hl = ofInf α l := rfl

lemma snoc_take_last {m : ℕ → ℕ} {k : ℕ} (p : FinPath m (k + 1)) :
    snoc (take p k (Nat.le_succ k)) (p (Fin.last k)) = p := by
  funext j
  by_cases hj : j.1 < k
  · simp [snoc, take, hj]
  · have hj_eq : j = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
    subst hj_eq
    simp [snoc]

end FinPath

/-- A recursive tree of closed intervals in `[0, 1]` with uniform level lengths `len k`,
branching numbers `m k ≥ 2`, and sibling separation `gap (k + 1)`. -/
structure HomogeneousCantorTree where
  /-- Branching number from level `k` to level `k + 1`. -/
  m : ℕ → ℕ
  /-- At least two children per interval at every level. -/
  hm : ∀ k, 2 ≤ m k
  /-- Left endpoint of the level-`k` interval indexed by `p`. -/
  leftPt : ∀ k, FinPath m k → ℝ
  /-- Common length of all level-`k` intervals. -/
  len : ℕ → ℝ
  /-- Level `0` has length `1`. -/
  len_zero : len 0 = 1
  /-- All interval lengths are strictly positive. -/
  len_pos : ∀ k, 0 < len k
  /-- Each child interval is contained in its parent interval. -/
  nesting : ∀ k (p : FinPath m k) (i : Fin (m k)),
    Set.Icc (leftPt (k + 1) (FinPath.snoc p i)) (leftPt (k + 1) (FinPath.snoc p i) + len (k + 1)) ⊆
    Set.Icc (leftPt k p) (leftPt k p + len k)
  /-- Minimum separation between distinct sibling intervals at level `k + 1`. -/
  gap : ℕ → ℝ
  /-- Distinct sibling intervals at level `k + 1` are separated by at least `gap (k + 1)`. -/
  gap_sep : ∀ k (p : FinPath m k) (i j : Fin (m k)), i ≠ j →
    ∀ x ∈ Set.Icc (leftPt (k + 1) (FinPath.snoc p i)) (leftPt (k + 1) (FinPath.snoc p i) + len (k + 1)),
    ∀ y ∈ Set.Icc (leftPt (k + 1) (FinPath.snoc p j)) (leftPt (k + 1) (FinPath.snoc p j) + len (k + 1)),
    gap (k + 1) ≤ |x - y|

namespace HomogeneousCantorTree

/-- The closed interval `I_k(p)` at level `k` indexed by path `p`. -/
def interval (T : HomogeneousCantorTree) (k : ℕ) (p : FinPath T.m k) : Set ℝ :=
  Set.Icc (T.leftPt k p) (T.leftPt k p + T.len k)

/-- The level-`k` union `⋃ p, I_k(p)`. -/
def level (T : HomogeneousCantorTree) (k : ℕ) : Set ℝ :=
  ⋃ p : FinPath T.m k, T.interval k p

/-- The limit Cantor set `K := ⋂ k, ⋃ p, I_k(p)`. -/
def cantorSet (T : HomogeneousCantorTree) : Set ℝ :=
  ⋂ k, T.level k

lemma interval_nonempty (T : HomogeneousCantorTree) (k : ℕ) (p : FinPath T.m k) :
    (T.interval k p).Nonempty :=
  ⟨T.leftPt k p, Set.left_mem_Icc.mpr (by linarith [T.len_pos k])⟩

lemma interval_isCompact (T : HomogeneousCantorTree) (k : ℕ) (p : FinPath T.m k) :
    IsCompact (T.interval k p) := isCompact_Icc

lemma interval_isClosed (T : HomogeneousCantorTree) (k : ℕ) (p : FinPath T.m k) :
    IsClosed (T.interval k p) := isClosed_Icc

lemma interval_subset_of_le (T : HomogeneousCantorTree) {l k : ℕ} (hlk : l ≤ k)
    (p : FinPath T.m k) :
    T.interval k p ⊆ T.interval l (FinPath.take p l hlk) := by
  induction k with
  | zero =>
    have : l = 0 := Nat.eq_zero_of_le_zero hlk
    subst this; exact Set.Subset.rfl
  | succ k ih =>
    by_cases h : l = k + 1
    · subst h; exact Set.Subset.rfl
    · have hlk' : l ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hlk h)
      let pk : FinPath T.m k := FinPath.take p k (Nat.le_succ k)
      calc T.interval (k + 1) p
          = T.interval (k + 1) (FinPath.snoc pk (p (Fin.last k))) := by
            rw [FinPath.snoc_take_last]
        _ ⊆ T.interval k pk := T.nesting k pk (p (Fin.last k))
        _ ⊆ T.interval l (FinPath.take pk l hlk') := ih hlk' pk
        _ = T.interval l (FinPath.take p l hlk) := rfl

lemma level_antitone (T : HomogeneousCantorTree) : Antitone T.level := by
  intro l k hlk x hx
  rw [level, Set.mem_iUnion] at hx ⊢
  obtain ⟨p, hp⟩ := hx
  exact ⟨FinPath.take p l hlk, T.interval_subset_of_le hlk p hp⟩

lemma level_isCompact (T : HomogeneousCantorTree) (k : ℕ) : IsCompact (T.level k) := by
  have : Finite (FinPath T.m k) := inferInstance
  exact isCompact_iUnion (fun p => T.interval_isCompact k p)

lemma level_nonempty (T : HomogeneousCantorTree) (k : ℕ) : (T.level k).Nonempty := by
  let p : FinPath T.m k := fun j => ⟨0, by have := T.hm j; omega⟩
  obtain ⟨x, hx⟩ := T.interval_nonempty k p
  exact ⟨x, Set.mem_iUnion.mpr ⟨p, hx⟩⟩

/-- The Cantor set `K` is compact. -/
theorem cantorSet_isCompact (T : HomogeneousCantorTree) : IsCompact T.cantorSet :=
  IsCompact.of_isClosed_subset (T.level_isCompact 0)
    (isClosed_iInter (fun k => (T.level_isCompact k).isClosed))
    (Set.iInter_subset _ 0)

/-- The Cantor set `K` is nonempty. -/
theorem cantorSet_nonempty (T : HomogeneousCantorTree) : T.cantorSet.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T.level (fun k => T.level_antitone (Nat.le_succ k)) T.level_nonempty
    (T.level_isCompact 0) (fun k => (T.level_isCompact k).isClosed)

/-- Global separation: if `gap` is antitone on `1 ≤ j ≤ k`, any two points in distinct level-`k`
intervals are separated by at least `gap k`. -/
lemma global_sep (T : HomogeneousCantorTree) {k : ℕ} (_hk : 1 ≤ k)
    (hgap_anti : ∀ j, 1 ≤ j → j < k → T.gap k ≤ T.gap j)
    {p q : FinPath T.m k} (hpq : p ≠ q)
    {x y : ℝ} (hx : x ∈ T.interval k p) (hy : y ∈ T.interval k q) :
    T.gap k ≤ |x - y| := by
  have hex : ∃ j : Fin k, p j ≠ q j := by
    by_contra hall; push Not at hall; exact hpq (funext hall)
  classical
  have hex_nat : ∃ m : ℕ, ∃ hm : m < k, p ⟨m, hm⟩ ≠ q ⟨m, hm⟩ := by
    obtain ⟨j, hj⟩ := hex; exact ⟨j.1, j.2, hj⟩
  let j0 : ℕ := Nat.find hex_nat
  have hj0_spec := Nat.find_spec hex_nat
  obtain ⟨hj0_lt, hne⟩ := hj0_spec
  have hagree : FinPath.take p j0 hj0_lt.le = FinPath.take q j0 hj0_lt.le := by
    funext i
    by_contra h
    exact Nat.find_min hex_nat i.2 ⟨lt_trans i.2 hj0_lt, h⟩
  let r : FinPath T.m j0 := FinPath.take p j0 hj0_lt.le
  have hpx : FinPath.snoc r (p ⟨j0, hj0_lt⟩) = FinPath.take p (j0 + 1) hj0_lt := by
    funext i
    by_cases hi : i.1 < j0
    · simp [FinPath.snoc, r, FinPath.take, hi]
    · have hi_eq : i = Fin.last j0 := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi_eq; simp [FinPath.snoc, FinPath.take]
  have hqy : FinPath.snoc r (q ⟨j0, hj0_lt⟩) = FinPath.take q (j0 + 1) hj0_lt := by
    funext i
    by_cases hi : i.1 < j0
    · simp [FinPath.snoc, r, hagree, FinPath.take, hi]
    · have hi_eq : i = Fin.last j0 := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi_eq; simp [FinPath.snoc, FinPath.take]
  have hx' : x ∈ T.interval (j0 + 1) (FinPath.snoc r (p ⟨j0, hj0_lt⟩)) := by
    rw [hpx]; exact T.interval_subset_of_le hj0_lt p hx
  have hy' : y ∈ T.interval (j0 + 1) (FinPath.snoc r (q ⟨j0, hj0_lt⟩)) := by
    rw [hqy]; exact T.interval_subset_of_le hj0_lt q hy
  have hsep := T.gap_sep j0 r (p ⟨j0, hj0_lt⟩) (q ⟨j0, hj0_lt⟩) hne x hx' y hy'
  by_cases hlast : j0 + 1 = k
  · rwa [hlast] at hsep
  · exact (hgap_anti (j0 + 1) (Nat.succ_pos j0) (lt_of_le_of_ne hj0_lt hlast)).trans hsep

/-- The coding map `Φ : (∀ j, Fin (T.m j)) → ℝ` sending an infinite path `α` to a point
in `⋂ k, I_k(ofInf α k)`. -/
noncomputable def codeMap (T : HomogeneousCantorTree) (α : ∀ j, Fin (T.m j)) : ℝ :=
  (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => T.interval k (FinPath.ofInf α k))
    (fun k => by
      have h := T.nesting k (FinPath.ofInf α k) (α k)
      rwa [FinPath.snoc_ofInf] at h)
    (fun k => T.interval_nonempty k (FinPath.ofInf α k))
    (T.interval_isCompact 0 (FinPath.ofInf α 0))
    (fun k => T.interval_isClosed k (FinPath.ofInf α k))).choose

lemma codeMap_mem_interval (T : HomogeneousCantorTree) (α : ∀ j, Fin (T.m j)) (k : ℕ) :
    T.codeMap α ∈ T.interval k (FinPath.ofInf α k) :=
  Set.mem_iInter.mp (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => T.interval k (FinPath.ofInf α k))
    (fun k => by
      have h := T.nesting k (FinPath.ofInf α k) (α k)
      rwa [FinPath.snoc_ofInf] at h)
    (fun k => T.interval_nonempty k (FinPath.ofInf α k))
    (T.interval_isCompact 0 (FinPath.ofInf α 0))
    (fun k => T.interval_isClosed k (FinPath.ofInf α k))).choose_spec k

lemma codeMap_mem_cantorSet (T : HomogeneousCantorTree) (α : ∀ j, Fin (T.m j)) :
    T.codeMap α ∈ T.cantorSet := by
  rw [cantorSet, Set.mem_iInter]
  intro k
  exact Set.mem_iUnion.mpr ⟨FinPath.ofInf α k, T.codeMap_mem_interval α k⟩

lemma codeMap_continuous (T : HomogeneousCantorTree) (hlen_zero : Tendsto T.len atTop (nhds 0)) :
    Continuous T.codeMap := by
  rw [continuous_iff_continuousAt]
  intro α
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlen_zero ε hε
  have hlen_lt : T.len k < ε := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (T.len_pos k)] at this
    exact this
  let U : Set (∀ j, Fin (T.m j)) :=
    (Finset.range k : Set ℕ).pi (fun j => {α j})
  have hU_open : IsOpen U :=
    isOpen_set_pi (Finset.finite_toSet _) (fun j _ => isOpen_discrete _)
  have hα_U : α ∈ U := fun j _ => Set.mem_singleton _
  filter_upwards [hU_open.mem_nhds hα_U] with β hβ
  have hpref : FinPath.ofInf β k = FinPath.ofInf α k := by
    funext j
    have : β j.1 ∈ ({α j.1} : Set (Fin (T.m j.1))) :=
      hβ j.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2))
    exact Set.mem_singleton_iff.mp this
  have hα_mem := T.codeMap_mem_interval α k
  have hβ_mem := T.codeMap_mem_interval β k
  rw [hpref] at hβ_mem
  rw [Real.dist_eq]
  have habs : |T.codeMap β - T.codeMap α| ≤ T.len k := by
    rw [abs_le]
    exact ⟨by linarith [hβ_mem.1, hα_mem.2], by linarith [hβ_mem.2, hα_mem.1]⟩
  exact lt_of_le_of_lt habs hlen_lt

lemma codeMap_mem_interval_iff (T : HomogeneousCantorTree) {k : ℕ} (hk : 1 ≤ k)
    (hgap_pos : 0 < T.gap k)
    (hgap_anti : ∀ j, 1 ≤ j → j < k → T.gap k ≤ T.gap j)
    (α : ∀ j, Fin (T.m j)) (p : FinPath T.m k) :
    T.codeMap α ∈ T.interval k p ↔ FinPath.ofInf α k = p := by
  constructor
  · intro hmem
    by_contra hne
    have hsep := T.global_sep hk hgap_anti hne (T.codeMap_mem_interval α k) hmem
    simp only [sub_self, abs_zero] at hsep
    linarith
  · intro heq
    rw [← heq]
    exact T.codeMap_mem_interval α k

end HomogeneousCantorTree

/-- Uniform probability measure on a finite type `Fin m`. -/
noncomputable def uniformFinMeasure (m : ℕ) : Measure (Fin m) :=
  (m : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_uniformFinMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (uniformFinMeasure m) := by
  constructor
  simp [uniformFinMeasure, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENNReal.inv_mul_cancel (by exact_mod_cast hm.ne' : (m : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top m)]

/-- Uniform product measure pushed forward along `T.codeMap`. -/
noncomputable def cantorMeasure (T : HomogeneousCantorTree) : Measure ℝ :=
  Measure.map T.codeMap (Measure.infinitePi (fun j => uniformFinMeasure (T.m j)))

private lemma cantorMeasure_cantorSet (T : HomogeneousCantorTree)
    (hlen_zero : Tendsto T.len atTop (nhds 0)) :
    cantorMeasure T T.cantorSet = 1 := by
  have : ∀ j, IsProbabilityMeasure (uniformFinMeasure (T.m j)) :=
    fun j => isProbabilityMeasure_uniformFinMeasure (by have := T.hm j; omega)
  have hmeas : Measurable T.codeMap := (T.codeMap_continuous hlen_zero).measurable
  have hpre : T.codeMap ⁻¹' T.cantorSet = Set.univ := by
    ext α; simp [T.codeMap_mem_cantorSet α]
  rw [cantorMeasure, Measure.map_apply hmeas T.cantorSet_isCompact.isClosed.measurableSet, hpre,
    measure_univ]

private lemma cantorMeasure_interval (T : HomogeneousCantorTree)
    (hlen_zero : Tendsto T.len atTop (nhds 0))
    {k : ℕ} (hk : 1 ≤ k) (hgap_pos : 0 < T.gap k)
    (hgap_anti : ∀ j, 1 ≤ j → j < k → T.gap k ≤ T.gap j)
    (p : FinPath T.m k) :
    cantorMeasure T (T.interval k p) = ∏ j ∈ Finset.range k, ((T.m j : ℝ≥0∞)⁻¹) := by
  have : ∀ j, IsProbabilityMeasure (uniformFinMeasure (T.m j)) :=
    fun j => isProbabilityMeasure_uniformFinMeasure (by have := T.hm j; omega)
  have hmeas : Measurable T.codeMap := (T.codeMap_continuous hlen_zero).measurable
  let cyl : Set (∀ j, Fin (T.m j)) :=
    (Finset.range k : Set ℕ).pi (fun j => if h : j < k then {p ⟨j, h⟩} else Set.univ)
  have hpre : T.codeMap ⁻¹' T.interval k p = cyl := by
    ext α
    rw [Set.mem_preimage, T.codeMap_mem_interval_iff hk hgap_pos hgap_anti α p]
    constructor
    · intro heq j hj
      have hjk : j < k := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      simp only [hjk, ↓reduceDIte, Set.mem_singleton_iff]
      exact congrFun heq ⟨j, hjk⟩
    · intro hmem
      funext j
      have := hmem j.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2))
      simpa only [FinPath.ofInf, j.2, ↓reduceDIte, Set.mem_singleton_iff] using this
  have hms : MeasurableSet (T.interval k p) := isClosed_Icc.measurableSet
  rw [cantorMeasure, Measure.map_apply hmeas hms, hpre]
  rw [Measure.infinitePi_pi _ (fun j _ => by
    by_cases h : j < k <;> simp [h])]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  simp [hjk, uniformFinMeasure]

private lemma cantorMeasure_interval_eq_ofReal (T : HomogeneousCantorTree)
    (hlen_zero : Tendsto T.len atTop (nhds 0))
    {k : ℕ} (hk : 1 ≤ k) (hgap_pos : 0 < T.gap k)
    (hgap_anti : ∀ j, 1 ≤ j → j < k → T.gap k ≤ T.gap j)
    (p : FinPath T.m k) :
    cantorMeasure T (T.interval k p) =
      ENNReal.ofReal ((∏ j ∈ Finset.range k, (T.m j : ℝ))⁻¹) := by
  rw [cantorMeasure_interval T hlen_zero hk hgap_pos hgap_anti p]
  have hpos : ∀ j, (0 : ℝ) < (T.m j : ℝ) := fun j => by
    have := T.hm j; exact_mod_cast (by omega : 0 < T.m j)
  rw [← Finset.prod_inv_distrib]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (inv_pos.mpr (hpos j)).le)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_inv_of_pos (hpos j), ENNReal.ofReal_natCast]

private lemma cantorMeasure_interval_zero (T : HomogeneousCantorTree)
    (hlen_zero : Tendsto T.len atTop (nhds 0)) (p : FinPath T.m 0) :
    cantorMeasure T (T.interval 0 p) = 1 := by
  have : ∀ j, IsProbabilityMeasure (uniformFinMeasure (T.m j)) :=
    fun j => isProbabilityMeasure_uniformFinMeasure (by have := T.hm j; omega)
  have hmeas : Measurable T.codeMap := (T.codeMap_continuous hlen_zero).measurable
  have hpre : T.codeMap ⁻¹' T.interval 0 p = Set.univ := by
    ext α
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    have heq : FinPath.ofInf α 0 = p := funext fun j => Fin.elim0 j
    rw [← heq]
    exact T.codeMap_mem_interval α 0
  have hms : MeasurableSet (T.interval 0 p) := isClosed_Icc.measurableSet
  rw [cantorMeasure, Measure.map_apply hmeas hms, hpre, measure_univ]

private lemma card_separated_bound {α : Type*} (S : Finset α) (x : α → ℝ) {g r : ℝ}
    (hg : 0 < g) (hr : 0 ≤ r)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g ≤ |x i - x j|)
    (hdiam : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ r) :
    (S.card : ℝ) * g ≤ r + g := by
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    set lo : ℝ := S.inf' ⟨a, ha⟩ x
    set hi : ℝ := S.sup' ⟨a, ha⟩ x
    have hdiff : hi - lo ≤ r := by
      have ⟨i_hi, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' ⟨a, ha⟩ x
      have ⟨i_lo, lo_mem, lo_eq⟩ := Finset.exists_mem_eq_inf' ⟨a, ha⟩ x
      calc hi - lo = x i_hi - x i_lo := by dsimp only [hi, lo]; rw [hi_eq, lo_eq]
        _ ≤ |x i_hi - x i_lo| := le_abs_self _
        _ ≤ r := hdiam i_hi hi_mem i_lo lo_mem
    have hdisj : Set.PairwiseDisjoint (S : Set α) (fun i => Set.Ico (x i) (x i + g)) := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_iff]
      intro z ⟨hzi, hzj⟩
      have h := hsep i hi j hj hij
      rcases le_or_gt (x i) (x j) with hle | hgt
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h; linarith [hzi.2, hzj.1]
      · rw [abs_of_pos (sub_pos.mpr hgt)] at h; linarith [hzj.2, hzi.1]
    have hsub : (⋃ i ∈ S, Set.Ico (x i) (x i + g)) ⊆ Set.Ico lo (hi + g) := by
      intro z hz
      rw [Set.mem_iUnion₂] at hz
      obtain ⟨i, hi_mem, hzi⟩ := hz
      exact ⟨(Finset.inf'_le x hi_mem).trans hzi.1,
        lt_of_lt_of_le hzi.2 (by linarith [Finset.le_sup' x hi_mem])⟩
    have hvol : ∑ i ∈ S, volume (Set.Ico (x i) (x i + g)) ≤ volume (Set.Ico lo (hi + g)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
      exact measure_mono hsub
    simp only [Real.volume_Ico, add_sub_cancel_left] at hvol
    rw [Finset.sum_const, nsmul_eq_mul] at hvol
    have hvol_real : (S.card : ℝ) * g ≤ hi + g - lo := by
      have h1 : ENNReal.ofReal ((S.card : ℝ) * g) ≤ ENNReal.ofReal (hi + g - lo) := by
        simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hvol
      exact (ENNReal.ofReal_le_ofReal_iff (by
        have : lo ≤ hi := (Finset.inf'_le x ha).trans (Finset.le_sup' x ha)
        linarith)).mp h1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp; linarith

/-- **Proposition 5.2 (Mass Distribution Principle for Homogeneous Cantor Sets)**
(manuscript p. 18–19): under the geometric spacing, branching, and growth conditions on a
`HomogeneousCantorTree`, `dimFormula n Ψ ≤ dimH T.cantorSet`. -/
theorem proposition_5_2_cantor_dimH_ge (T : HomogeneousCantorTree) (n : ℕ) (hn : 1 ≤ n)
    (Ψ : ℝ → ℝ) (hΨ : IsApproxFunc Ψ) (H : ℕ → ℝ) (c1' c2 κ : ℝ)
    (hc1' : 0 < c1') (hc2 : 0 < c2) (hκ : 0 < κ)
    (hlen : ∀ k, 1 ≤ k → T.len k = κ * Ψ (H k))
    (hgap : ∀ k, 1 ≤ k → T.gap k = (c2 / 2) * (H k) ^ (-((n : ℝ) + 1)))
    (hgap_lt_len : ∀ k, 1 ≤ k → T.gap k < T.len (k - 1))
    (hlen_lt_gap : ∀ k, 1 ≤ k → T.len k < T.gap k)
    (hm_ge : ∀ k, 1 ≤ k → (1 / 4) * c1' * (H k) ^ (n + 1) * T.len (k - 1) ≤ (T.m (k - 1) : ℝ))
    (hH_growth : ∀ k, 2 ≤ k → (T.len (k - 1)) ^ (-(k : ℝ)) ≤ H k)
    (hlim : Filter.Tendsto (fun k => ((-Real.log (Ψ (H k)) / Real.log (H k) : ℝ) : EReal))
      Filter.atTop (nhds (lowerOrder Ψ)))
    (hH_top : Filter.Tendsto H Filter.atTop Filter.atTop) :
    dimFormula n Ψ ≤ dimH T.cantorSet := by
  have _ := hΨ; have _ := hn
  -- Step 1: length tends to 0, and len / gap are strictly decreasing.
  have hlen_zero : Tendsto T.len atTop (nhds 0) := by
    refine squeeze_zero' (g := fun k => (c2 / 2) * (H k) ^ (-((n : ℝ) + 1)))
      (Filter.Eventually.of_forall fun k => (T.len_pos k).le) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have h := hlen_lt_gap k hk
      rw [hgap k hk] at h
      exact h.le
    · have h1 : Tendsto (fun k => (H k) ^ (-((n : ℝ) + 1))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (n : ℝ) + 1)).comp hH_top
      simpa using h1.const_mul (c2 / 2)
  have hgap_pos : ∀ k, 1 ≤ k → 0 < T.gap k := fun k hk =>
    lt_trans (T.len_pos k) (hlen_lt_gap k hk)
  have hlen_strictAnti : ∀ k, T.len (k + 1) < T.len k := fun k =>
    lt_trans (hlen_lt_gap (k + 1) (Nat.succ_pos k)) (hgap_lt_len (k + 1) (Nat.succ_pos k))
  have hgap_strictAnti : ∀ k, 1 ≤ k → T.gap (k + 1) < T.gap k := fun k hk =>
    lt_trans (hgap_lt_len (k + 1) (Nat.succ_pos k)) (hlen_lt_gap k hk)
  have hgap_anti : ∀ k j, 1 ≤ j → j < k → T.gap k ≤ T.gap j := by
    intro k j hj hjk
    have hstep : ∀ d : ℕ, T.gap (j + d) ≤ T.gap j := by
      intro d
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have : j + (d + 1) = (j + d) + 1 := by omega
        rw [this]
        exact (hgap_strictAnti (j + d) (by omega)).le.trans ih
    have hk_eq : k = j + (k - j) := by omega
    rw [hk_eq]
    exact hstep (k - j)
  -- Step 2: reduce to showing s ≤ dimH K for every s : ℝ≥0 with 0 < s < dimFormula n Ψ.
  refine le_of_forall_lt_imp_le_of_dense fun s_e hs_e => ?_
  by_cases hs0 : s_e = 0
  · rw [hs0]; exact bot_le
  have hstop : s_e ≠ ⊤ := ne_top_of_lt hs_e
  let s_nn : ℝ≥0 := s_e.toNNReal
  have hs_eq : (s_nn : ℝ≥0∞) = s_e := ENNReal.coe_toNNReal hstop
  rw [← hs_eq] at hs_e ⊢
  set s : ℝ := (s_nn : ℝ)
  have hs_pos : 0 < s := by
    have : (0 : ℝ≥0) < s_nn := pos_iff_ne_zero.mpr (by
      intro h; apply hs0; rw [← hs_eq, h, ENNReal.coe_zero])
    exact_mod_cast this
  -- Step 3: show lowerOrder Ψ = (lam : EReal) with n + 1 ≤ lam and s < (n + 1) / lam ≤ 1.
  have hlam_ge : (((n : ℝ) + 1 : ℝ) : EReal) ≤ lowerOrder Ψ := by
    have hH2 : ∀ᶠ k in atTop, 2 ≤ H k := hH_top.eventually (Filter.eventually_ge_atTop 2)
    have hlow_ev : ∀ᶠ k in atTop,
        (((n : ℝ) + 1 + Real.log (2 * κ / c2) / Real.log (H k) : ℝ) : EReal) ≤
          ((-Real.log (Ψ (H k)) / Real.log (H k) : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop 1, hH2] with k hk hHk
      apply EReal.coe_le_coe_iff.mpr
      have hH_pos : 0 < H k := by linarith
      have hH1 : 1 ≤ H k := by linarith
      have hlogH : 0 < Real.log (H k) := Real.log_pos (by linarith)
      have hlt := hlen_lt_gap k hk
      rw [hlen k hk, hgap k hk] at hlt
      have hΨ_lt : Ψ (H k) < (c2 / (2 * κ)) * (H k) ^ (-((n : ℝ) + 1)) := by
        have : κ * Ψ (H k) < κ * ((c2 / (2 * κ)) * (H k) ^ (-((n : ℝ) + 1))) := by
          convert hlt using 1; field_simp
        exact lt_of_mul_lt_mul_left this hκ.le
      have hlog_le : Real.log (Ψ (H k)) ≤
          Real.log (c2 / (2 * κ)) - ((n : ℝ) + 1) * Real.log (H k) := by
        have h1 := Real.log_le_log (hΨ.1 (H k) hH1) hΨ_lt.le
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hH_pos _).ne',
          Real.log_rpow hH_pos] at h1
        linarith
      have hlog_inv : Real.log (2 * κ / c2) = -Real.log (c2 / (2 * κ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      have : ((n : ℝ) + 1) + (-Real.log (c2 / (2 * κ))) / Real.log (H k) =
          (((n : ℝ) + 1) * Real.log (H k) - Real.log (c2 / (2 * κ))) / Real.log (H k) := by
        field_simp; ring
      rw [this, div_le_div_iff_of_pos_right hlogH]
      linarith
    have hlogH_top : Tendsto (fun k => Real.log (H k)) atTop atTop :=
      Real.tendsto_log_atTop.comp hH_top
    have hrhs_tend : Tendsto (fun k => (((n : ℝ) + 1 + Real.log (2 * κ / c2) / Real.log (H k) : ℝ) : EReal))
        atTop (nhds (((n : ℝ) + 1 : ℝ) : EReal)) := by
      apply EReal.continuous_coe_iff.mpr continuous_id |>.tendsto _ |>.comp
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogH_top)
    exact le_of_tendsto_of_tendsto hrhs_tend hlim hlow_ev
  cases hlam_eq : lowerOrder Ψ with
  | bot =>
    rw [hlam_eq] at hlam_ge
    exact absurd hlam_ge (not_le_of_gt (EReal.bot_lt_coe _))
  | top =>
    rw [dimFormula, hlam_eq] at hs_e
    simp at hs_e
  | coe lam =>
    rw [hlam_eq] at hlam_ge
    have hlam_ge_r : (n : ℝ) + 1 ≤ lam := EReal.coe_le_coe_iff.mp hlam_ge
    have hlam_pos : 0 < lam := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs_lt_div : s < ((n : ℝ) + 1) / lam := by
      rw [dimFormula, hlam_eq] at hs_e
      have hnum_eq : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
        have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [← this, ENNReal.ofReal_natCast]
      have htoE : ((lam : EReal).toENNReal) = ENNReal.ofReal lam := rfl
      rw [hnum_eq, htoE, ← ENNReal.ofReal_div_of_pos hlam_pos, ← ENNReal.ofReal_coe_nnreal] at hs_e
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hs_e
    have hs_lt_one : s < 1 := lt_of_lt_of_le hs_lt_div (by
      rw [div_le_one hlam_pos]; exact hlam_ge_r)
    have hslam_lt : s * lam < (n : ℝ) + 1 := (lt_div_iff₀ hlam_pos).mp hs_lt_div
    set δ : ℝ := ((n : ℝ) + 1) - s * lam
    have hδ_pos : 0 < δ := by linarith
    -- Step 4: choose threshold k0 ≥ 2 for the asymptotic bound on Ψ(H k) and 1/k ≤ δ/(2).
    have hev_lam : ∀ᶠ k in atTop,
        ((-Real.log (Ψ (H k)) / Real.log (H k) : ℝ) : EReal) <
          ((lam + δ / (2 * s) : ℝ) : EReal) :=
      hlim.eventually (Iio_mem_nhds (by
        rw [hlam_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith [div_pos hδ_pos (by linarith : 0 < 2 * s)])))
    have hev_H2 : ∀ᶠ k in atTop, 2 ≤ H k := hH_top.eventually (Filter.eventually_ge_atTop 2)
    have hev_inv : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / (k : ℝ) ≤ δ / 2 := by
      have ht : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
    have hev_all : ∀ᶠ k in atTop, 2 ≤ k ∧ 2 ≤ H k ∧ (1 : ℝ) / (k : ℝ) ≤ δ / 2 ∧
        -Real.log (Ψ (H k)) / Real.log (H k) < lam + δ / (2 * s) := by
      filter_upwards [Filter.eventually_ge_atTop 2, hev_H2, hev_inv, hev_lam] with k hk hHk hi hl
      exact ⟨hk, hHk, hi, EReal.coe_lt_coe_iff.mp hl⟩
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hev_all
    -- Key single-level bound: for all k ≥ k0, μ(I_k(p)) ≤ C1 * (len k)^s.
    set C1 : ℝ := (4 / c1') * κ ^ (-s)
    have hC1_pos : 0 < C1 := by positivity
    have hsingle : ∀ k, k0 ≤ k → ∀ p : FinPath T.m k,
        cantorMeasure T (T.interval k p) ≤ ENNReal.ofReal (C1 * (T.len k) ^ s) := by
      intro k hk p
      obtain ⟨hk2, hHk2, hinv_k, hlog_k⟩ := hk0 k hk
      have hk1 : 1 ≤ k := by omega
      have hH_pos : 0 < H k := by linarith
      have hH1 : 1 ≤ H k := by linarith
      have hlogH : 0 < Real.log (H k) := Real.log_pos (by linarith)
      have hΨ_lb : (H k) ^ (-(lam + δ / (2 * s))) ≤ Ψ (H k) := by
        have h1 : -Real.log (Ψ (H k)) < (lam + δ / (2 * s)) * Real.log (H k) :=
          (div_lt_iff₀ hlogH).mp hlog_k
        have h2 : Real.log ((H k) ^ (-(lam + δ / (2 * s)))) ≤ Real.log (Ψ (H k)) := by
          rw [Real.log_rpow hH_pos]; linarith
        exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hH_pos _) (hΨ.1 (H k) hH1)).mp h2
      have hlen_lb : κ ^ s * (H k) ^ (-(s * (lam + δ / (2 * s)))) ≤ (T.len k) ^ s := by
        rw [hlen k hk1, Real.mul_rpow hκ.le (hΨ.1 (H k) hH1).le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (H k) ^ (-(s * (lam + δ / (2 * s))))
            = ((H k) ^ (-(lam + δ / (2 * s)))) ^ s := by
              rw [← Real.rpow_mul hH_pos.le]; congr 1; ring
          _ ≤ (Ψ (H k)) ^ s :=
              Real.rpow_le_rpow (Real.rpow_pos_of_pos hH_pos _).le hΨ_lb hs_pos.le
      have hlen_prev_inv : (T.len (k - 1))⁻¹ ≤ (H k) ^ ((1 : ℝ) / (k : ℝ)) := by
        have hg := hH_growth k hk2
        have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (T.len_pos (k - 1)).le _) hg
          (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
        rw [← Real.rpow_mul (T.len_pos (k - 1)).le] at h1
        have hexp : -(k : ℝ) * ((1 : ℝ) / (k : ℝ)) = -1 := by field_simp
        rw [hexp, Real.rpow_neg_one] at h1
        exact h1
      have hprod_ge : (T.m (k - 1) : ℝ) ≤ ∏ j ∈ Finset.range k, (T.m j : ℝ) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        have hprev_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range (k - 1), (T.m j : ℝ) := by
          have hall : ∀ d : ℕ, (1 : ℝ) ≤ ∏ j ∈ Finset.range d, (T.m j : ℝ) := fun d => by
            induction d with
            | zero => simp
            | succ d ih =>
              rw [Finset.prod_range_succ]
              have hd : (1 : ℝ) ≤ (T.m d : ℝ) := by have := T.hm d; exact_mod_cast (by omega : 1 ≤ T.m d)
              nlinarith
          exact hall (k - 1)
        conv_rhs => rw [hk_eq, Finset.prod_range_succ]
        have h := mul_le_mul_of_nonneg_right hprev_ge1 (Nat.cast_nonneg (α := ℝ) (T.m (k - 1)))
        linarith
      have hprod_inv_le : (∏ j ∈ Finset.range k, (T.m j : ℝ))⁻¹ ≤ C1 * (T.len k) ^ s := by
        have hm_pos : 0 < (1 / 4) * c1' * (H k) ^ (n + 1) * T.len (k - 1) := by
          have := T.len_pos (k - 1); positivity
        have hstep1 : (∏ j ∈ Finset.range k, (T.m j : ℝ))⁻¹ ≤
            (4 / c1') * (H k) ^ (-((n : ℝ) + 1)) * (T.len (k - 1))⁻¹ := by
          calc (∏ j ∈ Finset.range k, (T.m j : ℝ))⁻¹
              ≤ (T.m (k - 1) : ℝ)⁻¹ :=
                inv_anti₀ (by have := T.hm (k - 1); exact_mod_cast (by omega : 0 < T.m (k - 1))) hprod_ge
            _ ≤ ((1 / 4) * c1' * (H k) ^ (n + 1) * T.len (k - 1))⁻¹ :=
                inv_anti₀ hm_pos (hm_ge k hk1)
            _ = (4 / c1') * (H k) ^ (-((n : ℝ) + 1)) * (T.len (k - 1))⁻¹ := by
                rw [Real.rpow_neg hH_pos.le]
                have : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
                rw [this, Real.rpow_natCast]
                field_simp
        have hstep2 : (H k) ^ (-((n : ℝ) + 1)) * (T.len (k - 1))⁻¹ ≤
            (H k) ^ (-(s * (lam + δ / (2 * s)))) := by
          calc (H k) ^ (-((n : ℝ) + 1)) * (T.len (k - 1))⁻¹
              ≤ (H k) ^ (-((n : ℝ) + 1)) * (H k) ^ ((1 : ℝ) / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hlen_prev_inv (Real.rpow_nonneg hH_pos.le _)
            _ = (H k) ^ (-((n : ℝ) + 1) + (1 : ℝ) / (k : ℝ)) :=
                (Real.rpow_add hH_pos _ _).symm
            _ ≤ (H k) ^ (-(s * (lam + δ / (2 * s)))) := by
                apply Real.rpow_le_rpow_of_exponent_le hH1
                have hcancel : s * (lam + δ / (2 * s)) = s * lam + δ / 2 := by
                  field_simp
                rw [hcancel]
                linarith
        calc (∏ j ∈ Finset.range k, (T.m j : ℝ))⁻¹
            ≤ (4 / c1') * (H k) ^ (-(s * (lam + δ / (2 * s)))) := by
              rw [mul_assoc] at hstep1
              exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
          _ = C1 * (κ ^ s * (H k) ^ (-(s * (lam + δ / (2 * s))))) := by
              simp only [C1]
              rw [mul_assoc, ← mul_assoc (κ ^ (-s)), ← Real.rpow_add hκ, neg_add_cancel,
                Real.rpow_zero, one_mul]
          _ ≤ C1 * (T.len k) ^ s :=
              mul_le_mul_of_nonneg_left hlen_lb hC1_pos.le
      rw [cantorMeasure_interval_eq_ofReal T hlen_zero hk1 (hgap_pos k hk1)
        (fun j hj hjk => hgap_anti k j hj hjk) p]
      exact ENNReal.ofReal_le_ofReal hprod_inv_le
    -- Step 5: uniform Hölder bound μ(U) ≤ C * (ediam U)^s for all U with ediam U ≤ len k0.
    set C : ℝ := max C1 ((16 / (c1' * c2)) * C1)
    have hC_pos : 0 < C := lt_of_lt_of_le hC1_pos (le_max_left _ _)
    have hholder : ∀ U : Set ℝ, Metric.ediam U ≤ ENNReal.ofReal (T.len k0) →
        cantorMeasure T U ≤ ENNReal.ofReal C * Metric.ediam U ^ s := by
      intro U hU_diam
      have hzero : cantorMeasure T (T.cantorSetᶜ) = 0 := by
        have : ∀ j, IsProbabilityMeasure (uniformFinMeasure (T.m j)) :=
          fun j => isProbabilityMeasure_uniformFinMeasure (by have := T.hm j; omega)
        have hmeas : Measurable T.codeMap := (T.codeMap_continuous hlen_zero).measurable
        have hpre : T.codeMap ⁻¹' T.cantorSetᶜ = ∅ := by
          ext α; simp [T.codeMap_mem_cantorSet α]
        rw [cantorMeasure, Measure.map_apply hmeas T.cantorSet_isCompact.isClosed.measurableSet.compl,
          hpre, measure_empty]
      by_cases hne : (U ∩ T.cantorSet).Nonempty
      · have hμU_eq : cantorMeasure T U = cantorMeasure T (U ∩ T.cantorSet) := by
          have hle1 : cantorMeasure T U ≤ cantorMeasure T (U ∩ T.cantorSet) :=
            calc cantorMeasure T U
                ≤ cantorMeasure T (U ∩ T.cantorSet ∪ T.cantorSetᶜ) :=
                  measure_mono (fun x hx => by by_cases h : x ∈ T.cantorSet <;> simp [hx, h])
              _ ≤ cantorMeasure T (U ∩ T.cantorSet) + cantorMeasure T T.cantorSetᶜ :=
                  measure_union_le _ _
              _ = cantorMeasure T (U ∩ T.cantorSet) := by rw [hzero, add_zero]
          exact le_antisymm hle1 (measure_mono Set.inter_subset_left)
        rw [hμU_eq]
        by_cases hdiam0 : Metric.ediam U = 0
        · -- Single point: measure is 0 because ∏ m_j ≥ 2^k → ∞.
          rw [hdiam0, ENNReal.zero_rpow_of_pos hs_pos, mul_zero]
          obtain ⟨x0, hx0⟩ := hne
          have hsub : U ∩ T.cantorSet ⊆ {x0} := by
            intro y hy
            rw [Set.mem_singleton_iff]
            have h0 : edist y x0 = 0 :=
              le_antisymm ((Metric.edist_le_ediam_of_mem hy.1 hx0.1).trans hdiam0.le) bot_le
            exact eq_of_edist_eq_zero h0
          refine (measure_mono hsub).trans ?_
          refine le_of_forall_pos_le_add fun ε hε => ?_
          rw [zero_add]
          by_cases htop : ε = ⊤
          · rw [htop]; exact le_top
          have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
          obtain ⟨k, hk1, h2k⟩ : ∃ k : ℕ, 1 ≤ k ∧ ((2 : ℝ) ^ k)⁻¹ ≤ ε.toReal := by
            have ht : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
            obtain ⟨k, hk⟩ := (ht.eventually (Iic_mem_nhds hpos)).exists
            exact ⟨max k 1, le_max_right _ _, by
              have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (max k 1) :=
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _)
              exact (inv_anti₀ (by positivity) this).trans hk⟩
          have hx0_lvl : x0 ∈ T.level k := Set.mem_iInter.mp hx0.2 k
          rw [HomogeneousCantorTree.level, Set.mem_iUnion] at hx0_lvl
          obtain ⟨p, hp⟩ := hx0_lvl
          have h2k_le_prod : (2 : ℝ) ^ k ≤ ∏ j ∈ Finset.range k, (T.m j : ℝ) := by
            have hall : ∀ d : ℕ, (2 : ℝ) ^ d ≤ ∏ j ∈ Finset.range d, (T.m j : ℝ) := fun d => by
              induction d with
              | zero => simp
              | succ d ih =>
                rw [pow_succ, Finset.prod_range_succ]
                exact mul_le_mul ih (by exact_mod_cast T.hm d) (by norm_num) (by positivity)
            exact hall k
          calc cantorMeasure T {x0}
              ≤ cantorMeasure T (T.interval k p) := measure_mono (Set.singleton_subset_iff.mpr hp)
            _ = ENNReal.ofReal ((∏ j ∈ Finset.range k, (T.m j : ℝ))⁻¹) :=
                cantorMeasure_interval_eq_ofReal T hlen_zero hk1 (hgap_pos k hk1)
                  (fun j hj hjk => hgap_anti k j hj hjk) p
            _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) :=
                ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) h2k_le_prod)
            _ ≤ ε := by
                rw [← ENNReal.ofReal_toReal htop]
                exact ENNReal.ofReal_le_ofReal h2k
        · -- Positive diameter: 0 < r ≤ T.len k0.
          have hdiam_ne_top : Metric.ediam U ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU_diam
          set r : ℝ := (Metric.ediam U).toReal
          have hr_pos : 0 < r := ENNReal.toReal_pos hdiam0 hdiam_ne_top
          have hr_le : r ≤ T.len k0 := by
            have := (ENNReal.ofReal_le_ofReal_iff (T.len_pos k0).le).mp
              (by rwa [ENNReal.ofReal_toReal hdiam_ne_top])
            exact this
          have hdiam_eq : Metric.ediam U = ENNReal.ofReal r := (ENNReal.ofReal_toReal hdiam_ne_top).symm
          -- Find k ≥ k0 + 1 such that T.len k ≤ r < T.len (k - 1).
          have hex_lt : ∃ m : ℕ, T.len m < r := (hlen_zero.eventually (Iio_mem_nhds hr_pos)).exists
          classical
          let k : ℕ := Nat.find hex_lt
          have hk_lt : T.len k < r := Nat.find_spec hex_lt
          have hk_gt_k0 : k0 < k := by
            by_contra hle; push Not at hle
            have hanti : T.len k0 ≤ T.len k := by
              have hstep : ∀ d : ℕ, T.len (k + d) ≤ T.len k := by
                intro d; induction d with
                | zero => exact le_rfl
                | succ d ih =>
                  have : k + (d + 1) = (k + d) + 1 := by omega
                  rw [this]; exact (hlen_strictAnti (k + d)).le.trans ih
              have : k0 = k + (k0 - k) := by omega
              rw [this]; exact hstep (k0 - k)
            linarith
          have hk1_ge_k0 : k0 ≤ k - 1 := by omega
          have hk_ge1 : 1 ≤ k := by omega
          have hprev_ge : r ≤ T.len (k - 1) := by
            have hnot := Nat.find_min hex_lt (show k - 1 < k by omega)
            linarith
          -- Use k' := k - 1 (so k' ≥ k0, len k' ≥ r, len (k'+1) < r).
          -- Wait: if r = len (k-1), step down to k - 1? We actually want len (k) ≤ r < len (k-1).
          -- So check r < len (k-1) vs r = len (k-1):
          have hmain : ∀ m : ℕ, k0 ≤ m → T.len (m + 1) ≤ r → r < T.len m →
              cantorMeasure T (U ∩ T.cantorSet) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ s := by
            intro m hm hlen_le hr_lt
            have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
            have hm_ge1 : 1 ≤ m := by
              obtain ⟨hk2, _, _, _⟩ := hk0 k0 le_rfl
              omega
            -- U ∩ K lies in a single level-m interval I_m(p).
            obtain ⟨x0, hx0⟩ := hne
            have hx0_lvl : x0 ∈ T.level m := Set.mem_iInter.mp hx0.2 m
            rw [HomogeneousCantorTree.level, Set.mem_iUnion] at hx0_lvl
            obtain ⟨p, hp⟩ := hx0_lvl
            have hsub_parent : U ∩ T.cantorSet ⊆ T.interval m p := by
              intro y hy
              have hy_lvl : y ∈ T.level m := Set.mem_iInter.mp hy.2 m
              rw [HomogeneousCantorTree.level, Set.mem_iUnion] at hy_lvl
              obtain ⟨q, hq⟩ := hy_lvl
              by_cases hqp : q = p
              · rwa [← hqp]
              · have hsep := T.global_sep hm_ge1
                  (fun j hj hjm => hgap_anti m j hj hjm) hqp hq hp
                have hgap_gt : r < T.gap m := lt_trans hr_lt (hlen_lt_gap m hm_ge1)
                have hdist : |y - x0| ≤ r := by
                  have h1 : edist y x0 ≤ ENNReal.ofReal r := by
                    rw [← hdiam_eq]; exact Metric.edist_le_ediam_of_mem hy.1 hx0.1
                  rw [edist_dist, Real.dist_eq] at h1
                  exact (ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp h1
                linarith
            -- Count which children i : Fin (T.m m) intersect U ∩ K.
            let S : Finset (Fin (T.m m)) :=
              Finset.univ.filter fun i =>
                (U ∩ T.cantorSet ∩ T.interval (m + 1) (FinPath.snoc p i)).Nonempty
            have hcov_S : U ∩ T.cantorSet ⊆
                ⋃ i ∈ S, T.interval (m + 1) (FinPath.snoc p i) := by
              intro y hy
              have hy_lvl : y ∈ T.level (m + 1) := Set.mem_iInter.mp hy.2 (m + 1)
              rw [HomogeneousCantorTree.level, Set.mem_iUnion] at hy_lvl
              obtain ⟨q, hq⟩ := hy_lvl
              have hq_take : FinPath.take q m (Nat.le_succ m) = p := by
                have hq_par := T.interval_subset_of_le (Nat.le_succ m) q hq
                have hy_par := hsub_parent hy
                by_contra hne_par
                have hsep := T.global_sep hm_ge1
                  (fun j hj hjm => hgap_anti m j hj hjm) hne_par hq_par hy_par
                simp only [sub_self, abs_zero] at hsep
                linarith [hgap_pos m hm_ge1]
              have hsnoc_eq : FinPath.snoc p (q (Fin.last m)) = q := by
                rw [← hq_take]; exact FinPath.snoc_take_last q
              refine Set.mem_iUnion₂.mpr ⟨q (Fin.last m), ?_, ?_⟩
              · rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, ⟨y, hy, by rw [hsnoc_eq]; exact hq⟩⟩
              · rw [hsnoc_eq]; exact hq
            have hS_bound : (S.card : ℝ) * T.gap (m + 1) ≤ r + T.gap (m + 1) := by
              let rep : Fin (T.m m) → ℝ := fun i =>
                if h : (U ∩ T.cantorSet ∩ T.interval (m + 1) (FinPath.snoc p i)).Nonempty
                then h.choose else 0
              refine card_separated_bound S rep (hgap_pos (m + 1) hm1) hr_pos.le ?_ ?_
              · intro i hi j hj hij
                have hi_ne := (Finset.mem_filter.mp hi).2
                have hj_ne := (Finset.mem_filter.mp hj).2
                simp only [rep, hi_ne, hj_ne, ↓reduceDIte]
                exact T.gap_sep m p i j hij hi_ne.choose hi_ne.choose_spec.2
                  hj_ne.choose hj_ne.choose_spec.2
              · intro i hi j hj
                have hi_ne := (Finset.mem_filter.mp hi).2
                have hj_ne := (Finset.mem_filter.mp hj).2
                simp only [rep, hi_ne, hj_ne, ↓reduceDIte]
                have h1 : edist hi_ne.choose hj_ne.choose ≤ ENNReal.ofReal r := by
                  rw [← hdiam_eq]
                  exact Metric.edist_le_ediam_of_mem hi_ne.choose_spec.1.1 hj_ne.choose_spec.1.1
                rw [edist_dist, Real.dist_eq] at h1
                exact (ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp h1
            have hμ_le_S : cantorMeasure T (U ∩ T.cantorSet) ≤
                ENNReal.ofReal ((S.card : ℝ) * (∏ j ∈ Finset.range (m + 1), (T.m j : ℝ))⁻¹) := by
              calc cantorMeasure T (U ∩ T.cantorSet)
                  ≤ ∑ i ∈ S, cantorMeasure T (T.interval (m + 1) (FinPath.snoc p i)) :=
                    (measure_mono hcov_S).trans (measure_biUnion_finset_le _ _)
                _ = ∑ _i ∈ S, ENNReal.ofReal ((∏ j ∈ Finset.range (m + 1), (T.m j : ℝ))⁻¹) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    exact cantorMeasure_interval_eq_ofReal T hlen_zero hm1 (hgap_pos (m + 1) hm1)
                      (fun j hj hjm => hgap_anti (m + 1) j hj hjm) _
                _ = ENNReal.ofReal ((S.card : ℝ) * (∏ j ∈ Finset.range (m + 1), (T.m j : ℝ))⁻¹) := by
                    rw [Finset.sum_const, nsmul_eq_mul,
                      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            rw [ENNReal.ofReal_rpow_of_nonneg hr_pos.le hs_pos.le,
              ← ENNReal.ofReal_mul hC_pos.le]
            refine hμ_le_S.trans (ENNReal.ofReal_le_ofReal ?_)
            by_cases hcase : r < T.gap (m + 1)
            · -- Case 1: len (m+1) ≤ r < gap (m+1) ⇒ S.card ≤ 1.
              have hS_le1 : S.card ≤ 1 := by
                have : (S.card : ℝ) < 2 := by nlinarith [hgap_pos (m + 1) hm1]
                exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
              have hprod_le : (∏ j ∈ Finset.range (m + 1), (T.m j : ℝ))⁻¹ ≤
                  C1 * (T.len (m + 1)) ^ s := by
                have hs1 := hsingle (m + 1) (by omega)
                  (FinPath.snoc p ⟨0, by have := T.hm m; omega⟩)
                rw [cantorMeasure_interval_eq_ofReal T hlen_zero hm1 (hgap_pos (m + 1) hm1)
                  (fun j hj hjm => hgap_anti (m + 1) j hj hjm)] at hs1
                have hrhs_nn : 0 ≤ C1 * (T.len (m + 1)) ^ s :=
                  mul_nonneg hC1_pos.le (Real.rpow_nonneg (T.len_pos (m + 1)).le _)
                exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hs1
              calc (S.card : ℝ) * (∏ j ∈ Finset.range (m + 1), (T.m j : ℝ))⁻¹
                  ≤ 1 * (C1 * (T.len (m + 1)) ^ s) := by
                    exact mul_le_mul (by exact_mod_cast hS_le1) hprod_le
                      (by positivity) (by norm_num)
                _ = C1 * (T.len (m + 1)) ^ s := one_mul _
                _ ≤ C * r ^ s :=
                    mul_le_mul (le_max_left _ _)
                      (Real.rpow_le_rpow (T.len_pos (m + 1)).le hlen_le hs_pos.le)
                      (Real.rpow_nonneg (T.len_pos (m + 1)).le _) hC_pos.le
            · -- Case 2: gap (m+1) ≤ r < len m ⇒ S.card ≤ 2 * r / gap (m+1).
              push Not at hcase
              have hS_le : (S.card : ℝ) ≤ 2 * r / T.gap (m + 1) := by
                rw [le_div_iff₀ (hgap_pos (m + 1) hm1)]
                linarith
              have hm_pos : 0 < (1 / 4) * c1' * (H (m + 1)) ^ (n + 1) * T.len m := by
                have := T.len_pos m
                have hHp : 0 < H (m + 1) := by linarith [(hk0 (m + 1) (by omega)).2.1]
                positivity
              have hH_pos : 0 < H (m + 1) := by
                have := (hk0 (m + 1) (by omega)).2.1; linarith
              have hprod_split : (∏ j ∈ Finset.range (m + 1), (T.m j : ℝ))⁻¹ =
                  (T.m m : ℝ)⁻¹ * (∏ j ∈ Finset.range m, (T.m j : ℝ))⁻¹ := by
                rw [Finset.prod_range_succ, mul_inv, mul_comm]
              have hprev_bound : (∏ j ∈ Finset.range m, (T.m j : ℝ))⁻¹ ≤ C1 * (T.len m) ^ s := by
                have hs1 := hsingle m hm p
                rw [cantorMeasure_interval_eq_ofReal T hlen_zero hm_ge1 (hgap_pos m hm_ge1)
                  (fun j hj hjm => hgap_anti m j hj hjm)] at hs1
                have hrhs_nn : 0 ≤ C1 * (T.len m) ^ s :=
                  mul_nonneg hC1_pos.le (Real.rpow_nonneg (T.len_pos m).le _)
                exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hs1
              have hcancel : (2 * r / T.gap (m + 1)) * (T.m m : ℝ)⁻¹ ≤
                  (16 / (c1' * c2)) * (r / T.len m) := by
                calc (2 * r / T.gap (m + 1)) * (T.m m : ℝ)⁻¹
                    ≤ (2 * r / T.gap (m + 1)) *
                        ((1 / 4) * c1' * (H (m + 1)) ^ (n + 1) * T.len m)⁻¹ := by
                      apply mul_le_mul_of_nonneg_left (inv_anti₀ hm_pos (hm_ge (m + 1) hm1))
                      exact div_nonneg (by linarith) (hgap_pos (m + 1) hm1).le
                  _ = (16 / (c1' * c2)) * (r / T.len m) := by
                      rw [hgap (m + 1) hm1, Real.rpow_neg hH_pos.le]
                      have : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
                      rw [this, Real.rpow_natCast]
                      have hlenp := (T.len_pos m).ne'
                      have hHpow := (pow_pos hH_pos (n + 1)).ne'
                      field_simp [hc1'.ne', hc2.ne', hlenp, hHpow]
                      ring
              have hr_pow : r / T.len m ≤ (r / T.len m) ^ s := by
                have h01 : r / T.len m ≤ 1 := (div_le_one (T.len_pos m)).mpr hr_lt.le
                have hpos' : 0 < r / T.len m := div_pos hr_pos (T.len_pos m)
                calc r / T.len m = (r / T.len m) ^ (1 : ℝ) := (Real.rpow_one _).symm
                  _ ≤ (r / T.len m) ^ s :=
                      Real.rpow_le_rpow_of_exponent_ge hpos' h01 hs_lt_one.le
              have hprod_nn : 0 ≤ (∏ j ∈ Finset.range m, (T.m j : ℝ))⁻¹ :=
                inv_nonneg.mpr (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
              have hcoeff_nn : 0 ≤ (16 / (c1' * c2)) * (r / T.len m) :=
                mul_nonneg (by positivity) (div_nonneg hr_pos.le (T.len_pos m).le)
              calc (S.card : ℝ) * (∏ j ∈ Finset.range (m + 1), (T.m j : ℝ))⁻¹
                  ≤ (2 * r / T.gap (m + 1)) * (∏ j ∈ Finset.range (m + 1), (T.m j : ℝ))⁻¹ :=
                    mul_le_mul_of_nonneg_right hS_le (by positivity)
                _ = ((2 * r / T.gap (m + 1)) * (T.m m : ℝ)⁻¹) *
                      (∏ j ∈ Finset.range m, (T.m j : ℝ))⁻¹ := by
                    rw [hprod_split]; ring
                _ ≤ ((16 / (c1' * c2)) * (r / T.len m)) * (C1 * (T.len m) ^ s) :=
                    mul_le_mul hcancel hprev_bound hprod_nn hcoeff_nn
                _ ≤ ((16 / (c1' * c2)) * (r / T.len m) ^ s) * (C1 * (T.len m) ^ s) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hr_pow (by positivity))
                      (mul_nonneg hC1_pos.le (Real.rpow_nonneg (T.len_pos m).le _))
                _ = ((16 / (c1' * c2)) * C1) * r ^ s := by
                    rw [Real.div_rpow hr_pos.le (T.len_pos m).le]
                    have hlenp := (Real.rpow_pos_of_pos (T.len_pos m) s).ne'
                    field_simp [hlenp]
                _ ≤ C * r ^ s := by
                    gcongr
                    exact le_max_right _ _
          by_cases heq_r : r < T.len (k - 1)
          · rw [hdiam_eq]
            have hk_eq : (k - 1) + 1 = k := by omega
            exact hmain (k - 1) hk1_ge_k0 (by rw [hk_eq]; exact hk_lt.le) heq_r
          · -- Boundary case r = T.len (k - 1).
            push Not at heq_r
            have hr_eq : r = T.len (k - 1) := le_antisymm hprev_ge heq_r
            by_cases hk_big : k0 + 1 ≤ k - 1
            · rw [hdiam_eq]
              have hk_eq : (k - 2) + 1 = k - 1 := by omega
              exact hmain (k - 2) (by omega) (by rw [hk_eq, hr_eq])
                (by rw [hr_eq, ← hk_eq]; exact hlen_strictAnti (k - 2))
            · have hk1_eq : k - 1 = k0 := by omega
              rw [hdiam_eq, hr_eq, hk1_eq]
              obtain ⟨x0, hx0⟩ := hne
              have hx0_lvl : x0 ∈ T.level k0 := Set.mem_iInter.mp hx0.2 k0
              rw [HomogeneousCantorTree.level, Set.mem_iUnion] at hx0_lvl
              obtain ⟨p, hp⟩ := hx0_lvl
              have hsub : U ∩ T.cantorSet ⊆ T.interval k0 p := by
                intro y hy
                have hy_lvl : y ∈ T.level k0 := Set.mem_iInter.mp hy.2 k0
                rw [HomogeneousCantorTree.level, Set.mem_iUnion] at hy_lvl
                obtain ⟨q, hq⟩ := hy_lvl
                by_cases hqp : q = p
                · rwa [← hqp]
                · have hk0_1 : 1 ≤ k0 := by have := (hk0 k0 le_rfl).1; omega
                  have hsep := T.global_sep hk0_1
                    (fun j hj hjm => hgap_anti k0 j hj hjm) hqp hq hp
                  have hgap_gt : T.len k0 < T.gap k0 := hlen_lt_gap k0 hk0_1
                  have hdist : |y - x0| ≤ T.len k0 := by
                    have h1 : edist y x0 ≤ ENNReal.ofReal (T.len k0) :=
                      (Metric.edist_le_ediam_of_mem hy.1 hx0.1).trans hU_diam
                    rw [edist_dist, Real.dist_eq] at h1
                    exact (ENNReal.ofReal_le_ofReal_iff (T.len_pos k0).le).mp h1
                  linarith
              calc cantorMeasure T (U ∩ T.cantorSet)
                  ≤ cantorMeasure T (T.interval k0 p) := measure_mono hsub
                _ ≤ ENNReal.ofReal (C1 * (T.len k0) ^ s) := hsingle k0 le_rfl p
                _ = ENNReal.ofReal C1 * ENNReal.ofReal (T.len k0) ^ s := by
                    rw [ENNReal.ofReal_mul hC1_pos.le,
                      ENNReal.ofReal_rpow_of_nonneg (T.len_pos k0).le hs_pos.le]
                _ ≤ ENNReal.ofReal C * ENNReal.ofReal (T.len k0) ^ s := by
                    gcongr
                    exact le_max_left _ _
      · have hempty : U ∩ T.cantorSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        have hsub : U ⊆ T.cantorSetᶜ := fun x hx hK => by
          have : x ∈ U ∩ T.cantorSet := ⟨hx, hK⟩
          rw [hempty] at this; exact this
        calc cantorMeasure T U ≤ cantorMeasure T T.cantorSetᶜ := measure_mono hsub
          _ = 0 := hzero
          _ ≤ ENNReal.ofReal C * Metric.ediam U ^ s := bot_le
    -- Step 6: apply Mathlib's `le_hausdorffMeasure` to (ENNReal.ofReal C)⁻¹ • cantorMeasure T.
    have hle_μH : (ENNReal.ofReal C)⁻¹ • cantorMeasure T ≤ μH[s] := by
      refine Measure.le_hausdorffMeasure s _ (ENNReal.ofReal (T.len k0))
        (ENNReal.ofReal_pos.mpr (T.len_pos k0)) ?_
      intro U hU
      rw [Measure.smul_apply, smul_eq_mul]
      calc (ENNReal.ofReal C)⁻¹ * cantorMeasure T U
          ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * Metric.ediam U ^ s) :=
            mul_le_mul_of_nonneg_left (hholder U hU) bot_le
        _ = Metric.ediam U ^ s := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel
              (ENNReal.ofReal_pos.mpr hC_pos).ne' ENNReal.ofReal_ne_top, one_mul]
    have hμH_ne0 : μH[(s_nn : ℝ)] T.cantorSet ≠ 0 := by
      have hpos : 0 < (ENNReal.ofReal C)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
      have hge := hle_μH T.cantorSet
      rw [Measure.smul_apply, smul_eq_mul, cantorMeasure_cantorSet T hlen_zero, mul_one] at hge
      exact (lt_of_lt_of_le hpos hge).ne'
    exact le_dimH_of_hausdorffMeasure_ne_zero hμH_ne0

end ExactOrderAlgebraic
