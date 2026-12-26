import ExactOrderAlgebraic.Beresnevich.HeightAndPoly
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Minkowski Linear Forms, Lemma 1, Proposition 1, and Bad-Set Bounds

Self-contained formalization of the elementary ingredients of Beresnevich (1999),
*On approximation of real numbers by real algebraic numbers*, Acta Arith. 90, 97–112:
- Greedy maximal separated subset
- Minkowski's linear forms theorem for `(P(x), P'(x), a_2, ..., a_n)`
- Beresnevich's Lemma 1 (root extraction via mean value / IVT)
- Beresnevich's Proposition 1 (measure estimate on `B_{n,I}(Q, ε)`)
- Bad-set estimates for `B_3` (finite polynomial family), `B_4` (degree `< n`), and `B_5` (endpoints)
-/

open scoped Polynomial ENNReal
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Greedy maximal separated subset -/

/-- Every finite subset `S ⊆ ℝ` contains a `δ`-separated subset `R ⊆ S` whose
`δ`-neighborhood covers `S`. -/
lemma exists_maximal_separated_subset (S : Finset ℝ) {δ : ℝ} (_hδ : 0 < δ) :
    ∃ R : Finset ℝ, R ⊆ S ∧
      (∀ α ∈ R, ∀ β ∈ R, α ≠ β → δ ≤ |α - β|) ∧
      (∀ α ∈ S, ∃ β ∈ R, |α - β| < δ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨R, hRS, hsep, hcov⟩ := ih
    by_cases hclose : ∃ β ∈ R, |a - β| < δ
    · refine ⟨R, hRS.trans (Finset.subset_insert a S), hsep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hclose
      · exact hcov x hxS
    · push Not at hclose
      refine ⟨insert a R, Finset.insert_subset_insert a hRS, ?_, ?_⟩
      · intro α hα β hβ hne
        rcases Finset.mem_insert.mp hα with rfl | hαR <;>
        rcases Finset.mem_insert.mp hβ with rfl | hβR
        · exact absurd rfl hne
        · exact hclose β hβR
        · rw [abs_sub_comm]; exact hclose α hαR
        · exact hsep α hαR β hβR hne
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact ⟨x, Finset.mem_insert_self x R, by simpa using _hδ⟩
        · obtain ⟨β, hβR, hdist⟩ := hcov x hxS
          exact ⟨β, Finset.mem_insert_of_mem hβR, hdist⟩

/-- Covering a set `E ⊆ ℝ` by `R.card` closed intervals of radius `r` yields a lower bound
on `R.card`. -/
lemma card_ge_of_subset_iUnion_Icc {E : Set ℝ} {R : Finset ℝ} {r : ℝ} (hr : 0 < r)
    (hcov : E ⊆ ⋃ α ∈ R, Set.Icc (α - r) (α + r)) :
    (volume E).toReal / (2 * r) ≤ (R.card : ℝ) := by
  have hvol : volume E ≤ (R.card : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
    calc volume E
        ≤ volume (⋃ α ∈ R, Set.Icc (α - r) (α + r)) := measure_mono hcov
      _ ≤ ∑ α ∈ R, volume (Set.Icc (α - r) (α + r)) := measure_biUnion_finset_le R _
      _ = ∑ _α ∈ R, ENNReal.ofReal (2 * r) := by
          apply Finset.sum_congr rfl
          intro α _
          rw [Real.volume_Icc]
          congr 1; ring
      _ = (R.card : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by simp
  have hfin : (R.card : ℝ≥0∞) * ENNReal.ofReal (2 * r) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hreal : (volume E).toReal ≤ (R.card : ℝ) * (2 * r) := by
    have := ENNReal.toReal_mono hfin hvol
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by linarith)] at this
  exact (div_le_iff₀ (by linarith)).mpr hreal

/-! ### 2. Polynomial evaluation and derivative helpers -/

/-- Evaluation of an integer polynomial at a real point. -/
noncomputable def evalR (P : ℤ[X]) (x : ℝ) : ℝ :=
  Polynomial.eval x (P.map (Int.castRingHom ℝ))

/-- Evaluation of the derivative of an integer polynomial at a real point. -/
noncomputable def derivR (P : ℤ[X]) (x : ℝ) : ℝ :=
  Polynomial.eval x ((Polynomial.derivative P).map (Int.castRingHom ℝ))

lemma hasDerivAt_evalR (P : ℤ[X]) (x : ℝ) :
    HasDerivAt (evalR P) (derivR P x) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 : evalR (p + q) = fun y => evalR p y + evalR q y := by
      funext y; simp [evalR]
    have h2 : derivR (p + q) x = derivR p x + derivR q x := by
      simp [derivR]
    rw [h1, h2]
    exact hp.add hq
  | monomial k a =>
    have h1 : evalR (Polynomial.monomial k a) = fun y => (a : ℝ) * y ^ k := by
      funext y; simp [evalR, Polynomial.eval_monomial]
    have h2 : derivR (Polynomial.monomial k a) x = (a : ℝ) * ((k : ℝ) * x ^ (k - 1)) := by
      simp only [derivR, Polynomial.derivative_monomial, Polynomial.map_monomial,
        Polynomial.eval_monomial, eq_intCast, Int.cast_mul, Int.cast_natCast]
      ring
    rw [h1, h2]
    exact (hasDerivAt_pow k x).const_mul (a : ℝ)

lemma hasDerivAt_derivR (P : ℤ[X]) (x : ℝ) :
    HasDerivAt (derivR P) (derivR (Polynomial.derivative P) x) x :=
  hasDerivAt_evalR (Polynomial.derivative P) x

lemma evalR_neg (P : ℤ[X]) (x : ℝ) : evalR (-P) x = -evalR P x := by
  simp [evalR]

lemma derivR_neg (P : ℤ[X]) (x : ℝ) : derivR (-P) x = -derivR P x := by
  simp [derivR]

lemma abs_derivR_le (P : ℤ[X]) {n H : ℕ} (hdeg : P.natDegree ≤ n) (hH : polyHeight P ≤ H)
    {x : ℝ} (hx : |x| ≤ 1) :
    |derivR P x| ≤ (n : ℝ) ^ 2 * (H : ℝ) := by
  unfold derivR
  rw [Polynomial.eval_eq_sum_range]
  by_cases hn0 : n = 0
  · subst hn0
    have hP0 : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hP0, Polynomial.derivative_C, Polynomial.map_zero]
    simp
  · have hsub : Finset.range (((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree + 1) ⊆
        Finset.range n := by
      intro i hi; simp only [Finset.mem_range] at hi ⊢
      have h1 : ((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree ≤
          (Polynomial.derivative P).natDegree := Polynomial.natDegree_map_le
      have h2 : (Polynomial.derivative P).natDegree ≤ P.natDegree - 1 :=
        Polynomial.natDegree_derivative_le P
      by_cases h0 : P.natDegree = 0
      · have hd0 : Polynomial.derivative P = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
        have : ((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree = 0 := by
          simp [hd0]
        omega
      · omega
    have heq : ∑ i ∈ Finset.range (((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree + 1),
        ((Polynomial.derivative P).map (Int.castRingHom ℝ)).coeff i * x ^ i =
        ∑ i ∈ Finset.range n, (P.coeff (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) * x ^ i := by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro i _
        simp [Polynomial.coeff_map, Polynomial.coeff_derivative]
      · intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        have h1 : ((Polynomial.derivative P).map (Int.castRingHom ℝ)).coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_derivative] at h1
        have h1' : (P.coeff (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) = 0 := by
          have := h1
          push_cast at this ⊢
          exact this
        rw [h1', zero_mul]
    have hle : |∑ i ∈ Finset.range n, (P.coeff (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) * x ^ i| ≤
        ∑ _i ∈ Finset.range n, (H : ℝ) * (n : ℝ) := by
      calc |∑ i ∈ Finset.range n, (P.coeff (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) * x ^ i|
          ≤ ∑ i ∈ Finset.range n, |(P.coeff (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) * x ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range n, (H : ℝ) * (n : ℝ) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_range] at hi
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i + 1 : ℕ))]
            have hc : |(P.coeff (i + 1) : ℝ)| ≤ (H : ℝ) := by
              have hleN := (polyHeight_le_iff P H).mp hH (i + 1)
              have hcast : ((P.coeff (i + 1)).natAbs : ℝ) = |(P.coeff (i + 1) : ℝ)| := by
                rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
              rw [← hcast]
              exact_mod_cast hleN
            have hi_le : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ n)
            have hxp : |x| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
            calc |(P.coeff (i + 1) : ℝ)| * ((i + 1 : ℕ) : ℝ) * |x| ^ i
                ≤ (H : ℝ) * (n : ℝ) * 1 := by
                    apply mul_le_mul (mul_le_mul hc hi_le (by positivity) (by positivity)) hxp
                      (by positivity) (by positivity)
              _ = (H : ℝ) * (n : ℝ) := mul_one _
    rw [heq]
    calc |∑ i ∈ Finset.range n, (P.coeff (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) * x ^ i|
        ≤ ∑ _i ∈ Finset.range n, (H : ℝ) * (n : ℝ) := hle
      _ = (n : ℝ) ^ 2 * (H : ℝ) := by simp; ring

lemma abs_secondDerivR_le (P : ℤ[X]) {n H : ℕ} (hdeg : P.natDegree ≤ n) (hH : polyHeight P ≤ H)
    {x : ℝ} (hx : |x| ≤ 1) :
    |derivR (Polynomial.derivative P) x| ≤ (n : ℝ) ^ 4 * (H : ℝ) := by
  have hd_deg : (Polynomial.derivative P).natDegree ≤ n :=
    (Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hdeg)
  have hd_ht : polyHeight (Polynomial.derivative P) ≤ n * H := by
    rw [polyHeight_le_iff]
    intro j
    rw [Polynomial.coeff_derivative, Int.natAbs_mul]
    have hcast_abs : ((j : ℤ) + 1).natAbs = j + 1 := by
      rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    rw [hcast_abs]
    by_cases hlt : j + 1 ≤ n
    · exact (Nat.mul_le_mul ((polyHeight_le_iff P H).mp hH (j + 1)) hlt).trans_eq (mul_comm _ _)
    · have : P.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
  calc |derivR (Polynomial.derivative P) x|
      ≤ (n : ℝ) ^ 2 * ((n * H : ℕ) : ℝ) := abs_derivR_le (Polynomial.derivative P) hd_deg hd_ht hx
    _ = (n : ℝ) ^ 3 * (H : ℝ) := by push_cast; ring
    _ ≤ (n : ℝ) ^ 4 * (H : ℝ) := by
        have hn1 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
          by_cases h0 : n = 0
          · subst h0; norm_num
          · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
            have hcube : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
            calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
              _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left h1 hcube
              _ = (n : ℝ) ^ 4 := by ring
        exact mul_le_mul_of_nonneg_right hn1 (by positivity)

/-! ### 3. Beresnevich's Lemma 1 (Taylor/IVT root extraction) -/

/-- **Beresnevich (1999), Lemma 1**: If `|P(x₀)| ≤ ε`, `|P'(x₀)| > 0`, and
`P''` is controlled on `[x₀ - δ, x₀ + δ] ⊆ I` with `δ := 2ε / |P'(x₀)|`, then `P` has a
real root `α ∈ [x₀ - δ, x₀ + δ]` with `|P'(α)| ≥ |P'(x₀)| / 2`. -/
lemma exists_root_near_of_small_eval_large_deriv (P : ℤ[X]) {x₀ ε M : ℝ}
    (hε : 0 < ε) (hP0 : |evalR P x₀| ≤ ε) (hd0 : 0 < |derivR P x₀|)
    (hM : 0 ≤ M)
    (hsec : ∀ y ∈ Set.Icc (x₀ - 2 * ε / |derivR P x₀|) (x₀ + 2 * ε / |derivR P x₀|),
      |derivR (Polynomial.derivative P) y| ≤ M)
    (hsmall : M * (2 * ε / |derivR P x₀|) ≤ |derivR P x₀| / 2) :
    ∃ α ∈ Set.Icc (x₀ - 2 * ε / |derivR P x₀|) (x₀ + 2 * ε / |derivR P x₀|),
      evalR P α = 0 ∧ |derivR P x₀| / 2 ≤ |derivR P α| := by
  set δ : ℝ := 2 * ε / |derivR P x₀| with hδ_def
  have hδ_pos : 0 < δ := by positivity
  -- On [x₀ - δ, x₀ + δ], derivR P y has the same sign as derivR P x₀ and |derivR P y| ≥ |derivR P x₀| / 2
  have hderiv_lb : ∀ y ∈ Set.Icc (x₀ - δ) (x₀ + δ),
      |derivR P y - derivR P x₀| ≤ |derivR P x₀| / 2 := by
    intro y hy
    have hdiff : ∀ z ∈ Set.Icc (x₀ - δ) (x₀ + δ),
        HasDerivAt (derivR P) (derivR (Polynomial.derivative P) z) z :=
      fun z _ => hasDerivAt_derivR P z
    have hx0_mem : x₀ ∈ Set.Icc (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := derivR P) (f' := derivR (Polynomial.derivative P)) (s := Set.Icc (x₀ - δ) (x₀ + δ))
      (fun z hz => (hdiff z hz).hasDerivWithinAt)
      (fun z hz => by simpa [Real.norm_eq_abs] using hsec z hz)
      (convex_Icc _ _) hx0_mem hy
    have hdist : |y - x₀| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    calc |derivR P y - derivR P x₀|
        = ‖derivR P y - derivR P x₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ M * ‖y - x₀‖ := hlip
      _ = M * |y - x₀| := by rw [Real.norm_eq_abs]
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hdist hM
      _ ≤ |derivR P x₀| / 2 := hsmall
  have hcont : ContinuousOn (evalR P) (Set.Icc (x₀ - δ) (x₀ + δ)) :=
    (P.map (Int.castRingHom ℝ)).continuous.continuousOn
  have hright : ∃ η ∈ Set.Ioo x₀ (x₀ + δ),
      evalR P (x₀ + δ) - evalR P x₀ = derivR P η * δ := by
    obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope (evalR P)
      (by linarith : x₀ < x₀ + δ)
      (hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      (fun z _ => (hasDerivAt_evalR P z).differentiableAt.differentiableWithinAt)
    rw [(hasDerivAt_evalR P η).deriv] at hslope
    refine ⟨η, hη, ?_⟩
    field_simp [ne_of_gt hδ_pos] at hslope
    linarith
  have hleft : ∃ ξ ∈ Set.Ioo (x₀ - δ) x₀,
      evalR P x₀ - evalR P (x₀ - δ) = derivR P ξ * δ := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (evalR P)
      (by linarith : x₀ - δ < x₀)
      (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      (fun z _ => (hasDerivAt_evalR P z).differentiableAt.differentiableWithinAt)
    rw [(hasDerivAt_evalR P ξ).deriv] at hslope
    refine ⟨ξ, hξ, ?_⟩
    field_simp [ne_of_gt hδ_pos] at hslope
    linarith
  obtain ⟨η, hη, hη_eq⟩ := hright
  obtain ⟨ξ, hξ, hξ_eq⟩ := hleft
  have hη_bound := hderiv_lb η ⟨by linarith [hη.1], hη.2.le⟩
  have hξ_bound := hderiv_lb ξ ⟨hξ.1.le, by linarith [hξ.2]⟩
  have hδ_mul : |derivR P x₀| / 2 * δ = ε := by
    rw [hδ_def]; field_simp [ne_of_gt hd0]
  have hsign_prod : evalR P (x₀ - δ) * evalR P (x₀ + δ) ≤ 0 := by
    rcases lt_or_gt_of_ne (abs_pos.mp hd0) with hneg | hpos
    · have habs : |derivR P x₀| = -derivR P x₀ := abs_of_neg hneg
      have h1 : derivR P η ≤ derivR P x₀ / 2 := by
        have := (abs_le.mp hη_bound).2; linarith
      have h2 : derivR P ξ ≤ derivR P x₀ / 2 := by
        have := (abs_le.mp hξ_bound).2; linarith
      have hP_pos : evalR P (x₀ + δ) ≤ 0 := by
        have : evalR P x₀ ≤ ε := (abs_le.mp hP0).2
        nlinarith
      have hP_neg : 0 ≤ evalR P (x₀ - δ) := by
        have : -ε ≤ evalR P x₀ := (abs_le.mp hP0).1
        nlinarith
      nlinarith
    · have habs : |derivR P x₀| = derivR P x₀ := abs_of_pos hpos
      have h1 : derivR P x₀ / 2 ≤ derivR P η := by
        have := (abs_le.mp hη_bound).1; linarith
      have h2 : derivR P x₀ / 2 ≤ derivR P ξ := by
        have := (abs_le.mp hξ_bound).1; linarith
      have hP_pos : 0 ≤ evalR P (x₀ + δ) := by
        have : -ε ≤ evalR P x₀ := (abs_le.mp hP0).1
        nlinarith
      have hP_neg : evalR P (x₀ - δ) ≤ 0 := by
        have : evalR P x₀ ≤ ε := (abs_le.mp hP0).2
        nlinarith
      nlinarith
  have hzero : ∃ α ∈ Set.Icc (x₀ - δ) (x₀ + δ), evalR P α = 0 := by
    rcases le_or_gt (evalR P (x₀ - δ)) (evalR P (x₀ + δ)) with hle | hgt
    · have h0_in : (0 : ℝ) ∈ Set.Icc (evalR P (x₀ - δ)) (evalR P (x₀ + δ)) :=
        ⟨by nlinarith, by nlinarith⟩
      exact intermediate_value_Icc (by linarith) hcont h0_in
    · have h0_in : (0 : ℝ) ∈ Set.Icc (evalR P (x₀ + δ)) (evalR P (x₀ - δ)) :=
        ⟨by nlinarith, by nlinarith⟩
      exact intermediate_value_Icc' (by linarith) hcont h0_in
  obtain ⟨α, hα_mem, hα_zero⟩ := hzero
  refine ⟨α, hα_mem, hα_zero, ?_⟩
  have hα_bd := hderiv_lb α hα_mem
  have htri : |derivR P x₀| - |derivR P α| ≤ |derivR P α - derivR P x₀| := by
    have := abs_sub_abs_le_abs_sub (derivR P x₀) (derivR P α)
    rwa [abs_sub_comm] at this
  linarith

/-! ### 4. Minkowski's linear forms theorem for `(P(x), P'(x), a_2, ..., a_n)` -/

/-- The upper-triangular linear map `a ↦ (P(x), P'(x), a_2, ..., a_n)` on `ℝ^{n+1}`
for `n ≥ 2` has determinant `1`. -/
def polyDerivLinearMap (n : ℕ) (_hn : 2 ≤ n) (x : ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  { toFun := fun a i =>
      if i.val = 0 then ∑ j : Fin (n + 1), a j * x ^ j.val
      else if i.val = 1 then ∑ j : Fin (n + 1), (j.val : ℝ) * a j * x ^ (j.val - 1)
      else a i
    map_add' := fun a b => by
      funext i
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      · by_cases h1 : i.val = 1
        · simp only [h1, one_ne_zero, ↓reduceIte, Pi.add_apply, mul_add, add_mul,
            Finset.sum_add_distrib]
        · simp only [h0, h1, ↓reduceIte, Pi.add_apply]
    map_smul' := fun c a => by
      funext i
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      · by_cases h1 : i.val = 1
        · simp only [h1, one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        · simp only [h0, h1, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }

lemma det_polyDerivLinearMap (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    LinearMap.det (polyDerivLinearMap n hn x) = 1 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin (n + 1))) (Pi.basisFun ℝ (Fin (n + 1)))
      (polyDerivLinearMap n hn x)
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (n + 1)))]
  have htri : M.BlockTriangular id := by
    intro i j hji
    simp only [M, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      polyDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hne : j.val < i.val := hji
    by_cases h0 : i.val = 0
    · omega
    · by_cases h1 : i.val = 1
      · have hj0 : j.val = 0 := by omega
        simp only [h1, one_ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [hj0]
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · simp only [h0, h1, ↓reduceIte]
        have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
        simp [Pi.single_eq_of_ne hij]
  rw [htri.det]
  apply Finset.prod_eq_one
  intro i _
  have hdiag : M i i = 1 := by
    simp only [M, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      polyDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [h0]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · by_cases h1 : i.val = 1
      · simp only [h1, one_ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [h1]
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [h0, h1, ↓reduceIte, Pi.single_eq_same]
  have : Unique { j : Fin (n + 1) // id j = i } :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨j, hj⟩ => Subtype.ext hj }
  rw [Matrix.det_unique]
  change M (default : { j : Fin (n + 1) // id j = i }).1 (default : { j : Fin (n + 1) // id j = i }).1 = 1
  have hd : (default : { j : Fin (n + 1) // id j = i }).1 = i :=
    (default : { j : Fin (n + 1) // id j = i }).2
  exact (congr_arg₂ M hd hd).trans hdiag

/-- **Minkowski's linear forms theorem** for integer polynomials of degree `≤ n`:
for any `x ∈ ℝ`, `ε > 0`, `M > 0`, `B > 0` with `ε * M * B^(n - 1) > 1`, there exists a
nonzero `P ∈ ℤ[X]` with `P.natDegree ≤ n`, `|P(x)| ≤ ε`, `|P'(x)| ≤ M`, and
`|a_j| ≤ B` for all `2 ≤ j ≤ n`. -/
lemma minkowski_poly_deriv (n : ℕ) (hn : 2 ≤ n) (x : ℝ)
    {ε M B : ℝ} (hε : 0 < ε) (hM : 0 < M) (hB : 0 < B)
    (hvol : 1 < ε * M * B ^ (n - 1)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧
      |evalR P x| ≤ ε ∧ |derivR P x| ≤ M ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ n → |(P.coeff j : ℝ)| ≤ B := by
  let L : AddSubgroup (Fin (n + 1) → ℝ) :=
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (n + 1))))).toAddSubgroup
  have : Countable L := by
    let φ : (Fin (n + 1) → ℤ) → L := fun c =>
      ⟨fun j => (c j : ℝ), by
        change (fun j => (c j : ℝ)) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (n + 1))))
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨c, ?_⟩
        funext j
        simp [Pi.basisFun_apply, Pi.single_apply]⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨v, hv⟩
      change v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (n + 1)))) at hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, hc⟩ := hv
      refine ⟨c, Subtype.ext ?_⟩
      funext j
      have := congr_fun hc j
      simpa [φ, Pi.basisFun_apply, Pi.single_apply, Finset.sum_ite_eq'] using this
    exact hsurj.countable
  let F : Set (Fin (n + 1) → ℝ) := ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin (n + 1)))
  have hfund : IsAddFundamentalDomain L F volume :=
    ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin (n + 1))) volume
  have hF_vol : volume F = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of (Pi.basisFun ℝ (Fin (n + 1))) = (1 : Matrix _ _ ℝ) := by
      ext i j; simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    simp [hmat]
  let r : Fin (n + 1) → ℝ := fun i =>
    if i.val = 0 then ε else if i.val = 1 then M else B
  let box : Set (Fin (n + 1) → ℝ) := Set.univ.pi (fun i => Set.Icc (-r i) (r i))
  let T := polyDerivLinearMap n hn x
  let s : Set (Fin (n + 1) → ℝ) := T ⁻¹' box
  have h_symm : ∀ y ∈ s, -y ∈ s := by
    intro y hy
    simp only [s, Set.mem_preimage, map_neg, box, Set.mem_pi, Set.mem_univ, forall_true_left,
      Pi.neg_apply, Set.mem_Icc] at hy ⊢
    intro i
    exact ⟨by linarith [(hy i).2], by linarith [(hy i).1]⟩
  have h_conv : Convex ℝ s := by
    have hbox_conv : Convex ℝ box :=
      convex_pi (fun i _ => convex_Icc (-r i) (r i))
    exact hbox_conv.linear_preimage T
  have hT_det : LinearMap.det T = 1 := det_polyDerivLinearMap n hn x
  have hbox_vol : volume box = ENNReal.ofReal (2 ^ (n + 1) * (ε * M * B ^ (n - 1))) := by
    change MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))
      (Set.univ.pi (fun i => Set.Icc (-r i) (r i))) = _
    rw [MeasureTheory.Measure.pi_pi]
    simp_rw [Real.volume_Icc]
    have hprod : ∏ i : Fin (n + 1), (r i - -r i) = 2 ^ (n + 1) * (ε * M * B ^ (n - 1)) := by
      have : ∀ i : Fin (n + 1), r i - -r i = 2 * r i := fun i => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      congr 1
      let i0 : Fin (n + 1) := ⟨0, by omega⟩
      let i1 : Fin (n + 1) := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
      rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) r hi1_mem]
      have hr0 : r i0 = ε := by simp [r, i0]
      have hr1 : r i1 = M := by simp [r, i1]
      have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, r i = B ^ (n - 1) := by
        have hconst : ∀ i ∈ (Finset.univ.erase i0).erase i1, r i = B := by
          intro i hi
          simp only [Finset.mem_erase] at hi
          have hne0 : i.val ≠ 0 := by intro h; exact hi.2.1 (Fin.ext h)
          have hne1 : i.val ≠ 1 := by intro h; exact hi.1 (Fin.ext h)
          simp [r, Fin.val_eq_zero_iff.not.mp hne0, hne1]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        congr 1
        rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_fin]
        omega
      rw [hr0, hr1, hrest, mul_assoc]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      dsimp [r]; split_ifs <;> linarith)]
    rw [hprod]
  have hs_vol : volume s = volume box := by
    rw [MeasureTheory.Measure.addHaar_preimage_linearMap volume (by rw [hT_det]; norm_num) box,
      hT_det, inv_one, abs_one, ENNReal.ofReal_one, one_mul]
  have hlt : volume F * 2 ^ Module.finrank ℝ (Fin (n + 1) → ℝ) < volume s := by
    have hfr : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
    rw [hF_vol, one_mul, hfr, hs_vol, hbox_vol]
    have h2 : (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [h2]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    nlinarith
  obtain ⟨v, hv_ne, hv_mem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund h_symm h_conv hlt
  -- Extract integer coefficients from `v ∈ L`
  have hcoeff_int : ∀ j : Fin (n + 1), ∃ z : ℤ, (z : ℝ) = (v : Fin (n + 1) → ℝ) j := by
    intro j
    have hv_span : (v : Fin (n + 1) → ℝ) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (n + 1)))) :=
      v.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
    obtain ⟨c, hc⟩ := hv_span
    refine ⟨c j, ?_⟩
    have := congr_fun hc j
    simpa [Pi.basisFun_apply, Pi.single_apply, Finset.sum_ite_eq'] using this
  choose c hc using hcoeff_int
  let P : ℤ[X] := ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  have hP_coeff : ∀ j : Fin (n + 1), P.coeff j.val = c j := by
    intro j
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hv_ne
    apply Subtype.ext
    funext j
    have hcj : c j = 0 := by rw [← hP_coeff j, h0, Polynomial.coeff_zero]
    rw [← hc j, hcj]; simp
  have hP_deg : P.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le _ _ |>.trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun j _ => ?_⟩
    dsimp only [Function.comp_apply]
    by_cases hcj : c j = 0
    · simp [hcj]
    · rw [Polynomial.natDegree_C_mul hcj, Polynomial.natDegree_X_pow]
      omega
  have hv_box := hv_mem
  simp only [s, Set.mem_preimage, box, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc] at hv_box
  refine ⟨P, hP_ne, hP_deg, ?_, ?_, ?_⟩
  · have h0 := hv_box ⟨0, by omega⟩
    simp only [T, polyDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, r] at h0
    have hev : evalR P x = ∑ j : Fin (n + 1), (v : Fin (n + 1) → ℝ) j * x ^ j.val := by
      unfold evalR
      rw [show P = ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.X ^ j.val from rfl]
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl; intro j _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Int.coe_castRingHom]
      dsimp only
      rw [hc j]
    rw [hev]; exact abs_le.mpr h0
  · have h1 := hv_box ⟨1, by omega⟩
    simp only [T, polyDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk, one_ne_zero, ↓reduceIte, r] at h1
    have hdev : derivR P x =
        ∑ j : Fin (n + 1), (j.val : ℝ) * (v : Fin (n + 1) → ℝ) j * x ^ (j.val - 1) := by
      unfold derivR
      rw [show P = ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.X ^ j.val from rfl]
      rw [map_sum, Polynomial.map_sum, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl; intro j _
      rw [Polynomial.derivative_C_mul_X_pow, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Int.coe_castRingHom]
      dsimp only
      rw [Int.cast_mul, Int.cast_natCast, hc j]
      ring
    rw [hdev]; exact abs_le.mpr h1
  · intro j hj2 hjn
    have hj := hv_box ⟨j, by omega⟩
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    simp only [T, polyDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hj0, hj1, ↓reduceIte, r] at hj
    rw [hP_coeff ⟨j, by omega⟩, hc ⟨j, by omega⟩]
    exact abs_le.mpr hj

/-! ### 5. Bad-set measure bounds (`B_3`, `B_4`, `B_5`) -/

/-- The finite set of all integer polynomials of degree `≤ n` and height `≤ H`. -/
noncomputable def boundedPolys (n H : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc (-(H : ℤ)) (H : ℤ))).image
    (fun c => ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.X ^ j.val)

lemma mem_boundedPolys_iff {n H : ℕ} {P : ℤ[X]} :
    P ∈ boundedPolys n H ↔ P.natDegree ≤ n ∧ polyHeight P ≤ H := by
  constructor
  · intro hP
    rw [boundedPolys, Finset.mem_image] at hP
    rcases hP with ⟨c, hc, rfl⟩
    rw [Fintype.mem_piFinset] at hc
    constructor
    · refine Polynomial.natDegree_sum_le _ _ |>.trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun j _ => ?_⟩
      dsimp only [Function.comp_apply]
      by_cases hcj : c j = 0
      · simp [hcj]
      · rw [Polynomial.natDegree_C_mul hcj, Polynomial.natDegree_X_pow]; omega
    · rw [polyHeight_le_iff]
      intro j
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j < n + 1
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp only [↓reduceIte]
          have hmem := Finset.mem_Icc.mp (hc ⟨j, hj⟩)
          omega
        · intro k _ hkj
          have : j ≠ k.val := fun h => hkj (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp
        · intro k _
          have : j ≠ k.val := by omega
          simp [this]
  · rintro ⟨hdeg, hht⟩
    rw [boundedPolys, Finset.mem_image]
    refine ⟨fun j => P.coeff j.val, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have := (polyHeight_le_iff P H).mp hht j.val
      omega
    · symm
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
      have hsub : Finset.range (P.natDegree + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (by omega)
      rw [Finset.sum_subset hsub (by
        intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        have hc0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hc0])]
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      rw [dite_eq_left (Finset.mem_range.mp hj)]

lemma card_boundedPolys_le (n H : ℕ) :
    (boundedPolys n H).card ≤ (2 * H + 1) ^ (n + 1) := by
  calc (boundedPolys n H).card
      ≤ (Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc (-(H : ℤ)) (H : ℤ))).card :=
        Finset.card_image_le
    _ = ∏ _j : Fin (n + 1), (Finset.Icc (-(H : ℤ)) (H : ℤ)).card := by
        rw [Fintype.card_piFinset]
    _ = (2 * H + 1) ^ (n + 1) := by
        have hc : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
          rw [Int.card_Icc]; omega
        simp [hc]

/-- Measure of `{x ∈ [a, b] : |P(x)| < ε}` tends to `0` as `ε → 0` for any nonzero `P ∈ ℤ[X]`. -/
lemma measure_small_poly_lt {a b : ℝ} {P : ℤ[X]} (hP : P ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ volume {x ∈ Set.Icc a b | |evalR P x| < ε} ≤ ENNReal.ofReal δ := by
  let S : ℕ → Set ℝ := fun k => {x ∈ Set.Icc a b | |evalR P x| < (1 : ℝ) / (k + 1 : ℕ)}
  have hmeas : ∀ k, MeasurableSet (S k) := by
    intro k
    have hcont : Continuous (fun x => |evalR P x|) :=
      continuous_abs.comp (P.map (Int.castRingHom ℝ)).continuous
    exact measurableSet_Icc.inter (hcont.measurable isOpen_Iio.measurableSet)
  have hanti : Antitone S := by
    intro i j hij x hx
    refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hfin : volume (S 0) ≠ ⊤ := by
    have hIcc : volume (Set.Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hIcc (measure_mono (fun x hx => hx.1))
  have hinter_eq : (⋂ k, S k) = {x ∈ Set.Icc a b | evalR P x = 0} := by
    ext x
    simp only [Set.mem_iInter, S, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_⟩
      by_contra hne
      have hpos : 0 < |evalR P x| := abs_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      have hk' := (h k).2
      push_cast at hk'
      linarith
    · intro hx k
      refine ⟨hx.1, ?_⟩
      simp [hx.2]; positivity
  have hinter_zero : volume (⋂ k, S k) = 0 := by
    rw [hinter_eq]
    have hPmap_ne : P.map (Int.castRingHom ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
    have hfin_roots : ({x ∈ Set.Icc a b | evalR P x = 0}).Finite :=
      ((P.map (Int.castRingHom ℝ)).roots.toFinset.finite_toSet).subset (by
        intro x hx
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPmap_ne,
          Polynomial.IsRoot.def]
        exact hx.2)
    exact hfin_roots.measure_zero volume
  have htend : Filter.Tendsto (fun k => volume (S k)) Filter.atTop (nhds 0) := by
    rw [← hinter_zero]
    exact MeasureTheory.tendsto_measure_iInter_atTop (fun k => (hmeas k).nullMeasurableSet) hanti ⟨0, hfin⟩
  have hpos_enn : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  have hev := htend.eventually (gt_mem_nhds hpos_enn)
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨(1 : ℝ) / (k + 1 : ℕ), by positivity, hk.le⟩

/-- **Bad set `B_3`**: for any finite set of nonzero integer polynomials `P ∈ boundedPolys n Q₂`,
there exists `ε₃ > 0` such that the union of `{x ∈ [a, b] : |P(x)| < ε₃}` has measure `≤ δ`. -/
lemma measure_B3_le {a b : ℝ} (n Q₂ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₃ : ℝ, 0 < ε₃ ∧
      volume (⋃ P ∈ (boundedPolys n Q₂).erase 0, {x ∈ Set.Icc a b | |evalR P x| < ε₃}) ≤
        ENNReal.ofReal δ := by
  let F := (boundedPolys n Q₂).erase 0
  by_cases hF : F.card = 0
  · refine ⟨1, one_pos, ?_⟩
    have hFe : (boundedPolys n Q₂).erase 0 = ∅ := Finset.card_eq_zero.mp hF
    rw [hFe]; simp
  · have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hF)
    have hε : ∀ P : ℤ[X], P ∈ F →
        ∃ ε : ℝ, 0 < ε ∧ volume {x ∈ Set.Icc a b | |evalR P x| < ε} ≤
          ENNReal.ofReal (δ / (F.card : ℝ)) := by
      intro P hP
      exact measure_small_poly_lt (Finset.ne_of_mem_erase hP) (by positivity)
    choose εfun hεpos hεvol using hε
    let ε₃ : ℝ := F.attach.inf' (by
      exact Finset.attach_nonempty_iff.mpr (Finset.card_pos.mp (Nat.pos_of_ne_zero hF)))
      (fun P => εfun P.1 P.2)
    have hε₃_pos : 0 < ε₃ := by
      rw [Finset.lt_inf'_iff]
      intro P _
      exact hεpos P.1 P.2
    refine ⟨ε₃, hε₃_pos, ?_⟩
    calc volume (⋃ P ∈ F, {x ∈ Set.Icc a b | |evalR P x| < ε₃})
        ≤ ∑ P ∈ F, volume {x ∈ Set.Icc a b | |evalR P x| < ε₃} := measure_biUnion_finset_le F _
      _ ≤ ∑ P ∈ F, ENNReal.ofReal (δ / (F.card : ℝ)) := by
          apply Finset.sum_le_sum
          intro P hP
          have hle : ε₃ ≤ εfun P hP :=
            Finset.inf'_le (fun Q : {x // x ∈ F} => εfun Q.1 Q.2)
              (by exact Finset.mem_attach F ⟨P, hP⟩)
          exact (measure_mono (show {x ∈ Set.Icc a b | |evalR P x| < ε₃} ⊆
            {x ∈ Set.Icc a b | |evalR P x| < εfun P hP} from
            fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩)).trans (hεvol P hP)
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (δ / (F.card : ℝ)) := by simp
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [ne_of_gt hFpos]

/-- **Bad set `B_4`**: the union of `r`-balls around all real roots of all nonzero integer
polynomials of degree `≤ n - 1` and height `≤ H` has measure at most
`n * (2 * H + 1)^n * (2 * r)`. -/
lemma measure_B4_le (n H : ℕ) {r : ℝ} (_hr : 0 < r) :
    volume (⋃ P ∈ (boundedPolys (n - 1) H).erase 0,
      ⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset, Set.Icc (α - r) (α + r)) ≤
      ENNReal.ofReal ((n : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ n * (2 * r)) := by
  let F := (boundedPolys (n - 1) H).erase 0
  calc volume (⋃ P ∈ F, ⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset,
          Set.Icc (α - r) (α + r))
      ≤ ∑ P ∈ F, volume (⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset,
          Set.Icc (α - r) (α + r)) := measure_biUnion_finset_le F _
    _ ≤ ∑ P ∈ F, ∑ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset,
          volume (Set.Icc (α - r) (α + r)) :=
        Finset.sum_le_sum (fun P _ => measure_biUnion_finset_le _ _)
    _ = ∑ P ∈ F, ((P.map (Int.castRingHom ℝ)).roots.toFinset.card : ℝ≥0∞) *
          ENNReal.ofReal (2 * r) := by
        apply Finset.sum_congr rfl; intro P _
        have : ∀ α : ℝ, volume (Set.Icc (α - r) (α + r)) = ENNReal.ofReal (2 * r) := by
          intro α; rw [Real.volume_Icc]; congr 1; ring
        simp [this]
    _ ≤ ∑ _P ∈ F, (n : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
        apply Finset.sum_le_sum
        intro P hP
        gcongr
        have hmem := (mem_boundedPolys_iff.mp (Finset.mem_of_mem_erase hP)).1
        have hcard : (P.map (Int.castRingHom ℝ)).roots.toFinset.card ≤ n := by
          calc (P.map (Int.castRingHom ℝ)).roots.toFinset.card
              ≤ (P.map (Int.castRingHom ℝ)).roots.card := Multiset.toFinset_card_le _
            _ ≤ (P.map (Int.castRingHom ℝ)).natDegree := Polynomial.card_roots' _
            _ ≤ P.natDegree := Polynomial.natDegree_map_le
            _ ≤ n := hmem.trans (Nat.sub_le n 1)
        exact_mod_cast hcard
    _ = (F.card : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (2 * r)) := by simp
    _ ≤ (((2 * H + 1) ^ n : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (2 * r)) := by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · gcongr
          have hcard : F.card ≤ (2 * H + 1) ^ n := by
            calc F.card ≤ (boundedPolys (n - 1) H).card :=
                  Finset.card_le_card (Finset.erase_subset 0 _)
              _ ≤ (2 * H + 1) ^ (n - 1 + 1) := card_boundedPolys_le (n - 1) H
              _ = (2 * H + 1) ^ n := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
          exact_mod_cast hcard
    _ = ENNReal.ofReal ((n : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ n * (2 * r)) := by
        rw [show (((2 * H + 1) ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((2 * H + 1 : ℕ) : ℝ) ^ n) by
              rw [← ENNReal.ofReal_natCast]; push_cast; rfl,
            show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by rw [ENNReal.ofReal_natCast],
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end ExactOrderAlgebraic.Beresnevich
