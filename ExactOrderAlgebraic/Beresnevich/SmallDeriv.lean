import ExactOrderAlgebraic.Beresnevich.MinkowskiAndProp1
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Small-Derivative Band Measure Bound (Elementary Fubini + Monotonicity)

For any `n ≥ 2`, interval `I = [a, b] ⊆ [-1/2, 1/2]`, height `Q ≥ 1`, and `0 < m ≤ M`,
this module bounds the Lebesgue measure of
```
{x ∈ I | ∃ P ∈ (boundedPolys n Q).erase 0, |evalR P x| ≤ ε ∧ m ≤ |derivR P x| ≤ M}
```
by grouping polynomials `P` by their derivative `R = P'`, noting that on each maximal
interval of `{x ∈ I : m ≤ |R(x)| ≤ M}` the polynomial `P` is strictly monotonic (so
`|P(x)| ≤ ε` has measure `≤ 2ε/m`), counting integer constant shifts `P(0) ∈ [-Q, Q]`,
and summing `μ({x ∈ I : |R(x)| ≤ M})` via Tonelli's theorem.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Counting polynomials in a bounded family with small value at a fixed `x` -/

/-- At any fixed `x : ℝ`, the number of `R ∈ boundedPolys d H` with `|evalR R x| ≤ M`
is at most `(2 * M + 1) * (2 * H + 1) ^ d`. -/
lemma card_boundedPolys_eval_le (d H : ℕ) (x M : ℝ) (_hM : 0 ≤ M) :
    ((boundedPolys d H).filter (fun R => |evalR R x| ≤ M)).card ≤
      (⌊2 * M⌋₊ + 1) * (2 * H + 1) ^ d := by
  let S := (boundedPolys d H).filter (fun R => |evalR R x| ≤ M)
  -- Group by `(R.coeff 1, ..., R.coeff d)` : `Fin d → Fin (2 * H + 1)`.
  let tail : ℤ[X] → (Fin d → ℤ) := fun R i => R.coeff (i.val + 1)
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(H : ℤ)) (H : ℤ))
  have hmaps : ∀ R ∈ S, tail R ∈ box := by
    intro R hR
    have hmem := (Finset.mem_filter.mp hR).1
    rw [mem_boundedPolys_iff] at hmem
    rw [Fintype.mem_piFinset]
    intro i
    have hc : (R.coeff (i.val + 1)).natAbs ≤ H :=
      (coeff_natAbs_le_polyHeight R (i.val + 1)).trans hmem.2
    change R.coeff (i.val + 1) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ)
    rw [Finset.mem_Icc]
    have h1 : (R.coeff (i.val + 1)).natAbs ≤ H := hc
    have h2 : -(H : ℤ) ≤ R.coeff (i.val + 1) ∧ R.coeff (i.val + 1) ≤ (H : ℤ) := by
      omega
    exact h2
  have hcard_box : box.card = (2 * H + 1) ^ d := by
    simp [box, Fintype.card_piFinset, Int.card_Icc]
    congr 1; omega
  have hfiber : ∀ t ∈ box, (S.filter (fun R => tail R = t)).card ≤ ⌊2 * M⌋₊ + 1 := by
    intro t _
    -- For fixed `t`, `R.coeff 0` determines `R` completely, and lies in an interval of length `2M`.
    have hinj : Set.InjOn (fun R : ℤ[X] => R.coeff 0) (S.filter (fun R => tail R = t)) := by
      intro R₁ hR₁ R₂ hR₂ heq
      have ht1 := (Finset.mem_filter.mp hR₁).2
      have ht2 := (Finset.mem_filter.mp hR₂).2
      have hm1 := (mem_boundedPolys_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR₁).1).1).1
      have hm2 := (mem_boundedPolys_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR₂).1).1).1
      ext j
      cases j with
      | zero => exact heq
      | succ k =>
        by_cases hk : k < d
        · have := congr_fun (ht1.trans ht2.symm) ⟨k, hk⟩
          simpa [tail] using this
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    let F := (S.filter (fun R => tail R = t)).image (fun R : ℤ[X] => R.coeff 0)
    have hcard_eq : (S.filter (fun R => tail R = t)).card = F.card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    by_cases hne : F.Nonempty
    · let cmin : ℤ := F.min' hne
      have hsub : F ⊆ Finset.Icc cmin (cmin + ⌊2 * M⌋₊) := by
        intro c hc
        rw [Finset.mem_Icc]
        refine ⟨Finset.min'_le F c hc, ?_⟩
        have hmin_mem : cmin ∈ F := Finset.min'_mem F hne
        rcases Finset.mem_image.mp hc with ⟨R₁, hR₁, rfl⟩
        rcases Finset.mem_image.mp hmin_mem with ⟨R₂, hR₂, hR₂_eq⟩
        have hdiff_eq : evalR R₁ x - evalR R₂ x = ((R₁.coeff 0 - R₂.coeff 0 : ℤ) : ℝ) := by
          have ht1 := (Finset.mem_filter.mp hR₁).2
          have ht2 := (Finset.mem_filter.mp hR₂).2
          have hd1 := (mem_boundedPolys_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR₁).1).1).1
          have hd2 := (mem_boundedPolys_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR₂).1).1).1
          have hP : R₁ - R₂ = Polynomial.C (R₁.coeff 0 - R₂.coeff 0) := by
            ext j
            cases j with
            | zero => simp
            | succ k =>
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_succ]
              by_cases hk : k < d
              · have := congr_fun (ht1.trans ht2.symm) ⟨k, hk⟩
                simp only [tail] at this
                rw [this, sub_self]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
          have : evalR (R₁ - R₂) x = evalR R₁ x - evalR R₂ x := by
            simp [evalR, Polynomial.eval_sub]
          rw [← this, hP]
          simp [evalR]
        have h1 : |evalR R₁ x| ≤ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₁).1).2
        have h2 : |evalR R₂ x| ≤ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₂).1).2
        have hleR : ((R₁.coeff 0 - R₂.coeff 0 : ℤ) : ℝ) ≤ 2 * M := by
          rw [← hdiff_eq]
          linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
        have hnonneg : (0 : ℤ) ≤ R₁.coeff 0 - R₂.coeff 0 := by
          have := Finset.min'_le F (R₁.coeff 0) hc
          linarith [hR₂_eq]
        have hleN : (R₁.coeff 0 - R₂.coeff 0).toNat ≤ ⌊2 * M⌋₊ := by
          apply Nat.le_floor
          have hcast : (((R₁.coeff 0 - R₂.coeff 0).toNat : ℕ) : ℝ) =
              ((R₁.coeff 0 - R₂.coeff 0 : ℤ) : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
          rw [hcast]; exact hleR
        have : R₁.coeff 0 - R₂.coeff 0 ≤ (⌊2 * M⌋₊ : ℤ) := by
          have hz := (Int.toNat_of_nonneg hnonneg).symm
          omega
        linarith [hR₂_eq]
      calc F.card ≤ (Finset.Icc cmin (cmin + ⌊2 * M⌋₊)).card := Finset.card_le_card hsub
        _ = ⌊2 * M⌋₊ + 1 := by simp [Int.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc S.card
      = ∑ t ∈ box, (S.filter (fun R => tail R = t)).card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _t ∈ box, (⌊2 * M⌋₊ + 1) := Finset.sum_le_sum hfiber
    _ = (⌊2 * M⌋₊ + 1) * box.card := by simp [mul_comm]
    _ = (⌊2 * M⌋₊ + 1) * (2 * H + 1) ^ d := by rw [hcard_box]

/-- Tonelli/Fubini bound on the sum of measures of `{x ∈ [a, b] : |evalR R x| ≤ M}`
over all `R ∈ boundedPolys d H`. -/
lemma sum_measure_eval_le {a b M : ℝ} (_hab : a ≤ b) (hM : 0 ≤ M) (d H : ℕ) :
    ∑ R ∈ boundedPolys d H, volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} ≤
      ENNReal.ofReal (((⌊2 * M⌋₊ + 1 : ℕ) : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ d * (b - a)) := by
  let F := boundedPolys d H
  let S : ℤ[X] → Set ℝ := fun R => {x ∈ Set.Icc a b | |evalR R x| ≤ M}
  have hmeas : ∀ R, MeasurableSet (S R) := fun R => by
    refine measurableSet_Icc.inter ?_
    have hcont : Continuous (fun x => |evalR R x|) :=
      (Polynomial.continuous _).abs
    exact isClosed_le hcont continuous_const |>.measurableSet
  have hsum_eq : ∑ R ∈ F, volume (S R) =
      ∫⁻ x, ∑ R ∈ F, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [lintegral_finsetSum F (fun R _ => measurable_const.indicator (hmeas R))]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [lintegral_indicator (hmeas R), setLIntegral_one]
  rw [hsum_eq]
  let K : ℝ≥0∞ := (((⌊2 * M⌋₊ + 1) * (2 * H + 1) ^ d : ℕ) : ℝ≥0∞)
  have hpt : ∀ x : ℝ, ∑ R ∈ F, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x ≤
      (Set.Icc a b).indicator (fun _ => K) x := by
    intro x
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]
      have hcard : ∑ R ∈ F, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x =
          ((F.filter (fun R => |evalR R x| ≤ M)).card : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases hR : |evalR R x| ≤ M
        · have : x ∈ S R := ⟨hx, hR⟩
          simp [Set.indicator_of_mem this, hR]
        · have : x ∉ S R := fun h => hR h.2
          simp [Set.indicator_of_notMem this, hR]
      rw [hcard]
      dsimp [F, K]
      exact_mod_cast card_boundedPolys_eval_le d H x M hM
    · rw [Set.indicator_of_notMem hx]
      have hzero : ∀ R ∈ F, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := fun R _ =>
        Set.indicator_of_notMem (fun h => hx h.1) _
      rw [Finset.sum_eq_zero hzero]
  calc ∫⁻ x, ∑ R ∈ F, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x
      ≤ ∫⁻ x, (Set.Icc a b).indicator (fun _ => K) x := lintegral_mono hpt
    _ = K * volume (Set.Icc a b) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    _ = ENNReal.ofReal (((⌊2 * M⌋₊ + 1 : ℕ) : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ d * (b - a)) := by
        rw [Real.volume_Icc]
        dsimp [K]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

/-! ### 2. Fixed-derivative measure bound on a band `m ≤ |R(x)| ≤ M` -/

/-- On an interval `[u, v]` where `m ≤ |evalR R x| ≤ M`, for any `f` with derivative
`evalR R`, the union over ALL integer constant shifts `c : ℤ` of `{x ∈ [u, v] : |f(x) + c| ≤ ε}`
has measure at most `(1 + 2ε + 2M(v - u)) * (2ε / m)`. -/
private lemma measure_real_shifts_on_interval (f : ℝ → ℝ) (R : ℤ[X]) {u v ε m M : ℝ}
    (huv : u ≤ v) (hε : 0 ≤ ε) (hm : 0 < m) (hM : 0 ≤ M)
    (hderiv_f : ∀ x : ℝ, HasDerivAt f (evalR R x) x)
    (hlo : ∀ x ∈ Set.Icc u v, m ≤ |evalR R x|)
    (hhi : ∀ x ∈ Set.Icc u v, |evalR R x| ≤ M) :
    volume (⋃ c : ℤ, {x ∈ Set.Icc u v | |f x + (c : ℝ)| ≤ ε}) ≤
      ENNReal.ofReal ((1 + 2 * ε + 2 * M * (v - u)) * (2 * ε / m)) := by
  let S : ℤ → Set ℝ := fun c => {x ∈ Set.Icc u v | |f x + (c : ℝ)| ≤ ε}
  have hsingle : ∀ c : ℤ, volume (S c) ≤ ENNReal.ofReal (2 * ε / m) := by
    intro c
    by_cases hemp : (S c).Nonempty
    · have hbdd_lo : BddBelow (S c) := ⟨u, fun x hx => hx.1.1⟩
      have hbdd_hi : BddAbove (S c) := ⟨v, fun x hx => hx.1.2⟩
      have hsub : S c ⊆ Set.Icc (sInf (S c)) (sSup (S c)) :=
        fun x hx => ⟨csInf_le hbdd_lo hx, le_csSup hbdd_hi hx⟩
      have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun x =>
        (hderiv_f x).continuousAt
      have hcl : IsClosed (S c) :=
        isClosed_Icc.inter (isClosed_le (hcont_f.add continuous_const).abs continuous_const)
      have hinf_mem : sInf (S c) ∈ S c := hcl.csInf_mem hemp hbdd_lo
      have hsup_mem : sSup (S c) ∈ S c := hcl.csSup_mem hemp hbdd_hi
      have hlen : sSup (S c) - sInf (S c) ≤ 2 * ε / m := by
        by_cases heq : sInf (S c) = sSup (S c)
        · rw [heq, sub_self]; positivity
        · have hlt : sInf (S c) < sSup (S c) := lt_of_le_of_ne (csInf_le hbdd_lo hsup_mem) heq
          obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x => f x + (c : ℝ)) hlt
            (hcont_f.add continuous_const).continuousOn
            (fun y _ => ((hderiv_f y).add_const (c : ℝ)).differentiableAt.differentiableWithinAt)
          rw [((hderiv_f ξ).add_const (c : ℝ)).deriv] at hslope
          have hξ_in : ξ ∈ Set.Icc u v :=
            ⟨hinf_mem.1.1.trans hξ.1.le, hξ.2.le.trans hsup_mem.1.2⟩
          have hsub_pos : 0 < sSup (S c) - sInf (S c) := sub_pos.mpr hlt
          have hprod : m * (sSup (S c) - sInf (S c)) ≤ 2 * ε := by
            calc m * (sSup (S c) - sInf (S c))
                ≤ |evalR R ξ| * (sSup (S c) - sInf (S c)) :=
                  mul_le_mul_of_nonneg_right (hlo ξ hξ_in) hsub_pos.le
              _ = |evalR R ξ * (sSup (S c) - sInf (S c))| := by
                  rw [abs_mul, abs_of_pos hsub_pos]
              _ = |(f (sSup (S c)) + (c : ℝ)) - (f (sInf (S c)) + (c : ℝ))| := by
                  rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
              _ ≤ |f (sSup (S c)) + (c : ℝ)| + |f (sInf (S c)) + (c : ℝ)| := abs_sub _ _
              _ ≤ ε + ε := add_le_add hsup_mem.2 hinf_mem.2
              _ = 2 * ε := by ring
          exact (le_div_iff₀ hm).mpr (by linarith)
      calc volume (S c) ≤ volume (Set.Icc (sInf (S c)) (sSup (S c))) := measure_mono hsub
        _ = ENNReal.ofReal (sSup (S c) - sInf (S c)) := Real.volume_Icc
        _ ≤ ENNReal.ofReal (2 * ε / m) := ENNReal.ofReal_le_ofReal hlen
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty]; exact zero_le
  have hmem_bound : ∀ c : ℤ, (S c).Nonempty →
      |f u + (c : ℝ)| ≤ ε + M * (v - u) := by
    rintro c ⟨x, hx, hPx⟩
    have hdiff : |f x - f u| ≤ M * (v - u) := by
      by_cases heq : u = x
      · rw [heq, sub_self, abs_zero]; exact mul_nonneg hM (sub_nonneg.mpr hx.2)
      · have hlt : u < x := lt_of_le_of_ne hx.1 heq
        have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun y =>
          (hderiv_f y).continuousAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hlt hcont_f.continuousOn
          (fun y _ => (hderiv_f y).differentiableAt.differentiableWithinAt)
        rw [(hderiv_f ξ).deriv] at hslope
        have hξ_in : ξ ∈ Set.Icc u v := ⟨hξ.1.le, hξ.2.le.trans hx.2⟩
        have h1 : |f x - f u| = |evalR R ξ| * (x - u) := by
          rw [← abs_of_pos (sub_pos.mpr hlt), ← abs_mul, hslope,
            div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
        rw [h1]
        exact mul_le_mul (hhi ξ hξ_in) (by linarith [hx.2]) (sub_nonneg.mpr hx.1) hM
    calc |f u + (c : ℝ)|
        = |(f x + (c : ℝ)) - (f x - f u)| := by ring_nf
      _ ≤ |f x + (c : ℝ)| + |f x - f u| := abs_sub _ _
      _ ≤ ε + M * (v - u) := add_le_add hPx hdiff
  let L : ℤ := ⌈-f u - (ε + M * (v - u))⌉
  let U : ℤ := ⌊-f u + (ε + M * (v - u))⌋
  let Cset : Finset ℤ := Finset.Icc L U
  have hsub : (⋃ c : ℤ, S c) ⊆ ⋃ c ∈ Cset, S c := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨c, hxc⟩
    refine Set.mem_biUnion ?_ hxc
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hb := abs_le.mp (hmem_bound c ⟨x, hxc⟩)
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hcard : (Cset.card : ℝ) ≤ 1 + 2 * ε + 2 * M * (v - u) := by
    have hU : (U : ℝ) ≤ -f u + (ε + M * (v - u)) := Int.floor_le _
    have hL : -f u - (ε + M * (v - u)) ≤ (L : ℝ) := Int.le_ceil _
    by_cases hLU : L ≤ U
    · have : (Cset.card : ℝ) = ((U - L : ℤ) : ℝ) + 1 := by
        have hnat : Cset.card = (U + 1 - L).toNat := by simp [Cset, Int.card_Icc]
        have hcast : ((Cset.card : ℕ) : ℤ) = U + 1 - L := by
          rw [hnat, Int.toNat_of_nonneg (by omega)]
        exact_mod_cast (show ((Cset.card : ℕ) : ℤ) = U - L + 1 by omega)
      rw [this]; push_cast; linarith
    · have : Cset = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [this]; simp; linarith [mul_nonneg hM (sub_nonneg.mpr huv)]
  calc volume (⋃ c : ℤ, S c)
      ≤ volume (⋃ c ∈ Cset, S c) := measure_mono hsub
    _ ≤ ∑ c ∈ Cset, volume (S c) := measure_biUnion_finset_le Cset S
    _ ≤ ∑ _c ∈ Cset, ENNReal.ofReal (2 * ε / m) := Finset.sum_le_sum fun c _ => hsingle c
    _ = (Cset.card : ℝ≥0∞) * ENNReal.ofReal (2 * ε / m) := by simp
    _ = ENNReal.ofReal ((Cset.card : ℝ) * (2 * ε / m)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((1 + 2 * ε + 2 * M * (v - u)) * (2 * ε / m)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))

/-- Antiderivative over `ℝ` of `evalR R` for any integer polynomial `R`. -/
private noncomputable def antiDerivR (R : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (R.natDegree + 1), ((R.coeff j : ℝ) / ((j + 1 : ℕ) : ℝ)) * x ^ (j + 1)

private lemma hasDerivAt_antiDerivR (R : ℤ[X]) (x : ℝ) :
    HasDerivAt (antiDerivR R) (evalR R x) x := by
  have heq : evalR R x = ∑ j ∈ Finset.range (R.natDegree + 1), (R.coeff j : ℝ) * x ^ j := by
    rw [evalR, Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective R]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [heq]
  have hterm : ∀ j ∈ Finset.range (R.natDegree + 1),
      HasDerivAt (fun t : ℝ => ((R.coeff j : ℝ) / ((j + 1 : ℕ) : ℝ)) * t ^ (j + 1))
        ((R.coeff j : ℝ) * x ^ j) x := by
    intro j _
    have h := (hasDerivAt_pow (j + 1) x).const_mul ((R.coeff j : ℝ) / ((j + 1 : ℕ) : ℝ))
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hval : ((R.coeff j : ℝ) / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * x ^ j) =
        (R.coeff j : ℝ) * x ^ j := by field_simp [hne]
    rw [← hval]
    exact h
  have hsum := HasDerivAt.fun_sum hterm
  exact hsum

private lemma evalR_eq_antiDerivR_add_coeff_zero (P : ℤ[X]) (x : ℝ) :
    evalR P x = antiDerivR (Polynomial.derivative P) x + (P.coeff 0 : ℝ) := by
  have hderiv : ∀ y, HasDerivAt (fun t => evalR P t - antiDerivR (Polynomial.derivative P) t) 0 y := by
    intro y
    have h1 := hasDerivAt_evalR P y
    have h2 := hasDerivAt_antiDerivR (Polynomial.derivative P) y
    have hsub := h1.sub h2
    have hzero : derivR P y - evalR (Polynomial.derivative P) y = 0 := by
      simp [derivR, evalR]
    rwa [hzero] at hsub
  have hconst := is_const_of_deriv_eq_zero
    (fun y => (hderiv y).differentiableAt)
    (fun y => (hderiv y).deriv)
    x 0
  have h0 : evalR P 0 = (P.coeff 0 : ℝ) := by simp [evalR, Polynomial.coeff_zero_eq_eval_zero]
  have ha0 : antiDerivR (Polynomial.derivative P) 0 = 0 := by
    unfold antiDerivR
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [zero_pow (Nat.succ_ne_zero j)]
  linarith

/-- For a nonzero `R : ℤ[X]` of degree `≤ n - 1` and `0 < m ≤ M`, the set
`{x ∈ [a, b] | m ≤ |evalR R x| ≤ M}` is partitioned by the roots of `R ± m` and `R ± M`
into at most `4 * n + 1` intervals `[u, v]` on each of which `|evalR R|` is either
everywhere in `[m, M]` or everywhere outside `(m, M)`. -/
private lemma measure_fixed_R_shifts_band {n : ℕ} (hn : 1 ≤ n)
    (R : ℤ[X]) (hR0 : R ≠ 0) (hRdeg : R.natDegree ≤ n - 1)
    {a b ε m M : ℝ} (hab : a < b) (hε : 0 ≤ ε) (hm : 0 < m) (hmM : m ≤ M) :
    volume (⋃ c : ℤ, {x ∈ Set.Icc a b |
      |antiDerivR R x + (c : ℝ)| ≤ ε ∧ m ≤ |evalR R x| ∧ |evalR R x| ≤ M}) ≤
      ENNReal.ofReal ((4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m)) +
      ENNReal.ofReal (4 * ε * (M / m)) * volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} := by
  classical
  let Rr : ℝ[X] := R.map (Int.castRingHom ℝ)
  have hRr_ne : Rr ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hR0
  have hRr_deg : Rr.natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective R]; exact hRdeg
  have hRr_eval : ∀ x : ℝ, Rr.eval x = evalR R x := fun x => by
    simp [Rr, evalR]
  -- To handle constant `R` cleanly, split by `R.natDegree = 0` first.
  by_cases hdeg0 : R.natDegree = 0
  · have hconst : ∀ x : ℝ, evalR R x = evalR R a := fun x => by
      have hC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hC]; simp [evalR]
    by_cases hin : m ≤ |evalR R a| ∧ |evalR R a| ≤ M
    · have h1 := measure_real_shifts_on_interval (antiDerivR R) R hab.le hε hm (by linarith [hin.1, hin.2])
        (hasDerivAt_antiDerivR R)
        (fun x _ => by rw [hconst x]; exact hin.1)
        (fun x _ => by rw [hconst x])
      have hvol_eq : volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} = ENNReal.ofReal (b - a) := by
        have : {x ∈ Set.Icc a b | |evalR R x| ≤ M} = Set.Icc a b := by
          ext x; simp [hconst x, hin.2]
        rw [this, Real.volume_Icc]
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
      calc volume (⋃ c : ℤ, {x ∈ Set.Icc a b |
              |antiDerivR R x + (c : ℝ)| ≤ ε ∧ m ≤ |evalR R x| ∧ |evalR R x| ≤ M})
          ≤ volume (⋃ c : ℤ, {x ∈ Set.Icc a b | |antiDerivR R x + (c : ℝ)| ≤ ε}) :=
            measure_mono (Set.iUnion_mono fun c x hx => ⟨hx.1, hx.2.1⟩)
        _ ≤ ENNReal.ofReal ((1 + 2 * ε + 2 * |evalR R a| * (b - a)) * (2 * ε / m)) := h1
        _ ≤ ENNReal.ofReal ((4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m)) +
            ENNReal.ofReal (4 * ε * (M / m)) * ENNReal.ofReal (b - a) := by
            have hM_nn : 0 ≤ M := by linarith
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hterm : 0 ≤ 2 * ε / m := by positivity
            have h1' : (1 + 2 * ε) * (2 * ε / m) ≤
                (4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m) := by
              have hp : 0 ≤ (1 + 2 * ε) * (2 * ε / m) := by positivity
              have : (4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m) =
                  (4 * (n : ℝ) + 1) * ((1 + 2 * ε) * (2 * ε / m)) := by ring
              rw [this]; nlinarith
            have h2' : 2 * |evalR R a| * (b - a) * (2 * ε / m) ≤ 4 * ε * (M / m) * (b - a) := by
              have : 2 * M * (b - a) * (2 * ε / m) = 4 * ε * (M / m) * (b - a) := by ring
              rw [← this]
              have h2ba : 0 ≤ 2 * (b - a) * (2 * ε / m) := by positivity
              nlinarith [hin.2]
            linarith
        _ = _ := by rw [hvol_eq]
    · have hemp : (⋃ c : ℤ, {x ∈ Set.Icc a b |
          |antiDerivR R x + (c : ℝ)| ≤ ε ∧ m ≤ |evalR R x| ∧ |evalR R x| ≤ M}) = ∅ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, _, h1, h2⟩
        exact hin ⟨by rwa [← hconst x], by rwa [← hconst x]⟩
      rw [hemp, measure_empty]; exact zero_le
  · have hRr_deg_pos : 0 < Rr.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective R]; omega
    have hsub_ne : ∀ c : ℝ, Rr - Polynomial.C c ≠ 0 := by
      intro c h0
      have := congr_arg Polynomial.natDegree (sub_eq_zero.mp h0)
      rw [Polynomial.natDegree_C] at this; omega
    let rts : Finset ℝ :=
      (Rr - Polynomial.C m).roots.toFinset ∪
      (Rr + Polynomial.C m).roots.toFinset ∪
      (Rr - Polynomial.C M).roots.toFinset ∪
      (Rr + Polynomial.C M).roots.toFinset
    have hcard_rts : rts.card ≤ 4 * n := by
      have h1 : (Rr - Polynomial.C m).roots.toFinset.card ≤ n := by
        have hd : (Rr - Polynomial.C m).natDegree ≤ n := by
          rw [Polynomial.natDegree_sub_C]; omega
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd)
      have h2 : (Rr + Polynomial.C m).roots.toFinset.card ≤ n := by
        have hd : (Rr + Polynomial.C m).natDegree ≤ n := by
          rw [show Rr + Polynomial.C m = Rr - Polynomial.C (-m) by simp [sub_eq_add_neg],
            Polynomial.natDegree_sub_C]; omega
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd)
      have h3 : (Rr - Polynomial.C M).roots.toFinset.card ≤ n := by
        have hd : (Rr - Polynomial.C M).natDegree ≤ n := by
          rw [Polynomial.natDegree_sub_C]; omega
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd)
      have h4 : (Rr + Polynomial.C M).roots.toFinset.card ≤ n := by
        have hd : (Rr + Polynomial.C M).natDegree ≤ n := by
          rw [show Rr + Polynomial.C M = Rr - Polynomial.C (-M) by simp [sub_eq_add_neg],
            Polynomial.natDegree_sub_C]; omega
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd)
      calc rts.card
          ≤ ((Rr - Polynomial.C m).roots.toFinset ∪
             (Rr + Polynomial.C m).roots.toFinset ∪
             (Rr - Polynomial.C M).roots.toFinset).card +
             (Rr + Polynomial.C M).roots.toFinset.card := Finset.card_union_le _ _
        _ ≤ ((Rr - Polynomial.C m).roots.toFinset ∪
             (Rr + Polynomial.C m).roots.toFinset).card +
             (Rr - Polynomial.C M).roots.toFinset.card +
             (Rr + Polynomial.C M).roots.toFinset.card := by
               linarith [Finset.card_union_le
                 ((Rr - Polynomial.C m).roots.toFinset ∪ (Rr + Polynomial.C m).roots.toFinset)
                 (Rr - Polynomial.C M).roots.toFinset]
        _ ≤ (Rr - Polynomial.C m).roots.toFinset.card +
             (Rr + Polynomial.C m).roots.toFinset.card +
             (Rr - Polynomial.C M).roots.toFinset.card +
             (Rr + Polynomial.C M).roots.toFinset.card := by
               linarith [Finset.card_union_le
                 (Rr - Polynomial.C m).roots.toFinset (Rr + Polynomial.C m).roots.toFinset]
        _ ≤ 4 * n := by omega
    let pts : Finset ℝ := ({a, b} : Finset ℝ) ∪ (rts.filter (fun x => x ∈ Set.Icc a b))
    have hcard_pts : pts.card ≤ 4 * n + 2 := by
      have h1 : ({a, b} : Finset ℝ).card ≤ 2 := Finset.card_le_two
      have h2 : (rts.filter (fun x => x ∈ Set.Icc a b)).card ≤ 4 * n :=
        (Finset.card_filter_le _ _).trans hcard_rts
      exact (Finset.card_union_le _ _).trans (by omega)
    let L : List ℝ := pts.sort (· ≤ ·)
    have hL_nodup : L.Nodup := Finset.sort_nodup pts (· ≤ ·)
    have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
    have hL_len : L.length = pts.card := Finset.length_sort (· ≤ ·)
    have hL_mem : ∀ x, x ∈ L ↔ x ∈ pts := fun x => Finset.mem_sort (· ≤ ·)
    have ha_mem : a ∈ L := (hL_mem a).mpr (Finset.mem_union_left _ (by simp))
    have hb_mem : b ∈ L := (hL_mem b).mpr (Finset.mem_union_left _ (by simp))
    have hL_len_ge2 : 2 ≤ L.length := by
      have : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair hab.ne
      have : 2 ≤ pts.card := this ▸ Finset.card_le_card Finset.subset_union_left
      omega
    have hnum_intervals : L.length - 1 ≤ 4 * n + 1 := by omega
    -- On each consecutive open interval `(u, v)` with no points of `rts`, `|evalR R|` never
    -- crosses `m` or `M`.
    let target : Set ℝ := ⋃ c : ℤ, {x ∈ Set.Icc a b |
      |antiDerivR R x + (c : ℝ)| ≤ ε ∧ m ≤ |evalR R x| ∧ |evalR R x| ≤ M}
    let idx : Finset (Fin (L.length - 1)) := Finset.univ
    let uOf : Fin (L.length - 1) → ℝ := fun i => L.get ⟨i.val, by omega⟩
    let vOf : Fin (L.length - 1) → ℝ := fun i => L.get ⟨i.val + 1, by omega⟩
    have huv_lt : ∀ i : Fin (L.length - 1), uOf i < vOf i := by
      intro i
      have hpair := List.pairwise_iff_get.mp hL_sorted
        ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (by show i.val < i.val + 1; omega)
      have hne : uOf i ≠ vOf i := by
        intro heq
        have := (List.Nodup.get_inj_iff hL_nodup).mp heq
        simp at this
      exact lt_of_le_of_ne hpair hne
    have huv_no_rts : ∀ i : Fin (L.length - 1), ∀ x ∈ Set.Ioo (uOf i) (vOf i), x ∉ rts := by
      intro i x hx hxrts
      have ha_le : a ≤ uOf i := by
        have hmem := (hL_mem (uOf i)).mp (List.get_mem L _)
        rcases Finset.mem_union.mp hmem with h | h
        · simp at h; rcases h with h | h <;> linarith
        · exact (Finset.mem_filter.mp h).2.1
      have hv_le : vOf i ≤ b := by
        have hmem := (hL_mem (vOf i)).mp (List.get_mem L _)
        rcases Finset.mem_union.mp hmem with h | h
        · simp at h; rcases h with h | h <;> linarith
        · exact (Finset.mem_filter.mp h).2.2
      have hx_in : x ∈ Set.Icc a b := ⟨ha_le.trans hx.1.le, hx.2.le.trans hv_le⟩
      have hx_L : x ∈ L := (hL_mem x).mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxrts, hx_in⟩))
      rcases List.mem_iff_get.mp hx_L with ⟨j, rfl⟩
      by_cases h1 : j.val ≤ i.val
      · by_cases h2 : j.val = i.val
        · have : L.get j = uOf i := by simp [uOf, h2]
          linarith [hx.1]
        · have hlt_j : j.val < i.val := by omega
          have := List.pairwise_iff_get.mp hL_sorted j ⟨i.val, by omega⟩ hlt_j
          linarith [hx.1]
      · by_cases h2 : i.val + 1 = j.val
        · have : L.get j = vOf i := by simp [vOf, h2]
          linarith [hx.2]
        · have hlt_j : i.val + 1 < j.val := by omega
          have := List.pairwise_iff_get.mp hL_sorted ⟨i.val + 1, by omega⟩ j hlt_j
          linarith [hx.2]
    have hcover : Set.Icc a b ⊆ (⋃ i : Fin (L.length - 1), Set.Icc (uOf i) (vOf i)) := by
      intro x hx
      have h0 : L.get ⟨0, by omega⟩ = a := by
        have hmem := (hL_mem (L.get ⟨0, by omega⟩)).mp (List.get_mem L _)
        have hle_a : L.get ⟨0, by omega⟩ ≤ a := by
          rcases List.mem_iff_get.mp ha_mem with ⟨j, hj⟩
          by_cases h0j : (0 : ℕ) = j.val
          · have hfin : (⟨0, by omega⟩ : Fin L.length) = j := Fin.ext h0j
            exact le_of_eq (by rw [hfin, hj])
          · have hlt : (0 : ℕ) < j.val := by omega
            calc L.get ⟨0, by omega⟩ ≤ L.get j := List.pairwise_iff_get.mp hL_sorted ⟨0, by omega⟩ j hlt
              _ = a := hj
        have hge_a : a ≤ L.get ⟨0, by omega⟩ := by
          rcases Finset.mem_union.mp hmem with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h <;> linarith
          · exact (Finset.mem_filter.mp h).2.1
        linarith
      have hlast : L.get ⟨L.length - 1, by omega⟩ = b := by
        have hmem := (hL_mem (L.get ⟨L.length - 1, by omega⟩)).mp (List.get_mem L _)
        have hge_b : b ≤ L.get ⟨L.length - 1, by omega⟩ := by
          rcases List.mem_iff_get.mp hb_mem with ⟨j, hj⟩
          by_cases hlj : j.val = L.length - 1
          · have hfin : j = (⟨L.length - 1, by omega⟩ : Fin L.length) := Fin.ext hlj
            exact le_of_eq (by rw [← hfin, hj])
          · have hlt : j.val < L.length - 1 := by omega
            calc b = L.get j := hj.symm
              _ ≤ L.get ⟨L.length - 1, by omega⟩ :=
                List.pairwise_iff_get.mp hL_sorted j ⟨L.length - 1, by omega⟩ hlt
        have hle_b : L.get ⟨L.length - 1, by omega⟩ ≤ b := by
          rcases Finset.mem_union.mp hmem with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h <;> linarith
          · exact (Finset.mem_filter.mp h).2.2
        linarith
      -- Simple induction on `k` to find `i < k` with `L[i] ≤ x ≤ L[i+1]`.
      have hfind : ∀ k : ℕ, (hk : k < L.length) → a ≤ x → x ≤ L.get ⟨k, hk⟩ →
          ∃ i : Fin (L.length - 1), uOf i ≤ x ∧ x ≤ vOf i := by
        intro k
        induction k with
        | zero =>
          intro hk hax hxa
          have hu0 : uOf ⟨0, by omega⟩ = L.get ⟨0, hk⟩ := rfl
          refine ⟨⟨0, by omega⟩, by rw [hu0, h0]; exact hax, ?_⟩
          have hlt0 : uOf ⟨0, by omega⟩ < vOf ⟨0, by omega⟩ := huv_lt ⟨0, by omega⟩
          linarith
        | succ k ih =>
          intro hk hax hxk
          by_cases hle : x ≤ L.get ⟨k, by omega⟩
          · exact ih (by omega) hax hle
          · exact ⟨⟨k, by omega⟩, le_of_not_ge hle, hxk⟩
      rcases hfind (L.length - 1) (by omega) hx.1 (by rw [hlast]; exact hx.2) with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    -- Partition `idx` into `good` intervals (where `|evalR R| ∈ [m, M]` on `[u, v]`) and bad ones.
    let good : Finset (Fin (L.length - 1)) :=
      idx.filter (fun i => ∀ x ∈ Set.Ioo (uOf i) (vOf i), m ≤ |evalR R x| ∧ |evalR R x| ≤ M)
    have hgood_Icc : ∀ i ∈ good, ∀ x ∈ Set.Icc (uOf i) (vOf i),
        m ≤ |evalR R x| ∧ |evalR R x| ≤ M := by
      intro i hi x hx
      have hIoo := (Finset.mem_filter.mp hi).2
      have hmid : (uOf i + vOf i) / 2 ∈ Set.Ioo (uOf i) (vOf i) := by
        have := huv_lt i; constructor <;> linarith
      have hcont : Continuous (fun y => |evalR R y|) := (Polynomial.continuous _).abs
      have hcl : IsClosed {y : ℝ | m ≤ |evalR R y| ∧ |evalR R y| ≤ M} :=
        (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
      have hsub : Set.Ioo (uOf i) (vOf i) ⊆ {y : ℝ | m ≤ |evalR R y| ∧ |evalR R y| ≤ M} :=
        fun y hy => hIoo y hy
      have hclos : closure (Set.Ioo (uOf i) (vOf i)) ⊆
          {y : ℝ | m ≤ |evalR R y| ∧ |evalR R y| ≤ M} :=
        hcl.closure_subset_iff.mpr hsub
      rw [closure_Ioo (huv_lt i).ne] at hclos
      exact hclos hx
    have hbad_empty : ∀ i : Fin (L.length - 1), i ∉ good →
        ∀ x ∈ Set.Ioo (uOf i) (vOf i), ¬(m ≤ |evalR R x| ∧ |evalR R x| ≤ M) := by
      intro i hi x hx hxband
      apply hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun y hy => ?_⟩
      -- By IVT on `[min x y, max x y] ⊆ Ioo (uOf i) (vOf i)`, `|evalR R|` cannot cross `m` or `M`.
      have hno_cross : ∀ z ∈ Set.Ioo (uOf i) (vOf i), |evalR R z| ≠ m ∧ |evalR R z| ≠ M := by
        intro z hz
        have hnz := huv_no_rts i z hz
        refine ⟨fun heq => hnz ?_, fun heq => hnz ?_⟩
        · rcases eq_or_eq_neg_of_abs_eq heq with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hsub_ne m)).mpr
                (by simp [Polynomial.IsRoot, hRr_eval, h])))))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (by
                rw [show Rr + Polynomial.C m = Rr - Polynomial.C (-m) by simp [sub_eq_add_neg]]
                exact hsub_ne (-m))).mpr
                (by simp [Polynomial.IsRoot, hRr_eval, h])))))
        · rcases eq_or_eq_neg_of_abs_eq heq with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hsub_ne M)).mpr
                (by simp [Polynomial.IsRoot, hRr_eval, h]))))
          · exact Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (by
                rw [show Rr + Polynomial.C M = Rr - Polynomial.C (-M) by simp [sub_eq_add_neg]]
                exact hsub_ne (-M))).mpr
                (by simp [Polynomial.IsRoot, hRr_eval, h])))
      have hcont : Continuous (fun z => |evalR R z|) := (Polynomial.continuous _).abs
      have hxm : m < |evalR R x| := lt_of_le_of_ne hxband.1 (hno_cross x hx).1.symm
      have hxM : |evalR R x| < M := lt_of_le_of_ne hxband.2 (hno_cross x hx).2
      constructor
      · by_contra hlt; push Not at hlt
        rcases le_total x y with hxy | hyx
        · have hmem : m ∈ Set.Icc (|evalR R y|) (|evalR R x|) := ⟨hlt.le, hxm.le⟩
          have hivt := intermediate_value_Icc' hxy hcont.continuousOn hmem
          rcases hivt with ⟨z, hz, hzm⟩
          exact (hno_cross z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩).1 hzm
        · have hmem : m ∈ Set.Icc (|evalR R y|) (|evalR R x|) := ⟨hlt.le, hxm.le⟩
          have hivt := intermediate_value_Icc hyx hcont.continuousOn hmem
          rcases hivt with ⟨z, hz, hzm⟩
          exact (hno_cross z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩).1 hzm
      · by_contra hgt; push Not at hgt
        rcases le_total x y with hxy | hyx
        · have hmem : M ∈ Set.Icc (|evalR R x|) (|evalR R y|) := ⟨hxM.le, hgt.le⟩
          have hivt := intermediate_value_Icc hxy hcont.continuousOn hmem
          rcases hivt with ⟨z, hz, hzM⟩
          exact (hno_cross z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩).2 hzM
        · have hmem : M ∈ Set.Icc (|evalR R x|) (|evalR R y|) := ⟨hxM.le, hgt.le⟩
          have hivt := intermediate_value_Icc' hyx hcont.continuousOn hmem
          rcases hivt with ⟨z, hz, hzM⟩
          exact (hno_cross z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩).2 hzM
    -- Cover `target` by `good` intervals plus the finite set `pts` (measure zero).
    have htarget_sub : target ⊆
        (⋃ i ∈ good, ⋃ c : ℤ, {x ∈ Set.Icc (uOf i) (vOf i) | |antiDerivR R x + (c : ℝ)| ≤ ε}) ∪
        (pts : Set ℝ) := by
      intro x hx
      by_cases hxpts : x ∈ pts
      · exact Or.inr hxpts
      · left
        rcases Set.mem_iUnion.mp hx with ⟨c, hxab, hcx, hxm, hxM⟩
        rcases Set.mem_iUnion.mp (hcover hxab) with ⟨i, hiu, hiv⟩
        have hlt_u : uOf i < x := lt_of_le_of_ne hiu fun h =>
          hxpts (h ▸ (hL_mem (uOf i)).mp (List.get_mem L _))
        have hlt_v : x < vOf i := lt_of_le_of_ne hiv fun h =>
          hxpts (h ▸ (hL_mem (vOf i)).mp (List.get_mem L _))
        have hgood_i : i ∈ good := by
          by_contra hng
          exact hbad_empty i hng x ⟨hlt_u, hlt_v⟩ ⟨hxm, hxM⟩
        exact Set.mem_biUnion hgood_i (Set.mem_iUnion.mpr ⟨c, ⟨hiu, hiv⟩, hcx⟩)
    -- Sum of lengths of `good` intervals is at most `volume {x ∈ [a, b] | |evalR R x| ≤ M}`.
    have hsum_len : ENNReal.ofReal (∑ i ∈ good, (vOf i - uOf i)) ≤
        volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} := by
      have hdisj : Set.PairwiseDisjoint (good : Set (Fin (L.length - 1)))
          (fun i => Set.Ioo (uOf i) (vOf i)) := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hv_le_u : vOf i ≤ uOf j := by
            by_cases heq : i.val + 1 = j.val
            · simp [vOf, uOf, heq]
            · exact List.pairwise_iff_get.mp hL_sorted
                ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ (by simp; omega)
          linarith [hxi.2, hxj.1]
        · have hv_le_u : vOf j ≤ uOf i := by
            by_cases heq : j.val + 1 = i.val
            · simp [vOf, uOf, heq]
            · exact List.pairwise_iff_get.mp hL_sorted
                ⟨j.val + 1, by omega⟩ ⟨i.val, by omega⟩ (by simp; omega)
          linarith [hxj.2, hxi.1]
      have hsub_band : (⋃ i ∈ good, Set.Ioo (uOf i) (vOf i)) ⊆
          {x ∈ Set.Icc a b | |evalR R x| ≤ M} := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
        have ha_le : a ≤ uOf i := by
          have hmem := (hL_mem (uOf i)).mp (List.get_mem L _)
          rcases Finset.mem_union.mp hmem with h | h
          · simp at h; rcases h with h | h <;> linarith
          · exact (Finset.mem_filter.mp h).2.1
        have hv_le : vOf i ≤ b := by
          have hmem := (hL_mem (vOf i)).mp (List.get_mem L _)
          rcases Finset.mem_union.mp hmem with h | h
          · simp at h; rcases h with h | h <;> linarith
          · exact (Finset.mem_filter.mp h).2.2
        exact ⟨⟨ha_le.trans hxi.1.le, hxi.2.le.trans hv_le⟩,
          (hgood_Icc i hi x ⟨hxi.1.le, hxi.2.le⟩).2⟩
      calc ENNReal.ofReal (∑ i ∈ good, (vOf i - uOf i))
          = ∑ i ∈ good, ENNReal.ofReal (vOf i - uOf i) :=
            ENNReal.ofReal_sum_of_nonneg (fun i _ => (sub_pos.mpr (huv_lt i)).le)
        _ = ∑ i ∈ good, volume (Set.Ioo (uOf i) (vOf i)) := by
            refine Finset.sum_congr rfl fun i _ => Real.volume_Ioo.symm
        _ = volume (⋃ i ∈ good, Set.Ioo (uOf i) (vOf i)) :=
            (measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)).symm
        _ ≤ volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} := measure_mono hsub_band
    have hgood_card : (good.card : ℝ) ≤ 4 * (n : ℝ) + 1 := by
      have : good.card ≤ L.length - 1 := by
        simpa [idx] using Finset.card_filter_le idx _
      exact_mod_cast (this.trans hnum_intervals)
    calc volume target
        ≤ volume ((⋃ i ∈ good, ⋃ c : ℤ,
            {x ∈ Set.Icc (uOf i) (vOf i) | |antiDerivR R x + (c : ℝ)| ≤ ε}) ∪ (pts : Set ℝ)) :=
          measure_mono htarget_sub
      _ ≤ volume (⋃ i ∈ good, ⋃ c : ℤ,
            {x ∈ Set.Icc (uOf i) (vOf i) | |antiDerivR R x + (c : ℝ)| ≤ ε}) +
            volume (pts : Set ℝ) := measure_union_le _ _
      _ = volume (⋃ i ∈ good, ⋃ c : ℤ,
            {x ∈ Set.Icc (uOf i) (vOf i) | |antiDerivR R x + (c : ℝ)| ≤ ε}) := by
          rw [(pts.finite_toSet.measure_zero volume), add_zero]
      _ ≤ ∑ i ∈ good, volume (⋃ c : ℤ,
            {x ∈ Set.Icc (uOf i) (vOf i) | |antiDerivR R x + (c : ℝ)| ≤ ε}) :=
          measure_biUnion_finset_le good _
      _ ≤ ∑ i ∈ good, ENNReal.ofReal
            ((1 + 2 * ε + 2 * M * (vOf i - uOf i)) * (2 * ε / m)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact measure_real_shifts_on_interval (antiDerivR R) R (huv_lt i).le hε hm (by linarith)
            (hasDerivAt_antiDerivR R)
            (fun x hx => (hgood_Icc i hi x hx).1)
            (fun x hx => (hgood_Icc i hi x hx).2)
      _ = ENNReal.ofReal (∑ i ∈ good, (1 + 2 * ε + 2 * M * (vOf i - uOf i)) * (2 * ε / m)) := by
          have hM_nn : 0 ≤ M := by linarith
          exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have := (sub_pos.mpr (huv_lt i)).le; positivity)).symm
      _ = ENNReal.ofReal ((good.card : ℝ) * (1 + 2 * ε) * (2 * ε / m) +
            4 * ε * (M / m) * ∑ i ∈ good, (vOf i - uOf i)) := by
          congr 1
          have h1 : ∀ i, (1 + 2 * ε + 2 * M * (vOf i - uOf i)) * (2 * ε / m) =
              (1 + 2 * ε) * (2 * ε / m) + 4 * ε * (M / m) * (vOf i - uOf i) := by
            intro i; ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ ENNReal.ofReal ((4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m) +
            4 * ε * (M / m) * ∑ i ∈ good, (vOf i - uOf i)) := by
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ (1 + 2 * ε) * (2 * ε / m) := by positivity
          nlinarith
      _ = ENNReal.ofReal ((4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m)) +
            ENNReal.ofReal (4 * ε * (M / m)) * ENNReal.ofReal (∑ i ∈ good, (vOf i - uOf i)) := by
          have hM_nn : 0 ≤ M := by linarith
          have hcoeff_nn : 0 ≤ 4 * ε * (M / m) := by positivity
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hcoeff_nn
            (Finset.sum_nonneg fun i _ => (sub_pos.mpr (huv_lt i)).le)),
            ENNReal.ofReal_mul hcoeff_nn]
      _ ≤ ENNReal.ofReal ((4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m)) +
            ENNReal.ofReal (4 * ε * (M / m)) * volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} := by
          gcongr

/-- **Band measure bound**: for any `n ≥ 1`, `Q ≥ 1`, `0 < m ≤ M`, and `0 ≤ ε`:
```
volume {x ∈ [a, b] | ∃ P ∈ (boundedPolys n Q).erase 0, |evalR P x| ≤ ε ∧ m ≤ |derivR P x| ≤ M}
  ≤ ((2nQ + 1)^n * (4n + 1) * (1 + 2ε) * (2ε / m))
  + (4ε * (M / m) * (⌊2M⌋₊ + 1) * (2nQ + 1)^(n-1) * (b - a)).
``` -/
theorem measure_deriv_band_le {n Q : ℕ} (hn : 1 ≤ n)
    {a b ε m M : ℝ} (hab : a < b) (hε : 0 ≤ ε) (hm : 0 < m) (hmM : m ≤ M) :
    volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ ε ∧ m ≤ |derivR P x| ∧ |derivR P x| ≤ M} ≤
      ENNReal.ofReal (
        ((2 * n * Q + 1 : ℕ) : ℝ) ^ n * (4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m) +
        4 * ε * (M / m) * ((⌊2 * M⌋₊ + 1 : ℕ) : ℝ) * ((2 * n * Q + 1 : ℕ) : ℝ) ^ (n - 1) * (b - a)) := by
  let F := (boundedPolys (n - 1) (n * Q)).erase 0
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ ε ∧ m ≤ |derivR P x| ∧ |derivR P x| ≤ M} ⊆
      ⋃ R ∈ F, ⋃ c : ℤ, {x ∈ Set.Icc a b |
        |antiDerivR R x + (c : ℝ)| ≤ ε ∧ m ≤ |evalR R x| ∧ |evalR R x| ≤ M} := by
    intro x ⟨hx, P, hP, hPx, hlo, hhi⟩
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
    have hPmem := mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2
    let R := Polynomial.derivative P
    have hR0 : R ≠ 0 := by
      intro h0
      have : derivR P x = 0 := by simp [derivR, R, h0]
      rw [this, abs_zero] at hlo; linarith
    have hRmem : R ∈ F := by
      refine Finset.mem_erase.mpr ⟨hR0, mem_boundedPolys_iff.mpr ⟨?_, ?_⟩⟩
      · exact (Polynomial.natDegree_derivative_le P).trans (by omega)
      · rw [polyHeight_le_iff]
        intro j
        have hc : R.coeff j = P.coeff (j + 1) * ((j + 1 : ℕ) : ℤ) :=
          Polynomial.coeff_derivative P j
        rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
        by_cases hj : j + 1 ≤ n
        · exact Nat.mul_le_mul (hPmem.2 |> (coeff_natAbs_le_polyHeight P (j + 1)).trans)
            hj |>.trans_eq (mul_comm _ _)
        · have : P.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [this]
    refine Set.mem_biUnion hRmem (Set.mem_iUnion.mpr ⟨P.coeff 0, hx, ?_, hlo, hhi⟩)
    have := evalR_eq_antiDerivR_add_coeff_zero P x
    rwa [← this]
  have hF_card : F.card ≤ (2 * (n * Q) + 1) ^ n := by
    calc F.card ≤ (boundedPolys (n - 1) (n * Q)).card := Finset.card_erase_le
      _ ≤ (2 * (n * Q) + 1) ^ (n - 1 + 1) := card_boundedPolys_le (n - 1) (n * Q)
      _ = (2 * (n * Q) + 1) ^ n := by rw [Nat.sub_add_cancel hn]
  have hF_cardR : (F.card : ℝ) ≤ ((2 * n * Q + 1 : ℕ) : ℝ) ^ n := by
    have : 2 * (n * Q) + 1 = 2 * n * Q + 1 := by ring
    exact_mod_cast (this ▸ hF_card)
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ ε ∧ m ≤ |derivR P x| ∧ |derivR P x| ≤ M}
      ≤ volume (⋃ R ∈ F, ⋃ c : ℤ, {x ∈ Set.Icc a b |
          |antiDerivR R x + (c : ℝ)| ≤ ε ∧ m ≤ |evalR R x| ∧ |evalR R x| ≤ M}) :=
        measure_mono hsub
    _ ≤ ∑ R ∈ F, volume (⋃ c : ℤ, {x ∈ Set.Icc a b |
          |antiDerivR R x + (c : ℝ)| ≤ ε ∧ m ≤ |evalR R x| ∧ |evalR R x| ≤ M}) :=
        measure_biUnion_finset_le F _
    _ ≤ ∑ R ∈ F, (ENNReal.ofReal ((4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m)) +
          ENNReal.ofReal (4 * ε * (M / m)) * volume {x ∈ Set.Icc a b | |evalR R x| ≤ M}) := by
        refine Finset.sum_le_sum fun R hR => ?_
        have hR0 : R ≠ 0 := (Finset.mem_erase.mp hR).1
        have hRdeg := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).1
        exact measure_fixed_R_shifts_band hn R hR0 hRdeg hab hε hm hmM
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal ((4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m)) +
          ENNReal.ofReal (4 * ε * (M / m)) *
            ∑ R ∈ F, volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (((2 * n * Q + 1 : ℕ) : ℝ) ^ n *
            (4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m)) +
          ENNReal.ofReal (4 * ε * (M / m)) *
            ENNReal.ofReal (((⌊2 * M⌋₊ + 1 : ℕ) : ℝ) *
              ((2 * n * Q + 1 : ℕ) : ℝ) ^ (n - 1) * (b - a)) := by
        refine add_le_add ?_ ?_
        · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ (4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m) := by positivity
          nlinarith
        · gcongr
          have hsum := sum_measure_eval_le (M := M) hab.le (by linarith) (n - 1) (n * Q)
          have hsub_sum : ∑ R ∈ F, volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} ≤
              ∑ R ∈ boundedPolys (n - 1) (n * Q), volume {x ∈ Set.Icc a b | |evalR R x| ≤ M} :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
          exact hsub_sum.trans (hsum.trans_eq (by congr 2; push_cast; ring))
    _ = ENNReal.ofReal (
          ((2 * n * Q + 1 : ℕ) : ℝ) ^ n * (4 * (n : ℝ) + 1) * (1 + 2 * ε) * (2 * ε / m) +
          4 * ε * (M / m) * ((⌊2 * M⌋₊ + 1 : ℕ) : ℝ) *
            ((2 * n * Q + 1 : ℕ) : ℝ) ^ (n - 1) * (b - a)) := by
        have hM_nn : 0 ≤ M := by linarith
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end ExactOrderAlgebraic.Beresnevich
