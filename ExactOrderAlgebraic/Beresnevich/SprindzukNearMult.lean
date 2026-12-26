import ExactOrderAlgebraic.Beresnevich.SprindzukNondeg
import Mathlib.Tactic

/-!
# Near-Multiple-Root Measure Bounds for Primitive Irreducible Polynomials (`n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukNondeg` (without
editing any existing `.lean` files) and establishes unconditional, `sorry`-free results advancing
the final `hmult` obligation of `SprindzukPrimIrred.measure_prim_irred_of_nondeg_and_near_mult`
for all `n ≥ 3`:

## Section 1 — Greedy Vitali 3r Covering & Pointwise-Multiplicity Density Split on `ℝ`
1. **`greedy_vitali_cover_Icc`**: for any finite family of closed intervals
   `τ i = Set.Icc (c i - R i) (c i + R i)` with `0 ≤ R i`, extracts a pairwise-disjoint
   subfamily `D ⊆ S` such that every `τ i` (`i ∈ S`) is contained in `τ3 j` (the 3-dilate of `τ j`)
   for some `j ∈ D` with `R i ≤ R j`.
2. **`measure_union_intervals_by_pointwise_mult`**: for any finite family of measurable subsets
   `σ i ⊆ τ i ⊆ Set.Icc a b` where `τ i = Set.Icc (c i - R i) (c i + R i)` (`0 < R i`) and
   `volume (σ i) ≤ ENNReal.ofReal ρ * volume (τ i)`:
   ```
   volume (⋃ i ∈ S, σ i)
     ≤ ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ)
       + 6 * volume {y ∈ Set.Icc a b | M < (S.filter (fun i => y ∈ τ i)).card}
   ```
   Proved completely from first principles via a density split (`volume (τ i) ≤ 2 * volume (τ i ∩ E_low)`
   vs. `volume (τ i) ≤ 2 * volume (τ i ∩ E_high)`) and `greedy_vitali_cover_Icc`.

## Section 2 — Exact Near-Multiple-Root Taylor / Cluster Bounds on `|y - x| ≤ d₁`
3. **`abs_evalR_le_of_dist_le_d1`** and **`abs_derivR_le_of_dist_le_d1`**:
   for any `P : ℤ[X]` with `P.natDegree = n` (`n ≥ 2`), ordered complex roots `α : Fin n → ℂ`,
   local scale `Λ = |P.leadingCoeff| * ∏_{j ≠ 0} ‖x - α j‖`, and any `y : ℝ` with
   `|y - x| ≤ R` and `‖x - α 0‖ ≤ R ≤ ‖x - α 1‖`:
   - `|evalR P y| ≤ 2 ^ n * Λ * R`
   - `|derivR P y| ≤ n * 2 ^ (n - 1) * Λ`
4. **`abs_evalR_derivR_le_around_root`**: fixed-root version around `α : ℂ` (independent of `x`),
   yielding for `lam = ‖P'(α)‖`, `d₁ = min_{j ≠ 0} ‖α - α j‖`, `|α.im| ≤ R`, and `|y - α.re| ≤ R ≤ d₁ / 2`:
   - `|evalR P y| ≤ 2 ^ n * lam * R`
   - `|derivR P y| ≤ n * 2 ^ (n - 1) * lam`
   and the inverse proximity bound:
   - if `‖(x : ℂ) - α‖ ≤ d₁ / 4`, then `‖(x : ℂ) - α‖ ≤ (4 / 3) ^ (n - 1) * |evalR P x| / lam`.

## Section 3 — Unconditional Moderate Near-Multiple-Root Power-Law Bound (all `n ≥ 3`)
5. **`measure_prim_irred_near_mult_moderate_pow`**: for **all `n ≥ 3`**, `[a, b] ⊆ [-1/2, 1/2]`,
   `Cε > 0`, `ε₁ > 0`, and any `0 < γ ≤ 1/2`, there exist `C₂ > 0` and `Q₂ : ℕ` such that for all
   `Q ≥ Q₂`, the set of `x ∈ [a, b]` admitting a primitive irreducible exact-degree `n`
   polynomial `P` of height `≤ Q` with `|evalR P x| ≤ Cε * Q⁻¹ ^ n`, near-multiple root
   `lam = ‖P'(α 0)‖ ∈ [(2 / (b - a)) * Q ^ (-3/2), Q ^ (-ε₁))`, well-separated from `x`
   (`4 * ‖x - α 0‖ ≤ ‖α 0 - α j‖` for all `j ≠ 0`), and moderate cluster product
   `Q ^ (-(2 - γ)) ≤ lam * ‖α 0 - α j‖` for all `j ≠ 0`, has measure
   `≤ ENNReal.ofReal (C₂ * Q ^ (-(min γ (1 / 4 : ℝ))))`.
   Proved unconditionally using `measure_union_intervals_by_pointwise_mult` with
   `M = (2 * Q + 1) ^ (n - 2)` and `SprindzukNondeg.measure_deg_two_small_eval_bounded_deriv_pow`!
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### Section 1: Greedy Vitali 3r Covering & Pointwise-Multiplicity Density Split on `ℝ` -/

/-- If two closed intervals `[c₁ - R₁, c₁ + R₁]` and `[c₂ - R₂, c₂ + R₂]` intersect and
`R₁ ≤ R₂`, then the first is contained in the 3-dilate `[c₂ - 3 * R₂, c₂ + 3 * R₂]`. -/
private lemma Icc_subset_dilate_three {c₁ c₂ R₁ R₂ : ℝ} (_hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂)
    (hne : (Set.Icc (c₁ - R₁) (c₁ + R₁) ∩ Set.Icc (c₂ - R₂) (c₂ + R₂)).Nonempty) :
    Set.Icc (c₁ - R₁) (c₁ + R₁) ⊆ Set.Icc (c₂ - 3 * R₂) (c₂ + 3 * R₂) := by
  obtain ⟨z, hz1, hz2⟩ := hne
  intro y hy
  constructor <;> linarith [hy.1, hy.2, hz1.1, hz1.2, hz2.1, hz2.2]

/-- Greedy Vitali 3r covering lemma for finite families of closed intervals on `ℝ`. -/
theorem greedy_vitali_cover_Icc {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c R : ι → ℝ) (hR_nn : ∀ i ∈ S, 0 ≤ R i) :
    ∃ D : Finset ι, D ⊆ S ∧
      (D : Set ι).PairwiseDisjoint (fun j => Set.Icc (c j - R j) (c j + R j)) ∧
      ∀ i ∈ S, ∃ j ∈ D, R i ≤ R j ∧
        Set.Icc (c i - R i) (c i + R i) ⊆ Set.Icc (c j - 3 * R j) (c j + 3 * R j) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S R hS
      let τ (i : ι) : Set ℝ := Set.Icc (c i - R i) (c i + R i)
      let S' : Finset ι := S.filter (fun i => Disjoint (τ i) (τ j))
      have hj_not_in_S' : j ∉ S' := by
        intro hmem
        have hdisj : Disjoint (τ j) (τ j) := (Finset.mem_filter.mp hmem).2
        have hj_in_τ : c j ∈ τ j := ⟨by linarith [hR_nn j hj_mem], by linarith [hR_nn j hj_mem]⟩
        exact Set.disjoint_left.mp hdisj hj_in_τ hj_in_τ
      have hS'_ssub : S' ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => hj_not_in_S' (heq ▸ hj_mem)⟩
      have hS'_card_lt : S'.card < k := hn ▸ Finset.card_lt_card hS'_ssub
      obtain ⟨D', hD'_sub, hD'_disj, hD'_cov⟩ :=
        ih S'.card hS'_card_lt S' (fun i hi => hR_nn i (Finset.mem_filter.mp hi).1) rfl
      refine ⟨insert j D', ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hj_mem
        · exact (Finset.mem_filter.mp (hD'_sub hi')).1
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx'
        · rcases hy with rfl | hy'
          · exact absurd rfl hxy
          · exact ((Finset.mem_filter.mp (hD'_sub hy')).2).symm
        · rcases hy with rfl | hy'
          · exact (Finset.mem_filter.mp (hD'_sub hx')).2
          · exact hD'_disj hx' hy' hxy
      · intro i hi
        by_cases hdisj : Disjoint (τ i) (τ j)
        · have hi' : i ∈ S' := Finset.mem_filter.mpr ⟨hi, hdisj⟩
          obtain ⟨j', hj'_mem, hR_le, hsub⟩ := hD'_cov i hi'
          exact ⟨j', Finset.mem_insert_of_mem hj'_mem, hR_le, hsub⟩
        · have hne : (τ i ∩ τ j).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hdisj
          exact ⟨j, Finset.mem_insert_self j D', hj_max i hi,
            Icc_subset_dilate_three (hR_nn i hi) (hj_max i hi) hne⟩
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSe
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- **Pointwise-multiplicity Vitali density-split lemma** on `[a, b]`:
if `σ i ⊆ τ i ⊆ Set.Icc a b` with `τ i = Set.Icc (c i - R i) (c i + R i)` (`0 ≤ R i`) and
`volume (σ i) ≤ ENNReal.ofReal ρ * volume (τ i)`, then for any threshold `M : ℕ`:
```
volume (⋃ i ∈ S, σ i)
  ≤ ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ)
    + 6 * volume {y ∈ Set.Icc a b | M < (S.filter (fun i => y ∈ τ i)).card}
``` -/
theorem measure_union_intervals_by_pointwise_mult {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {σ : ι → Set ℝ} {c R : ι → ℝ} {a b ρ : ℝ} (M : ℕ)
    (_hab : a ≤ b) (hρ : 0 ≤ ρ)
    (hR_nn : ∀ i ∈ S, 0 ≤ R i)
    (hσ_sub : ∀ i ∈ S, σ i ⊆ Set.Icc (c i - R i) (c i + R i))
    (hτ_sub : ∀ i ∈ S, Set.Icc (c i - R i) (c i + R i) ⊆ Set.Icc a b)
    (hdens : ∀ i ∈ S, volume (σ i) ≤ ENNReal.ofReal ρ * volume (Set.Icc (c i - R i) (c i + R i))) :
    volume (⋃ i ∈ S, σ i) ≤
      ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) +
        6 * volume {y ∈ Set.Icc a b |
          M < (S.filter (fun i => y ∈ Set.Icc (c i - R i) (c i + R i))).card} := by
  let τ (i : ι) : Set ℝ := Set.Icc (c i - R i) (c i + R i)
  let E_high : Set ℝ := {y ∈ Set.Icc a b | M < (S.filter (fun i => y ∈ τ i)).card}
  let E_low : Set ℝ := Set.Icc a b \ E_high
  have hE_high_eq : E_high =
      Set.Icc a b ∩ ⋃ T ∈ S.powerset.filter (fun T => M < T.card), ⋂ i ∈ T, τ i := by
    ext y
    simp only [E_high, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro ⟨hy, hcard⟩
      exact ⟨hy, S.filter (fun i => y ∈ τ i), ⟨Finset.filter_subset _ _, hcard⟩,
        fun i hi => (Finset.mem_filter.mp hi).2⟩
    · intro ⟨hy, T, ⟨hT_sub, hT_card⟩, hT_mem⟩
      refine ⟨hy, lt_of_lt_of_le hT_card (Finset.card_le_card fun i hi => ?_)⟩
      exact Finset.mem_filter.mpr ⟨hT_sub hi, hT_mem i hi⟩
  have hE_high_meas : MeasurableSet E_high := by
    rw [hE_high_eq]
    refine measurableSet_Icc.inter <| Finset.measurableSet_biUnion _ fun T _ =>
      Finset.measurableSet_biInter _ fun _ _ => measurableSet_Icc
  let S_low : Finset ι := S.filter (fun i => volume (τ i) ≤ 2 * volume (τ i ∩ E_low))
  let S_high : Finset ι := S.filter (fun i => ¬ (volume (τ i) ≤ 2 * volume (τ i ∩ E_low)))
  have hS_split : (⋃ i ∈ S, σ i) ⊆ (⋃ i ∈ S_low, σ i) ∪ (⋃ i ∈ S_high, σ i) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
    by_cases h : volume (τ i) ≤ 2 * volume (τ i ∩ E_low)
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hi, h⟩) hyi)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hi, h⟩) hyi)
  have hlow_bound : volume (⋃ i ∈ S_low, σ i) ≤ ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) := by
    have hsum_ind : ∑ i ∈ S_low, volume (τ i ∩ E_low) ≤ (M : ℝ≥0∞) * volume E_low := by
      have h1 : ∀ i ∈ S_low, volume (τ i ∩ E_low) = ∫⁻ y in E_low, (τ i).indicator (1 : ℝ → ℝ≥0∞) y := by
        intro i _
        rw [lintegral_indicator_one measurableSet_Icc, Measure.restrict_apply measurableSet_Icc]
      calc ∑ i ∈ S_low, volume (τ i ∩ E_low)
          = ∑ i ∈ S_low, ∫⁻ y in E_low, (τ i).indicator (1 : ℝ → ℝ≥0∞) y :=
            Finset.sum_congr rfl h1
        _ = ∫⁻ y in E_low, ∑ i ∈ S_low, (τ i).indicator (1 : ℝ → ℝ≥0∞) y :=
            (lintegral_finsetSum S_low fun _ _ => measurable_const.indicator measurableSet_Icc).symm
        _ ≤ ∫⁻ _y in E_low, (M : ℝ≥0∞) := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun y hy => ?_)
            have hcnt : ∑ i ∈ S_low, (τ i).indicator (1 : ℝ → ℝ≥0∞) y =
                ((S_low.filter (fun i => y ∈ τ i)).card : ℝ≥0∞) := by
              calc ∑ i ∈ S_low, (τ i).indicator (1 : ℝ → ℝ≥0∞) y
                  = ∑ i ∈ S_low, (if y ∈ τ i then (1 : ℝ≥0∞) else 0) :=
                    Finset.sum_congr rfl fun i _ => by by_cases hiy : y ∈ τ i <;> simp [Set.indicator, hiy]
                _ = ((S_low.filter (fun i => y ∈ τ i)).card : ℝ≥0∞) := by
                    simp [Finset.sum_boole (R := ℝ≥0∞) (fun i => y ∈ τ i) S_low]
            rw [hcnt]
            have hle_S : (S_low.filter (fun i => y ∈ τ i)).card ≤ (S.filter (fun i => y ∈ τ i)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
            have hle_M : (S.filter (fun i => y ∈ τ i)).card ≤ M := by
              by_contra hgt
              push Not at hgt
              exact hy.2 ⟨hy.1, hgt⟩
            exact_mod_cast hle_S.trans hle_M
        _ = (M : ℝ≥0∞) * volume E_low := setLIntegral_const E_low (M : ℝ≥0∞)
    have hE_low_vol : volume E_low ≤ ENNReal.ofReal (b - a) :=
      (measure_mono Set.sdiff_subset).trans_eq Real.volume_Icc
    calc volume (⋃ i ∈ S_low, σ i)
        ≤ ∑ i ∈ S_low, volume (σ i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ S_low, ENNReal.ofReal ρ * volume (τ i) :=
          Finset.sum_le_sum fun i hi => hdens i (Finset.mem_filter.mp hi).1
      _ = ENNReal.ofReal ρ * ∑ i ∈ S_low, volume (τ i) := (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal ρ * ∑ i ∈ S_low, (2 * volume (τ i ∩ E_low)) :=
          mul_le_mul_right (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2) _
      _ = ENNReal.ofReal ρ * (2 * ∑ i ∈ S_low, volume (τ i ∩ E_low)) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ρ * (2 * ((M : ℝ≥0∞) * volume E_low)) :=
          mul_le_mul_right (mul_le_mul_right hsum_ind 2) _
      _ ≤ ENNReal.ofReal ρ * (2 * ((M : ℝ≥0∞) * ENNReal.ofReal (b - a))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hE_low_vol _) 2) _
      _ = ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_natCast M,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_mul hρ]
          congr 1; ring
  have hhigh_bound : volume (⋃ i ∈ S_high, σ i) ≤ 6 * volume E_high := by
    obtain ⟨D, hD_sub, hD_disj, hD_cov⟩ :=
      greedy_vitali_cover_Icc S_high c R (fun i hi => hR_nn i (Finset.mem_filter.mp hi).1)
    have hD_dens : ∀ j ∈ D, volume (τ j) ≤ 2 * volume (τ j ∩ E_high) := by
      intro j hj
      have hj_hi := Finset.mem_filter.mp (hD_sub hj)
      have hlt : 2 * volume (τ j ∩ E_low) < volume (τ j) := lt_of_not_ge hj_hi.2
      have hsplit : volume (τ j) = volume (τ j ∩ E_low) + volume (τ j ∩ E_high) := by
        have hdisj : Disjoint (τ j ∩ E_low) (τ j ∩ E_high) :=
          Set.disjoint_iff_inter_eq_empty.mpr (by
            ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            intro ⟨⟨_, hl⟩, ⟨_, hh⟩⟩; exact hl.2 hh)
        have hunion : (τ j ∩ E_low) ∪ (τ j ∩ E_high) = τ j := by
          ext y; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hy
            by_cases hh : y ∈ E_high
            · exact Or.inr ⟨hy, hh⟩
            · exact Or.inl ⟨hy, hτ_sub j hj_hi.1 hy, hh⟩
        calc volume (τ j) = volume ((τ j ∩ E_low) ∪ (τ j ∩ E_high)) := by rw [hunion]
          _ = volume (τ j ∩ E_low) + volume (τ j ∩ E_high) :=
              measure_union hdisj (measurableSet_Icc.inter hE_high_meas)
      have hfin : volume (τ j ∩ E_low) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono (Set.inter_subset_left.trans (hτ_sub j hj_hi.1)))
      have hle_eh : volume (τ j ∩ E_low) ≤ volume (τ j ∩ E_high) := by
        by_contra hgt
        push Not at hgt
        have hcontra : volume (τ j) < 2 * volume (τ j ∩ E_low) := by
          rw [hsplit, two_mul]
          exact ENNReal.add_lt_add_left hfin hgt
        exact not_lt_of_ge hcontra.le hlt
      calc volume (τ j) = volume (τ j ∩ E_low) + volume (τ j ∩ E_high) := hsplit
        _ ≤ volume (τ j ∩ E_high) + volume (τ j ∩ E_high) := add_le_add_left hle_eh _
        _ = 2 * volume (τ j ∩ E_high) := (two_mul _).symm
    have hD_vol_3 : ∀ j ∈ D, volume (Set.Icc (c j - 3 * R j) (c j + 3 * R j)) = 3 * volume (τ j) := by
      intro j _
      rw [Real.volume_Icc, Real.volume_Icc]
      have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
      rw [h3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1; ring
    have hunion_sub : (⋃ i ∈ S_high, σ i) ⊆
        ⋃ j ∈ D, Set.Icc (c j - 3 * R j) (c j + 3 * R j) := by
      intro y hy
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨j, hj, _, hsub⟩ := hD_cov i hi
      exact Set.mem_biUnion hj (hsub (hσ_sub i (Finset.mem_filter.mp hi).1 hyi))
    have hD_inter_disj : (D : Set ι).PairwiseDisjoint (fun j => τ j ∩ E_high) := by
      intro x hx y hy hxy
      exact (hD_disj hx hy hxy).mono Set.inter_subset_left Set.inter_subset_left
    calc volume (⋃ i ∈ S_high, σ i)
        ≤ volume (⋃ j ∈ D, Set.Icc (c j - 3 * R j) (c j + 3 * R j)) := measure_mono hunion_sub
      _ ≤ ∑ j ∈ D, volume (Set.Icc (c j - 3 * R j) (c j + 3 * R j)) := measure_biUnion_finset_le _ _
      _ = ∑ j ∈ D, 3 * volume (τ j) := Finset.sum_congr rfl hD_vol_3
      _ ≤ ∑ j ∈ D, 3 * (2 * volume (τ j ∩ E_high)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_right (hD_dens j hj) 3
      _ = 6 * ∑ j ∈ D, volume (τ j ∩ E_high) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring_nf
      _ = 6 * volume (⋃ j ∈ D, τ j ∩ E_high) := by
          rw [measure_biUnion_finset hD_inter_disj (fun _ _ => measurableSet_Icc.inter hE_high_meas)]
      _ ≤ 6 * volume E_high :=
          mul_le_mul_right (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)) 6
  calc volume (⋃ i ∈ S, σ i)
      ≤ volume ((⋃ i ∈ S_low, σ i) ∪ (⋃ i ∈ S_high, σ i)) := measure_mono hS_split
    _ ≤ volume (⋃ i ∈ S_low, σ i) + volume (⋃ i ∈ S_high, σ i) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) + 6 * volume E_high :=
        add_le_add hlow_bound hhigh_bound

/-! ### Section 2: Exact Near-Multiple-Root Taylor / Cluster Bounds -/

/-- Complex derivative of a product of linear factors `∏ j : Fin n, (X - C (α j))`. -/
private lemma eval_derivative_prod_linear {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    Polynomial.eval z (Polynomial.derivative (∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))) =
      ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (z - α j) := by
  rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd : Polynomial.derivative (Polynomial.X - Polynomial.C (α k)) = (1 : ℂ[X]) := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
  rw [hd, mul_one, Polynomial.eval_prod]
  simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Exact `|evalR P y| ≤ 2 ^ n * Λ * R` bound on `|y - x| ≤ R` whenever `d₀ ≤ R ≤ d₁`,
where `Λ = |P.leadingCoeff| * ∏ j ≠ 0, ‖(x : ℂ) - α j‖`. -/
theorem abs_evalR_le_of_dist_le_d1 {P : ℤ[X]} {n : ℕ} {x y R : ℝ} {α : Fin n → ℂ}
    (hn : 2 ≤ n)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖)
    (hy : |y - x| ≤ R)
    (hd0 : ‖(x : ℂ) - α ⟨0, by omega⟩‖ ≤ R)
    (hd1 : R ≤ ‖(x : ℂ) - α ⟨1, by omega⟩‖) :
    |evalR P y| ≤ (2 : ℝ) ^ n *
      (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖(x : ℂ) - α j‖) * R := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hd0
  have hev_norm : |evalR P y| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(y : ℂ) - α j‖ := by
    let Pc := P.map (Int.castRingHom ℂ)
    have hcy : Pc.eval (y : ℂ) = ((evalR P y : ℝ) : ℂ) := by
      have h1 : Polynomial.aeval (y : ℂ) P = ((Polynomial.aeval y P : ℝ) : ℂ) := by
        simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) y P)
      simpa [Pc, evalR, Polynomial.aeval_def, Polynomial.eval_map] using h1
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcy]
    change ‖(P.map (Int.castRingHom ℂ)).eval (y : ℂ)‖ = _
    rw [hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
      Complex.norm_intCast]
  have hyx : ‖(y : ℂ) - (x : ℂ)‖ ≤ R := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hy
  have h0_le : ‖(y : ℂ) - α z0‖ ≤ 2 * R := by
    calc ‖(y : ℂ) - α z0‖ = ‖((y : ℂ) - (x : ℂ)) + ((x : ℂ) - α z0)‖ := by congr 1; ring
      _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - α z0‖ := norm_add_le _ _
      _ ≤ R + R := add_le_add hyx hd0
      _ = 2 * R := by ring
  have hj_le : ∀ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖ ≤ 2 * ‖(x : ℂ) - α j‖ := by
    intro j hj
    have hj_ne : j ≠ z0 := Finset.ne_of_mem_erase hj
    have hz1_le : z1 ≤ j := Fin.mk_le_mk.mpr (by
      have : j.val ≠ 0 := fun h => hj_ne (Fin.ext h)
      omega)
    have hR_le_dj : R ≤ ‖(x : ℂ) - α j‖ := hd1.trans (hord z1 j hz1_le)
    calc ‖(y : ℂ) - α j‖ = ‖((y : ℂ) - (x : ℂ)) + ((x : ℂ) - α j)‖ := by congr 1; ring
      _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - α j‖ := norm_add_le _ _
      _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α j‖ := add_le_add (hyx.trans hR_le_dj) le_rfl
      _ = 2 * ‖(x : ℂ) - α j‖ := by ring
  have hprod_le : ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖ ≤
      (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
    have hcard : (Finset.univ.erase z0).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    calc ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖
        ≤ ∏ j ∈ Finset.univ.erase z0, (2 * ‖(x : ℂ) - α j‖) := by
          gcongr with j hj; exact hj_le j hj
      _ = (2 : ℝ) ^ (Finset.univ.erase z0).card * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by rw [hcard]
  have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [hev_norm, ← Finset.mul_prod_erase Finset.univ (fun j => ‖(y : ℂ) - α j‖) (Finset.mem_univ z0)]
  calc |(P.leadingCoeff : ℝ)| * (‖(y : ℂ) - α z0‖ * ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖)
      ≤ |(P.leadingCoeff : ℝ)| * ((2 * R) *
          ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h0_le hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
          (abs_nonneg _)
    _ = ((2 : ℝ) * (2 : ℝ) ^ (n - 1)) *
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) * R := by ring
    _ = (2 : ℝ) ^ n *
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) * R := by rw [hpow]

/-- Exact `|derivR P y| ≤ n * 2 ^ (n - 1) * Λ` bound on `|y - x| ≤ R` whenever `d₀ ≤ R ≤ d₁`,
where `Λ = |P.leadingCoeff| * ∏ j ≠ 0, ‖(x : ℂ) - α j‖`. -/
theorem abs_derivR_le_of_dist_le_d1 {P : ℤ[X]} {n : ℕ} {x y R : ℝ} {α : Fin n → ℂ}
    (hn : 2 ≤ n)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖)
    (hy : |y - x| ≤ R)
    (hd0 : ‖(x : ℂ) - α ⟨0, by omega⟩‖ ≤ R)
    (hd1 : R ≤ ‖(x : ℂ) - α ⟨1, by omega⟩‖) :
    |derivR P y| ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) *
      (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖(x : ℂ) - α j‖) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hyx : ‖(y : ℂ) - (x : ℂ)‖ ≤ R := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hy
  have hdv_norm : |derivR P y| =
      |(P.leadingCoeff : ℝ)| * ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖ := by
    let Dc := (Polynomial.derivative P).map (Int.castRingHom ℂ)
    have hcy : Dc.eval (y : ℂ) = ((derivR P y : ℝ) : ℂ) := by
      have h1 : Polynomial.aeval (y : ℂ) (Polynomial.derivative P) =
          ((Polynomial.aeval y (Polynomial.derivative P) : ℝ) : ℂ) := by
        simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) y (Polynomial.derivative P))
      simpa [Dc, derivR, Polynomial.aeval_def, Polynomial.eval_map] using h1
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcy]
    have hd_map : Dc = Polynomial.derivative (P.map (Int.castRingHom ℂ)) :=
      (Polynomial.derivative_map P (Int.castRingHom ℂ)).symm
    rw [hd_map, hfac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        eval_derivative_prod_linear, norm_mul, Complex.norm_intCast]
  have h0_le : ‖(y : ℂ) - α z0‖ ≤ 2 * R := by
    calc ‖(y : ℂ) - α z0‖ = ‖((y : ℂ) - (x : ℂ)) + ((x : ℂ) - α z0)‖ := by congr 1; ring
      _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - α z0‖ := norm_add_le _ _
      _ ≤ R + R := add_le_add hyx hd0
      _ = 2 * R := by ring
  have hj_le : ∀ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖ ≤ 2 * ‖(x : ℂ) - α j‖ := by
    intro j hj
    have hj_ne : j ≠ z0 := Finset.ne_of_mem_erase hj
    have hz1_le : z1 ≤ j := Fin.mk_le_mk.mpr (by
      have : j.val ≠ 0 := fun h => hj_ne (Fin.ext h)
      omega)
    have hR_le_dj : R ≤ ‖(x : ℂ) - α j‖ := hd1.trans (hord z1 j hz1_le)
    calc ‖(y : ℂ) - α j‖ = ‖((y : ℂ) - (x : ℂ)) + ((x : ℂ) - α j)‖ := by congr 1; ring
      _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - α j‖ := norm_add_le _ _
      _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α j‖ := add_le_add (hyx.trans hR_le_dj) le_rfl
      _ = 2 * ‖(x : ℂ) - α j‖ := by ring
  have hterm_le : ∀ k : Fin n, ∏ j ∈ Finset.univ.erase k, ‖(y : ℂ) - α j‖ ≤
      (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
    intro k
    have hcard : (Finset.univ.erase z0).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    by_cases hk0 : k = z0
    · subst hk0
      calc ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖
          ≤ ∏ j ∈ Finset.univ.erase z0, (2 * ‖(x : ℂ) - α j‖) := by
            gcongr with j hj; exact hj_le j hj
        _ = (2 : ℝ) ^ (Finset.univ.erase z0).card * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by rw [hcard]
    · have hk_mem : k ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
      have hz0_mem : z0 ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hk0, Finset.mem_univ z0⟩
      have h0_le_dk : ‖(y : ℂ) - α z0‖ ≤ 2 * ‖(x : ℂ) - α k‖ := by
        have hz1_le : z1 ≤ k := Fin.mk_le_mk.mpr (by
          have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          omega)
        exact h0_le.trans (mul_le_mul_of_nonneg_left (hd1.trans (hord z1 k hz1_le)) (by norm_num))
      have herase_eq : (Finset.univ.erase k).erase z0 = (Finset.univ.erase z0).erase k := by
        ext j; simp [and_comm]
      have hrest : ∏ j ∈ (Finset.univ.erase k).erase z0, ‖(y : ℂ) - α j‖ ≤
          ∏ j ∈ (Finset.univ.erase z0).erase k, (2 * ‖(x : ℂ) - α j‖) := by
        rw [herase_eq]
        gcongr with j hj
        exact hj_le j (Finset.mem_of_mem_erase hj)
      rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun j => ‖(y : ℂ) - α j‖) hz0_mem]
      calc ‖(y : ℂ) - α z0‖ * ∏ j ∈ (Finset.univ.erase k).erase z0, ‖(y : ℂ) - α j‖
          ≤ (2 * ‖(x : ℂ) - α k‖) * ∏ j ∈ (Finset.univ.erase z0).erase k, (2 * ‖(x : ℂ) - α j‖) :=
            mul_le_mul h0_le_dk hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = ∏ j ∈ Finset.univ.erase z0, (2 * ‖(x : ℂ) - α j‖) :=
            Finset.mul_prod_erase (Finset.univ.erase z0) (fun j => 2 * ‖(x : ℂ) - α j‖) hk_mem
        _ = (2 : ℝ) ^ (Finset.univ.erase z0).card * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by rw [hcard]
  have hsum_le : ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖ ≤
      (n : ℝ) * (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
    calc ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖
        ≤ ∑ k : Fin n, ‖∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖ := norm_sum_le _ _
      _ = ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ‖(y : ℂ) - α j‖ :=
          Finset.sum_congr rfl fun _ _ => norm_prod _ _
      _ ≤ ∑ _k : Fin n, ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = (n : ℝ) * ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) := by simp
      _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by ring
  rw [hdv_norm]
  calc |(P.leadingCoeff : ℝ)| * ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖
      ≤ |(P.leadingCoeff : ℝ)| *
          ((n : ℝ) * (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) *
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) := by ring

/-- Fixed-root cluster bounds around `α 0`: if `‖α 0 - α j‖ ≥ 2 * R` for all `j ≠ 0` and
`|α 0.im| ≤ R`, then for every `y : ℝ` with `|y - α 0.re| ≤ R`:
- `|evalR P y| ≤ 2 ^ n * lam * R`
- `|derivR P y| ≤ n * 2 ^ (n - 1) * lam`,
where `lam = |P.leadingCoeff| * ∏ j ≠ 0, ‖α 0 - α j‖`. -/
theorem abs_evalR_derivR_le_around_root {P : ℤ[X]} {n : ℕ} {y R : ℝ} {α : Fin n → ℂ}
    (hn : 2 ≤ n)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hy : |y - (α ⟨0, by omega⟩).re| ≤ R)
    (him : |(α ⟨0, by omega⟩).im| ≤ R)
    (hd1 : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → 2 * R ≤ ‖α ⟨0, by omega⟩ - α j‖) :
    let z0 : Fin n := ⟨0, by omega⟩
    let lam : ℝ := |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
    |evalR P y| ≤ (2 : ℝ) ^ n * lam * R ∧
      |derivR P y| ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) * lam := by
  dsimp only
  let z0 : Fin n := ⟨0, by omega⟩
  let lam : ℝ := |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
  have h0_le : ‖(y : ℂ) - α z0‖ ≤ 2 * R := by
    have hre : |((y : ℂ) - α z0).re| ≤ R := by simpa using hy
    have hi : |((y : ℂ) - α z0).im| ≤ R := by simpa [abs_neg] using him
    calc ‖(y : ℂ) - α z0‖
        ≤ |((y : ℂ) - α z0).re| + |((y : ℂ) - α z0).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ R + R := add_le_add hre hi
      _ = 2 * R := by ring
  have hj_le : ∀ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖ ≤ 2 * ‖α z0 - α j‖ := by
    intro j hj
    have h2R := hd1 j (Finset.ne_of_mem_erase hj)
    calc ‖(y : ℂ) - α j‖ = ‖((y : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
      _ ≤ ‖(y : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _
      _ ≤ 2 * R + ‖α z0 - α j‖ := add_le_add_left h0_le _
      _ ≤ ‖α z0 - α j‖ + ‖α z0 - α j‖ := add_le_add_left h2R _
      _ = 2 * ‖α z0 - α j‖ := by ring
  have hcard : (Finset.univ.erase z0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  constructor
  · have hev_norm : |evalR P y| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(y : ℂ) - α j‖ := by
      let Pc := P.map (Int.castRingHom ℂ)
      have hcy : Pc.eval (y : ℂ) = ((evalR P y : ℝ) : ℂ) := by
        have h1 : Polynomial.aeval (y : ℂ) P = ((Polynomial.aeval y P : ℝ) : ℂ) := by
          simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) y P)
        simpa [Pc, evalR, Polynomial.aeval_def, Polynomial.eval_map] using h1
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcy]
      change ‖(P.map (Int.castRingHom ℂ)).eval (y : ℂ)‖ = _
      rw [hfac]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
        Complex.norm_intCast]
    have hprod_le : ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖ ≤
        (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
      calc ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖
          ≤ ∏ j ∈ Finset.univ.erase z0, (2 * ‖α z0 - α j‖) := by
            gcongr with j hj; exact hj_le j hj
        _ = (2 : ℝ) ^ (Finset.univ.erase z0).card * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by rw [hcard]
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    rw [hev_norm, ← Finset.mul_prod_erase Finset.univ (fun j => ‖(y : ℂ) - α j‖) (Finset.mem_univ z0)]
    calc |(P.leadingCoeff : ℝ)| * (‖(y : ℂ) - α z0‖ * ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖)
        ≤ |(P.leadingCoeff : ℝ)| * ((2 * R) *
            ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h0_le hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (by linarith [(abs_nonneg (α z0).im).trans him]))
            (abs_nonneg _)
      _ = ((2 : ℝ) * (2 : ℝ) ^ (n - 1)) * lam * R := by dsimp [lam]; ring
      _ = (2 : ℝ) ^ n * lam * R := by rw [hpow]
  · have hdv_norm : |derivR P y| =
        |(P.leadingCoeff : ℝ)| * ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖ := by
      let Dc := (Polynomial.derivative P).map (Int.castRingHom ℂ)
      have hcy : Dc.eval (y : ℂ) = ((derivR P y : ℝ) : ℂ) := by
        have h1 : Polynomial.aeval (y : ℂ) (Polynomial.derivative P) =
            ((Polynomial.aeval y (Polynomial.derivative P) : ℝ) : ℂ) := by
          simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) y (Polynomial.derivative P))
        simpa [Dc, derivR, Polynomial.aeval_def, Polynomial.eval_map] using h1
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcy]
      have hd_map : Dc = Polynomial.derivative (P.map (Int.castRingHom ℂ)) :=
        (Polynomial.derivative_map P (Int.castRingHom ℂ)).symm
      rw [hd_map, hfac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
          eval_derivative_prod_linear, norm_mul, Complex.norm_intCast]
    have hterm_le : ∀ k : Fin n, ∏ j ∈ Finset.univ.erase k, ‖(y : ℂ) - α j‖ ≤
        (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
      intro k
      by_cases hk0 : k = z0
      · subst hk0
        calc ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - α j‖
            ≤ ∏ j ∈ Finset.univ.erase z0, (2 * ‖α z0 - α j‖) := by
              gcongr with j hj; exact hj_le j hj
          _ = (2 : ℝ) ^ (Finset.univ.erase z0).card * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by rw [hcard]
      · have hk_mem : k ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
        have hz0_mem : z0 ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hk0, Finset.mem_univ z0⟩
        have h0_le_dk : ‖(y : ℂ) - α z0‖ ≤ 2 * ‖α z0 - α k‖ := by
          linarith [h0_le, hd1 k hk0, norm_nonneg (α z0 - α k)]
        have herase_eq : (Finset.univ.erase k).erase z0 = (Finset.univ.erase z0).erase k := by
          ext j; simp [and_comm]
        have hrest : ∏ j ∈ (Finset.univ.erase k).erase z0, ‖(y : ℂ) - α j‖ ≤
            ∏ j ∈ (Finset.univ.erase z0).erase k, (2 * ‖α z0 - α j‖) := by
          rw [herase_eq]
          gcongr with j hj
          exact hj_le j (Finset.mem_of_mem_erase hj)
        rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun j => ‖(y : ℂ) - α j‖) hz0_mem]
        calc ‖(y : ℂ) - α z0‖ * ∏ j ∈ (Finset.univ.erase k).erase z0, ‖(y : ℂ) - α j‖
            ≤ (2 * ‖α z0 - α k‖) * ∏ j ∈ (Finset.univ.erase z0).erase k, (2 * ‖α z0 - α j‖) :=
              mul_le_mul h0_le_dk hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = ∏ j ∈ Finset.univ.erase z0, (2 * ‖α z0 - α j‖) :=
              Finset.mul_prod_erase (Finset.univ.erase z0) (fun j => 2 * ‖α z0 - α j‖) hk_mem
          _ = (2 : ℝ) ^ (Finset.univ.erase z0).card * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by rw [hcard]
    have hsum_le : ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖ ≤
        (n : ℝ) * (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
      calc ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖
          ≤ ∑ k : Fin n, ‖∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖ := norm_sum_le _ _
        _ = ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ‖(y : ℂ) - α j‖ :=
            Finset.sum_congr rfl fun _ _ => norm_prod _ _
        _ ≤ ∑ _k : Fin n, ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) :=
            Finset.sum_le_sum fun k _ => hterm_le k
        _ = (n : ℝ) * ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) := by simp
        _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by ring
    rw [hdv_norm]
    calc |(P.leadingCoeff : ℝ)| * ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖
        ≤ |(P.leadingCoeff : ℝ)| *
            ((n : ℝ) * (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) * lam := by dsimp [lam]; ring

/-- Fixed-root inverse proximity bound: if `4 * ‖(x : ℂ) - α 0‖ ≤ ‖α 0 - α j‖` for all `j ≠ 0`
and `lam = |P.leadingCoeff| * ∏ j ≠ 0, ‖α 0 - α j‖ > 0`, then
`‖(x : ℂ) - α 0‖ ≤ (4 / 3) ^ (n - 1) * |evalR P x| / lam`. -/
lemma norm_sub_root_le_of_well_separated {P : ℤ[X]} {n : ℕ} {x : ℝ} {α : Fin n → ℂ}
    (hn : 2 ≤ n)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hsep : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → 4 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ ≤ ‖α ⟨0, by omega⟩ - α j‖)
    (hlam : 0 < |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖) :
    ‖(x : ℂ) - α ⟨0, by omega⟩‖ ≤
      (4 / 3 : ℝ) ^ (n - 1) * |evalR P x| /
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let lam : ℝ := |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
  have hev_norm : |evalR P x| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(x : ℂ) - α j‖ := by
    let Pc := P.map (Int.castRingHom ℂ)
    have hcx : Pc.eval (x : ℂ) = ((evalR P x : ℝ) : ℂ) := by
      have h1 : Polynomial.aeval (x : ℂ) P = ((Polynomial.aeval x P : ℝ) : ℂ) := by
        simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x P)
      simpa [Pc, evalR, Polynomial.aeval_def, Polynomial.eval_map] using h1
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcx]
    change ‖(P.map (Int.castRingHom ℂ)).eval (x : ℂ)‖ = _
    rw [hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
      Complex.norm_intCast]
  have hj_ge : ∀ j ∈ Finset.univ.erase z0, (3 / 4 : ℝ) * ‖α z0 - α j‖ ≤ ‖(x : ℂ) - α j‖ := by
    intro j hj
    have hs := hsep j (Finset.ne_of_mem_erase hj)
    have htri : ‖α z0 - α j‖ ≤ ‖(x : ℂ) - α z0‖ + ‖(x : ℂ) - α j‖ := by
      calc ‖α z0 - α j‖ = ‖((x : ℂ) - α j) - ((x : ℂ) - α z0)‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
        _ = ‖(x : ℂ) - α z0‖ + ‖(x : ℂ) - α j‖ := add_comm _ _
    linarith
  have hcard : (Finset.univ.erase z0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hprod_ge : (3 / 4 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ ≤
      ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
    calc (3 / 4 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
        = ∏ j ∈ Finset.univ.erase z0, ((3 / 4 : ℝ) * ‖α z0 - α j‖) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
          gcongr with j hj; exact hj_ge j hj
  have hmul_le : ‖(x : ℂ) - α z0‖ * ((3 / 4 : ℝ) ^ (n - 1) * lam) ≤ |evalR P x| := by
    rw [hev_norm, ← Finset.mul_prod_erase Finset.univ (fun j => ‖(x : ℂ) - α j‖) (Finset.mem_univ z0)]
    calc ‖(x : ℂ) - α z0‖ * ((3 / 4 : ℝ) ^ (n - 1) * lam)
        = |(P.leadingCoeff : ℝ)| *
            (‖(x : ℂ) - α z0‖ * ((3 / 4 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖)) := by
          dsimp [lam]; ring
      _ ≤ |(P.leadingCoeff : ℝ)| *
            (‖(x : ℂ) - α z0‖ * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _))
            (abs_nonneg _)
  have hinv_eq : (4 / 3 : ℝ) ^ (n - 1) = ((3 / 4 : ℝ) ^ (n - 1))⁻¹ := by
    rw [← inv_pow]; congr 1; norm_num
  rw [le_div_iff₀ hlam, hinv_eq, mul_comm (((3 / 4 : ℝ) ^ (n - 1))⁻¹), inv_eq_one_div,
      mul_one_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### Section 3: Unconditional Moderate Near-Multiple-Root Power-Law Bound (`n ≥ 3`) -/

/-- For a factorization `P.map (Int.castRingHom ℂ) = C (P.leadingCoeff : ℂ) * ∏ j, (X - C (α j))`,
the derivative norm at `α 0` equals `|P.leadingCoeff| * ∏ j ≠ 0, ‖α 0 - α j‖`. -/
private lemma norm_deriv_at_root_eq_prod_of_fac {P : ℤ[X]} {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    ‖Polynomial.eval (α ⟨0, by omega⟩)
        (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ =
      |(P.leadingCoeff : ℝ)| *
        ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let Qp : ℂ[X] := Polynomial.C (P.leadingCoeff : ℂ) *
    ∏ j ∈ Finset.univ.erase z0, (Polynomial.X - Polynomial.C (α j))
  have hfac' : P.map (Int.castRingHom ℂ) = (Polynomial.X - Polynomial.C (α z0)) * Qp := by
    rw [hfac, ← Finset.mul_prod_erase Finset.univ
      (fun j : Fin n => Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ z0)]
    dsimp [Qp]; ring
  have hd_eval : Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ))) =
      Polynomial.eval (α z0) Qp := by
    rw [hfac']
    simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
  change ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ = _
  rw [hd_eval]
  dsimp [Qp]
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
    Complex.norm_intCast]
  left; rfl

/-- **Unconditional moderate near-multiple-root power-law bound (all `n ≥ 3`)**:
For any `n ≥ 3`, `[a, b] ⊆ [-1/2, 1/2]`, `Cε > 0`, `ε₁ > 0`, and `0 < γ ≤ 1/2`, the set of
`x ∈ [a, b]` admitting a primitive irreducible exact-degree `n` polynomial `P` of height `≤ Q`
with `|evalR P x| ≤ Cε * Q⁻¹ ^ n`, near-multiple root
`(2 / (b - a)) * Q^(-3/2) ≤ ‖P'(α 0)‖ < Q^(-ε₁)`, well-separated from `x`
(`4 * ‖x - α 0‖ ≤ ‖α 0 - α j‖` for all `j ≠ 0`), and moderate cluster product
`Q^(-(2 - γ)) ≤ ‖P'(α 0)‖ * ‖α 0 - α j‖` for all `j ≠ 0` has Lebesgue measure
`≤ ENNReal.ofReal (C₂ * Q ^ (-(min γ (1 / 4 : ℝ))))` for all sufficiently large `Q`. -/
theorem measure_prim_irred_near_mult_moderate_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε ε₁ γ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hε₁ : 0 < ε₁) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2) :
    ∃ (C₂ : ℝ) (Q₂ : ℕ), 0 < C₂ ∧ ∀ Q : ℕ, Q₂ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (2 / (b - a)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            ‖Polynomial.eval (α ⟨0, by omega⟩)
                (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ ∧
          ‖Polynomial.eval (α ⟨0, by omega⟩)
              (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁) ∧
          (∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
            4 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ ≤ ‖α ⟨0, by omega⟩ - α j‖ ∧
            (Q : ℝ) ^ (-(2 - γ)) ≤
              ‖Polynomial.eval (α ⟨0, by omega⟩)
                  (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
                ‖α ⟨0, by omega⟩ - α j‖)} ≤
        ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-(min γ (1 / 4 : ℝ)))) := by
  classical
  by_cases hab : a < b
  · let C₀ : ℝ := 2 * (2 : ℝ) ^ n
    let M₀ : ℝ := (n : ℝ) * (2 : ℝ) ^ n
    obtain ⟨C', Q_deg2, hC'_pos, hQ_deg2⟩ :=
      measure_deg_two_small_eval_bounded_deriv_pow (δ := 1 / 2) (C₀ := C₀) (M₀ := M₀)
        (by norm_num) (by positivity) (by positivity)
    let C_rad : ℝ := (4 / 3 : ℝ) ^ (n - 1) * Cε
    let δ : ℝ := min γ (1 / 4 : ℝ)
    let C_low : ℝ := 2 * (b - a) * (3 : ℝ) ^ (n - 2) * (20 * C_rad)
    let C₂ : ℝ := C_low + 6 * C'
    let Q₂ : ℕ := max 2 (max Q_deg2 (Nat.ceil (10 * C_rad) + 2))
    refine ⟨C₂, Q₂, by positivity, fun Q hQ => ?_⟩
    have hQ_ge2 : 2 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_ge1 : 1 ≤ Q := by omega
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
    have hQ_2 : Q_deg2 ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
    have h10C_Q : 10 * C_rad ≤ (Q : ℝ) := by
      have hc := Nat.le_ceil (10 * C_rad)
      have hleN : Nat.ceil (10 * C_rad) ≤ Q := by
        have := (le_max_right _ _).trans ((le_max_right _ _).trans hQ); omega
      have hleR : (Nat.ceil (10 * C_rad) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hleN
      linarith
    have h4C_Q : 5 * C_rad ≤ (Q : ℝ) := by linarith [show 0 < C_rad by positivity]
    let Target : Set ℝ := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧
      ∃ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
        (2 / (b - a)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          ‖Polynomial.eval (α ⟨0, by omega⟩)
              (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ ∧
        ‖Polynomial.eval (α ⟨0, by omega⟩)
            (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁) ∧
        (∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
          4 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ ≤ ‖α ⟨0, by omega⟩ - α j‖ ∧
          (Q : ℝ) ^ (-(2 - γ)) ≤
            ‖Polynomial.eval (α ⟨0, by omega⟩)
                (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
              ‖α ⟨0, by omega⟩ - α j‖)}
    let lamOf (P : ℤ[X]) (α0 : ℂ) : ℝ :=
      ‖Polynomial.eval α0 (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖
    let d1Of (P : ℤ[X]) (α0 : ℂ) : ℝ :=
      let Pc := P.map (Int.castRingHom ℂ)
      let others := Pc.roots.toFinset.erase α0
      if h : others.Nonempty then others.inf' h (fun β => ‖α0 - β‖) else 0
    let rOf (p : ℤ[X] × ℂ) : ℝ := C_rad * (Q : ℝ) ^ (-(n : ℝ)) / lamOf p.1 p.2
    let R0Of (p : ℤ[X] × ℂ) : ℝ := min (d1Of p.1 p.2 / 5) ((Q : ℝ) ^ (-(3 / 2 : ℝ)) / lamOf p.1 p.2)
    let leftOf (p : ℤ[X] × ℂ) : ℝ := max a (p.2.re - R0Of p)
    let rightOf (p : ℤ[X] × ℂ) : ℝ := min b (p.2.re + R0Of p)
    let cOf (p : ℤ[X] × ℂ) : ℝ := (leftOf p + rightOf p) / 2
    let ROf (p : ℤ[X] × ℂ) : ℝ := (rightOf p - leftOf p) / 2
    let σ (p : ℤ[X] × ℂ) : Set ℝ :=
      Set.Icc (p.2.re - rOf p) (p.2.re + rOf p) ∩ Set.Icc (cOf p - ROf p) (cOf p + ROf p)
    let τ (p : ℤ[X] × ℂ) : Set ℝ := Set.Icc (cOf p - ROf p) (cOf p + ROf p)
    let validPairs (P : ℤ[X]) : Finset ℂ :=
      let Pc := P.map (Int.castRingHom ℂ)
      Pc.roots.toFinset.filter fun α0 =>
        (2 / (b - a)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ lamOf P α0 ∧
        lamOf P α0 < (Q : ℝ) ^ (-ε₁) ∧
        (∀ β ∈ Pc.roots.toFinset.erase α0,
          (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf P α0 * ‖α0 - β‖) ∧
        (∃ x ∈ Target, |x - α0.re| ≤ rOf (P, α0) ∧ |α0.im| ≤ rOf (P, α0))
    let S : Finset (ℤ[X] × ℂ) :=
      ((boundedPolys n Q).erase 0).filter (fun P => P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P)
        |>.biUnion (fun P => (validPairs P).image (fun α0 => (P, α0)))
    have hτ_eq : ∀ p : ℤ[X] × ℂ, τ p = Set.Icc (leftOf p) (rightOf p) := by
      intro p; dsimp [τ, cOf, ROf]; congr 1 <;> ring
    have hp_spec : ∀ p ∈ S,
        p.1 ∈ (boundedPolys n Q).erase 0 ∧ p.1.IsPrimitive ∧ p.1.natDegree = n ∧ Irreducible p.1 ∧
        (2 / (b - a)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ lamOf p.1 p.2 ∧
        lamOf p.1 p.2 < (Q : ℝ) ^ (-ε₁) ∧
        p.2 ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset ∧
        (∀ β ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2,
          (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf p.1 p.2 * ‖p.2 - β‖) ∧
        (∃ x ∈ Target, |x - p.2.re| ≤ rOf p ∧ |p.2.im| ≤ rOf p) := by
      intro p hp
      obtain ⟨P, hP_f, hp_im⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hP_mem, hP_prim, hP_deg, hP_irr⟩ := Finset.mem_filter.mp hP_f
      obtain ⟨α0, hα0_f, rfl⟩ := Finset.mem_image.mp hp_im
      obtain ⟨hα0_root, hlam_lo, hlam_hi, hd1_ge, hx_ex⟩ := Finset.mem_filter.mp hα0_f
      exact ⟨hP_mem, hP_prim, hP_deg, hP_irr, hlam_lo, hlam_hi, hα0_root, hd1_ge, hx_ex⟩
    have hlam_pos : ∀ p ∈ S, 0 < lamOf p.1 p.2 := fun p hp =>
      lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (sub_pos.mpr hab))
        (Real.rpow_pos_of_pos hQ_pos _)) (hp_spec p hp).2.2.2.2.1
    have hothers_ne : ∀ p ∈ S,
        ((p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2).Nonempty := by
      intro p hp
      obtain ⟨hP_mem, _, hdeg, _, _, _, hroot, _, _⟩ := hp_spec p hp
      have hlpos := hlam_pos p hp
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      let Pc := p.1.map (Int.castRingHom ℂ)
      have hP_ne : p.1 ≠ 0 := (Finset.mem_erase.mp hP_mem).1
      have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
      have hPc_deg : Pc.natDegree = n := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
      have hcard_r : Pc.roots.card = n := by
        rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Pc)
      have hmem_r : p.2 ∈ Pc.roots := Multiset.mem_toFinset.mp hroot
      have hcard_e : (Pc.roots.erase p.2).card = n - 1 := by
        rw [Multiset.card_erase_of_mem hmem_r, hcard_r]; rfl
      obtain ⟨β, hβ_m⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (Pc.roots.erase p.2).card)
      have hβ_ne : β ≠ p.2 := by
        intro heq
        rw [heq] at hβ_m
        have hmult : 2 ≤ Pc.roots.count p.2 := by
          have h1 := Multiset.count_erase_self p.2 Pc.roots
          have hpos : 0 < (Pc.roots.erase p.2).count p.2 := Multiset.count_pos.mpr hβ_m
          omega
        have hsq : (Polynomial.X - Polynomial.C p.2) ^ 2 ∣ Pc := by
          rw [← Polynomial.le_rootMultiplicity_iff hPc_ne]
          simpa [Polynomial.count_roots] using hmult
        rcases hsq with ⟨q, hq⟩
        have hd0 : Polynomial.eval p.2 (Polynomial.derivative Pc) = 0 := by
          rw [hq]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
        have : lamOf p.1 p.2 = 0 := by dsimp [lamOf]; rw [hd0]; simp
        linarith
      have hβ_in : β ∈ Pc.roots.toFinset.erase p.2 :=
        Finset.mem_erase.mpr ⟨hβ_ne, Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hβ_m)⟩
      rw [hemp] at hβ_in; exact Finset.notMem_empty _ hβ_in
    have hr_le_R0 : ∀ p ∈ S, rOf p ≤ R0Of p := by
      intro p hp
      have hlpos := hlam_pos p hp
      have hd1_ge := (hp_spec p hp).2.2.2.2.2.2.2.1
      have hne := hothers_ne p hp
      have h1 : rOf p ≤ d1Of p.1 p.2 / 5 := by
        dsimp [d1Of]; rw [dite_eq_left hne]
        refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr ?_
        have hinf : ∀ β ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2,
            5 * rOf p ≤ ‖p.2 - β‖ := fun β hβ => by
          have hge := hd1_ge β hβ
          have hQ_inv_le : (Q : ℝ) ^ (-(n : ℝ)) ≤ (Q : ℝ) ^ (-(2 - γ)) * (Q : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_add hQ_pos]
            exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
              have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith)
          have h5C : 5 * C_rad * (Q : ℝ) ^ (-(n : ℝ)) ≤ (Q : ℝ) ^ (-(2 - γ)) := by
            calc 5 * C_rad * (Q : ℝ) ^ (-(n : ℝ))
                ≤ 5 * C_rad * ((Q : ℝ) ^ (-(2 - γ)) * (Q : ℝ) ^ (-(1 : ℝ))) := by gcongr
              _ = (5 * C_rad / (Q : ℝ)) * (Q : ℝ) ^ (-(2 - γ)) := by
                  rw [Real.rpow_neg_one]; ring
              _ ≤ 1 * (Q : ℝ) ^ (-(2 - γ)) := by gcongr; rw [div_le_one hQ_pos]; linarith
              _ = (Q : ℝ) ^ (-(2 - γ)) := one_mul _
          have hr_eq : 5 * rOf p = 5 * C_rad * (Q : ℝ) ^ (-(n : ℝ)) / lamOf p.1 p.2 := by
            dsimp [rOf]; ring
          rw [hr_eq, div_le_iff₀ hlpos]; linarith
        exact ((Finset.le_inf'_iff hne _).mpr hinf).trans_eq' (by ring)
      have h2 : rOf p ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) / lamOf p.1 p.2 := by
        dsimp [rOf]
        refine div_le_div_of_nonneg_right ?_ hlpos.le
        have hexp : (Q : ℝ) ^ (-(n : ℝ)) ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) * (Q : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hQ_pos]
          exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
            have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith)
        calc C_rad * (Q : ℝ) ^ (-(n : ℝ))
            ≤ C_rad * ((Q : ℝ) ^ (-(3 / 2 : ℝ)) * (Q : ℝ) ^ (-(1 : ℝ))) := by gcongr
          _ = (C_rad / (Q : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_neg_one]; ring
          _ ≤ 1 * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr; rw [div_le_one hQ_pos]; linarith
          _ = (Q : ℝ) ^ (-(3 / 2 : ℝ)) := one_mul _
      exact le_min h1 h2
    have hR0_le_half : ∀ p ∈ S, R0Of p ≤ (b - a) / 2 := by
      intro p hp
      have hlo := (hp_spec p hp).2.2.2.2.1
      have hlpos := hlam_pos p hp
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ hlpos (by norm_num : (0 : ℝ) < 2)]
      have h1 : (2 : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ lamOf p.1 p.2 * (b - a) := by
        have hba : 0 < b - a := by linarith
        have := mul_le_mul_of_nonneg_right hlo hba.le
        have heq : 2 / (b - a) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) * (b - a) = 2 * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
          field_simp [hba.ne']
        linarith
      linarith
    have hR0_ge : ∀ p ∈ S, (Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2) ≤ R0Of p := by
      intro p hp
      have hlpos := hlam_pos p hp
      have hd1_ge := (hp_spec p hp).2.2.2.2.2.2.2.1
      have hne := hothers_ne p hp
      have h1 : (Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2) ≤ d1Of p.1 p.2 / 5 := by
        dsimp [d1Of]; rw [dite_eq_left hne]
        refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr ?_
        have hinf : ∀ β ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2,
            (Q : ℝ) ^ (-(2 - γ)) / lamOf p.1 p.2 ≤ ‖p.2 - β‖ := fun β hβ =>
          (div_le_iff₀ hlpos).mpr (by linarith [hd1_ge β hβ])
        calc (Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2) * 5
            = (Q : ℝ) ^ (-(2 - γ)) / lamOf p.1 p.2 := by field_simp [hlpos.ne']
          _ ≤ _ := (Finset.le_inf'_iff hne _).mpr hinf
      have h2 : (Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2) ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) / lamOf p.1 p.2 := by
        have hpow : (Q : ℝ) ^ (-(2 - γ)) ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
        have hhalf : (Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2) ≤ (Q : ℝ) ^ (-(2 - γ)) / lamOf p.1 p.2 := by
          rw [div_le_div_iff₀ (by positivity) hlpos]
          nlinarith [Real.rpow_pos_of_pos hQ_pos (-(2 - γ))]
        exact hhalf.trans (div_le_div_of_nonneg_right hpow hlpos.le)
      exact le_min h1 h2
    have hr_le_half_R0 : ∀ p ∈ S, rOf p ≤ R0Of p / 2 := by
      intro p hp
      have hlpos := hlam_pos p hp
      have hQ_inv_le : (Q : ℝ) ^ (-(n : ℝ)) ≤ (Q : ℝ) ^ (-(2 - γ)) * (Q : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hQ_pos]
        exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
          have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
      have h10C : 10 * C_rad * (Q : ℝ) ^ (-(n : ℝ)) ≤ (Q : ℝ) ^ (-(2 - γ)) := by
        calc 10 * C_rad * (Q : ℝ) ^ (-(n : ℝ))
            ≤ 10 * C_rad * ((Q : ℝ) ^ (-(2 - γ)) * (Q : ℝ) ^ (-(1 : ℝ))) := by gcongr
          _ = (10 * C_rad / (Q : ℝ)) * (Q : ℝ) ^ (-(2 - γ)) := by
              rw [Real.rpow_neg_one]; ring
          _ ≤ 1 * (Q : ℝ) ^ (-(2 - γ)) := by gcongr; rw [div_le_one hQ_pos]; linarith
          _ = (Q : ℝ) ^ (-(2 - γ)) := one_mul _
      have hr_le : rOf p ≤ ((Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2)) / 2 := by
        have heq : ((Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2)) / 2 =
            (Q : ℝ) ^ (-(2 - γ)) / (10 * lamOf p.1 p.2) := by ring
        rw [heq]; dsimp [rOf]
        rw [div_le_div_iff₀ hlpos (by positivity)]
        have := mul_le_mul_of_nonneg_right h10C hlpos.le
        linarith
      exact hr_le.trans (div_le_div_of_nonneg_right (hR0_ge p hp) (by norm_num))
    have hτ_len_ge : ∀ p ∈ S, ENNReal.ofReal (R0Of p / 2) ≤ volume (τ p) := by
      intro p hp
      obtain ⟨x, hxT, hxr, _⟩ := (hp_spec p hp).2.2.2.2.2.2.2.2
      have hR0_half := hR0_le_half p hp
      have hlen : R0Of p / 2 ≤ rightOf p - leftOf p := by
        have hxr' : |x - p.2.re| ≤ R0Of p / 2 := hxr.trans (hr_le_half_R0 p hp)
        rw [abs_le] at hxr'
        have hx1 : a ≤ x := hxT.1.1
        have hx2 : x ≤ b := hxT.1.2
        dsimp [leftOf, rightOf]
        by_cases hL : a ≤ p.2.re - R0Of p
        · by_cases hR : p.2.re + R0Of p ≤ b
          · rw [max_eq_right hL, min_eq_right hR]; linarith
          · rw [max_eq_right hL, min_eq_left (le_of_not_ge hR)]; linarith
        · by_cases hR : p.2.re + R0Of p ≤ b
          · rw [max_eq_left (le_of_not_ge hL), min_eq_right hR]; linarith
          · rw [max_eq_left (le_of_not_ge hL), min_eq_left (le_of_not_ge hR)]; linarith
      rw [hτ_eq, Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal hlen
    have hROf_nn : ∀ p ∈ S, 0 ≤ ROf p := by
      intro p hp
      have hlen := hτ_len_ge p hp
      rw [hτ_eq, Real.volume_Icc] at hlen
      dsimp [ROf]
      have : leftOf p ≤ rightOf p := by
        by_contra hlt; push Not at hlt
        have hz : ENNReal.ofReal (rightOf p - leftOf p) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
        rw [hz] at hlen
        have := ENNReal.ofReal_eq_zero.mp (le_antisymm hlen (by simp))
        have hpos : 0 < R0Of p := lt_of_lt_of_le (by have := hlam_pos p hp; positivity) (hR0_ge p hp)
        linarith
      linarith
    have hτ_sub_ab : ∀ p ∈ S, τ p ⊆ Set.Icc a b := by
      intro p _; rw [hτ_eq]; intro y hy
      exact ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    let ρ : ℝ := 20 * C_rad * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ)
    have hρ_nn : 0 ≤ ρ := by positivity
    have hdens : ∀ p ∈ S, volume (σ p) ≤ ENNReal.ofReal ρ * volume (τ p) := by
      intro p hp
      have hlpos := hlam_pos p hp
      have hσ_le : volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) := by
        calc volume (σ p) ≤ volume (Set.Icc (p.2.re - rOf p) (p.2.re + rOf p)) :=
              measure_mono Set.inter_subset_left
          _ = ENNReal.ofReal (2 * rOf p) := by rw [Real.volume_Icc]; congr 1; ring
      have hratio : 2 * rOf p ≤ ρ * (R0Of p / 2) := by
        have hR0_lo := hR0_ge p hp
        calc 2 * rOf p = 2 * C_rad * (Q : ℝ) ^ (-(n : ℝ)) / lamOf p.1 p.2 := by dsimp [rOf]; ring
          _ = ρ * (((Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2)) / 2) := by
              dsimp [ρ]
              have hexp : (Q : ℝ) ^ (-(n : ℝ) + 2 - γ) * (Q : ℝ) ^ (-(2 - γ)) = (Q : ℝ) ^ (-(n : ℝ)) := by
                rw [← Real.rpow_add hQ_pos]; congr 1; ring
              calc 2 * C_rad * (Q : ℝ) ^ (-(n : ℝ)) / lamOf p.1 p.2
                  = 2 * C_rad * ((Q : ℝ) ^ (-(n : ℝ) + 2 - γ) * (Q : ℝ) ^ (-(2 - γ))) / lamOf p.1 p.2 := by
                    rw [hexp]
                _ = 20 * C_rad * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ) *
                      (((Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2)) / 2) := by
                      field_simp [hlpos.ne']; ring
          _ ≤ ρ * (R0Of p / 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hR0_lo (by norm_num)) hρ_nn
      calc volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) := hσ_le
        _ ≤ ENNReal.ofReal (ρ * (R0Of p / 2)) := ENNReal.ofReal_le_ofReal hratio
        _ = ENNReal.ofReal ρ * ENNReal.ofReal (R0Of p / 2) := ENNReal.ofReal_mul hρ_nn
        _ ≤ ENNReal.ofReal ρ * volume (τ p) := mul_le_mul_right (hτ_len_ge p hp) _
    have hTarget_sub : Target ⊆ ⋃ p ∈ S, σ p := by
      intro x hxT
      have hxT_orig : x ∈ Target := hxT
      obtain ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hP_irr, hPx, α, hfac, hlam_lo, hlam_hi, hsep_all⟩ := hxT
      let z0 : Fin n := ⟨0, by omega⟩
      have hlam_eq : lamOf P (α z0) =
          |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ :=
        norm_deriv_at_root_eq_prod_of_fac (by omega : 1 ≤ n) hfac
      have hlam_p : 0 < lamOf P (α z0) :=
        lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (sub_pos.mpr hab))
          (Real.rpow_pos_of_pos hQ_pos _)) hlam_lo
      have hdist_le : ‖(x : ℂ) - α z0‖ ≤ rOf (P, α z0) := by
        have h1 := norm_sub_root_le_of_well_separated (by omega) hfac
          (fun j hj => (hsep_all j hj).1) (hlam_eq ▸ hlam_p)
        rw [← hlam_eq] at h1
        have hPx' : |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) := by
          simpa [inv_pow, Real.rpow_neg hQ_pos.le, Real.rpow_natCast] using hPx
        exact h1.trans (by
          dsimp [rOf, C_rad]
          have : (4 / 3 : ℝ) ^ (n - 1) * |evalR P x| ≤
              (4 / 3 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ) ^ (-(n : ℝ))) := by gcongr
          calc (4 / 3 : ℝ) ^ (n - 1) * |evalR P x| / lamOf P (α z0)
              ≤ (4 / 3 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ) ^ (-(n : ℝ))) / lamOf P (α z0) :=
                div_le_div_of_nonneg_right this hlam_p.le
            _ = (4 / 3 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ)) / lamOf P (α z0) := by ring)
      have ⟨hre, him⟩ := dist_re_im_le_of_norm_sub_le hdist_le
      have hα0_root : α z0 ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset := by
        have hP_ne : P ≠ 0 := (Finset.mem_erase.mp hP_mem).1
        have hPc_ne : P.map (Int.castRingHom ℂ) ≠ 0 :=
          (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPc_ne).mpr ?_)
        rw [hfac]; simp [Polynomial.eval_mul, Polynomial.eval_prod]
        right; exact Finset.prod_eq_zero (Finset.mem_univ z0) (sub_self _)
      have hd1_all : ∀ β ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset.erase (α z0),
          (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf P (α z0) * ‖α z0 - β‖ := by
        intro β hβ
        have hβ_ne : β ≠ α z0 := (Finset.mem_erase.mp hβ).1
        have hβ_r : β ∈ (P.map (Int.castRingHom ℂ)).roots :=
          Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hβ)
        have hβ_ev : Polynomial.eval β (P.map (Int.castRingHom ℂ)) = 0 :=
          (Polynomial.isRoot_of_mem_roots hβ_r)
        rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hβ_ev
        have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by
          exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr (Finset.mem_erase.mp hP_mem).1
        have hprod0 := hβ_ev.resolve_left hlc_ne
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hprod0
        obtain ⟨j, _, hj0⟩ := hprod0
        have hβ_eq : β = α j := sub_eq_zero.mp (by simpa using hj0)
        have hj_ne : j ≠ z0 := fun h => hβ_ne (hβ_eq.trans (by rw [h]))
        rw [hβ_eq]; exact (hsep_all j hj_ne).2
      have hp_in_S : (P, α z0) ∈ S :=
        Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hP_mem, hP_prim, hP_deg, hP_irr⟩,
          Finset.mem_image.mpr ⟨α z0, Finset.mem_filter.mpr
            ⟨hα0_root, hlam_lo, hlam_hi, hd1_all, ⟨x, hxT_orig, hre, him⟩⟩, rfl⟩⟩
      refine Set.mem_biUnion hp_in_S ⟨?_, ?_⟩
      · rw [abs_le] at hre; exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
      · change x ∈ τ (P, α z0)
        rw [hτ_eq]
        have hR0_ge_r := hr_le_R0 (P, α z0) hp_in_S
        have hre' : |x - (α z0).re| ≤ R0Of (P, α z0) := hre.trans hR0_ge_r
        rw [abs_le] at hre'
        exact ⟨max_le hx_ab.1 (by linarith [hre'.2]), le_min hx_ab.2 (by linarith [hre'.1])⟩
    let M : ℕ := (2 * Q + 1) ^ (n - 2)
    have hvit := measure_union_intervals_by_pointwise_mult S M hab.le hρ_nn hROf_nn
      (fun _ _ => Set.inter_subset_right) hτ_sub_ab hdens
    let E_high : Set ℝ := {y ∈ Set.Icc a b | M < (S.filter (fun p => y ∈ τ p)).card}
    let E_deg2 : Set ℝ := {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
      ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
        |evalR D y| ≤ C₀ * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ∧ |derivR D y| < M₀}
    have hE_high_sub : E_high ⊆ E_deg2 := by
      intro y ⟨hy_ab, hcard⟩
      have hy_half : y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hy_ab.1], by linarith [hy_ab.2]⟩
      let hitS := S.filter (fun p => y ∈ τ p)
      let key (p : ℤ[X] × ℂ) : Fin (n - 2) → ℤ := fun i => p.1.coeff (n - i.val)
      let B_all : Finset (Fin (n - 2) → ℤ) :=
        Fintype.piFinset fun _ : Fin (n - 2) => Finset.Icc (-(Q : ℤ)) (Q : ℤ)
      have hB_card : B_all.card = M := by
        dsimp [B_all, M]; rw [Fintype.card_piFinset]; simp [Int.card_Icc]; congr 1; omega
      have hmaps : ∀ p ∈ hitS, key p ∈ B_all := by
        intro p hp
        have hP_mem := (hp_spec p (Finset.mem_filter.mp hp).1).1
        have hH : polyHeight p.1 ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2).2
        refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
        have hle := (polyHeight_le_iff p.1 Q).mp hH (n - i.val)
        dsimp [key]; omega
      have hfst_inj : Set.InjOn Prod.fst (hitS : Set (ℤ[X] × ℂ)) := by
        intro p hp q hq heq
        by_contra hne
        have hp_f := Finset.mem_filter.mp hp
        have hq_f := Finset.mem_filter.mp hq
        have hα_ne : p.2 ≠ q.2 := fun h => hne (Prod.ext heq h)
        have hq_root : q.2 ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2 := by
          refine Finset.mem_erase.mpr ⟨hα_ne.symm, ?_⟩
          have := (hp_spec q hq_f.1).2.2.2.2.2.2.1
          rwa [← heq] at this
        have hR0_p : 5 * R0Of p ≤ ‖p.2 - q.2‖ := by
          have h1 : R0Of p ≤ d1Of p.1 p.2 / 5 := min_le_left _ _
          have h2 : d1Of p.1 p.2 ≤ ‖p.2 - q.2‖ := by
            dsimp [d1Of]; rw [dite_eq_left (hothers_ne p hp_f.1)]
            exact Finset.inf'_le _ hq_root
          linarith
        have hR0_q : 5 * R0Of q ≤ ‖p.2 - q.2‖ := by
          have h1 : R0Of q ≤ d1Of q.1 q.2 / 5 := min_le_left _ _
          have h2 : d1Of q.1 q.2 ≤ ‖q.2 - p.2‖ := by
            dsimp [d1Of]; rw [dite_eq_left (hothers_ne q hq_f.1)]
            refine Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hα_ne, ?_⟩)
            have := (hp_spec p hp_f.1).2.2.2.2.2.2.1
            rwa [heq] at this
          rw [norm_sub_rev] at h2; linarith
        have hpy : |y - p.2.re| ≤ R0Of p := by
          have := hp_f.2; rw [hτ_eq] at this
          rw [abs_le]; exact ⟨by linarith [(le_max_right _ _).trans this.1],
            by linarith [this.2.trans (min_le_right _ _)]⟩
        have hqy : |y - q.2.re| ≤ R0Of q := by
          have := hq_f.2; rw [hτ_eq] at this
          rw [abs_le]; exact ⟨by linarith [(le_max_right _ _).trans this.1],
            by linarith [this.2.trans (min_le_right _ _)]⟩
        have hpim : |p.2.im| ≤ R0Of p :=
          (hp_spec p hp_f.1).2.2.2.2.2.2.2.2.choose_spec.2.2.trans (hr_le_R0 p hp_f.1)
        have hqim : |q.2.im| ≤ R0Of q :=
          (hp_spec q hq_f.1).2.2.2.2.2.2.2.2.choose_spec.2.2.trans (hr_le_R0 q hq_f.1)
        have hdist_p : ‖(y : ℂ) - p.2‖ ≤ 2 * R0Of p := by
          have hre : |((y : ℂ) - p.2).re| ≤ R0Of p := by simpa using hpy
          have hi : |((y : ℂ) - p.2).im| ≤ R0Of p := by simpa [abs_neg] using hpim
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
        have hdist_q : ‖(y : ℂ) - q.2‖ ≤ 2 * R0Of q := by
          have hre : |((y : ℂ) - q.2).re| ≤ R0Of q := by simpa using hqy
          have hi : |((y : ℂ) - q.2).im| ≤ R0Of q := by simpa [abs_neg] using hqim
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
        have htri : ‖p.2 - q.2‖ ≤ ‖(y : ℂ) - p.2‖ + ‖(y : ℂ) - q.2‖ := by
          calc ‖p.2 - q.2‖ = ‖((y : ℂ) - q.2) - ((y : ℂ) - p.2)‖ := by congr 1; ring
            _ ≤ ‖(y : ℂ) - q.2‖ + ‖(y : ℂ) - p.2‖ := norm_sub_le _ _
            _ = ‖(y : ℂ) - p.2‖ + ‖(y : ℂ) - q.2‖ := add_comm _ _
        have hpos_d : 0 < ‖p.2 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hα_ne)
        linarith
      obtain ⟨p, hp_in, q, hq_in, hpq_ne, hkey_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to (hB_card.symm ▸ hcard) hmaps
      have hP_ne_R : p.1 ≠ q.1 := fun h => hpq_ne (hfst_inj hp_in hq_in h)
      have htop : ∀ i : ℕ, i < n - 2 → p.1.coeff (n - i) = q.1.coeff (n - i) := fun i hi =>
        congr_fun hkey_eq ⟨i, hi⟩
      have hpS := (Finset.mem_filter.mp hp_in).1
      have hqS := (Finset.mem_filter.mp hq_in).1
      obtain ⟨hD_mem, hev_tri, hdv_tri⟩ :=
        exists_deg_le_of_same_top_coeffs (k := n - 2) (by omega) (by omega)
          (hp_spec p hpS).1 (hp_spec q hqS).1 (hp_spec p hpS).2.2.1 (hp_spec q hqS).2.2.1
          htop hP_ne_R
      rw [show n - (n - 2) = 2 by omega] at hD_mem
      have hbound_pt : ∀ r ∈ hitS,
          |evalR r.1 y| ≤ (2 : ℝ) ^ n * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ∧
          |derivR r.1 y| < (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
        intro r hr
        have hrS := (Finset.mem_filter.mp hr).1
        obtain ⟨hPr_mem, _, hPr_deg, _, _, hlam_lt, hr_root, _, hr_x⟩ := hp_spec r hrS
        have hPr_ne : r.1 ≠ 0 := (Finset.mem_erase.mp hPr_mem).1
        let Pc := r.1.map (Int.castRingHom ℂ)
        have hPc_splits : Pc.Splits := IsAlgClosed.splits Pc
        have hPc_deg : Pc.natDegree = n := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPr_deg]
        have hcard_r : Pc.roots.card = n := by
          rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp hPc_splits
        have hmem_r : r.2 ∈ Pc.roots := Multiset.mem_toFinset.mp hr_root
        let L : List ℂ := (Pc.roots.erase r.2).toList
        have hL_len : L.length = n - 1 := by
          dsimp [L]; rw [Multiset.length_toList, Multiset.card_erase_of_mem hmem_r, hcard_r]; rfl
        let α : Fin n → ℂ := fun j => if h : j.val = 0 then r.2 else L.get ⟨j.val - 1, by omega⟩
        have hα_0 : α ⟨0, by omega⟩ = r.2 := by simp [α]
        have hmult_eq : ((List.ofFn α : List ℂ) : Multiset ℂ) = Pc.roots := by
          have hcons : List.ofFn α = r.2 :: L := by
            apply List.ext_getElem
            · simp [hL_len]; omega
            · intro i hi1 hi2
              cases i with
              | zero => simp [α]
              | succ m => simp [α]
          rw [hcons]
          change r.2 ::ₘ (L : Multiset ℂ) = Pc.roots
          rw [Multiset.coe_toList, Multiset.cons_erase hmem_r]
        have hfac : Pc = Polynomial.C (r.1.leadingCoeff : ℂ) *
            ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) := by
          have h1 := hPc_splits.eq_prod_roots
          have hPc_lc : Pc.leadingCoeff = (r.1.leadingCoeff : ℂ) := by
            rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
              Polynomial.coeff_map]; rfl
          rw [hPc_lc, ← hmult_eq] at h1
          rw [h1]; congr 1
          change ((List.ofFn α).map (fun a => Polynomial.X - Polynomial.C a)).prod = _
          rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
        have hy_re : |y - (α ⟨0, by omega⟩).re| ≤ R0Of r := by
          rw [hα_0]
          have := (Finset.mem_filter.mp hr).2; rw [hτ_eq] at this
          rw [abs_le]; exact ⟨by linarith [(le_max_right _ _).trans this.1],
            by linarith [this.2.trans (min_le_right _ _)]⟩
        have him : |(α ⟨0, by omega⟩).im| ≤ R0Of r := by
          rw [hα_0]; exact hr_x.choose_spec.2.2.trans (hr_le_R0 r hrS)
        have hd1 : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → 2 * R0Of r ≤ ‖α ⟨0, by omega⟩ - α j‖ := by
          intro j hj
          rw [hα_0]
          have hj_pos : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have hαj_mem_L : α j ∈ L := by
            dsimp [α]; rw [dite_eq_right hj_pos]; exact List.get_mem _ _
          have hαj_mem_e : α j ∈ Pc.roots.erase r.2 := by rwa [← Multiset.mem_toList]
          have hαj_ne : α j ≠ r.2 := by
            intro heq; rw [heq] at hαj_mem_e
            have hmult : 2 ≤ Pc.roots.count r.2 := by
              have h1 := Multiset.count_erase_self r.2 Pc.roots
              have hpos : 0 < (Pc.roots.erase r.2).count r.2 := Multiset.count_pos.mpr hαj_mem_e
              omega
            have hsq : (Polynomial.X - Polynomial.C r.2) ^ 2 ∣ Pc := by
              rw [← Polynomial.le_rootMultiplicity_iff ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hPr_ne)]
              simpa [Polynomial.count_roots] using hmult
            rcases hsq with ⟨q, hq⟩
            have hd0 : Polynomial.eval r.2 (Polynomial.derivative Pc) = 0 := by
              rw [hq]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
            have : lamOf r.1 r.2 = 0 := by dsimp [lamOf]; rw [hd0]; simp
            linarith [hlam_pos r hrS]
          have hαj_in : α j ∈ Pc.roots.toFinset.erase r.2 :=
            Finset.mem_erase.mpr ⟨hαj_ne, Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hαj_mem_e)⟩
          have h1 : R0Of r ≤ d1Of r.1 r.2 / 5 := min_le_left _ _
          have h2 : d1Of r.1 r.2 ≤ ‖r.2 - α j‖ := by
            dsimp [d1Of]; rw [dite_eq_left (hothers_ne r hrS)]
            exact Finset.inf'_le _ hαj_in
          have hR0_nn : 0 ≤ R0Of r := (div_nonneg (by positivity) (hlam_pos r hrS).le).trans (hr_le_R0 r hrS)
          linarith
        have ⟨hev_r, hdv_r⟩ := abs_evalR_derivR_le_around_root (by omega) hfac hy_re him hd1
        have hlam_eq := norm_deriv_at_root_eq_prod_of_fac (by omega : 1 ≤ n) hfac
        rw [hα_0] at hlam_eq
        have hlam_le_1 : lamOf r.1 r.2 < 1 :=
          hlam_lt.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hQ_ge1R (by linarith))
        constructor
        · have hR_up : lamOf r.1 r.2 * R0Of r ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
            have := min_le_right (d1Of r.1 r.2 / 5) ((Q : ℝ) ^ (-(3 / 2 : ℝ)) / lamOf r.1 r.2)
            exact (le_div_iff₀' (hlam_pos r hrS)).mp this
          calc |evalR r.1 y| ≤ (2 : ℝ) ^ n * lamOf r.1 r.2 * R0Of r := by
                dsimp [lamOf]; rw [hlam_eq]; rw [hα_0] at hev_r; exact hev_r
            _ = (2 : ℝ) ^ n * (lamOf r.1 r.2 * R0Of r) := by ring
            _ ≤ (2 : ℝ) ^ n * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
        · calc |derivR r.1 y| ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) * lamOf r.1 r.2 := by
                dsimp [lamOf]; rw [hlam_eq]; rw [hα_0] at hdv_r; exact hdv_r
            _ < (n : ℝ) * (2 : ℝ) ^ (n - 1) * 1 := by gcongr
            _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) := mul_one _
      have ⟨hp_ev, hp_dv⟩ := hbound_pt p hp_in
      have ⟨hq_ev, hq_dv⟩ := hbound_pt q hq_in
      refine ⟨hy_half, p.1 - q.1, hD_mem, ?_, ?_⟩
      · exact (hev_tri y).trans (by dsimp [C₀]; linarith)
      · exact (hdv_tri y).trans_lt (by
          dsimp [M₀]
          have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
            rw [← pow_succ', show n - 1 + 1 = n by omega]
          have heq : (n : ℝ) * (2 : ℝ) ^ (n - 1) + (n : ℝ) * (2 : ℝ) ^ (n - 1) =
              (n : ℝ) * (2 : ℝ) ^ n := by
            rw [← hpow]; ring
          linarith)
    have hE_high_vol : volume E_high ≤ ENNReal.ofReal (C' * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
      have h1 := hQ_deg2 Q hQ_2
      have hexp : -(1 + (1 / 2 : ℝ)) = -(3 / 2 : ℝ) := by norm_num
      have hexp2 : -((1 / 2 : ℝ) / 2) = -(1 / 4 : ℝ) := by norm_num
      rw [hexp, hexp2] at h1
      exact (measure_mono hE_high_sub).trans h1
    have hlow_final : ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) ≤
        ENNReal.ofReal (C_low * (Q : ℝ) ^ (-δ)) := by
      apply ENNReal.ofReal_le_ofReal
      have hM_le : (M : ℝ) ≤ (3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2) := by
        have h2Q : ((2 * Q + 1 : ℕ) : ℝ) ≤ 3 * (Q : ℝ) := by push_cast; linarith
        calc (M : ℝ) = (((2 * Q + 1 : ℕ) : ℝ)) ^ (n - 2) := by dsimp [M]; push_cast; rfl
          _ ≤ (3 * (Q : ℝ)) ^ (n - 2) := pow_le_pow_left₀ (by positivity) h2Q (n - 2)
          _ = (3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2) := mul_pow _ _ _
      have hrpow_eq : (Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ) = (Q : ℝ) ^ (-γ) := by
        rw [← Real.rpow_natCast (Q : ℝ) (n - 2), ← Real.rpow_add hQ_pos]
        congr 1; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
      have hrpow_le : (Q : ℝ) ^ (-γ) ≤ (Q : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [δ]; linarith [min_le_left γ (1 / 4)])
      calc 2 * (b - a) * (M : ℝ) * ρ
          ≤ 2 * (b - a) * ((3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2)) *
              (20 * C_rad * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ)) := by gcongr
        _ = C_low * ((Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ)) := by dsimp [C_low]; ring
        _ = C_low * (Q : ℝ) ^ (-γ) := by rw [hrpow_eq]
        _ ≤ C_low * (Q : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have hhigh_final : 6 * volume E_high ≤ ENNReal.ofReal (6 * C' * (Q : ℝ) ^ (-δ)) := by
      have hrpow_le : (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (Q : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [δ]; linarith [min_le_right γ (1 / 4)])
      calc 6 * volume E_high
          ≤ 6 * ENNReal.ofReal (C' * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := mul_le_mul_right hE_high_vol 6
        _ = ENNReal.ofReal (6 * C' * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
            have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
            rw [h6, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]; congr 1; ring
        _ ≤ ENNReal.ofReal (6 * C' * (Q : ℝ) ^ (-δ)) := ENNReal.ofReal_le_ofReal (by gcongr)
    calc volume Target
        ≤ volume (⋃ p ∈ S, σ p) := measure_mono hTarget_sub
      _ ≤ ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) + 6 * volume E_high := hvit
      _ ≤ ENNReal.ofReal (C_low * (Q : ℝ) ^ (-δ)) + ENNReal.ofReal (6 * C' * (Q : ℝ) ^ (-δ)) :=
          add_le_add hlow_final hhigh_final
      _ = ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp [C₂]; ring
  · have hvol : volume (Set.Icc a b) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (by linarith)]
    refine ⟨1, 1, by norm_num, fun Q _ => ?_⟩
    exact (measure_mono (fun x hx => hx.1)).trans (by rw [hvol]; simp)

end ExactOrderAlgebraic.Beresnevich
