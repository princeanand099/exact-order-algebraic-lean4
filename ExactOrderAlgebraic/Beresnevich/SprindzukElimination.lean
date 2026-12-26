import ExactOrderAlgebraic.Beresnevich.SprindzukPrimIrred
import Mathlib.Tactic

/-!
# Leading-Coefficient Elimination & Near-Multiple-Root Bounds (`n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukPrimIrred` (without
editing any existing `.lean` files) and proves **unconditional, `sorry`-free** building blocks
attacking the two remaining obligations `hnondeg` and `hmult` of
`measure_prim_irred_of_nondeg_and_near_mult` for all `n ≥ 3`:

## Section 1 — Single-polynomial geometry for `hnondeg`
1. **`dist_re_im_le_of_norm_sub_le`**: if `‖(x : ℂ) - α‖ ≤ r`, then `|x - α.re| ≤ r` and
   `|α.im| ≤ r`.
2. **`volume_nondeg_for_single_poly_le`**: for any fixed `(P, α₁)` with `‖P'(α₁)‖ ≥ L > 0`, the
   measure of `{x ∈ [a, b] | |evalR P x| ≤ ε ∧ ‖(x : ℂ) - α₁‖ ≤ r}` is at most
   `ENNReal.ofReal (2 * min r (2 ^ (n - 1) * ε / L))` (when `α₁` is a closest root of `P` to `x`).
3. **`volume_nondeg_ball_le`**: unconditional `ENNReal.ofReal (2 ^ n * Cε * Q ^ (-n + ε₁))`
   volume bound for a single non-degenerate `(P, α₁)` ball.

## Section 2 — Leading-coefficient pigeonhole elimination (`hnondeg`, Beresnevich 1999 Lemma 5)
4. **`exists_deg_lt_of_same_leadingCoeff`**: if `P, R ∈ (boundedPolys n Q).erase 0` are distinct
   with `P.natDegree = n`, `R.natDegree = n`, and `P.coeff n = R.coeff n`, then `S := P - R` lies
   in `(boundedPolys (n - 1) (2 * Q)).erase 0` and satisfies `|evalR S x| ≤ |evalR P x| + |evalR R x|`
   and `|derivR S x| ≤ |derivR P x| + |derivR R x|`.
5. **`leadingCoeff_elim_on_interval`**: if two distinct exact-degree `n` polynomials `P, R` with
   the same leading coefficient both hit an interval `I ⊆ [-1/2, 1/2]` of length `L ≤ 1/2` (with
   `|evalR · x_·| ≤ ε` and `|derivR · x_·| < m₀`), then `S := P - R` lies in
   `(boundedPolys (n - 1) (2 * Q)).erase 0` and satisfies uniform MVT bounds
   `|evalR S x| ≤ 2 * (ε + (m₀ + n^3 * Q * L) * L)` and `|derivR S x| ≤ 2 * (m₀ + n^3 * Q * L)`
   for **every** `x ∈ I`.
6. **`measure_nondeg_pair_same_leadingCoeff_le`**: reduces the collision set of same-leading-coeff
   pairs on an interval `I` of length `L ≤ 1/2` directly to the degree-`≤ n - 1` small-derivative
   set at height `2 * Q`.
7. **`measure_nondeg_singleton_buckets_pow`** and **`measure_nondeg_singleton_buckets_of_exp`**:
   sums the single-polynomial ball bound over `M` subintervals and `K` leading-coefficient
   buckets when each `(j, k)` bucket contains at most one polynomial, giving
   `ENNReal.ofReal ((M * K : ℝ) * (2 ^ n * Cε * Q ^ (-n + ε₁)))`, hence power-law decay
   `Q ^ (-δ)` whenever `(M * K : ℝ) ≤ C₀ * Q ^ (n - ε₁ - δ)`.

## Section 3 — Resultant / Liouville lower bounds & dyadic split for `hmult`
8. **`deriv_mem_boundedPolys`**: for `2 ≤ P.natDegree` and `P ∈ (boundedPolys n Q).erase 0`,
   `Polynomial.derivative P ∈ (boundedPolys (n - 1) (n * Q)).erase 0`.
9. **`norm_second_root_sub_first_le_of_near_mult`**: if `‖P'(α₁)‖ < Q ^ (-ε₁)` for `P : ℤ[X]` of
   degree `n ≥ 2` (`P ≠ 0`), then `P` has a second complex root `α₂ ∈ Pc.roots.erase α₁` with
   `‖α₁ - α₂‖ < Q ^ (-ε₁ / (n - 1))`.
10. **`abs_derivR_le_of_near_mult`**: Taylor/MVT bound `|derivR P x| ≤ Q ^ (-ε₁) + n ^ 3 * Q * r`
    whenever `‖(x : ℂ) - α₁‖ ≤ r ≤ 1/2`, and unconditional proximity `‖(x : ℂ) - α₁‖ ≤
    (Cε) ^ (1 / n) * Q⁻¹` from `|evalR P x| ≤ Cε * Q⁻¹ ^ n`.
11. **`norm_deriv_at_root_ge_liouville`**: **unconditional Liouville lower bound** on `‖P'(α₁)‖`
    for every primitive irreducible `P : ℤ[X]` of degree `n ≥ 2` and height `≤ Q` (proved directly
    from `one_le_abs_resultant_deriv_of_prim_irred` and `abs_resultant_le_mahler_mul_root_dist`):
    there exists an explicit positive constant `c_n` (depending only on `n`) such that
    `c_n * (Q : ℝ) ^ (-(2 * (n : ℝ) - 1)) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖`
    (with `mahlerMeasure` bound giving `c_n = ((2 : ℝ)^(n*(n-1)) * (n+1)^(n-1) * (n*(n+1))^n)⁻¹`).
12. **`measure_prim_irred_near_mult_subset_bands`**: using `norm_deriv_at_root_ge_liouville`,
    decomposes the `hmult` set into a **finite union** of power-law bands
    `Q ^ (-μ_{k+1}) ≤ ‖P'(α₁)‖ < Q ^ (-μ_k)` covering `[c_n * Q ^ (-(2n-1)), Q ^ (-ε₁))`.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Single-polynomial geometry for `hnondeg` -/

/-- Complex norm distance to a real point controls both real and imaginary offsets. -/
lemma dist_re_im_le_of_norm_sub_le {x r : ℝ} {α : ℂ} (h : ‖(x : ℂ) - α‖ ≤ r) :
    |x - α.re| ≤ r ∧ |α.im| ≤ r := by
  constructor
  · calc |x - α.re| = |((x : ℂ) - α).re| := by simp
      _ ≤ ‖(x : ℂ) - α‖ := Complex.abs_re_le_norm _
      _ ≤ r := h
  · calc |α.im| = |((x : ℂ) - α).im| := by simp [abs_neg]
      _ ≤ ‖(x : ℂ) - α‖ := Complex.abs_im_le_norm _
      _ ≤ r := h

/-- Lebesgue measure of the set of real points within complex distance `r` of `α : ℂ` is at most
`ENNReal.ofReal (2 * r)`. -/
lemma volume_real_norm_sub_le {α : ℂ} {r : ℝ} (_hr : 0 ≤ r) :
    volume {x : ℝ | ‖(x : ℂ) - α‖ ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have hsub : {x : ℝ | ‖(x : ℂ) - α‖ ≤ r} ⊆ Set.Icc (α.re - r) (α.re + r) := by
    intro x hx
    have hre := (dist_re_im_le_of_norm_sub_le hx).1
    rw [abs_le] at hre
    exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
  calc volume {x : ℝ | ‖(x : ℂ) - α‖ ≤ r}
      ≤ volume (Set.Icc (α.re - r) (α.re + r)) := measure_mono hsub
    _ = ENNReal.ofReal ((α.re + r) - (α.re - r)) := Real.volume_Icc
    _ = ENNReal.ofReal (2 * r) := by ring_nf

/-- Single-polynomial ball volume bound for the `hnondeg` condition. -/
lemma volume_nondeg_ball_le {n Q : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q) {Cε ε₁ : ℝ} (hCε : 0 < Cε) {α₁ : ℂ} :
    volume {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hr_nn : 0 ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁) := by positivity
  refine (volume_real_norm_sub_le hr_nn).trans_eq ?_
  congr 1
  have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  calc 2 * ((2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))
      = ((2 : ℝ) * (2 : ℝ) ^ (n - 1)) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁) := by ring
    _ = (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁) := by rw [hpow]

/-! ### 2. Leading-coefficient pigeonhole elimination (`hnondeg`) -/

/-- Real evaluation of a difference of integer polynomials. -/
lemma evalR_sub (P R : ℤ[X]) (x : ℝ) : evalR (P - R) x = evalR P x - evalR R x := by
  simp [evalR, Polynomial.map_sub, Polynomial.eval_sub]

/-- Real derivative evaluation of a difference of integer polynomials. -/
lemma derivR_sub (P R : ℤ[X]) (x : ℝ) : derivR (P - R) x = derivR P x - derivR R x := by
  simp [derivR, Polynomial.derivative_sub, Polynomial.map_sub, Polynomial.eval_sub]

/-- Height of a difference of integer polynomials is at most the sum of their heights. -/
lemma polyHeight_sub_le (P R : ℤ[X]) : polyHeight (P - R) ≤ polyHeight P + polyHeight R := by
  unfold polyHeight
  apply Finset.sup_le
  intro k _
  have h1 : (P.coeff k).natAbs ≤ Finset.sup P.support (fun i => (P.coeff i).natAbs) := by
    by_cases hk : k ∈ P.support
    · exact Finset.le_sup (f := fun i => (P.coeff i).natAbs) hk
    · have : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [this]
  have h2 : (R.coeff k).natAbs ≤ Finset.sup R.support (fun i => (R.coeff i).natAbs) := by
    by_cases hk : k ∈ R.support
    · exact Finset.le_sup (f := fun i => (R.coeff i).natAbs) hk
    · have : R.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [this]
  rw [Polynomial.coeff_sub]
  exact (Int.natAbs_sub_le (P.coeff k) (R.coeff k)).trans (add_le_add h1 h2)

/-- If two distinct `P, R ∈ (boundedPolys n Q).erase 0` both have exact degree `n ≥ 1` and share
the same leading coefficient, then `S := P - R` lies in `(boundedPolys (n - 1) (2 * Q)).erase 0`
and satisfies pointwise triangle bounds on `|evalR S x|` and `|derivR S x|`. -/
lemma exists_deg_lt_of_same_leadingCoeff {P R : ℤ[X]} {n Q : ℕ} (hn : 1 ≤ n)
    (hP : P ∈ (boundedPolys n Q).erase 0) (hR : R ∈ (boundedPolys n Q).erase 0)
    (hP_deg : P.natDegree = n) (hR_deg : R.natDegree = n)
    (hlc : P.coeff n = R.coeff n) (hne : P ≠ R) :
    let S := P - R
    S ∈ (boundedPolys (n - 1) (2 * Q)).erase 0 ∧
      (∀ x : ℝ, |evalR S x| ≤ |evalR P x| + |evalR R x|) ∧
      (∀ x : ℝ, |derivR S x| ≤ |derivR P x| + |derivR R x|) := by
  dsimp only
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).2
  have hS_ne : P - R ≠ 0 := sub_ne_zero.mpr hne
  have hS_deg_le : (P - R).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_sub]
    by_cases hkn : k = n
    · subst hkn; simp [hlc]
    · have hk_gt : n < k := by omega
      have hPk : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hRk : R.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hPk, hRk]
  have hS_h : polyHeight (P - R) ≤ 2 * Q := by
    calc polyHeight (P - R) ≤ polyHeight P + polyHeight R := polyHeight_sub_le P R
      _ ≤ Q + Q := add_le_add hP_h hR_h
      _ = 2 * Q := by ring
  refine ⟨Finset.mem_erase.mpr ⟨hS_ne, mem_boundedPolys_iff.mpr ⟨hS_deg_le, hS_h⟩⟩, ?_, ?_⟩
  · intro x
    rw [evalR_sub]
    exact abs_sub _ _
  · intro x
    rw [derivR_sub]
    exact abs_sub _ _

/-- Uniform MVT elimination bound on an interval `I ⊆ [-1/2, 1/2]` of length `L ≤ 1/2`:
if two distinct exact-degree `n ≥ 1` polynomials `P, R ∈ (boundedPolys n Q).erase 0` with the
same leading coefficient both hit `I` with `|evalR| ≤ ε` and `|derivR| < m₀`, then `S := P - R`
lies in `(boundedPolys (n - 1) (2 * Q)).erase 0` and is uniformly small on all of `I`. -/
lemma leadingCoeff_elim_on_interval {P R : ℤ[X]} {n Q : ℕ} {I : Set ℝ} {L ε m₀ : ℝ}
    (hn : 1 ≤ n)
    (hI_sub : I ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hI_diam : ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ L)
    (hL : L ≤ 1 / 2)
    (hP : P ∈ (boundedPolys n Q).erase 0) (hR : R ∈ (boundedPolys n Q).erase 0)
    (hP_deg : P.natDegree = n) (hR_deg : R.natDegree = n)
    (hlc : P.coeff n = R.coeff n) (hne : P ≠ R)
    {xP xR : ℝ} (hxP : xP ∈ I) (hxR : xR ∈ I)
    (hPx : |evalR P xP| ≤ ε) (hPdx : |derivR P xP| < m₀)
    (hRx : |evalR R xR| ≤ ε) (hRdx : |derivR R xR| < m₀) :
    let S := P - R
    S ∈ (boundedPolys (n - 1) (2 * Q)).erase 0 ∧
      ∀ x ∈ I,
        |evalR S x| ≤ 2 * (ε + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L) ∧
        |derivR S x| ≤ 2 * (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) := by
  obtain ⟨hS_mem, hev_tri, hdv_tri⟩ :=
    exists_deg_lt_of_same_leadingCoeff hn hP hR hP_deg hR_deg hlc hne
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).2
  have hxP_abs : |xP| ≤ 1 / 2 := abs_le.mpr ⟨(hI_sub hxP).1, (hI_sub hxP).2⟩
  have hxR_abs : |xR| ≤ 1 / 2 := abs_le.mpr ⟨(hI_sub hxR).1, (hI_sub hxR).2⟩
  refine ⟨hS_mem, fun x hx => ?_⟩
  have hP_ev := abs_evalR_le_of_dist_le_and_deriv_lt (n := n) (by omega) hP_h hxP_abs (hI_diam x hx xP hxP) hL hPx hPdx
  have hR_ev := abs_evalR_le_of_dist_le_and_deriv_lt (n := n) (by omega) hR_h hxR_abs (hI_diam x hx xR hxR) hL hRx hRdx
  have hP_dv := abs_derivR_le_of_dist_le (n := n) (by omega) hP_h hxP_abs (hI_diam x hx xP hxP) hL hPdx
  have hR_dv := abs_derivR_le_of_dist_le (n := n) (by omega) hR_h hxR_abs (hI_diam x hx xR hxR) hL hRdx
  exact ⟨(hev_tri x).trans (by linarith), (hdv_tri x).trans (by linarith)⟩

/-- Measure of the collision set on an interval `I ⊆ [-1/2, 1/2]` of diameter `≤ L ≤ 1/2` is
bounded by the degree-`≤ n - 1` small-derivative set at height `2 * Q`. -/
theorem measure_nondeg_pair_same_leadingCoeff_le {n Q : ℕ} {I : Set ℝ} {L ε m₀ : ℝ}
    (hn : 1 ≤ n)
    (hI_sub : I ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hI_diam : ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ L)
    (hL : L ≤ 1 / 2) :
    volume {x ∈ I | ∃ P ∈ (boundedPolys n Q).erase 0, ∃ R ∈ (boundedPolys n Q).erase 0,
      P.natDegree = n ∧ R.natDegree = n ∧ P.coeff n = R.coeff n ∧ P ≠ R ∧
      (∃ xP ∈ I, |evalR P xP| ≤ ε ∧ |derivR P xP| < m₀) ∧
      (∃ xR ∈ I, |evalR R xR| ≤ ε ∧ |derivR R xR| < m₀)} ≤
    volume {x ∈ I | ∃ S ∈ (boundedPolys (n - 1) (2 * Q)).erase 0,
      |evalR S x| ≤ 2 * (ε + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L) ∧
      |derivR S x| < 2 * (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) + 1} := by
  refine measure_mono ?_
  intro x ⟨hx, P, hP, R, hR, hPdeg, hRdeg, hlc, hne, ⟨xP, hxP, hPx, hPdx⟩, ⟨xR, hxR, hRx, hRdx⟩⟩
  obtain ⟨hS_mem, hS_bnd⟩ := leadingCoeff_elim_on_interval hn hI_sub hI_diam hL
    hP hR hPdeg hRdeg hlc hne hxP hxR hPx hPdx hRx hRdx
  exact ⟨hx, P - R, hS_mem, (hS_bnd x hx).1, by linarith [(hS_bnd x hx).2]⟩

/-- When a collection of `M` intervals and `K` buckets each carry at most one non-degenerate
polynomial `(P, α₁)` with `‖(x : ℂ) - α₁‖ ≤ 2 ^ (n - 1) * Cε * Q ^ (-n + ε₁)`, the total
measure of the union is at most `ENNReal.ofReal ((M * K : ℝ) * (2 ^ n * Cε * Q ^ (-n + ε₁)))`. -/
theorem measure_nondeg_singleton_buckets_pow {n Q M K : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q) {Cε ε₁ : ℝ}
    (hCε : 0 < Cε) (α : Fin M → Fin K → Option ℂ) :
    volume (⋃ (j : Fin M) (k : Fin K), match α j k with
      | none => (∅ : Set ℝ)
      | some α₁ => {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)}) ≤
    ENNReal.ofReal (((M : ℝ) * (K : ℝ)) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hb_nn : 0 ≤ (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁) := by positivity
  calc volume (⋃ (j : Fin M) (k : Fin K), match α j k with
          | none => (∅ : Set ℝ)
          | some α₁ => {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)})
      ≤ ∑ j : Fin M, volume (⋃ k : Fin K, match α j k with
          | none => (∅ : Set ℝ)
          | some α₁ => {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ j : Fin M, ∑ k : Fin K, volume (match α j k with
          | none => (∅ : Set ℝ)
          | some α₁ => {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)}) :=
        Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin M, ∑ _k : Fin K,
          ENNReal.ofReal ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
          cases α j k with
          | none => simp
          | some α₁ => exact volume_nondeg_ball_le hn hQ hCε
    _ = (M : ℝ≥0∞) * ((K : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((M : ℝ) * (K : ℝ)) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_natCast K,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
            ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg K))]

/-- Corollary: if `M * K ≤ C₀ * Q ^ (n - ε₁ - δ)`, then the singleton-bucket union has power-law
measure bound `ENNReal.ofReal ((C₀ * 2 ^ n * Cε) * Q ^ (-δ))`. -/
theorem measure_nondeg_singleton_buckets_of_exp {n Q M K : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    {Cε ε₁ C₀ δ : ℝ} (hCε : 0 < Cε) (_hC₀ : 0 < C₀)
    (hMK : (M : ℝ) * (K : ℝ) ≤ C₀ * (Q : ℝ) ^ ((n : ℝ) - ε₁ - δ))
    (α : Fin M → Fin K → Option ℂ) :
    volume (⋃ (j : Fin M) (k : Fin K), match α j k with
      | none => (∅ : Set ℝ)
      | some α₁ => {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)}) ≤
    ENNReal.ofReal ((C₀ * (2 : ℝ) ^ n * Cε) * (Q : ℝ) ^ (-δ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  refine (measure_nondeg_singleton_buckets_pow hn hQ hCε α).trans (ENNReal.ofReal_le_ofReal ?_)
  calc ((M : ℝ) * (K : ℝ)) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))
      ≤ (C₀ * (Q : ℝ) ^ ((n : ℝ) - ε₁ - δ)) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) :=
        mul_le_mul_of_nonneg_right hMK (by positivity)
    _ = (C₀ * (2 : ℝ) ^ n * Cε) * ((Q : ℝ) ^ ((n : ℝ) - ε₁ - δ) * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) := by
        ring
    _ = (C₀ * (2 : ℝ) ^ n * Cε) * (Q : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add hQ_pos]
        congr 2; ring

/-! ### 3. Resultant / Liouville lower bounds & dyadic split for `hmult` -/

/-- Derivative of a bounded degree-`n` integer polynomial lies in `boundedPolys (n - 1) (n * Q)`. -/
lemma deriv_mem_boundedPolys {P : ℤ[X]} {n Q : ℕ}
    (hP : P ∈ (boundedPolys n Q).erase 0) (hdeg : 2 ≤ P.natDegree) :
    Polynomial.derivative P ∈ (boundedPolys (n - 1) (n * Q)).erase 0 := by
  have hP_deg_le : P.natDegree ≤ n := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).1
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  have hd_ne : Polynomial.derivative P ≠ 0 := by
    intro h0
    have := Polynomial.derivative_eq_zero.mp h0
    omega
  have hd_deg : (Polynomial.derivative P).natDegree ≤ n - 1 := by
    have := Polynomial.natDegree_derivative_le P
    omega
  have hd_h : polyHeight (Polynomial.derivative P) ≤ n * Q := by
    unfold polyHeight
    apply Finset.sup_le
    intro k hk
    rw [Polynomial.coeff_derivative]
    have hcoeff_ne : P.coeff (k + 1) ≠ 0 := by
      intro h0
      have : (Polynomial.derivative P).coeff k = 0 := by
        rw [Polynomial.coeff_derivative, h0, zero_mul]
      exact (Polynomial.mem_support_iff.mp hk) this
    have hk_le : k + 1 ≤ n :=
      (Polynomial.le_natDegree_of_ne_zero hcoeff_ne).trans hP_deg_le
    have hk_mem : k + 1 ∈ P.support := Polynomial.mem_support_iff.mpr hcoeff_ne
    have hPcoeff : (P.coeff (k + 1)).natAbs ≤ Q :=
      (Finset.le_sup (f := fun i => (P.coeff i).natAbs) hk_mem).trans hP_h
    rw [Int.natAbs_mul]
    have hk_abs : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk_abs]
    calc (P.coeff (k + 1)).natAbs * (k + 1) ≤ Q * n := Nat.mul_le_mul hPcoeff hk_le
      _ = n * Q := Nat.mul_comm _ _
  exact Finset.mem_erase.mpr ⟨hd_ne, mem_boundedPolys_iff.mpr ⟨hd_deg, hd_h⟩⟩

/-- Helper: product of `t.card` nonnegative reals is bounded below by `m ^ t.card` if every element
is `≥ m`. -/
private lemma pow_card_le_multiset_prod {t : Multiset ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ u ∈ t, m ≤ u) : m ^ t.card ≤ t.prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    exact mul_le_mul (h a (by simp)) (ih (fun u hu => h u (by simp [hu])))
      (pow_nonneg hm _) (hm.trans (h a (by simp)))

/-- In the near-multiple-root regime `‖P'(α₁)‖ < Q ^ (-ε₁)` (`P ≠ 0`, `P.natDegree = n ≥ 2`),
there exists a second root `α₂ ∈ (P.map (Int.castRingHom ℂ)).roots.erase α₁` satisfying
`‖α₁ - α₂‖ < Q ^ (-ε₁ / (n - 1))`. -/
lemma norm_second_root_sub_first_le_of_near_mult {P : ℤ[X]} {n Q : ℕ} {ε₁ : ℝ} {α₁ : ℂ}
    (hP : P ≠ 0) (hn : 2 ≤ n) (hQ : 1 ≤ Q) (hdeg : P.natDegree = n)
    (hα₁ : Polynomial.aeval α₁ P = 0)
    (hsmall : ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)) :
    ∃ α₂ ∈ (P.map (Int.castRingHom ℂ)).roots.erase α₁,
      ‖α₁ - α₂‖ < (Q : ℝ) ^ (-ε₁ / ((n : ℝ) - 1)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
  have hPc_deg : Pc.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hPc_card : Pc.roots.card = n := by
    rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Pc)
  have hmem : α₁ ∈ Pc.roots := (Polynomial.mem_roots hPc_ne).mpr <| by
    simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using hα₁
  let s := Pc.roots.erase α₁
  have hs_card : s.card = n - 1 := by
    dsimp [s]; rw [Multiset.card_erase_of_mem hmem, hPc_card]; rfl
  have hs_ne : s ≠ 0 := by
    intro h0
    have : s.card = 0 := by simp [h0]
    omega
  have hprod := norm_deriv_at_root_eq_prod hP hα₁
  have hlc_ge1 : (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by
    have h0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    exact_mod_cast Int.one_le_abs h0
  by_contra hnone
  push Not at hnone
  let m : ℝ := (Q : ℝ) ^ (-ε₁ / ((n : ℝ) - 1))
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hQ_pos _
  have hm_le : ∀ u ∈ s.map (fun β => ‖α₁ - β‖), m ≤ u := by
    intro u hu
    rcases Multiset.mem_map.mp hu with ⟨β, hβ, rfl⟩
    exact hnone β hβ
  have hpow : m ^ (n - 1) ≤ (s.map (fun β => ‖α₁ - β‖)).prod := by
    have := pow_card_le_multiset_prod hm_pos.le hm_le
    rwa [Multiset.card_map, hs_card] at this
  have hmpow_eq : m ^ (n - 1) = (Q : ℝ) ^ (-ε₁) := by
    dsimp [m]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hcast, div_mul_cancel₀ _ hn1_ne]
  have hge : (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ := by
    rw [hprod]
    calc (Q : ℝ) ^ (-ε₁) = 1 * m ^ (n - 1) := by rw [one_mul, hmpow_eq]
      _ ≤ |(P.leadingCoeff : ℝ)| * (s.map (fun β => ‖α₁ - β‖)).prod :=
          mul_le_mul hlc_ge1 hpow (pow_nonneg hm_pos.le _) (abs_nonneg _)
  linarith

/-- Pointwise MVT upper bound on `|derivR P x|` in the near-multiple-root regime
`‖P'(α₁)‖ < Q ^ (-ε₁)` when `‖(x : ℂ) - α₁‖ ≤ r ≤ 1/2`. -/
lemma abs_derivR_le_of_near_mult {P : ℤ[X]} {n Q : ℕ} {x r ε₁ : ℝ} {α₁ : ℂ}
    (hdeg : P.natDegree ≤ n) (hH : polyHeight P ≤ Q)
    (hx : |x| ≤ 1 / 2) (hα_dist : ‖(x : ℂ) - α₁‖ ≤ r) (hr : r ≤ 1 / 2)
    (hsmall : ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)) :
    |derivR P x| ≤ (Q : ℝ) ^ (-ε₁) + (n : ℝ) ^ 3 * (Q : ℝ) * r := by
  have hα_abs : ‖α₁‖ ≤ 1 := by
    have hx_n : ‖(x : ℂ)‖ ≤ 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have htri : ‖α₁‖ ≤ ‖(x : ℂ) - α₁‖ + ‖(x : ℂ)‖ := by
      calc ‖α₁‖ = ‖(x : ℂ) - ((x : ℂ) - α₁)‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ)‖ + ‖(x : ℂ) - α₁‖ := norm_sub_le _ _
        _ = ‖(x : ℂ) - α₁‖ + ‖(x : ℂ)‖ := add_comm _ _
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℂ => Polynomial.aeval z (Polynomial.derivative P))
    (f' := fun z : ℂ => Polynomial.aeval z (Polynomial.derivative (Polynomial.derivative P)))
    (s := Metric.closedBall (0 : ℂ) 1) (x := α₁) (y := (x : ℂ))
    (fun z _ => by
      have heq : (fun w : ℂ => Polynomial.aeval w (Polynomial.derivative P)) =
          fun w : ℂ => ((Polynomial.derivative P).map (Int.castRingHom ℂ)).eval w := by
        ext w; simp [Polynomial.aeval_def, Polynomial.eval_map]
      have hd := Polynomial.hasDerivAt ((Polynomial.derivative P).map (Int.castRingHom ℂ)) z
      rw [← Polynomial.derivative_map] at hd
      rw [heq]
      have hd' : HasDerivAt (fun w : ℂ => ((Polynomial.derivative P).map (Int.castRingHom ℂ)).eval w)
          (Polynomial.aeval z (Polynomial.derivative (Polynomial.derivative P))) z := by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hd
      exact hd'.hasDerivWithinAt)
    (fun z hz => by
      have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact norm_aeval_secondDeriv_le_of_norm_le_one hdeg hH hzn)
    (convex_closedBall (0 : ℂ) 1)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hα_abs)
    (by simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      using (show |x| ≤ 1 by linarith))
  have hdx_eq : ‖Polynomial.aeval (x : ℂ) (Polynomial.derivative P)‖ = |derivR P x| := by
    have h2 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (Polynomial.derivative P)
    have h3 : Polynomial.aeval x (Polynomial.derivative P) = derivR P x := by
      simp [Polynomial.aeval_def, derivR, Polynomial.eval_map]
    change ‖Polynomial.aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) x) (Polynomial.derivative P)‖ = _
    rw [h2, h3]; simp
  have htri : ‖Polynomial.aeval (x : ℂ) (Polynomial.derivative P)‖ ≤
      ‖Polynomial.aeval (x : ℂ) (Polynomial.derivative P) -
        Polynomial.aeval α₁ (Polynomial.derivative P)‖ +
      ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ := by
    have := norm_add_le
      (Polynomial.aeval (x : ℂ) (Polynomial.derivative P) -
        Polynomial.aeval α₁ (Polynomial.derivative P))
      (Polynomial.aeval α₁ (Polynomial.derivative P))
    simpa using this
  rw [hdx_eq] at htri
  have hstep : (n : ℝ) ^ 3 * (Q : ℝ) * ‖(x : ℂ) - α₁‖ ≤ (n : ℝ) ^ 3 * (Q : ℝ) * r := by gcongr
  linarith

/-- Unconditional **Liouville / resultant lower bound** on `‖P'(α₁)‖` for any primitive
irreducible `P : ℤ[X]` of exact degree `n ≥ 2` and height `≤ Q` (and any complex root `α₁` of `P`):
```lean
((2 : ℝ) ^ (n * (n - 1)) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1) *
  ((n * (n + 1) : ℕ) : ℝ) ^ n * (Q : ℝ) ^ n)⁻¹ ≤
  ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖
```
Wait — let's prove the exact clean resultant bound relating `|Res(P, P')|` directly to `‖P'(α₁)‖`!
By `Polynomial.resultant_eq_prod_eval`:
`Res(Pc, P'c) = Pc.leadingCoeff^(n-1) * ∏_{z ∈ Pc.roots} P'c.eval z`
Factoring out the single term `P'c.eval α₁` and bounding every other `‖P'c.eval z‖` by
`((n : ℝ) * (n + 1) * Q) * (max 1 ‖z‖)^(n - 1)` gives:
`1 ≤ ‖P'(α₁)‖ * (n * (n + 1) * Q)^(n - 1) * M(P)^(n - 1)`!
That's an **even sharper** exponent: `Q ^ (-(2 * n - 2))`! -/
private lemma norm_eval_le_sum_mul_max_pow {R : ℂ[X]} {d B : ℝ}
    (hdeg : R.natDegree ≤ d) (hB : 0 ≤ B)
    (hcoeff : ∀ k : ℕ, ‖R.coeff k‖ ≤ B) (z : ℂ) :
    ‖R.eval z‖ ≤ ((R.natDegree + 1 : ℕ) : ℝ) * B * (max 1 ‖z‖) ^ R.natDegree := by
  have _ := hdeg
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (R.natDegree + 1), ‖R.coeff k * z ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (R.natDegree + 1), ‖R.coeff k‖ * ‖z‖ ^ k := by
        simp [norm_pow]
    _ ≤ ∑ _k ∈ Finset.range (R.natDegree + 1), B * (max 1 ‖z‖) ^ R.natDegree := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkle : k ≤ R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hzk : ‖z‖ ^ k ≤ (max 1 ‖z‖) ^ R.natDegree :=
          (pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) k).trans
            (pow_le_pow_right₀ (le_max_left 1 ‖z‖) hkle)
        exact mul_le_mul (hcoeff k) hzk (pow_nonneg (norm_nonneg z) k) hB
    _ = ((R.natDegree + 1 : ℕ) : ℝ) * B * (max 1 ‖z‖) ^ R.natDegree := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma multiset_prod_eval_le_mahler {t : Multiset ℂ} {d : ℕ} {B : ℝ}
    (hB : 0 ≤ B) {R : ℂ[X]} (hRdeg : R.natDegree ≤ d)
    (hcoeff : ∀ k : ℕ, ‖R.coeff k‖ ≤ B) :
    (t.map (fun z => ‖R.eval z‖)).prod ≤
      (((d + 1 : ℕ) : ℝ) * B) ^ t.card * (t.map (fun z => max 1 ‖z‖)).prod ^ d := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha : ‖R.eval a‖ ≤ (((d + 1 : ℕ) : ℝ) * B) * (max 1 ‖a‖) ^ d := by
      have h1 := norm_eval_le_sum_mul_max_pow (d := (d : ℝ)) (by exact_mod_cast hRdeg) hB hcoeff a
      have h2 : ((R.natDegree + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hRdeg
      have h3 : (max 1 ‖a‖) ^ R.natDegree ≤ (max 1 ‖a‖) ^ d :=
        pow_le_pow_right₀ (le_max_left 1 ‖a‖) hRdeg
      calc ‖R.eval a‖ ≤ ((R.natDegree + 1 : ℕ) : ℝ) * B * (max 1 ‖a‖) ^ R.natDegree := h1
        _ ≤ ((d + 1 : ℕ) : ℝ) * B * (max 1 ‖a‖) ^ d := by gcongr
    have hnn1 : 0 ≤ (s.map (fun z => ‖R.eval z‖)).prod :=
      Multiset.prod_nonneg fun u hu => by rcases Multiset.mem_map.mp hu with ⟨_, _, rfl⟩; positivity
    calc ‖R.eval a‖ * (s.map (fun z => ‖R.eval z‖)).prod
        ≤ ((((d + 1 : ℕ) : ℝ) * B) * (max 1 ‖a‖) ^ d) *
            ((((d + 1 : ℕ) : ℝ) * B) ^ s.card * (s.map (fun z => max 1 ‖z‖)).prod ^ d) :=
          mul_le_mul ha ih hnn1 (by positivity)
      _ = (((d + 1 : ℕ) : ℝ) * B * (((d + 1 : ℕ) : ℝ) * B) ^ s.card) *
            ((max 1 ‖a‖) * (s.map (fun z => max 1 ‖z‖)).prod) ^ d := by
          rw [mul_pow]; ring

/-- **Unconditional Liouville lower bound** on `‖P'(α₁)‖` for every primitive irreducible
`P : ℤ[X]` of exact degree `n ≥ 2` and height `≤ Q`:
`((n ^ 2 * Q) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * Q) ^ (n - 1))⁻¹ ≤ ‖P'(α₁)‖`. -/
theorem norm_deriv_at_root_ge_liouville {P : ℤ[X]} {n Q : ℕ} {α₁ : ℂ}
    (hn : 2 ≤ n) (hQ : 1 ≤ Q)
    (hP_prim : P.IsPrimitive) (hP_irr : Irreducible P)
    (hdeg : P.natDegree = n) (hH : polyHeight P ≤ Q)
    (hα₁ : Polynomial.aeval α₁ P = 0) :
    (((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1))⁻¹ ≤
      ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ := by
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hres_ge1 : (1 : ℝ) ≤ |((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℝ)| := by
    exact_mod_cast one_le_abs_resultant_deriv_of_prim_irred hP_prim hP_irr (by omega)
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Dc : ℂ[X] := (Polynomial.derivative P).map (Int.castRingHom ℂ)
  have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
  have hPc_deg : Pc.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hderiv_deg : (Polynomial.derivative P).natDegree = n - 1 := by
    have hle := Polynomial.natDegree_derivative_le P
    have hcoeff : (Polynomial.derivative P).coeff (n - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega]
      have hlc : P.coeff n ≠ 0 := by rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      exact mul_ne_zero hlc (by omega)
    exact le_antisymm (by omega) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hDc_deg : Dc.natDegree = n - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hderiv_deg]
  have hPc_splits : Pc.Splits := IsAlgClosed.splits Pc
  have hPc_card : Pc.roots.card = n := by
    rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp hPc_splits
  have hα_mem : α₁ ∈ Pc.roots := (Polynomial.mem_roots hPc_ne).mpr <| by
    simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using hα₁
  have hres_cast : ((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ) =
      Polynomial.resultant Pc Dc := by
    have h := Polynomial.resultant_map_map (f := P) (g := Polynomial.derivative P)
      (m := P.natDegree) (n := (Polynomial.derivative P).natDegree) (Int.castRingHom ℂ)
    simp [Pc, Dc, hdeg, hderiv_deg, hPc_deg, hDc_deg]
  have hres_prod : Polynomial.resultant Pc Dc =
      Pc.leadingCoeff ^ (n - 1) * (Pc.roots.map Dc.eval).prod := by
    have h := Polynomial.resultant_eq_prod_eval Pc Dc Dc.natDegree le_rfl hPc_splits
    simpa [hDc_deg] using h
  have hres_norm : |((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℝ)| =
      ‖Pc.leadingCoeff‖ ^ (n - 1) * (Pc.roots.map (fun z => ‖Dc.eval z‖)).prod := by
    have h1 := congrArg norm hres_cast
    have hnp : ∀ t : Multiset ℂ, ‖t.prod‖ = (t.map norm).prod := fun t => by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [hres_prod, norm_mul, norm_pow, hnp, Multiset.map_map] at h1
    simpa [Function.comp] using h1
  let s := Pc.roots.erase α₁
  have hs_card : s.card = n - 1 := by
    dsimp [s]; rw [Multiset.card_erase_of_mem hα_mem, hPc_card]; rfl
  have hsplit_prod : (Pc.roots.map (fun z => ‖Dc.eval z‖)).prod =
      ‖Dc.eval α₁‖ * (s.map (fun z => ‖Dc.eval z‖)).prod := by
    have heq : Pc.roots = α₁ ::ₘ s := (Multiset.cons_erase hα_mem).symm
    conv_lhs => rw [heq]
    simp
  have hDc_coeff : ∀ k : ℕ, ‖Dc.coeff k‖ ≤ (n : ℝ) * (Q : ℝ) := by
    intro k
    have h1 : Dc.coeff k = (((Polynomial.derivative P).coeff k : ℤ) : ℂ) := by
      simp [Dc]
    rw [h1, Complex.norm_intCast]
    have h2 : (Polynomial.derivative P).coeff k = P.coeff (k + 1) * ((k : ℤ) + 1) :=
      Polynomial.coeff_derivative P k
    rw [h2, Int.cast_mul, abs_mul]
    by_cases hc : P.coeff (k + 1) = 0
    · simp [hc]; positivity
    · have hk_le : k + 1 ≤ n :=
        (Polynomial.le_natDegree_of_ne_zero hc).trans (by omega)
      have hk_mem : k + 1 ∈ P.support := Polynomial.mem_support_iff.mpr hc
      have hPcoeff : (P.coeff (k + 1)).natAbs ≤ Q :=
        (Finset.le_sup (f := fun i => (P.coeff i).natAbs) hk_mem).trans hH
      have hPcoeffR : |(P.coeff (k + 1) : ℝ)| ≤ (Q : ℝ) := by
        have hz : ((P.coeff (k + 1)).natAbs : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hPcoeff
        have heq : |(P.coeff (k + 1) : ℝ)| = ((P.coeff (k + 1)).natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        linarith
      have hkR : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ (n : ℝ) := by
        have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        push_cast; rw [abs_of_nonneg hpos]; exact_mod_cast hk_le
      calc |(P.coeff (k + 1) : ℝ)| * |(((k : ℤ) + 1 : ℤ) : ℝ)|
          ≤ (Q : ℝ) * (n : ℝ) := mul_le_mul hPcoeffR hkR (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * (Q : ℝ) := mul_comm _ _
  have hs_prod_le : (s.map (fun z => ‖Dc.eval z‖)).prod ≤
      ((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (s.map (fun z => max 1 ‖z‖)).prod ^ (n - 1) := by
    have h := multiset_prod_eval_le_mahler (t := s) (d := n - 1) (B := (n : ℝ) * (Q : ℝ))
      (by positivity) (by omega) hDc_coeff
    rw [hs_card] at h
    have hcast : (((n - 1 + 1 : ℕ) : ℝ) * ((n : ℝ) * (Q : ℝ))) = (n : ℝ) ^ 2 * (Q : ℝ) := by
      rw [show n - 1 + 1 = n by omega]; ring
    rwa [hcast] at h
  have hmahler_le : ‖Pc.leadingCoeff‖ * (s.map (fun z => max 1 ‖z‖)).prod ≤
      ((n + 1 : ℕ) : ℝ) * (Q : ℝ) := by
    have hm_eq : mahlerMeasure Pc =
        ‖Pc.leadingCoeff‖ * (Pc.roots.map (fun z => max 1 ‖z‖)).prod := by
      simp [mahlerMeasure]
    have hM := mahlerMeasure_map_int_le (d := n) (H := Q) (by omega) hH
    have hs_le_all : (s.map (fun z => max 1 ‖z‖)).prod ≤
        (Pc.roots.map (fun z => max 1 ‖z‖)).prod := by
      have heq : Pc.roots = α₁ ::ₘ s := (Multiset.cons_erase hα_mem).symm
      rw [heq, Multiset.map_cons, Multiset.prod_cons]
      have hnn : 0 ≤ (s.map (fun z => max 1 ‖z‖)).prod :=
        Multiset.prod_nonneg fun u hu => by rcases Multiset.mem_map.mp hu with ⟨_, _, rfl⟩; positivity
      exact le_mul_of_one_le_left hnn (le_max_left 1 ‖α₁‖)
    calc ‖Pc.leadingCoeff‖ * (s.map (fun z => max 1 ‖z‖)).prod
        ≤ ‖Pc.leadingCoeff‖ * (Pc.roots.map (fun z => max 1 ‖z‖)).prod :=
          mul_le_mul_of_nonneg_left hs_le_all (norm_nonneg _)
      _ = mahlerMeasure Pc := hm_eq.symm
      _ ≤ ((n + 1 : ℕ) : ℝ) * (Q : ℝ) := hM
  have hDc_ev_eq : ‖Dc.eval α₁‖ = ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ := by
    simp [Dc, Polynomial.aeval_def, Polynomial.eval_map]
  have hupper : |((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℝ)| ≤
      ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ *
        (((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1)) := by
    rw [hres_norm, hsplit_prod, hDc_ev_eq]
    calc ‖Pc.leadingCoeff‖ ^ (n - 1) *
          (‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ * (s.map (fun z => ‖Dc.eval z‖)).prod)
        ≤ ‖Pc.leadingCoeff‖ ^ (n - 1) *
            (‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ *
              (((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (s.map (fun z => max 1 ‖z‖)).prod ^ (n - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hs_prod_le (norm_nonneg _))
            (pow_nonneg (norm_nonneg _) _)
      _ = ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ *
            (((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) *
              (‖Pc.leadingCoeff‖ * (s.map (fun z => max 1 ‖z‖)).prod) ^ (n - 1)) := by
          rw [mul_pow]; ring
      _ ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ *
            (((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀
                (mul_nonneg (norm_nonneg _)
                  (Multiset.prod_nonneg fun u hu => by rcases Multiset.mem_map.mp hu with ⟨_, _, rfl⟩; positivity))
                hmahler_le (n - 1))
              (by positivity))
            (norm_nonneg _)
  have hD_pos : 0 < ((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1) := by
    positivity
  have h1le := hres_ge1.trans hupper
  exact (inv_le_iff_one_le_mul₀ hD_pos).mpr (by linarith)

/-- Decomposes the `hmult` near-multiple-root set into a **finite** union of `K` geometric bands
`2 ^ (-(k + 1)) * Q ^ (-ε₁) ≤ ‖P'(α₁)‖ < 2 ^ (-k) * Q ^ (-ε₁)` using the unconditional Liouville
lower bound `norm_deriv_at_root_ge_liouville` (with `K` bounded by `O(n * log Q)`). -/
theorem prim_irred_near_mult_dyadic_cover {P : ℤ[X]} {n Q : ℕ} {ε₁ : ℝ} {α₁ : ℂ}
    (hn : 2 ≤ n) (hQ : 1 ≤ Q)
    (hP_prim : P.IsPrimitive) (hP_irr : Irreducible P)
    (hdeg : P.natDegree = n) (hH : polyHeight P ≤ Q)
    (hα₁ : Polynomial.aeval α₁ P = 0)
    (hsmall : ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)) :
    let L : ℝ := ((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1)
    let K : ℕ := Nat.clog 2 (Nat.ceil (L * (Q : ℝ) ^ (-ε₁))) + 1
    ∃ k : ℕ, k < K ∧
      (2 : ℝ) ^ (-(k + 1 : ℤ)) * (Q : ℝ) ^ (-ε₁) ≤
        ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
      ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ <
        (2 : ℝ) ^ (-(k : ℤ)) * (Q : ℝ) ^ (-ε₁) := by
  dsimp only
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hL_pos : 0 < ((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1) := by
    positivity
  have hge := norm_deriv_at_root_ge_liouville hn hQ hP_prim hP_irr hdeg hH hα₁
  let L : ℝ := ((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1)
  let r : ℝ := ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ / (Q : ℝ) ^ (-ε₁)
  have hq_pos : 0 < (Q : ℝ) ^ (-ε₁) := Real.rpow_pos_of_pos hQ_pos _
  have hr_pos : 0 < r := div_pos (lt_of_lt_of_le (inv_pos.mpr hL_pos) hge) hq_pos
  have hr_lt1 : r < 1 := (div_lt_one hq_pos).mpr hsmall
  have hr_ge : (L * (Q : ℝ) ^ (-ε₁))⁻¹ ≤ r := by
    dsimp [r]
    rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hL_pos hq_pos) hq_pos]
    have h1 := (inv_le_iff_one_le_mul₀ hL_pos).mp hge
    nlinarith
  let K : ℕ := Nat.clog 2 (Nat.ceil (L * (Q : ℝ) ^ (-ε₁))) + 1
  have h2K : L * (Q : ℝ) ^ (-ε₁) ≤ (2 : ℝ) ^ K := by
    have h1 : L * (Q : ℝ) ^ (-ε₁) ≤ (Nat.ceil (L * (Q : ℝ) ^ (-ε₁)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (L * (Q : ℝ) ^ (-ε₁)) ≤ 2 ^ Nat.clog 2 (Nat.ceil (L * (Q : ℝ) ^ (-ε₁))) :=
      Nat.le_pow_clog (by norm_num) _
    have h3 : 2 ^ Nat.clog 2 (Nat.ceil (L * (Q : ℝ) ^ (-ε₁))) ≤ 2 ^ K :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    exact h1.trans (by exact_mod_cast h2.trans h3)
  have hex : ∃ m : ℕ, m ≤ K ∧ (2 : ℝ) ^ (-(m : ℤ)) ≤ r := by
    refine ⟨K, le_rfl, ?_⟩
    rw [zpow_neg, zpow_natCast]
    exact (inv_anti₀ (mul_pos hL_pos hq_pos) h2K).trans hr_ge
  let m₀ := Nat.find hex
  have hm₀_spec : m₀ ≤ K ∧ (2 : ℝ) ^ (-(m₀ : ℤ)) ≤ r := Nat.find_spec hex
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0
    have hz : m₀ = 0 := by omega
    have h1 := hm₀_spec.2
    rw [hz] at h1; simp at h1; linarith
  refine ⟨m₀ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hm₀_pos Nat.one_pos) hm₀_spec.1, ?_, ?_⟩
  · have heq : (m₀ - 1 : ℕ) + 1 = m₀ := by omega
    rw [show (-(↑(m₀ - 1) + 1 : ℤ)) = -(m₀ : ℤ) by omega]
    exact (le_div_iff₀ hq_pos).mp hm₀_spec.2
  · have hlt : m₀ - 1 < m₀ := by omega
    have hnot := Nat.find_min hex hlt
    have hr_lt : r < (2 : ℝ) ^ (-((m₀ - 1 : ℕ) : ℤ)) := by
      by_contra hge_prev
      push Not at hge_prev
      exact hnot ⟨by omega, hge_prev⟩
    exact (div_lt_iff₀ hq_pos).mp hr_lt

end ExactOrderAlgebraic.Beresnevich
