import ExactOrderAlgebraic.Beresnevich.SprindzukElimination
import Mathlib.Tactic

/-!
# Ordered Root Clusters, Multi-Coefficient Elimination & Collision Power-Law Bounds (`n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukElimination` (without
editing any existing `.lean` files) and provides clean, unconditional, `sorry`-free results
advancing the Bernik (1989) / Beresnevich (1999) proof for all `n ≥ 3`:

## Section 1 — Ordered complex root cluster decomposition
1. **`exists_ordered_roots_of_natDegree_eq`**: for any `P : ℤ[X]` with `P.natDegree = n` (`n ≥ 1`)
   and any `x : ℝ`, there exists `α : Fin n → ℂ` such that:
   - `P.map (Int.castRingHom ℂ) = C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (X - C (α j))`,
   - `∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖`,
   - `|evalR P x| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(x : ℂ) - α j‖`,
   - `‖Polynomial.eval (α 0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ = |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase 0, ‖α 0 - α j‖`,
   - `∀ j : Fin n, j ≠ 0 → ‖α 0 - α j‖ ≤ 2 * ‖(x : ℂ) - α j‖ ∧ ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α 0‖ + ‖α 0 - α j‖`.

## Section 2 — Multi-coefficient elimination (`1 ≤ k ≤ n`)
2. **`exists_deg_le_of_same_top_coeffs`**: generalizes
   `SprindzukElimination.exists_deg_lt_of_same_leadingCoeff` to any `1 ≤ k ≤ n`.
3. **`top_coeffs_elim_on_interval`**: generalizes
   `SprindzukElimination.leadingCoeff_elim_on_interval` to any `1 ≤ k ≤ n` on an interval
   `I ⊆ [-1/2, 1/2]` of diameter `≤ L ≤ 1/2`.

## Section 3 — Unconditional linear (`k = n - 1`) collision power-law bound (`n ≥ 3`)
4. **`measure_deg_one_small_eval_le`**: explicit elementary measure bound
   `≤ ENNReal.ofReal (40 * η * (H : ℝ))` for `{x ∈ [-1/2, 1/2] | ∃ D ∈ (boundedPolys 1 H).erase 0, |evalR D x| ≤ η}`
   whenever `η < 1`.
5. **`measure_collision_top_n_sub_1_pow`**: unconditional power-law bound
   `≤ ENNReal.ofReal (160 * Cε * (Q : ℝ) ^ (-((n : ℝ) - 1)))` for all `n ≥ 3` on `[a, b] ⊆ [-1/2, 1/2]`.
6. **`measure_collision_top_n_sub_1_interval_pow`**: interval-level MVT version with diameter `≤ L`.

## Section 4 — Unconditional quadratic (`k = n - 2`) collision power-law bound (`n ≥ 3`)
7. **`measure_collision_top_n_sub_2_pow`**: unconditional power-law bound
   `≤ ENNReal.ofReal (C * (Q : ℝ) ^ (-(1 / 2 : ℝ)))` for all `n ≥ 3` (using
   `SprindzukClosure.measure_very_small_deriv_two_pow`).

## Section 5 — Near-multiple-root dyadic-band sum & cluster product bounds (`hmult`)
8. **`cluster_second_root_le_of_near_mult`**: ordered-root version of
   `norm_second_root_sub_first_le_of_near_mult` showing `‖α 0 - α 1‖ < Q ^ (-ε₁ / (n - 1))`.
9. **`measure_prim_irred_near_mult_of_band_bound`**: reduces the `hmult` power-law bound to a
   uniform power-law bound on each of the `K = O(n log Q)` dyadic derivative bands
   `2 ^ (-(k + 1)) * Q ^ (-ε₁) ≤ ‖P'(α₁)‖ < 2 ^ (-k) * Q ^ (-ε₁)`.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Ordered complex root cluster decomposition -/

/-- For any `P : ℤ[X]` with `P.natDegree = n` (`n ≥ 1`) and any `x : ℝ`, the `n` complex roots of
`P` (counted with multiplicity) can be ordered as `α : Fin n → ℂ` by nondecreasing distance to
`x`, yielding exact factorization, evaluation, derivative-at-`α 0`, and cluster triangle bounds. -/
theorem exists_ordered_roots_of_natDegree_eq {P : ℤ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : P.natDegree = n) (x : ℝ) :
    ∃ α : Fin n → ℂ,
      P.map (Int.castRingHom ℂ) =
        Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
      (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
      |evalR P x| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(x : ℂ) - α j‖ ∧
      ‖Polynomial.eval (α ⟨0, by omega⟩)
          (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ =
        |(P.leadingCoeff : ℝ)| *
          ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ ∧
      (∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
        ‖α ⟨0, by omega⟩ - α j‖ ≤ 2 * ‖(x : ℂ) - α j‖ ∧
        ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α ⟨0, by omega⟩‖ + ‖α ⟨0, by omega⟩ - α j‖) := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_lc : Pc.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.coeff_map]
    rfl
  have hPc_deg : Pc.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hPc_splits : Pc.Splits := IsAlgClosed.splits Pc
  have hPc_card : Pc.roots.card = n := by
    rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp hPc_splits
  -- Convert `Pc.roots` to a list of length `n` and sort by `‖(x : ℂ) - ·‖`.
  let leR : ℂ → ℂ → Bool := fun a b => decide (‖(x : ℂ) - a‖ ≤ ‖(x : ℂ) - b‖)
  let L : List ℂ := Pc.roots.toList.mergeSort leR
  have hL_perm : L.Perm Pc.roots.toList := List.mergeSort_perm Pc.roots.toList leR
  have hL_coe : (L : Multiset ℂ) = Pc.roots := by
    calc (L : Multiset ℂ) = (Pc.roots.toList : Multiset ℂ) := Multiset.coe_eq_coe.mpr hL_perm
      _ = Pc.roots := Multiset.coe_toList Pc.roots
  have hL_len : L.length = n := by
    rw [← Multiset.coe_card, hL_coe, hPc_card]
  have hL_sorted : L.Pairwise (fun a b => ‖(x : ℂ) - a‖ ≤ ‖(x : ℂ) - b‖) := by
    have hp := List.pairwise_mergeSort
      (le := leR)
      (by intro a b c hab hbc
          simp only [leR, decide_eq_true_eq] at hab hbc ⊢
          exact le_trans hab hbc)
      (by intro a b
          simp only [leR, Bool.or_eq_true, decide_eq_true_eq]
          exact le_total ‖(x : ℂ) - a‖ ‖(x : ℂ) - b‖)
      Pc.roots.toList
    exact hp.imp fun hab => by simpa [leR] using hab
  let α : Fin n → ℂ := fun j => L.get ⟨j.val, by omega⟩
  have hlist_eq : List.ofFn α = L := by
    apply List.ext_getElem
    · simp [hL_len]
    · intro i hi1 hi2
      simp [α]
  have hmult_eq : ((List.ofFn α : List ℂ) : Multiset ℂ) = Pc.roots := by
    rw [hlist_eq, hL_coe]
  have hfac : Pc = Polynomial.C (P.leadingCoeff : ℂ) *
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) := by
    have h1 := hPc_splits.eq_prod_roots
    rw [hPc_lc, ← hmult_eq] at h1
    rw [h1]
    congr 1
    change ((List.ofFn α).map (fun a => Polynomial.X - Polynomial.C a)).prod = _
    rw [List.map_ofFn, ← Fin.prod_ofFn]
    rfl
  have hord : ∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖ := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hpair := List.pairwise_iff_getElem.mp hL_sorted i.val j.val
        (by omega) (by omega) hlt
      exact hpair
  have heval : |evalR P x| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(x : ℂ) - α j‖ := by
    have hcx : Pc.eval (x : ℂ) = ((evalR P x : ℝ) : ℂ) := by
      have h1 : Polynomial.aeval (x : ℂ) P = ((Polynomial.aeval x P : ℝ) : ℂ) := by
        simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x P)
      simpa [Pc, evalR, Polynomial.aeval_def, Polynomial.eval_map] using h1
    have hnorm : ‖Pc.eval (x : ℂ)‖ = |evalR P x| := by
      rw [hcx, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
      Complex.norm_intCast]
  have hderiv : ‖Polynomial.eval (α ⟨0, by omega⟩) (Polynomial.derivative Pc)‖ =
      |(P.leadingCoeff : ℝ)| *
        ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ := by
    let z0 : Fin n := ⟨0, by omega⟩
    let Qp : ℂ[X] := Polynomial.C (P.leadingCoeff : ℂ) *
      ∏ j ∈ Finset.univ.erase z0, (Polynomial.X - Polynomial.C (α j))
    have hfac' : Pc = (Polynomial.X - Polynomial.C (α z0)) * Qp := by
      rw [hfac, ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin n => Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ z0)]
      dsimp [Qp]; ring
    have hd_eval : Polynomial.eval (α z0) (Polynomial.derivative Pc) =
        Polynomial.eval (α z0) Qp := by
      rw [hfac']
      simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
    change ‖Polynomial.eval (α z0) (Polynomial.derivative Pc)‖ =
      |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
    rw [hd_eval]
    dsimp [Qp]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
      Complex.norm_intCast]
  refine ⟨α, hfac, hord, heval, hderiv, fun j _ => ?_⟩
  let z0 : Fin n := ⟨0, by omega⟩
  have hmin : ‖(x : ℂ) - α z0‖ ≤ ‖(x : ℂ) - α j‖ := hord z0 j (Fin.mk_le_mk.mpr (Nat.zero_le _))
  constructor
  · calc ‖α z0 - α j‖
        = ‖((x : ℂ) - α j) - ((x : ℂ) - α z0)‖ := by congr 1; ring
      _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
      _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α j‖ := add_le_add_right hmin _
      _ = 2 * ‖(x : ℂ) - α j‖ := by ring
  · calc ‖(x : ℂ) - α j‖
        = ‖((x : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
      _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _

/-! ### 2. Multi-coefficient elimination (`1 ≤ k ≤ n`) -/

/-- Generalizes `SprindzukElimination.exists_deg_lt_of_same_leadingCoeff` to any `k` (`1 ≤ k ≤ n`):
if two distinct exact-degree `n` polynomials `P, R ∈ (boundedPolys n Q).erase 0` agree on their top
`k` coefficients `P.coeff (n - j) = R.coeff (n - j)` for all `j < k`, then `S := P - R` lies in
`(boundedPolys (n - k) (2 * Q)).erase 0` and satisfies pointwise triangle bounds. -/
lemma exists_deg_le_of_same_top_coeffs {P R : ℤ[X]} {n k Q : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hP : P ∈ (boundedPolys n Q).erase 0) (hR : R ∈ (boundedPolys n Q).erase 0)
    (hP_deg : P.natDegree = n) (hR_deg : R.natDegree = n)
    (htop : ∀ j : ℕ, j < k → P.coeff (n - j) = R.coeff (n - j)) (hne : P ≠ R) :
    let S := P - R
    S ∈ (boundedPolys (n - k) (2 * Q)).erase 0 ∧
      (∀ x : ℝ, |evalR S x| ≤ |evalR P x| + |evalR R x|) ∧
      (∀ x : ℝ, |derivR S x| ≤ |derivR P x| + |derivR R x|) := by
  dsimp only
  have _ := hk1
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).2
  have hS_ne : P - R ≠ 0 := sub_ne_zero.mpr hne
  have hS_deg_le : (P - R).natDegree ≤ n - k := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [Polynomial.coeff_sub]
    by_cases hmn : m ≤ n
    · have hj : n - m < k := by omega
      have hsub : n - (n - m) = m := by omega
      have heq := htop (n - m) hj
      rw [hsub] at heq
      simp [heq]
    · have hPm : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hRm : R.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hPm, hRm]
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

/-- Uniform MVT multi-coefficient elimination bound on an interval `I ⊆ [-1/2, 1/2]` of diameter
`≤ L ≤ 1/2`: generalizes `SprindzukElimination.leadingCoeff_elim_on_interval` to any `1 ≤ k ≤ n`. -/
lemma top_coeffs_elim_on_interval {P R : ℤ[X]} {n k Q : ℕ} {I : Set ℝ} {L ε m₀ : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hI_sub : I ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hI_diam : ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ L)
    (hL : L ≤ 1 / 2)
    (hP : P ∈ (boundedPolys n Q).erase 0) (hR : R ∈ (boundedPolys n Q).erase 0)
    (hP_deg : P.natDegree = n) (hR_deg : R.natDegree = n)
    (htop : ∀ j : ℕ, j < k → P.coeff (n - j) = R.coeff (n - j)) (hne : P ≠ R)
    {xP xR : ℝ} (hxP : xP ∈ I) (hxR : xR ∈ I)
    (hPx : |evalR P xP| ≤ ε) (hPdx : |derivR P xP| < m₀)
    (hRx : |evalR R xR| ≤ ε) (hRdx : |derivR R xR| < m₀) :
    let S := P - R
    S ∈ (boundedPolys (n - k) (2 * Q)).erase 0 ∧
      ∀ x ∈ I,
        |evalR S x| ≤ 2 * (ε + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L) ∧
        |derivR S x| ≤ 2 * (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) := by
  obtain ⟨hS_mem, hev_tri, hdv_tri⟩ :=
    exists_deg_le_of_same_top_coeffs hk1 hkn hP hR hP_deg hR_deg htop hne
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).2
  have hxP_abs : |xP| ≤ 1 / 2 := abs_le.mpr ⟨(hI_sub hxP).1, (hI_sub hxP).2⟩
  have hxR_abs : |xR| ≤ 1 / 2 := abs_le.mpr ⟨(hI_sub hxR).1, (hI_sub hxR).2⟩
  refine ⟨hS_mem, fun x hx => ?_⟩
  have hP_ev := abs_evalR_le_of_dist_le_and_deriv_lt (n := n) (by omega) hP_h hxP_abs
    (hI_diam x hx xP hxP) hL hPx hPdx
  have hR_ev := abs_evalR_le_of_dist_le_and_deriv_lt (n := n) (by omega) hR_h hxR_abs
    (hI_diam x hx xR hxR) hL hRx hRdx
  have hP_dv := abs_derivR_le_of_dist_le (n := n) (by omega) hP_h hxP_abs
    (hI_diam x hx xP hxP) hL hPdx
  have hR_dv := abs_derivR_le_of_dist_le (n := n) (by omega) hR_h hxR_abs
    (hI_diam x hx xR hxR) hL hRdx
  exact ⟨(hev_tri x).trans (by linarith), (hdv_tri x).trans (by linarith)⟩

/-! ### 3. Unconditional linear (`k = n - 1`) collision power-law bound (`n ≥ 3`) -/

/-- Elementary sharp measure bound for nonzero degree-`≤ 1` integer polynomials of height `≤ H`
with `|evalR D x| ≤ η < 1` on `[-1/2, 1/2]`: NO logarithmic factor because for each `a₁ ≠ 0`,
`|a₀| ≤ |a₁|` leaves at most `2 |a₁| + 1 ≤ 3 |a₁|` values of `a₀`, cancelling `1 / |a₁|`. -/
theorem measure_deg_one_small_eval_le {H : ℕ} {η : ℝ} (hH : 1 ≤ H) (hη_pos : 0 < η) (hη_lt : η < 1) :
    volume {x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
      ∃ D ∈ (boundedPolys 1 H).erase 0, |evalR D x| ≤ η} ≤
      ENNReal.ofReal (40 * (H : ℝ) * η) := by
  let A₁ : Finset ℤ := (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0
  let A₀ (a₁ : ℤ) : Finset ℤ := Finset.Icc (-(a₁.natAbs + 1 : ℤ)) (a₁.natAbs + 1 : ℤ)
  have hsub : {x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
      ∃ D ∈ (boundedPolys 1 H).erase 0, |evalR D x| ≤ η} ⊆
      ⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
        Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - η / |(a₁ : ℝ)|)
                (-(a₀ : ℝ) / (a₁ : ℝ) + η / |(a₁ : ℝ)|) := by
    intro x ⟨hx, D, hD, hDx⟩
    have hD_ne : D ≠ 0 := (Finset.mem_erase.mp hD).1
    have hD_deg : D.natDegree ≤ 1 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hD).2).1
    have hD_h : polyHeight D ≤ H := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hD).2).2
    have hdeg1 : D.natDegree = 1 := by
      by_contra hne
      have hd0 : D.natDegree = 0 := by omega
      have hC : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : D.coeff 0 ≠ 0 := fun h => hD_ne (by rw [hC, h, map_zero])
      have hge1 : (1 : ℝ) ≤ |evalR D x| := by
        have : evalR D x = (D.coeff 0 : ℝ) := by rw [hC]; simp [evalR]
        rw [this]; exact_mod_cast Int.one_le_abs hc0
      linarith
    let a₁ : ℤ := D.coeff 1
    let a₀ : ℤ := D.coeff 0
    have ha₁_ne : a₁ ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
      simpa [Polynomial.leadingCoeff, hdeg1, a₁] using this
    have hD_eq : D = Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
      ext m
      match m with
      | 0 => simp [a₀]
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C_succ, add_zero, a₁]
      | m + 2 =>
        have hm0 : D.coeff (m + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < m + 2)
        simp only [hm0, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          show 1 ≠ m + 2 by omega, ↓reduceIte, mul_zero, Polynomial.coeff_C_succ, add_zero]
    have hev : evalR D x = (a₁ : ℝ) * x + (a₀ : ℝ) := by
      simp [evalR, hD_eq, Polynomial.eval_add, Polynomial.eval_mul]
    rw [hev] at hDx
    have ha₁_mem : a₁ ∈ A₁ := by
      refine Finset.mem_erase.mpr ⟨ha₁_ne, Finset.mem_Icc.mpr ?_⟩
      have hle : a₁.natAbs ≤ H := (polyHeight_le_iff D H).mp hD_h 1
      omega
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨hx.1, hx.2⟩
    have ha₀_mem : a₀ ∈ A₀ a₁ := by
      refine Finset.mem_Icc.mpr ?_
      have htri : |(a₀ : ℝ)| ≤ |(a₁ : ℝ) * x + (a₀ : ℝ)| + |(a₁ : ℝ) * x| := by
        have := abs_add_le ((a₁ : ℝ) * x + (a₀ : ℝ)) (-((a₁ : ℝ) * x))
        simpa using this
      have hmul : |(a₁ : ℝ) * x| ≤ |(a₁ : ℝ)| := by
        rw [abs_mul]
        calc |(a₁ : ℝ)| * |x| ≤ |(a₁ : ℝ)| * 1 := by
              gcongr; linarith
          _ = |(a₁ : ℝ)| := mul_one _
      have ha₀_le : |(a₀ : ℝ)| ≤ (a₁.natAbs : ℝ) + 1 := by
        have hcast : |(a₁ : ℝ)| = (a₁.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        linarith
      have hna : a₀.natAbs ≤ a₁.natAbs + 1 := by
        have hcast : ((a₀.natAbs : ℕ) : ℝ) = |(a₀ : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        exact_mod_cast (show (a₀.natAbs : ℝ) ≤ ((a₁.natAbs + 1 : ℕ) : ℝ) by push_cast; linarith)
      omega
    have ha₁_pos : 0 < |(a₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast ha₁_ne)
    have hdist : |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ η / |(a₁ : ℝ)| := by
      have : (a₁ : ℝ) * (x - (-(a₀ : ℝ) / (a₁ : ℝ))) = (a₁ : ℝ) * x + (a₀ : ℝ) := by
        field_simp [show (a₁ : ℝ) ≠ 0 by exact_mod_cast ha₁_ne]; ring
      have hmul : |(a₁ : ℝ)| * |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ η := by
        rw [← abs_mul, this]; exact hDx
      exact (le_div_iff₀' ha₁_pos).mpr hmul
    refine Set.mem_biUnion ha₁_mem (Set.mem_biUnion ha₀_mem ?_)
    rw [abs_le] at hdist
    exact ⟨by linarith, by linarith⟩
  have hstep : ∀ a₁ ∈ A₁,
      ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * η / |(a₁ : ℝ)|) ≤ ENNReal.ofReal (10 * η) := by
    intro a₁ ha₁
    have ha₁_ne : a₁ ≠ 0 := (Finset.mem_erase.mp ha₁).1
    have ha₁_ge1 : 1 ≤ a₁.natAbs := Int.natAbs_pos.mpr ha₁_ne
    have hcard : (A₀ a₁).card = 2 * a₁.natAbs + 3 := by
      dsimp [A₀]; rw [Int.card_Icc]; omega
    have hcard_le : ((A₀ a₁).card : ℝ) ≤ 5 * |(a₁ : ℝ)| := by
      have hcast : |(a₁ : ℝ)| = (a₁.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hcard, hcast]
      have h1 : (1 : ℝ) ≤ (a₁.natAbs : ℝ) := by exact_mod_cast ha₁_ge1
      push_cast; linarith
    have ha₁_pos : 0 < |(a₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast ha₁_ne)
    calc ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * η / |(a₁ : ℝ)|)
        = ((A₀ a₁).card : ℝ≥0∞) * ENNReal.ofReal (2 * η / |(a₁ : ℝ)|) := by simp
      _ = ENNReal.ofReal (((A₀ a₁).card : ℝ) * (2 * η / |(a₁ : ℝ)|)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((5 * |(a₁ : ℝ)|) * (2 * η / |(a₁ : ℝ)|)) := by
          apply ENNReal.ofReal_le_ofReal; gcongr
      _ = ENNReal.ofReal (10 * η) := by
          congr 1; field_simp [ha₁_pos.ne']; ring
  have hA₁_card : (A₁.card : ℝ) ≤ 4 * (H : ℝ) := by
    have h1 : A₁.card ≤ (Finset.Icc (-(H : ℤ)) (H : ℤ)).card := Finset.card_erase_le
    have h2 : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
      rw [Int.card_Icc]; omega
    have h3 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    calc (A₁.card : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2.le
      _ = 2 * (H : ℝ) + 1 := by push_cast; ring
      _ ≤ 4 * (H : ℝ) := by linarith
  calc volume {x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
          ∃ D ∈ (boundedPolys 1 H).erase 0, |evalR D x| ≤ η}
      ≤ volume (⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
          Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - η / |(a₁ : ℝ)|)
                  (-(a₀ : ℝ) / (a₁ : ℝ) + η / |(a₁ : ℝ)|)) := measure_mono hsub
    _ ≤ ∑ a₁ ∈ A₁, volume (⋃ a₀ ∈ A₀ a₁,
          Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - η / |(a₁ : ℝ)|)
                  (-(a₀ : ℝ) / (a₁ : ℝ) + η / |(a₁ : ℝ)|)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ a₁ ∈ A₁, ∑ a₀ ∈ A₀ a₁,
          volume (Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - η / |(a₁ : ℝ)|)
                          (-(a₀ : ℝ) / (a₁ : ℝ) + η / |(a₁ : ℝ)|)) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ = ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * η / |(a₁ : ℝ)|) := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₀ _ => ?_
        rw [Real.volume_Icc]; congr 1; ring
    _ ≤ ∑ _a₁ ∈ A₁, ENNReal.ofReal (10 * η) := Finset.sum_le_sum hstep
    _ = (A₁.card : ℝ≥0∞) * ENNReal.ofReal (10 * η) := by simp
    _ = ENNReal.ofReal ((A₁.card : ℝ) * (10 * η)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (40 * (H : ℝ) * η) := by
        apply ENNReal.ofReal_le_ofReal
        calc (A₁.card : ℝ) * (10 * η) ≤ (4 * (H : ℝ)) * (10 * η) := by gcongr
          _ = 40 * (H : ℝ) * η := by ring

/-- **Unconditional power-law bound for the same-top-`(n - 1)`-coefficients collision set**
for ALL `n ≥ 3` on `[a, b] ⊆ [-1/2, 1/2]`:
measure is at most `ENNReal.ofReal (160 * Cε * Q ^ (-(n - 1)))` for all sufficiently large `Q`. -/
theorem measure_collision_top_n_sub_1_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) (hCε : 0 < Cε) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b |
        ∃ P ∈ (boundedPolys n Q).erase 0, ∃ R ∈ (boundedPolys n Q).erase 0,
          P.natDegree = n ∧ R.natDegree = n ∧
          (∀ j : ℕ, j < n - 1 → P.coeff (n - j) = R.coeff (n - j)) ∧ P ≠ R ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |evalR R x| ≤ Cε * (Q : ℝ)⁻¹ ^ n} ≤
        ENNReal.ofReal (160 * Cε * (Q : ℝ) ^ (-((n : ℝ) - 1))) := by
  let Q₀ : ℕ := max 2 (Nat.ceil (2 * Cε) + 2)
  refine ⟨Q₀, fun Q hQ => ?_⟩
  have hQ_ge2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_c : Nat.ceil (2 * Cε) + 2 ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  let η : ℝ := 2 * Cε * (Q : ℝ)⁻¹ ^ n
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by
    have h2C_lt : 2 * Cε < (Q : ℝ) := by
      have h1 := Nat.le_ceil (2 * Cε)
      have h2 : (Nat.ceil (2 * Cε) : ℝ) + 1 < (Q : ℝ) := by exact_mod_cast (by omega : _ < Q)
      linarith
    have hpow_le : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ := by
      calc (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hQ_ge1R) (by omega)
        _ = (Q : ℝ)⁻¹ := pow_one _
    calc η = 2 * Cε * (Q : ℝ)⁻¹ ^ n := rfl
      _ ≤ 2 * Cε * (Q : ℝ)⁻¹ := by gcongr
      _ = 2 * Cε / (Q : ℝ) := (div_eq_mul_inv _ _).symm
      _ < 1 := (div_lt_one hQ_pos).mpr h2C_lt
  have hsub : {x ∈ Set.Icc a b |
      ∃ P ∈ (boundedPolys n Q).erase 0, ∃ R ∈ (boundedPolys n Q).erase 0,
        P.natDegree = n ∧ R.natDegree = n ∧
        (∀ j : ℕ, j < n - 1 → P.coeff (n - j) = R.coeff (n - j)) ∧ P ≠ R ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |evalR R x| ≤ Cε * (Q : ℝ)⁻¹ ^ n} ⊆
      {x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
        ∃ D ∈ (boundedPolys 1 (2 * Q)).erase 0, |evalR D x| ≤ η} := by
    intro x ⟨hx, P, hP, R, hR, hPdeg, hRdeg, htop, hne, hPx, hRx⟩
    obtain ⟨hS_mem, hev_tri, _⟩ :=
      exists_deg_le_of_same_top_coeffs (k := n - 1) (by omega) (by omega)
        hP hR hPdeg hRdeg htop hne
    have hn1 : n - (n - 1) = 1 := by omega
    rw [hn1] at hS_mem
    refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, P - R, hS_mem, ?_⟩
    exact (hev_tri x).trans (by dsimp [η]; linarith)
  refine (measure_mono hsub).trans ?_
  refine (measure_deg_one_small_eval_le (H := 2 * Q) (by omega) hη_pos hη_lt1).trans_eq ?_
  congr 1
  have hrpow : (Q : ℝ) * (Q : ℝ)⁻¹ ^ n = (Q : ℝ) ^ (-((n : ℝ) - 1)) := by
    rw [inv_pow, ← Real.rpow_natCast (Q : ℝ) n, ← Real.rpow_neg hQ_pos.le,
        show (Q : ℝ) * (Q : ℝ) ^ (-(n : ℝ)) = (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ (-(n : ℝ)) by
          rw [Real.rpow_one],
        ← Real.rpow_add hQ_pos]
    congr 1; ring
  calc 40 * ((2 * Q : ℕ) : ℝ) * η
      = 160 * Cε * ((Q : ℝ) * (Q : ℝ)⁻¹ ^ n) := by dsimp [η]; push_cast; ring
    _ = 160 * Cε * (Q : ℝ) ^ (-((n : ℝ) - 1)) := by rw [hrpow]

/-- Interval-level MVT version of the same-top-`(n - 1)`-coefficients collision bound on an
interval `I ⊆ [-1/2, 1/2]` of diameter `≤ L ≤ 1/2` (for all `n ≥ 3`). -/
theorem measure_collision_top_n_sub_1_interval_le {n Q : ℕ} {I : Set ℝ} {L ε m₀ : ℝ}
    (hn : 3 ≤ n) (hQ : 1 ≤ Q)
    (hI_sub : I ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hI_diam : ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ L)
    (hL : L ≤ 1 / 2)
    (hη_pos : 0 < 2 * (ε + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L))
    (hη_lt : 2 * (ε + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L) < 1) :
    volume {x ∈ I |
      ∃ P ∈ (boundedPolys n Q).erase 0, ∃ R ∈ (boundedPolys n Q).erase 0,
        P.natDegree = n ∧ R.natDegree = n ∧
        (∀ j : ℕ, j < n - 1 → P.coeff (n - j) = R.coeff (n - j)) ∧ P ≠ R ∧
        (∃ xP ∈ I, |evalR P xP| ≤ ε ∧ |derivR P xP| < m₀) ∧
        (∃ xR ∈ I, |evalR R xR| ≤ ε ∧ |derivR R xR| < m₀)} ≤
      ENNReal.ofReal (160 * (Q : ℝ) * (ε + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L)) := by
  let η : ℝ := 2 * (ε + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L)
  have hsub : {x ∈ I |
      ∃ P ∈ (boundedPolys n Q).erase 0, ∃ R ∈ (boundedPolys n Q).erase 0,
        P.natDegree = n ∧ R.natDegree = n ∧
        (∀ j : ℕ, j < n - 1 → P.coeff (n - j) = R.coeff (n - j)) ∧ P ≠ R ∧
        (∃ xP ∈ I, |evalR P xP| ≤ ε ∧ |derivR P xP| < m₀) ∧
        (∃ xR ∈ I, |evalR R xR| ≤ ε ∧ |derivR R xR| < m₀)} ⊆
      {x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
        ∃ D ∈ (boundedPolys 1 (2 * Q)).erase 0, |evalR D x| ≤ η} := by
    intro x ⟨hx, P, hP, R, hR, hPdeg, hRdeg, htop, hne, ⟨xP, hxP, hPx, hPdx⟩, ⟨xR, hxR, hRx, hRdx⟩⟩
    obtain ⟨hS_mem, hS_bnd⟩ := top_coeffs_elim_on_interval (k := n - 1) (by omega) (by omega)
      hI_sub hI_diam hL hP hR hPdeg hRdeg htop hne hxP hxR hPx hPdx hRx hRdx
    have hn1 : n - (n - 1) = 1 := by omega
    rw [hn1] at hS_mem
    exact ⟨hI_sub hx, P - R, hS_mem, (hS_bnd x hx).1⟩
  refine (measure_mono hsub).trans ?_
  refine (measure_deg_one_small_eval_le (H := 2 * Q) (by omega) hη_pos hη_lt).trans_eq ?_
  congr 1; push_cast; ring

/-! ### 4. Unconditional quadratic (`k = n - 2`) collision power-law bound (`n ≥ 3`) -/

/-- **Unconditional power-law bound for the same-top-`(n - 2)`-coefficients collision set**
for ALL `n ≥ 3` on any `[a, b]`: directly reduces `D = P - R` to
`SprindzukClosure.measure_very_small_deriv_two_pow` at height `2 * Q`. -/
theorem measure_collision_top_n_sub_2_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε m₀ : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b |
        ∃ P ∈ (boundedPolys n Q).erase 0, ∃ R ∈ (boundedPolys n Q).erase 0,
          P.natDegree = n ∧ R.natDegree = n ∧
          (∀ j : ℕ, j < n - 2 → P.coeff (n - j) = R.coeff (n - j)) ∧ P ≠ R ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |evalR R x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧
          |derivR P x| < m₀ ∧ |derivR R x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C₂, Q₂, hC₂_pos, hQ₂⟩ :=
    measure_very_small_deriv_two_pow hab (Cε := 8 * Cε) (m₀ := 2 * m₀) (by positivity) (by positivity)
  refine ⟨C₂, max 1 Q₂, hC₂_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge2 : Q₂ ≤ 2 * Q := by
    have := (le_max_right _ _).trans hQ
    omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  have hsub : {x ∈ Set.Icc a b |
      ∃ P ∈ (boundedPolys n Q).erase 0, ∃ R ∈ (boundedPolys n Q).erase 0,
        P.natDegree = n ∧ R.natDegree = n ∧
        (∀ j : ℕ, j < n - 2 → P.coeff (n - j) = R.coeff (n - j)) ∧ P ≠ R ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |evalR R x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧
        |derivR P x| < m₀ ∧ |derivR R x| < m₀} ⊆
      {x ∈ Set.Icc a b | ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
        |evalR D x| ≤ (8 * Cε) * ((2 * Q : ℕ) : ℝ)⁻¹ ^ 2 ∧ |derivR D x| < 2 * m₀} := by
    intro x ⟨hx, P, hP, R, hR, hPdeg, hRdeg, htop, hne, hPx, hRx, hPdx, hRdx⟩
    obtain ⟨hS_mem, hev_tri, hdv_tri⟩ :=
      exists_deg_le_of_same_top_coeffs (k := n - 2) (by omega) (by omega)
        hP hR hPdeg hRdeg htop hne
    have hn2 : n - (n - 2) = 2 := by omega
    rw [hn2] at hS_mem
    have hpow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hQ_ge1R) (by omega)
    have hev : |evalR (P - R) x| ≤ (8 * Cε) * ((2 * Q : ℕ) : ℝ)⁻¹ ^ 2 := by
      calc |evalR (P - R) x|
          ≤ |evalR P x| + |evalR R x| := hev_tri x
        _ ≤ Cε * (Q : ℝ)⁻¹ ^ n + Cε * (Q : ℝ)⁻¹ ^ n := add_le_add hPx hRx
        _ = 2 * Cε * (Q : ℝ)⁻¹ ^ n := by ring
        _ ≤ 2 * Cε * (Q : ℝ)⁻¹ ^ 2 := by gcongr
        _ = (8 * Cε) * ((2 * Q : ℕ) : ℝ)⁻¹ ^ 2 := by push_cast; ring
    have hdv : |derivR (P - R) x| < 2 * m₀ :=
      (hdv_tri x).trans_lt (by linarith)
    exact ⟨hx, P - R, hS_mem, hev, hdv⟩
  refine (measure_mono hsub).trans ?_
  refine (hQ₂ (2 * Q) hQ_ge2).trans (ENNReal.ofReal_le_ofReal ?_)
  have hinv_le : ((2 * Q : ℕ) : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hQ_pos (by push_cast; linarith) (by norm_num)
  exact mul_le_mul_of_nonneg_left hinv_le hC₂_pos.le

/-! ### 5. Near-multiple-root dyadic-band reduction (`hmult`) -/

/-- Ordered-root cluster version of the near-multiple-root proximity bound: if `α : Fin n → ℂ`
is ordered by distance to `x` (`n ≥ 2`, `P ≠ 0`, `P.natDegree = n`) and
`‖P'(α 0)‖ < Q ^ (-ε₁)`, then the second closest root `α 1` satisfies
`‖α 0 - α 1‖ < Q ^ (-ε₁ / (n - 1))`. -/
lemma cluster_second_root_le_of_near_mult {P : ℤ[X]} {n Q : ℕ} {ε₁ : ℝ} {α : Fin n → ℂ}
    (hP : P ≠ 0) (hn : 2 ≤ n) (hQ : 1 ≤ Q)
    (hderiv : ‖Polynomial.eval (α ⟨0, by omega⟩)
        (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ =
      |(P.leadingCoeff : ℝ)| *
        ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖)
    (hsmall : ‖Polynomial.eval (α ⟨0, by omega⟩)
        (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁)) :
    ∃ j : Fin n, j ≠ ⟨0, by omega⟩ ∧
      ‖α ⟨0, by omega⟩ - α j‖ < (Q : ℝ) ^ (-ε₁ / ((n : ℝ) - 1)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlc_ge1 : (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP)
  by_contra hnone
  push Not at hnone
  let m : ℝ := (Q : ℝ) ^ (-ε₁ / ((n : ℝ) - 1))
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hQ_pos _
  have hprod_ge : m ^ (n - 1) ≤
      ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ := by
    have hpow_le : ∀ s : Finset (Fin n),
        (∀ j ∈ s, m ≤ ‖α ⟨0, by omega⟩ - α j‖) →
        m ^ s.card ≤ ∏ j ∈ s, ‖α ⟨0, by omega⟩ - α j‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hmem
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_le_mul (hmem a (Finset.mem_insert_self a t))
          (ih fun j hj => hmem j (Finset.mem_insert_of_mem hj))
          (pow_nonneg hm_pos.le _) (norm_nonneg _)
    have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [← hcard]
    exact hpow_le _ fun j hj => hnone j (Finset.ne_of_mem_erase hj)
  have hmpow_eq : m ^ (n - 1) = (Q : ℝ) ^ (-ε₁) := by
    dsimp [m]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hcast, div_mul_cancel₀ _ hn1_ne]
  have hge : (Q : ℝ) ^ (-ε₁) ≤
      ‖Polynomial.eval (α ⟨0, by omega⟩)
          (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ := by
    rw [hderiv]
    calc (Q : ℝ) ^ (-ε₁) = 1 * m ^ (n - 1) := by rw [one_mul, hmpow_eq]
      _ ≤ |(P.leadingCoeff : ℝ)| *
            ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ :=
          mul_le_mul hlc_ge1 hprod_ge (pow_nonneg hm_pos.le _) (abs_nonneg _)
  linarith

/-- Reduces the `hmult` power-law bound of `SprindzukPrimIrred.measure_prim_irred_of_nondeg_and_near_mult`
to a uniform power-law bound on each geometric derivative band
`2 ^ (-(k + 1)) * Q ^ (-ε₁) ≤ ‖P'(α₁)‖ < 2 ^ (-k) * Q ^ (-ε₁)` (`k < K`). -/
theorem measure_prim_irred_near_mult_of_band_bound (n : ℕ) (hn : 2 ≤ n)
    {a b Cε m₀ ε₁ δ₂ C₂ : ℝ} {Q₀ : ℕ}
    (hδ₂ : 0 < δ₂) (_hC₂ : 0 < C₂)
    (hband : ∀ Q : ℕ, Q₀ ≤ Q →
      let L : ℝ := ((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1)
      let K : ℕ := Nat.clog 2 (Nat.ceil (L * (Q : ℝ) ^ (-ε₁))) + 1
      ∀ k : ℕ, k < K →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
          ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
            (2 : ℝ) ^ (-(k + 1 : ℤ)) * (Q : ℝ) ^ (-ε₁) ≤
              ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
            ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ <
              (2 : ℝ) ^ (-(k : ℤ)) * (Q : ℝ) ^ (-ε₁)} ≤
          ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ₂))) :
    ∀ Q : ℕ, max 1 Q₀ ≤ Q →
      let L : ℝ := ((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1)
      let K : ℕ := Nat.clog 2 (Nat.ceil (L * (Q : ℝ) ^ (-ε₁))) + 1
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)} ≤
        ENNReal.ofReal ((K : ℝ) * C₂ * (Q : ℝ) ^ (-δ₂)) := by
  intro Q hQ
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge0 : Q₀ ≤ Q := (le_max_right _ _).trans hQ
  have _ := hδ₂
  dsimp only
  let L : ℝ := ((n : ℝ) ^ 2 * (Q : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (n - 1)
  let K : ℕ := Nat.clog 2 (Nat.ceil (L * (Q : ℝ) ^ (-ε₁))) + 1
  let B (k : ℕ) : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
      ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
        (2 : ℝ) ^ (-(k + 1 : ℤ)) * (Q : ℝ) ^ (-ε₁) ≤
          ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
        ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ <
          (2 : ℝ) ^ (-(k : ℤ)) * (Q : ℝ) ^ (-ε₁)}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
      ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
        ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)} ⊆
      ⋃ k ∈ Finset.range K, B k := by
    intro x ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α₁, hα₁, hsmall⟩
    obtain ⟨k, hk, hlo, hhi⟩ :=
      prim_irred_near_mult_dyadic_cover hn hQ_ge1 hprim hirr hdeg
        (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2 hα₁ hsmall
    exact Set.mem_biUnion (Finset.mem_range.mpr hk)
      ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α₁, hα₁, hlo, hhi⟩
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
          ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
            ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)}
      ≤ volume (⋃ k ∈ Finset.range K, B k) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range K, volume (B k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range K, ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ₂)) :=
        Finset.sum_le_sum fun k hk => hband Q hQ_ge0 k (Finset.mem_range.mp hk)
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ₂)) := by simp
    _ = ENNReal.ofReal ((K : ℝ) * C₂ * (Q : ℝ) ^ (-δ₂)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K), mul_assoc]

end ExactOrderAlgebraic.Beresnevich
