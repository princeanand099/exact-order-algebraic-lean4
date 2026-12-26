import ExactOrderAlgebraic.Beresnevich.SprindzukDegThree
import Mathlib.Tactic

/-!
# Cubic Resultant/Discriminant Bounds & Very-Tight-Cluster Closure (`n = 3`)

This module builds directly on `SprindzukDegThree`, `SprindzukClusterClosure`,
`SprindzukNearMult`, `SprindzukPrimIrred`, and `Gelfond` (without modifying any existing file)
and establishes:

1. **`one_le_abs_resultant_of_prim_irred_not_assoc`**: for any two primitive irreducible
   polynomials `P, R : ℤ[X]` of the same degree `n ≥ 1` that are not `Associated`,
   `1 ≤ |Polynomial.resultant P R|`.
2. **`cubic_discriminant_lower_bound`**: for any primitive irreducible cubic `P : ℤ[X]` with
   ordered complex roots `α : Fin 3 → ℂ` (`d_0 ≤ d_1 ≤ d_2`, `d_j = ‖(x : ℂ) - α j‖`),
   `1 ≤ 64 * (|a_3| * d_1 ^ 2 * d_2) * (|a_3| * d_2) ^ 3`, and the corollary when
   `|a_3| * d_1 ^ 2 * d_2 < Q ^ (-(2 - γ))`:
   `(1 / 4) * Q ^ ((2 - γ) / 3) ≤ |a_3| * d_2` and `d_1 ≤ 2 * Q ^ (-2 * (2 - γ) / 3)`.
3. **`cubic_resultant_upper_bound`**: for any two non-associated primitive irreducible cubics
   `P, R ∈ (boundedPolys 3 Q).erase 0` of exact degree `3` with complex root triples `α, β` and
   two close roots `α 0, α 1` and `β 0, β 1` within scale `R0` (`‖α 0 - β 0‖ ≤ 4 * R0`,
   `‖α 0 - α 1‖ ≤ 2 * R0`, `‖β 0 - β 1‖ ≤ 2 * R0`, `6 * R0 ≤ ‖β 0 - β 2‖`):
   `1 ≤ 2048 * 128 ^ 2 * Q ^ 4 * (|a_3(R)| * ‖β 0 - β 2‖ * R0 ^ 2) ^ 2`.
4. **`measure_deg_three_very_tight_cluster_pow`**: unconditional power-law bound
   `≤ ENNReal.ofReal (C' * Q ^ (-(η / 4)))` for the cubic very-tight-cluster regime
   `|a_3| * d_1 ^ 2 * d_2 < Q ^ (-(2 + η))` (for ANY `η > 0`), proved via `|Res(P, R)| < 1`
   and `SprindzukNearMult.measure_union_intervals_by_pointwise_mult` with `M = 1`!
-/

open scoped BigOperators Polynomial ENNReal
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Nonzero integer resultant for non-associated primitive irreducible polynomials -/

/-- Two distinct polynomials with positive leading coefficients cannot be `Associated` in `ℤ[X]`. -/
lemma not_associated_of_ne_of_pos_leadingCoeff {P R : ℤ[X]}
    (hP : 0 < P.leadingCoeff) (hR : 0 < R.leadingCoeff) (hne : P ≠ R) :
    ¬ Associated P R := by
  rintro ⟨u, hu⟩
  have hu_eq : (u : ℤ[X]) = Polynomial.C (u : ℤ[X]).leadingCoeff := by
    have hunit : IsUnit (u : ℤ[X]) := u.isUnit
    rw [Polynomial.isUnit_iff] at hunit
    rcases hunit with ⟨c, _, heq⟩
    rw [← heq, Polynomial.leadingCoeff_C]
  have hlc_u : (u : ℤ[X]).leadingCoeff = 1 ∨ (u : ℤ[X]).leadingCoeff = -1 := by
    have hunit : IsUnit (u : ℤ[X]) := u.isUnit
    rw [Polynomial.isUnit_iff] at hunit
    rcases hunit with ⟨c, hc, heq⟩
    rw [← heq, Polynomial.leadingCoeff_C]
    exact Int.isUnit_iff.mp hc
  have hlc_eq : R.leadingCoeff = P.leadingCoeff * (u : ℤ[X]).leadingCoeff := by
    rw [← hu, Polynomial.leadingCoeff_mul]
  rcases hlc_u with h1 | hm1
  · rw [hu_eq, h1, map_one, mul_one] at hu; exact hne hu
  · rw [hm1] at hlc_eq; linarith

/-! ### 2. Complex factorization helpers for cubics -/

private lemma roots_eq_of_fac_fin3 {P : ℤ[X]} (hP_ne : P ≠ 0) {α : Fin 3 → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j))) :
    (P.map (Int.castRingHom ℂ)).roots = (List.ofFn α : Multiset ℂ) := by
  have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hprod_eq : ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)) =
      ((List.ofFn α).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
  rw [hfac, Polynomial.roots_C_mul _ hlc_ne, hprod_eq]
  exact Polynomial.roots_multiset_prod_X_sub_C (List.ofFn α : Multiset ℂ)

private lemma norm_eval_cubic_of_fac {P : ℤ[X]} {α : Fin 3 → ℂ} (z : ℂ)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j))) :
    ‖Polynomial.eval z (P.map (Int.castRingHom ℂ))‖ =
      |(P.leadingCoeff : ℝ)| * (‖z - α 0‖ * ‖z - α 1‖ * ‖z - α 2‖) := by
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul,
      Complex.norm_intCast, norm_prod, Fin.prod_univ_three]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private lemma mahlerMeasure_cubic_eq {P : ℤ[X]} (hP_ne : P ≠ 0) {α : Fin 3 → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j))) :
    mahlerMeasure (P.map (Int.castRingHom ℂ)) =
      |(P.leadingCoeff : ℝ)| * (max 1 ‖α 0‖ * max 1 ‖α 1‖ * max 1 ‖α 2‖) := by
  unfold mahlerMeasure
  have hlc : (P.map (Int.castRingHom ℂ)).leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.coeff_map]; rfl
  rw [hlc, Complex.norm_intCast, roots_eq_of_fac_fin3 hP_ne hfac]
  congr 1
  simp [List.ofFn_succ, mul_assoc]

/-! ### 3. Step 1a: Cubic discriminant lower bound -/

/-- **Cubic discriminant lower bound**: for any primitive irreducible cubic `P : ℤ[X]`
(`P.natDegree = 3`) with ordered complex roots `α : Fin 3 → ℂ` (`d_0 ≤ d_1 ≤ d_2`, where
`d_j = ‖(x : ℂ) - α j‖`),
`1 ≤ 64 * (|a_3| * d_1 ^ 2 * d_2) * (|a_3| * d_2) ^ 3`. -/
theorem cubic_discriminant_lower_bound {P : ℤ[X]} {x : ℝ} {α : Fin 3 → ℂ}
    (hP_prim : P.IsPrimitive) (hP_irr : Irreducible P) (hdeg : P.natDegree = 3)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) :
    1 ≤ 64 * (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖) *
      (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 * |(P.leadingCoeff : ℝ)| := by
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hres_ge1 : (1 : ℝ) ≤ ‖((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast one_le_abs_resultant_deriv_of_prim_irred hP_prim hP_irr (by omega)
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Dc : ℂ[X] := (Polynomial.derivative P).map (Int.castRingHom ℂ)
  have hPc_deg : Pc.natDegree = 3 := by
    dsimp [Pc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hDc_deg : Dc.natDegree ≤ 2 := by
    dsimp [Dc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have := Polynomial.natDegree_derivative_le P; omega
  have hres_eq : ((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ) =
      Pc.leadingCoeff ^ 2 * ((Pc.roots.map (fun z => Polynomial.eval z Dc)).prod) := by
    have hdeg_d : (Polynomial.derivative P).natDegree = 2 := by
      have hle := Polynomial.natDegree_derivative_le P
      have hcoeff : (Polynomial.derivative P).coeff 2 ≠ 0 := by
        rw [Polynomial.coeff_derivative]
        have hlc : P.coeff 3 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
          rwa [Polynomial.leadingCoeff, hdeg] at this
        exact mul_ne_zero hlc (by norm_num)
      exact le_antisymm (by omega) (Polynomial.le_natDegree_of_ne_zero hcoeff)
    have hmap := Polynomial.resultant_map_map (f := P) (g := Polynomial.derivative P)
      (m := 3) (n := 2) (φ := Int.castRingHom ℂ)
    have hcast_eq : ((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ) =
        Pc.resultant Dc 3 2 := by
      have hres_def : Polynomial.resultant P (Polynomial.derivative P) =
          Polynomial.resultant P (Polynomial.derivative P) 3 2 := by
        simp [hdeg, hdeg_d]
      rw [hres_def]
      simp [Pc, Dc]
    rw [hcast_eq, ← hPc_deg]
    exact Polynomial.resultant_eq_prod_eval Pc Dc 2 hDc_deg (IsAlgClosed.splits Pc)
  have hDc_eq : Dc = Polynomial.derivative Pc :=
    (Polynomial.derivative_map P (Int.castRingHom ℂ)).symm
  have hd_norm : ∀ i : Fin 3,
      ‖Polynomial.eval (α i) Dc‖ =
        |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ := by
    intro i
    rw [hDc_eq]
    let Qp : ℂ[X] := Polynomial.C (P.leadingCoeff : ℂ) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))
    have hfac' : Pc = (Polynomial.X - Polynomial.C (α i)) * Qp := by
      dsimp [Pc]
      rw [hfac, ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin 3 => Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ i)]
      dsimp [Qp]; ring
    have hev : Polynomial.eval (α i) (Polynomial.derivative Pc) = Polynomial.eval (α i) Qp := by
      rw [hfac']; simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
    rw [hev]
    dsimp [Qp]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
      Complex.norm_intCast]
  have hprod_norm : ‖(Pc.roots.map (fun z => Polynomial.eval z Dc)).prod‖ =
      ‖Polynomial.eval (α 0) Dc‖ * ‖Polynomial.eval (α 1) Dc‖ * ‖Polynomial.eval (α 2) Dc‖ := by
    rw [roots_eq_of_fac_fin3 hP_ne hfac]
    simp [List.ofFn_succ, mul_assoc]
  have hlc_norm : ‖Pc.leadingCoeff‖ = |(P.leadingCoeff : ℝ)| := by
    dsimp [Pc]
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.coeff_map]
    simp [Complex.norm_intCast]
  have hres_norm : ‖((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ)‖ =
      |(P.leadingCoeff : ℝ)| ^ 5 *
        (‖α 0 - α 1‖ ^ 2 * ‖α 0 - α 2‖ ^ 2 * ‖α 1 - α 2‖ ^ 2) := by
    rw [hres_eq, norm_mul, norm_pow, hlc_norm, hprod_norm, hd_norm 0, hd_norm 1, hd_norm 2]
    have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [h0, h1, h2,
        Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    have hr10 : ‖α 1 - α 0‖ = ‖α 0 - α 1‖ := norm_sub_rev _ _
    have hr20 : ‖α 2 - α 0‖ = ‖α 0 - α 2‖ := norm_sub_rev _ _
    have hr21 : ‖α 2 - α 1‖ = ‖α 1 - α 2‖ := norm_sub_rev _ _
    rw [hr10, hr20, hr21]; ring
  have hd01 : ‖(x : ℂ) - α 0‖ ≤ ‖(x : ℂ) - α 1‖ := hord 0 1 (by decide)
  have hd12 : ‖(x : ℂ) - α 1‖ ≤ ‖(x : ℂ) - α 2‖ := hord 1 2 (by decide)
  have h01 : ‖α 0 - α 1‖ ≤ 2 * ‖(x : ℂ) - α 1‖ := by
    calc ‖α 0 - α 1‖ = ‖((x : ℂ) - α 1) - ((x : ℂ) - α 0)‖ := by congr 1; ring
      _ ≤ ‖(x : ℂ) - α 1‖ + ‖(x : ℂ) - α 0‖ := norm_sub_le _ _
      _ ≤ 2 * ‖(x : ℂ) - α 1‖ := by linarith
  have h02 : ‖α 0 - α 2‖ ≤ 2 * ‖(x : ℂ) - α 2‖ := by
    calc ‖α 0 - α 2‖ = ‖((x : ℂ) - α 2) - ((x : ℂ) - α 0)‖ := by congr 1; ring
      _ ≤ ‖(x : ℂ) - α 2‖ + ‖(x : ℂ) - α 0‖ := norm_sub_le _ _
      _ ≤ 2 * ‖(x : ℂ) - α 2‖ := by linarith
  have h12 : ‖α 1 - α 2‖ ≤ 2 * ‖(x : ℂ) - α 2‖ := by
    calc ‖α 1 - α 2‖ = ‖((x : ℂ) - α 2) - ((x : ℂ) - α 1)‖ := by congr 1; ring
      _ ≤ ‖(x : ℂ) - α 2‖ + ‖(x : ℂ) - α 1‖ := norm_sub_le _ _
      _ ≤ 2 * ‖(x : ℂ) - α 2‖ := by linarith
  calc (1 : ℝ)
      ≤ ‖((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ)‖ := hres_ge1
    _ = |(P.leadingCoeff : ℝ)| ^ 5 *
          (‖α 0 - α 1‖ ^ 2 * ‖α 0 - α 2‖ ^ 2 * ‖α 1 - α 2‖ ^ 2) := hres_norm
    _ ≤ |(P.leadingCoeff : ℝ)| ^ 5 *
          ((2 * ‖(x : ℂ) - α 1‖) ^ 2 * (2 * ‖(x : ℂ) - α 2‖) ^ 2 * (2 * ‖(x : ℂ) - α 2‖) ^ 2) := by
        gcongr
    _ = 64 * (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖) *
          (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 * |(P.leadingCoeff : ℝ)| := by ring

/-! ### 4. Step 1b: Pairwise cubic resultant upper bound -/

/-- **Pairwise cubic resultant separation**: if `P, R ∈ (boundedPolys 3 Q).erase 0` are
non-associated primitive irreducible cubics of exact degree `3` with complex root factorizations
`α, β` such that `α 0, α 1` and `β 0, β 1` lie within scale `R0` (`‖α 0 - β 0‖ ≤ 4 * R0`,
`‖α 0 - α 1‖ ≤ 2 * R0`, `‖β 0 - β 1‖ ≤ 2 * R0`, `6 * R0 ≤ ‖β 0 - β 2‖`), then
`1 ≤ 2048 * 128 ^ 2 * Q ^ 4 * (|a_3(R)| * ‖β 0 - β 2‖ * R0 ^ 2) ^ 2`. -/
theorem cubic_resultant_upper_bound {P R : ℤ[X]} {Q : ℕ} {R0 : ℝ}
    {α β : Fin 3 → ℂ}
    (hP_mem : P ∈ (boundedPolys 3 Q).erase 0) (hR_mem : R ∈ (boundedPolys 3 Q).erase 0)
    (hP_prim : P.IsPrimitive) (hR_prim : R.IsPrimitive)
    (hP_irr : Irreducible P) (hR_irr : Irreducible R)
    (hP_deg : P.natDegree = 3) (hR_deg : R.natDegree = 3)
    (hnot_assoc : ¬ Associated P R)
    (hfacP : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)))
    (hfacR : R.map (Int.castRingHom ℂ) =
      Polynomial.C (R.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (β j)))
    (hR0_nn : 0 ≤ R0)
    (h00 : ‖α 0 - β 0‖ ≤ 4 * R0)
    (hα01 : ‖α 0 - α 1‖ ≤ 2 * R0)
    (hβ01 : ‖β 0 - β 1‖ ≤ 2 * R0)
    (hβ02 : 6 * R0 ≤ ‖β 0 - β 2‖) :
    1 ≤ 2048 * (128 : ℝ) ^ 2 * (Q : ℝ) ^ 4 *
      (|(R.leadingCoeff : ℝ)| * ‖β 0 - β 2‖ * R0 ^ 2) ^ 2 := by
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hR_ne : R ≠ 0 := hR_irr.ne_zero
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2).2
  have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR_mem).2).2
  have hres_ge1 : (1 : ℝ) ≤ ‖((Polynomial.resultant P R : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast one_le_abs_resultant_of_prim_irred_not_assoc hP_prim hR_prim hP_irr hR_irr
      (by omega) (by omega) hnot_assoc
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Rc : ℂ[X] := R.map (Int.castRingHom ℂ)
  have hPc_deg : Pc.natDegree = 3 := by
    dsimp [Pc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
  have hRc_deg : Rc.natDegree = 3 := by
    dsimp [Rc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hR_deg]
  have hres_eq : ((Polynomial.resultant P R : ℤ) : ℂ) =
      Pc.leadingCoeff ^ 3 * ((Pc.roots.map (fun z => Polynomial.eval z Rc)).prod) := by
    have hmap := Polynomial.resultant_map_map (f := P) (g := R) (m := 3) (n := 3)
      (φ := Int.castRingHom ℂ)
    have hcast_eq : ((Polynomial.resultant P R : ℤ) : ℂ) = Pc.resultant Rc 3 3 := by
      have hres_def : Polynomial.resultant P R = Polynomial.resultant P R 3 3 := by
        simp [hP_deg, hR_deg]
      rw [hres_def]
      simp [Pc, Rc]
    rw [hcast_eq, ← hPc_deg]
    simpa [hPc_deg] using Polynomial.resultant_eq_prod_eval Pc Rc 3 hRc_deg.le (IsAlgClosed.splits Pc)
  have hlc_norm : ‖Pc.leadingCoeff‖ = |(P.leadingCoeff : ℝ)| := by
    dsimp [Pc]
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.coeff_map]; simp [Complex.norm_intCast]
  have hres_norm : ‖((Polynomial.resultant P R : ℤ) : ℂ)‖ =
      |(P.leadingCoeff : ℝ)| ^ 3 *
        (‖Polynomial.eval (α 0) Rc‖ * ‖Polynomial.eval (α 1) Rc‖ * ‖Polynomial.eval (α 2) Rc‖) := by
    rw [hres_eq, norm_mul, norm_pow, hlc_norm, roots_eq_of_fac_fin3 hP_ne hfacP]
    congr 1
    simp [List.ofFn_succ, mul_assoc]
  have hαi_β0 : ∀ i : Fin 2, ‖α ⟨i.val, by omega⟩ - β 0‖ ≤ 6 * R0 := by
    intro i
    fin_cases i
    · dsimp; linarith
    · dsimp
      calc ‖α 1 - β 0‖ = ‖(α 1 - α 0) + (α 0 - β 0)‖ := by congr 1; ring
        _ ≤ ‖α 1 - α 0‖ + ‖α 0 - β 0‖ := norm_add_le _ _
        _ = ‖α 0 - α 1‖ + ‖α 0 - β 0‖ := by rw [norm_sub_rev]
        _ ≤ 2 * R0 + 4 * R0 := add_le_add hα01 h00
        _ = 6 * R0 := by ring
  have hR_eval_close : ∀ i : Fin 2,
      ‖Polynomial.eval (α ⟨i.val, by omega⟩) Rc‖ ≤
        128 * (|(R.leadingCoeff : ℝ)| * ‖β 0 - β 2‖ * R0 ^ 2) := by
    intro i
    have h0 := hαi_β0 i
    have h1 : ‖α ⟨i.val, by omega⟩ - β 1‖ ≤ 8 * R0 := by
      calc ‖α ⟨i.val, by omega⟩ - β 1‖
          = ‖(α ⟨i.val, by omega⟩ - β 0) + (β 0 - β 1)‖ := by congr 1; ring
        _ ≤ ‖α ⟨i.val, by omega⟩ - β 0‖ + ‖β 0 - β 1‖ := norm_add_le _ _
        _ ≤ 6 * R0 + 2 * R0 := add_le_add h0 hβ01
        _ = 8 * R0 := by ring
    have h2 : ‖α ⟨i.val, by omega⟩ - β 2‖ ≤ 2 * ‖β 0 - β 2‖ := by
      calc ‖α ⟨i.val, by omega⟩ - β 2‖
          = ‖(α ⟨i.val, by omega⟩ - β 0) + (β 0 - β 2)‖ := by congr 1; ring
        _ ≤ ‖α ⟨i.val, by omega⟩ - β 0‖ + ‖β 0 - β 2‖ := norm_add_le _ _
        _ ≤ 6 * R0 + ‖β 0 - β 2‖ := add_le_add_left h0 _
        _ ≤ 2 * ‖β 0 - β 2‖ := by linarith
    dsimp [Rc]
    rw [norm_eval_cubic_of_fac _ hfacR]
    calc |(R.leadingCoeff : ℝ)| *
            (‖α ⟨i.val, by omega⟩ - β 0‖ * ‖α ⟨i.val, by omega⟩ - β 1‖ *
              ‖α ⟨i.val, by omega⟩ - β 2‖)
        ≤ |(R.leadingCoeff : ℝ)| * ((6 * R0) * (8 * R0) * (2 * ‖β 0 - β 2‖)) := by
          gcongr
      _ = 96 * (|(R.leadingCoeff : ℝ)| * ‖β 0 - β 2‖ * R0 ^ 2) := by ring
      _ ≤ 128 * (|(R.leadingCoeff : ℝ)| * ‖β 0 - β 2‖ * R0 ^ 2) := by
          gcongr; norm_num
  have hmahP : mahlerMeasure Pc ≤ 4 * (Q : ℝ) := by
    have h := mahlerMeasure_map_int_le hP_deg.le hP_h
    simpa [Pc] using h
  have hmahR : mahlerMeasure Rc ≤ 4 * (Q : ℝ) := by
    have h := mahlerMeasure_map_int_le hR_deg.le hR_h
    simpa [Rc] using h
  have hpair_max : ∀ u v : ℂ, ‖u - v‖ ≤ 2 * max 1 ‖u‖ * max 1 ‖v‖ := by
    intro u v
    have hu1 : ‖u‖ ≤ max 1 ‖u‖ := le_max_right _ _
    have hv1 : ‖v‖ ≤ max 1 ‖v‖ := le_max_right _ _
    have hm1 : 1 ≤ max 1 ‖u‖ := le_max_left _ _
    have hm2 : 1 ≤ max 1 ‖v‖ := le_max_left _ _
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ max 1 ‖u‖ + max 1 ‖v‖ := add_le_add hu1 hv1
      _ ≤ max 1 ‖u‖ * max 1 ‖v‖ + max 1 ‖u‖ * max 1 ‖v‖ := by nlinarith
      _ = 2 * max 1 ‖u‖ * max 1 ‖v‖ := by ring
  have hfar : |(P.leadingCoeff : ℝ)| ^ 3 * ‖Polynomial.eval (α 2) Rc‖ ≤ 2048 * (Q : ℝ) ^ 4 := by
    dsimp [Rc]
    rw [norm_eval_cubic_of_fac _ hfacR]
    have h0 := hpair_max (α 2) (β 0)
    have h1 := hpair_max (α 2) (β 1)
    have h2 := hpair_max (α 2) (β 2)
    have hprod_bound :
        ‖α 2 - β 0‖ * ‖α 2 - β 1‖ * ‖α 2 - β 2‖ ≤
          8 * (max 1 ‖α 2‖) ^ 3 * (max 1 ‖β 0‖ * max 1 ‖β 1‖ * max 1 ‖β 2‖) := by
      calc ‖α 2 - β 0‖ * ‖α 2 - β 1‖ * ‖α 2 - β 2‖
          ≤ (2 * max 1 ‖α 2‖ * max 1 ‖β 0‖) * (2 * max 1 ‖α 2‖ * max 1 ‖β 1‖) *
              (2 * max 1 ‖α 2‖ * max 1 ‖β 2‖) := by gcongr
        _ = 8 * (max 1 ‖α 2‖) ^ 3 * (max 1 ‖β 0‖ * max 1 ‖β 1‖ * max 1 ‖β 2‖) := by ring
    have haP_le : |(P.leadingCoeff : ℝ)| * max 1 ‖α 2‖ ≤ mahlerMeasure Pc := by
      dsimp [Pc]; rw [mahlerMeasure_cubic_eq hP_ne hfacP]
      have hm0 : 1 ≤ max 1 ‖α 0‖ := le_max_left _ _
      have hm1 : 1 ≤ max 1 ‖α 1‖ := le_max_left _ _
      have hm2 : 0 ≤ max 1 ‖α 2‖ := by positivity
      have h01_ge1 : 1 ≤ max 1 ‖α 0‖ * max 1 ‖α 1‖ := by nlinarith
      have : max 1 ‖α 2‖ ≤ max 1 ‖α 0‖ * max 1 ‖α 1‖ * max 1 ‖α 2‖ := by nlinarith
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have hmp_nn : 0 ≤ mahlerMeasure Pc := mahlerMeasure_nonneg Pc
    have hmr_nn : 0 ≤ mahlerMeasure Rc := mahlerMeasure_nonneg Rc
    calc |(P.leadingCoeff : ℝ)| ^ 3 *
            (|(R.leadingCoeff : ℝ)| * (‖α 2 - β 0‖ * ‖α 2 - β 1‖ * ‖α 2 - β 2‖))
        ≤ |(P.leadingCoeff : ℝ)| ^ 3 *
            (|(R.leadingCoeff : ℝ)| *
              (8 * (max 1 ‖α 2‖) ^ 3 * (max 1 ‖β 0‖ * max 1 ‖β 1‖ * max 1 ‖β 2‖))) := by
          gcongr
      _ = 8 * (|(P.leadingCoeff : ℝ)| * max 1 ‖α 2‖) ^ 3 *
            (|(R.leadingCoeff : ℝ)| * (max 1 ‖β 0‖ * max 1 ‖β 1‖ * max 1 ‖β 2‖)) := by ring
      _ = 8 * (|(P.leadingCoeff : ℝ)| * max 1 ‖α 2‖) ^ 3 * mahlerMeasure Rc := by
          dsimp [Rc]; rw [mahlerMeasure_cubic_eq hR_ne hfacR]
      _ ≤ 8 * (mahlerMeasure Pc) ^ 3 * mahlerMeasure Rc := by gcongr
      _ ≤ 8 * (4 * (Q : ℝ)) ^ 3 * (4 * (Q : ℝ)) := by gcongr
      _ = 2048 * (Q : ℝ) ^ 4 := by ring
  have hc0 := hR_eval_close 0
  have hc1 := hR_eval_close 1
  dsimp at hc0 hc1
  calc (1 : ℝ)
      ≤ ‖((Polynomial.resultant P R : ℤ) : ℂ)‖ := hres_ge1
    _ = (|(P.leadingCoeff : ℝ)| ^ 3 * ‖Polynomial.eval (α 2) Rc‖) *
          (‖Polynomial.eval (α 0) Rc‖ * ‖Polynomial.eval (α 1) Rc‖) := by rw [hres_norm]; ring
    _ ≤ (2048 * (Q : ℝ) ^ 4) *
          ((128 * (|(R.leadingCoeff : ℝ)| * ‖β 0 - β 2‖ * R0 ^ 2)) *
            (128 * (|(R.leadingCoeff : ℝ)| * ‖β 0 - β 2‖ * R0 ^ 2))) := by
        gcongr
    _ = 2048 * (128 : ℝ) ^ 2 * (Q : ℝ) ^ 4 *
          (|(R.leadingCoeff : ℝ)| * ‖β 0 - β 2‖ * R0 ^ 2) ^ 2 := by ring

/-! ### 5. Step 2: Unconditional power-law bound for `n = 3` very tight clusters (`M = 1`) -/

/-- Helper: extract a fresh `α : Fin 3 → ℂ` ordered by distance to `x` from `P.map ℂ`,
or note that if two factorizations exist their root multisets are equal. -/
private lemma exists_mem_of_roots_eq_fin3 {α β : Fin 3 → ℂ}
    (h : (List.ofFn α : Multiset ℂ) = (List.ofFn β : Multiset ℂ)) (i : Fin 3) :
    ∃ j : Fin 3, α i = β j := by
  have hm : α i ∈ (List.ofFn α : Multiset ℂ) := by
    change α i ∈ List.ofFn α
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [h] at hm
  change α i ∈ List.ofFn β at hm
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
  exact ⟨j, hj.symm⟩

set_option maxHeartbeats 1200000 in
/-- **Unconditional power-law bound for `n = 3` very tight clusters**:
for ANY `[a, b] ⊆ [-1/2, 1/2]` and ANY `η > 0`, there exist `C' > 0` and `Q₀ : ℕ` such that for
all `Q ≥ Q₀`,
```
volume {x ∈ [a, b] | ∃ P ∈ (boundedPolys 3 Q).erase 0,
  P.IsPrimitive ∧ P.natDegree = 3 ∧ Irreducible P ∧
  ∃ α : Fin 3 → ℂ,
    P.map (Int.castRingHom ℂ) =
      C P.leadingCoeff * ∏ j : Fin 3, (X - C (α j)) ∧
    (∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
    |P.leadingCoeff| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖ < Q ^ (-(2 + η))}
≤ ENNReal.ofReal (C' * Q ^ (-(η / 4))).
```
Proved via `cubic_discriminant_lower_bound`, `cubic_resultant_upper_bound`, and
`SprindzukNearMult.measure_union_intervals_by_pointwise_mult` with pointwise multiplicity `M = 1`
(since the enlarged intervals `τ(P)` are 100% pairwise disjoint!). -/
theorem measure_deg_three_very_tight_cluster_pow {a b η : ℝ}
    (_ha : -(1 / 2 : ℝ) ≤ a) (_hb : b ≤ 1 / 2) (hη : 0 < η) :
    ∃ (C' : ℝ) (Q₀ : ℕ), 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = 3 ∧ Irreducible P ∧
        ∃ α : Fin 3 → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖ <
            (Q : ℝ) ^ (-(2 + η))} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-(η / 4))) := by
  classical
  by_cases hab : a < b
  · have hba_pos : 0 < b - a := by linarith
    let C' : ℝ := 16000 * (b - a)
    let Q₀ : ℕ := max 4096 (max (Nat.ceil (1 / (125 * (b - a))) + 2)
      (Nat.ceil ((4000 : ℝ) ^ (4 / η)) + 2))
    refine ⟨C', Q₀, by positivity, fun Q hQ => ?_⟩
    have hQ_ge4096 : 4096 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_ba : Nat.ceil (1 / (125 * (b - a))) + 2 ≤ Q :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
    have hQ_eta : Nat.ceil ((4000 : ℝ) ^ (4 / η)) + 2 ≤ Q :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    -- Threshold 1: 64 ≤ Q ^ (1/2)
    have h64_le_Qhalf : (64 : ℝ) ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (64 : ℝ) ^ 2 ≤ ((Q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((Q : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le]
        have : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, Real.rpow_one]
        exact_mod_cast hQ_ge4096
      nlinarith [Real.rpow_pos_of_pos hQ_pos (1 / 2 : ℝ)]
    -- Threshold 2: (1/250) * Q^(-(1 + η/4)) ≤ (b - a) / 2
    have hcap_le : (1 / 250 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) ≤ (b - a) / 2 := by
      have h1 : 1 / (125 * (b - a)) ≤ (Q : ℝ) := by
        have hc := Nat.le_ceil (1 / (125 * (b - a)))
        have hle : (Nat.ceil (1 / (125 * (b - a))) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (1 / (125 * (b - a))) ≤ Q)
        linarith
      have hpow : (Q : ℝ) ^ (-(1 + η / 4)) ≤ (Q : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (Q : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
      have hinv : (Q : ℝ)⁻¹ ≤ 125 * (b - a) := by
        have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 125 * (b - a))).mp h1
        rw [inv_eq_one_div, div_le_iff₀ hQ_pos]
        linarith
      linarith
    -- Threshold 3: 2000 * Q^(-η/4) ≤ 1
    have h2000_le : 2000 * (Q : ℝ) ^ (-(η / 4)) ≤ 1 := by
      have h1 : (4000 : ℝ) ^ (4 / η) ≤ (Q : ℝ) := by
        have hc := Nat.le_ceil ((4000 : ℝ) ^ (4 / η))
        have hle : (Nat.ceil ((4000 : ℝ) ^ (4 / η)) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((4000 : ℝ) ^ (4 / η)) ≤ Q)
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ η / 4)
      have hcancel : ((4000 : ℝ) ^ (4 / η)) ^ (η / 4) = 4000 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4000),
            show (4 / η) * (η / 4) = 1 by field_simp [hη.ne'], Real.rpow_one]
      rw [hcancel] at h2
      have hmul : (Q : ℝ) ^ (η / 4) * (Q : ℝ) ^ (-(η / 4)) = 1 := by
        rw [← Real.rpow_add hQ_pos]; simp
      calc 2000 * (Q : ℝ) ^ (-(η / 4))
          ≤ 4000 * (Q : ℝ) ^ (-(η / 4)) := by gcongr; norm_num
        _ ≤ (Q : ℝ) ^ (η / 4) * (Q : ℝ) ^ (-(η / 4)) := by gcongr
        _ = 1 := hmul
    have h4000_le : 4000 * (Q : ℝ) ^ (-(η / 4)) ≤ 1 := by
      have h1 : (4000 : ℝ) ^ (4 / η) ≤ (Q : ℝ) := by
        have hc := Nat.le_ceil ((4000 : ℝ) ^ (4 / η))
        have hle : (Nat.ceil ((4000 : ℝ) ^ (4 / η)) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((4000 : ℝ) ^ (4 / η)) ≤ Q)
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ η / 4)
      have hcancel : ((4000 : ℝ) ^ (4 / η)) ^ (η / 4) = 4000 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4000),
            show (4 / η) * (η / 4) = 1 by field_simp [hη.ne'], Real.rpow_one]
      rw [hcancel] at h2
      have hmul : (Q : ℝ) ^ (η / 4) * (Q : ℝ) ^ (-(η / 4)) = 1 := by
        rw [← Real.rpow_add hQ_pos]; simp
      calc 4000 * (Q : ℝ) ^ (-(η / 4))
          ≤ (Q : ℝ) ^ (η / 4) * (Q : ℝ) ^ (-(η / 4)) := by gcongr
        _ = 1 := hmul
    let Target : Set ℝ := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = 3 ∧ Irreducible P ∧
      ∃ α : Fin 3 → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖ <
          (Q : ℝ) ^ (-(2 + η))}
    -- Witness predicate on normalized (positive leading coeff) cubics P
    let IsValid (P : ℤ[X]) : Prop :=
      P ∈ (boundedPolys 3 Q).erase 0 ∧ P.IsPrimitive ∧ P.natDegree = 3 ∧ Irreducible P ∧
      0 < P.leadingCoeff ∧
      ∃ x ∈ Target, ∃ α : Fin 3 → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖ <
          (Q : ℝ) ^ (-(2 + η))
    -- Key discriminant consequence for any witness (x, α) of P
    have hdisc_conseq : ∀ {P : ℤ[X]} {x : ℝ} {α : Fin 3 → ℂ},
        P ∈ (boundedPolys 3 Q).erase 0 → P.IsPrimitive → P.natDegree = 3 → Irreducible P →
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)) →
        (∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) →
        |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖ <
          (Q : ℝ) ^ (-(2 + η)) →
        (1 / 4 : ℝ) * (Q : ℝ) ^ ((1 + η) / 3) ≤ |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖ ∧
        (1 / 4 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ‖(x : ℂ) - α 2‖ ∧
        4 * ‖(x : ℂ) - α 1‖ ≤ (1 / 2 : ℝ) * ‖(x : ℂ) - α 2‖ := by
      intro P x α hP_mem hP_prim hP_deg hP_irr hfac hord htight
      have hdisc := cubic_discriminant_lower_bound hP_prim hP_irr hP_deg hfac hord
      have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2).2
      have ha3_le : |(P.leadingCoeff : ℝ)| ≤ (Q : ℝ) := by
        have h1 : P.leadingCoeff.natAbs ≤ Q := (polyHeight_le_iff P Q).mp hP_h P.natDegree
        have h2 : |(P.leadingCoeff : ℝ)| = (P.leadingCoeff.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [h2]; exact_mod_cast h1
      have ha3_pos : 0 < |(P.leadingCoeff : ℝ)| :=
        abs_pos.mpr (by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP_irr.ne_zero)
      have hcube : 1 ≤ 64 * (Q : ℝ) ^ (-(1 + η)) *
          (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 := by
        have hpow_mul : (Q : ℝ) ^ (-(2 + η)) * (Q : ℝ) = (Q : ℝ) ^ (-(1 + η)) := by
          nth_rw 2 [← Real.rpow_one (Q : ℝ)]; rw [← Real.rpow_add hQ_pos]; congr 1; ring
        calc (1 : ℝ)
            ≤ 64 * (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖) *
                (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 * |(P.leadingCoeff : ℝ)| := hdisc
          _ ≤ 64 * (Q : ℝ) ^ (-(2 + η)) *
                (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 * (Q : ℝ) := by gcongr
          _ = 64 * ((Q : ℝ) ^ (-(2 + η)) * (Q : ℝ)) *
                (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 := by ring
          _ = 64 * (Q : ℝ) ^ (-(1 + η)) *
                (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 := by rw [hpow_mul]
      have hΛ_ge : (1 / 4 : ℝ) * (Q : ℝ) ^ ((1 + η) / 3) ≤
          |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖ := by
        have hpow3 : ((1 / 4 : ℝ) * (Q : ℝ) ^ ((1 + η) / 3)) ^ 3 ≤
            (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ ((1 + η) / 3)) 3, ← Real.rpow_mul hQ_pos.le]
          have heq : ((1 + η) / 3) * ((3 : ℕ) : ℝ) = 1 + η := by push_cast; ring
          rw [heq]
          have hpos_r : 0 < (Q : ℝ) ^ (1 + η) := Real.rpow_pos_of_pos hQ_pos _
          have hmul : (Q : ℝ) ^ (-(1 + η)) * (Q : ℝ) ^ (1 + η) = 1 := by
            rw [← Real.rpow_add hQ_pos]; simp
          have := mul_le_mul_of_nonneg_right hcube hpos_r.le
          have hrhs : 64 * (Q : ℝ) ^ (-(1 + η)) * (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 *
              (Q : ℝ) ^ (1 + η) = 64 * (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 := by
            calc _ = 64 * ((Q : ℝ) ^ (-(1 + η)) * (Q : ℝ) ^ (1 + η)) *
                    (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) ^ 3 := by ring
              _ = _ := by rw [hmul]; ring
          linarith
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp hpow3
      have hd2_ge : (1 / 4 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ‖(x : ℂ) - α 2‖ := by
        have hΛ_ge' : (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) ≤
            |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖ :=
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)) (by norm_num)).trans hΛ_ge
        have hmul : (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) ≤ (Q : ℝ) * ‖(x : ℂ) - α 2‖ :=
          hΛ_ge'.trans (mul_le_mul_of_nonneg_right ha3_le (norm_nonneg _))
        have hdiv : (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) / (Q : ℝ) ≤ ‖(x : ℂ) - α 2‖ :=
          (div_le_iff₀' hQ_pos).mpr hmul
        have hpow_eq : (Q : ℝ) ^ (-(2 / 3 : ℝ)) = (Q : ℝ) ^ (1 / 3 : ℝ) / (Q : ℝ) := by
          rw [div_eq_mul_inv ((Q : ℝ) ^ (1 / 3 : ℝ)) (Q : ℝ),
              show ((Q : ℝ)⁻¹) = (Q : ℝ) ^ (-1 : ℝ) from (Real.rpow_neg_one (Q : ℝ)).symm,
              ← Real.rpow_add hQ_pos]
          congr 1; ring
        calc (1 / 4 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ))
            = (1 / 4 : ℝ) * ((Q : ℝ) ^ (1 / 3 : ℝ) / (Q : ℝ)) := by rw [hpow_eq]
          _ = (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) / (Q : ℝ) := by ring
          _ ≤ ‖(x : ℂ) - α 2‖ := hdiv
      have hd1_sq : ‖(x : ℂ) - α 1‖ ^ 2 ≤ 4 * (Q : ℝ) ^ (-(7 / 3 : ℝ)) := by
        have hΛ_ge' : (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) ≤
            |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖ :=
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)) (by norm_num)).trans hΛ_ge
        have h1 : ‖(x : ℂ) - α 1‖ ^ 2 * ((1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ)) ≤
            (Q : ℝ) ^ (-2 : ℝ) := by
          have hpow_le : (Q : ℝ) ^ (-(2 + η)) ≤ (Q : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
          calc ‖(x : ℂ) - α 1‖ ^ 2 * ((1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ))
              ≤ ‖(x : ℂ) - α 1‖ ^ 2 * (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 2‖) :=
                mul_le_mul_of_nonneg_left hΛ_ge' (sq_nonneg _)
            _ = |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ ^ 2 * ‖(x : ℂ) - α 2‖ := by ring
            _ ≤ (Q : ℝ) ^ (-(2 + η)) := htight.le
            _ ≤ (Q : ℝ) ^ (-2 : ℝ) := hpow_le
        have hden_pos : 0 < (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) := by positivity
        have hdiv := (le_div_iff₀ hden_pos).mpr h1
        refine hdiv.trans_eq ?_
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hQ_pos.le,
            show ((1 / 4 : ℝ)⁻¹) = (4 : ℝ) by norm_num,
            mul_comm (4 : ℝ), ← mul_assoc, ← Real.rpow_add hQ_pos, mul_comm _ (4 : ℝ)]
        congr 2; ring
      have hd1_le : ‖(x : ℂ) - α 1‖ ≤ 2 * (Q : ℝ) ^ (-(7 / 6 : ℝ)) := by
        have hsq : ‖(x : ℂ) - α 1‖ ^ 2 ≤ (2 * (Q : ℝ) ^ (-(7 / 6 : ℝ))) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ (-(7 / 6 : ℝ))) 2, ← Real.rpow_mul hQ_pos.le]
          have : -(7 / 6 : ℝ) * ((2 : ℕ) : ℝ) = -(7 / 3 : ℝ) := by push_cast; ring
          rw [this]; norm_num; exact hd1_sq
        nlinarith [norm_nonneg ((x : ℂ) - α 1), Real.rpow_pos_of_pos hQ_pos (-(7 / 6 : ℝ))]
      have h4d1 : 4 * ‖(x : ℂ) - α 1‖ ≤ (1 / 2 : ℝ) * ‖(x : ℂ) - α 2‖ := by
        have hrel : 8 * (Q : ℝ) ^ (-(7 / 6 : ℝ)) ≤ (1 / 8 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) := by
          have hpow_mul : (Q : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-(7 / 6 : ℝ)) =
              (Q : ℝ) ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_add hQ_pos]; congr 1; ring
          have h64 : (64 : ℝ) ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := h64_le_Qhalf
          calc 8 * (Q : ℝ) ^ (-(7 / 6 : ℝ))
              = (1 / 8 : ℝ) * (64 * (Q : ℝ) ^ (-(7 / 6 : ℝ))) := by ring
            _ ≤ (1 / 8 : ℝ) * ((Q : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-(7 / 6 : ℝ))) := by gcongr
            _ = (1 / 8 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [hpow_mul]
        linarith
      exact ⟨hΛ_ge, hd2_ge, h4d1⟩
    -- Finite family S of valid normalized cubics
    let S : Finset ℤ[X] := ((boundedPolys 3 Q).erase 0).filter IsValid
    -- Canonical representative (xP, αP) for each P ∈ S
    let xOf (P : ℤ[X]) : ℝ :=
      if h : IsValid P then h.2.2.2.2.2.choose else a
    let αOf (P : ℤ[X]) : Fin 3 → ℂ :=
      if h : IsValid P then h.2.2.2.2.2.choose_spec.2.choose else fun _ => 0
    let ΛOf (P : ℤ[X]) : ℝ := |(P.leadingCoeff : ℝ)| * ‖αOf P 0 - αOf P 2‖
    let rOf (P : ℤ[X]) : ℝ := Real.sqrt 2 * (Q : ℝ) ^ (-(1 + η / 2)) / Real.sqrt (ΛOf P)
    let R0Of (P : ℤ[X]) : ℝ := (1 / 1000 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) / Real.sqrt (ΛOf P)
    let leftOf (P : ℤ[X]) : ℝ := max a ((αOf P 0).re - R0Of P)
    let rightOf (P : ℤ[X]) : ℝ := min b ((αOf P 0).re + R0Of P)
    let cOf (P : ℤ[X]) : ℝ := (leftOf P + rightOf P) / 2
    let ROf (P : ℤ[X]) : ℝ := (rightOf P - leftOf P) / 2
    let τ (P : ℤ[X]) : Set ℝ := Set.Icc (cOf P - ROf P) (cOf P + ROf P)
    let σ (P : ℤ[X]) : Set ℝ :=
      Set.Icc ((αOf P 0).re - rOf P) ((αOf P 0).re + rOf P) ∩ τ P
    have hτ_eq : ∀ P : ℤ[X], τ P = Set.Icc (leftOf P) (rightOf P) := by
      intro P; dsimp [τ, cOf, ROf]; congr 1 <;> ring
    have hP_rep : ∀ P ∈ S,
        P ∈ (boundedPolys 3 Q).erase 0 ∧ P.IsPrimitive ∧ P.natDegree = 3 ∧ Irreducible P ∧
        0 < P.leadingCoeff ∧ xOf P ∈ Target ∧
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (αOf P j)) ∧
        (∀ i j : Fin 3, i ≤ j → ‖(xOf P : ℂ) - αOf P i‖ ≤ ‖(xOf P : ℂ) - αOf P j‖) ∧
        |(P.leadingCoeff : ℝ)| * ‖(xOf P : ℂ) - αOf P 1‖ ^ 2 * ‖(xOf P : ℂ) - αOf P 2‖ <
          (Q : ℝ) ^ (-(2 + η)) := by
      intro P hP
      have hv : IsValid P := (Finset.mem_filter.mp hP).2
      have hx : xOf P = hv.2.2.2.2.2.choose := by dsimp [xOf]; rw [dite_eq_left hv]
      have hα : αOf P = hv.2.2.2.2.2.choose_spec.2.choose := by dsimp [αOf]; rw [dite_eq_left hv]
      rw [hx, hα]
      have hs1 := hv.2.2.2.2.2.choose_spec.1
      have hs2 := hv.2.2.2.2.2.choose_spec.2.choose_spec
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hs1, hs2.1, hs2.2.1, hs2.2.2⟩
    have hP_geom : ∀ P ∈ S,
        (1 / 8 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ‖αOf P 0 - αOf P 2‖ ∧
        (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) ≤ ΛOf P ∧
        rOf P ≤ 2000 * (Q : ℝ) ^ (-(η / 4)) * R0Of P ∧
        rOf P ≤ R0Of P ∧
        R0Of P ≤ (b - a) / 2 ∧
        6 * R0Of P ≤ ‖αOf P 0 - αOf P 2‖ ∧
        ‖αOf P 0 - αOf P 1‖ ≤ 2 * rOf P ∧
        |(αOf P 0).im| ≤ rOf P := by
      intro P hP
      obtain ⟨hPm, hPp, hPd, hPi, _, hxT, hfac, hord, htight⟩ := hP_rep P hP
      obtain ⟨hΛ_ge, hd2_ge, h4d1⟩ := hdisc_conseq hPm hPp hPd hPi hfac hord htight
      have hd01 : ‖(xOf P : ℂ) - αOf P 0‖ ≤ ‖(xOf P : ℂ) - αOf P 1‖ := hord 0 1 (by decide)
      have hsep_ge : (1 / 2 : ℝ) * ‖(xOf P : ℂ) - αOf P 2‖ ≤ ‖αOf P 0 - αOf P 2‖ := by
        have htri : ‖(xOf P : ℂ) - αOf P 2‖ ≤
            ‖(xOf P : ℂ) - αOf P 0‖ + ‖αOf P 0 - αOf P 2‖ := by
          calc ‖(xOf P : ℂ) - αOf P 2‖
              = ‖((xOf P : ℂ) - αOf P 0) + (αOf P 0 - αOf P 2)‖ := by congr 1; ring
            _ ≤ ‖(xOf P : ℂ) - αOf P 0‖ + ‖αOf P 0 - αOf P 2‖ := norm_add_le _ _
        linarith [norm_nonneg ((xOf P : ℂ) - αOf P 2)]
      have hsep_Q : (1 / 8 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ‖αOf P 0 - αOf P 2‖ := by linarith
      have hΛ_root_ge : (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) ≤ ΛOf P := by
        have hΛ_ge' : (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) ≤
            |(P.leadingCoeff : ℝ)| * ‖(xOf P : ℂ) - αOf P 2‖ :=
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)) (by norm_num)).trans hΛ_ge
        dsimp [ΛOf]
        calc (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ)
            ≤ (1 / 2 : ℝ) * (|(P.leadingCoeff : ℝ)| * ‖(xOf P : ℂ) - αOf P 2‖) := by linarith
          _ = |(P.leadingCoeff : ℝ)| * ((1 / 2 : ℝ) * ‖(xOf P : ℂ) - αOf P 2‖) := by ring
          _ ≤ |(P.leadingCoeff : ℝ)| * ‖αOf P 0 - αOf P 2‖ := by gcongr
      have hΛ_pos : 0 < ΛOf P := lt_of_lt_of_le (by positivity) hΛ_root_ge
      have hsqrt_pos : 0 < Real.sqrt (ΛOf P) := Real.sqrt_pos.mpr hΛ_pos
      have hsqrt_ge : (1 / 4 : ℝ) ≤ Real.sqrt (ΛOf P) := by
        have h1 : (1 / 8 : ℝ) ≤ ΛOf P :=
          le_trans (by
            have := Real.one_le_rpow hQ_ge1R (by norm_num : (0 : ℝ) ≤ 1 / 3)
            linarith) hΛ_root_ge
        nlinarith [Real.sq_sqrt hΛ_pos.le, Real.sqrt_nonneg (ΛOf P)]
      have hratio : rOf P ≤ 2000 * (Q : ℝ) ^ (-(η / 4)) * R0Of P := by
        have hpow_mul : (Q : ℝ) ^ (-(η / 4)) * (Q : ℝ) ^ (-(1 + η / 4)) =
            (Q : ℝ) ^ (-(1 + η / 2)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        calc rOf P
            = Real.sqrt 2 * (Q : ℝ) ^ (-(1 + η / 2)) / Real.sqrt (ΛOf P) := rfl
          _ ≤ 2 * (Q : ℝ) ^ (-(1 + η / 2)) / Real.sqrt (ΛOf P) := by gcongr
          _ = 2000 * (Q : ℝ) ^ (-(η / 4)) *
                ((1 / 1000 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) / Real.sqrt (ΛOf P)) := by
              rw [← hpow_mul]; ring
          _ = 2000 * (Q : ℝ) ^ (-(η / 4)) * R0Of P := rfl
      have hr_le_R0 : rOf P ≤ R0Of P :=
        hratio.trans (by
          calc 2000 * (Q : ℝ) ^ (-(η / 4)) * R0Of P
              ≤ 1 * R0Of P := mul_le_mul_of_nonneg_right h2000_le (by dsimp [R0Of]; positivity)
            _ = R0Of P := one_mul _)
      have hR0_upper : R0Of P ≤ (1 / 250 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) := by
        dsimp [R0Of]
        rw [div_le_iff₀ hsqrt_pos]
        calc (1 / 1000 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4))
            = (1 / 250 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) * (1 / 4 : ℝ) := by ring
          _ ≤ (1 / 250 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) * Real.sqrt (ΛOf P) := by gcongr
      have hR0_ba : R0Of P ≤ (b - a) / 2 := hR0_upper.trans hcap_le
      have h6R0 : 6 * R0Of P ≤ ‖αOf P 0 - αOf P 2‖ := by
        have hpow_le : (Q : ℝ) ^ (-(1 + η / 4)) ≤ (Q : ℝ) ^ (-(2 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
        have h1 : 6 * R0Of P ≤ (6 / 250 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) := by
          calc 6 * R0Of P ≤ 6 * ((1 / 250 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4))) := by linarith
            _ ≤ 6 * ((1 / 250 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ))) := by gcongr
            _ = (6 / 250 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) := by ring
        have hpos_q : 0 < (Q : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hQ_pos _
        linarith
      have hd1_le_r : ‖(xOf P : ℂ) - αOf P 1‖ ≤ rOf P := by
        have hsep_ub : ‖αOf P 0 - αOf P 2‖ ≤ 2 * ‖(xOf P : ℂ) - αOf P 2‖ := by
          calc ‖αOf P 0 - αOf P 2‖
              = ‖((xOf P : ℂ) - αOf P 2) - ((xOf P : ℂ) - αOf P 0)‖ := by congr 1; ring
            _ ≤ ‖(xOf P : ℂ) - αOf P 2‖ + ‖(xOf P : ℂ) - αOf P 0‖ := norm_sub_le _ _
            _ ≤ 2 * ‖(xOf P : ℂ) - αOf P 2‖ := by linarith [hord 0 2 (by decide)]
        have hsq : ΛOf P * ‖(xOf P : ℂ) - αOf P 1‖ ^ 2 ≤ 2 * (Q : ℝ) ^ (-(2 + η)) := by
          dsimp [ΛOf]
          calc (|(P.leadingCoeff : ℝ)| * ‖αOf P 0 - αOf P 2‖) * ‖(xOf P : ℂ) - αOf P 1‖ ^ 2
              ≤ (|(P.leadingCoeff : ℝ)| * (2 * ‖(xOf P : ℂ) - αOf P 2‖)) *
                  ‖(xOf P : ℂ) - αOf P 1‖ ^ 2 := by gcongr
            _ = 2 * (|(P.leadingCoeff : ℝ)| * ‖(xOf P : ℂ) - αOf P 1‖ ^ 2 *
                  ‖(xOf P : ℂ) - αOf P 2‖) := by ring
            _ ≤ 2 * (Q : ℝ) ^ (-(2 + η)) := by linarith
        have hsq_r : (rOf P) ^ 2 = 2 * (Q : ℝ) ^ (-(2 + η)) / ΛOf P := by
          dsimp [rOf]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sq_sqrt hΛ_pos.le, ← Real.rpow_natCast ((Q : ℝ) ^ (-(1 + η / 2))) 2,
              ← Real.rpow_mul hQ_pos.le]
          congr 3; push_cast; ring
        have hle_sq : ‖(xOf P : ℂ) - αOf P 1‖ ^ 2 ≤ (rOf P) ^ 2 := by
          rw [hsq_r, le_div_iff₀ hΛ_pos]; linarith
        nlinarith [norm_nonneg ((xOf P : ℂ) - αOf P 1), show 0 ≤ rOf P by dsimp [rOf]; positivity]
      have h01 : ‖αOf P 0 - αOf P 1‖ ≤ 2 * rOf P := by
        calc ‖αOf P 0 - αOf P 1‖
            = ‖((xOf P : ℂ) - αOf P 1) - ((xOf P : ℂ) - αOf P 0)‖ := by congr 1; ring
          _ ≤ ‖(xOf P : ℂ) - αOf P 1‖ + ‖(xOf P : ℂ) - αOf P 0‖ := norm_sub_le _ _
          _ ≤ rOf P + rOf P := add_le_add hd1_le_r (hd01.trans hd1_le_r)
          _ = 2 * rOf P := by ring
      have him : |(αOf P 0).im| ≤ rOf P := by
        have h1 : |(αOf P 0).im| = |((xOf P : ℂ) - αOf P 0).im| := by simp [abs_neg]
        rw [h1]
        exact (Complex.abs_im_le_norm _).trans (hd01.trans hd1_le_r)
      exact ⟨hsep_Q, hΛ_root_ge, hratio, hr_le_R0, hR0_ba, h6R0, h01, him⟩
    have hτ_len_ge : ∀ P ∈ S, ENNReal.ofReal (R0Of P / 2) ≤ volume (τ P) := by
      intro P hP
      have hx_ab : xOf P ∈ Set.Icc a b := (hP_rep P hP).2.2.2.2.2.1.1
      obtain ⟨_, _, _, hr_le_R0, hR0_ba, _, h01, him⟩ := hP_geom P hP
      have hx_re : |xOf P - (αOf P 0).re| ≤ R0Of P / 2 := by
        obtain ⟨_, _, _, _, _, _, hfac, hord, htight⟩ := hP_rep P hP
        have hd01 : ‖(xOf P : ℂ) - αOf P 0‖ ≤ ‖(xOf P : ℂ) - αOf P 1‖ := hord 0 1 (by decide)
        have hsep_ub : ‖αOf P 0 - αOf P 2‖ ≤ 2 * ‖(xOf P : ℂ) - αOf P 2‖ := by
          calc ‖αOf P 0 - αOf P 2‖
              = ‖((xOf P : ℂ) - αOf P 2) - ((xOf P : ℂ) - αOf P 0)‖ := by congr 1; ring
            _ ≤ ‖(xOf P : ℂ) - αOf P 2‖ + ‖(xOf P : ℂ) - αOf P 0‖ := norm_sub_le _ _
            _ ≤ 2 * ‖(xOf P : ℂ) - αOf P 2‖ := by linarith [hord 0 2 (by decide)]
        have hΛ_pos : 0 < ΛOf P := lt_of_lt_of_le (by positivity) (hP_geom P hP).2.1
        have hsq : ΛOf P * ‖(xOf P : ℂ) - αOf P 0‖ ^ 2 ≤ 2 * (Q : ℝ) ^ (-(2 + η)) := by
          dsimp [ΛOf]
          calc (|(P.leadingCoeff : ℝ)| * ‖αOf P 0 - αOf P 2‖) * ‖(xOf P : ℂ) - αOf P 0‖ ^ 2
              ≤ (|(P.leadingCoeff : ℝ)| * (2 * ‖(xOf P : ℂ) - αOf P 2‖)) *
                  ‖(xOf P : ℂ) - αOf P 1‖ ^ 2 := by gcongr
            _ = 2 * (|(P.leadingCoeff : ℝ)| * ‖(xOf P : ℂ) - αOf P 1‖ ^ 2 *
                  ‖(xOf P : ℂ) - αOf P 2‖) := by ring
            _ ≤ 2 * (Q : ℝ) ^ (-(2 + η)) := by linarith
        have hsq_r : (rOf P) ^ 2 = 2 * (Q : ℝ) ^ (-(2 + η)) / ΛOf P := by
          dsimp [rOf]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sq_sqrt hΛ_pos.le, ← Real.rpow_natCast ((Q : ℝ) ^ (-(1 + η / 2))) 2,
              ← Real.rpow_mul hQ_pos.le]
          congr 3; push_cast; ring
        have hle_r : ‖(xOf P : ℂ) - αOf P 0‖ ≤ rOf P := by
          have : ‖(xOf P : ℂ) - αOf P 0‖ ^ 2 ≤ (rOf P) ^ 2 := by
            rw [hsq_r, le_div_iff₀ hΛ_pos]; linarith
          nlinarith [norm_nonneg ((xOf P : ℂ) - αOf P 0), show 0 ≤ rOf P by dsimp [rOf]; positivity]
        have hre : |xOf P - (αOf P 0).re| = |((xOf P : ℂ) - αOf P 0).re| := by simp
        have hr_le_half_R0 : rOf P ≤ R0Of P / 2 := by
          have hr_rel := (hP_geom P hP).2.2.1
          have hR0_nn : 0 ≤ R0Of P := by
            have hΛ_pos : 0 < ΛOf P := lt_of_lt_of_le (by positivity) (hP_geom P hP).2.1
            dsimp [R0Of]; positivity
          nlinarith [hr_rel, h4000_le, hR0_nn]
        rw [hre]
        exact (Complex.abs_re_le_norm _).trans (hle_r.trans hr_le_half_R0)
      rw [abs_le] at hx_re
      have hlen : R0Of P / 2 ≤ rightOf P - leftOf P := by
        dsimp [leftOf, rightOf]
        by_cases hL : a ≤ (αOf P 0).re - R0Of P
        · by_cases hR : (αOf P 0).re + R0Of P ≤ b
          · rw [max_eq_right hL, min_eq_right hR]; linarith
          · rw [max_eq_right hL, min_eq_left (le_of_not_ge hR)]; linarith [hx_ab.2]
        · by_cases hR : (αOf P 0).re + R0Of P ≤ b
          · rw [max_eq_left (le_of_not_ge hL), min_eq_right hR]; linarith [hx_ab.1]
          · rw [max_eq_left (le_of_not_ge hL), min_eq_left (le_of_not_ge hR)]; linarith
      rw [hτ_eq, Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal hlen
    have hROf_nn : ∀ P ∈ S, 0 ≤ ROf P := by
      intro P hP
      have hlen := hτ_len_ge P hP
      rw [hτ_eq, Real.volume_Icc] at hlen
      have hR0_pos : 0 < R0Of P := by
        have hΛ_pos : 0 < ΛOf P := lt_of_lt_of_le (by positivity) (hP_geom P hP).2.1
        dsimp [R0Of]; positivity
      have : leftOf P ≤ rightOf P := by
        by_contra hlt; push Not at hlt
        rw [ENNReal.ofReal_eq_zero.mpr (by linarith : rightOf P - leftOf P ≤ 0)] at hlen
        have h0 : R0Of P / 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hlen zero_le)
        linarith
      dsimp [ROf]; linarith
    have hτ_sub_ab : ∀ P ∈ S, τ P ⊆ Set.Icc a b := by
      intro P _; rw [hτ_eq]; intro y hy
      exact ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    let ρ : ℝ := 8000 * (Q : ℝ) ^ (-(η / 4))
    have hρ_nn : 0 ≤ ρ := by positivity
    have hdens : ∀ P ∈ S, volume (σ P) ≤ ENNReal.ofReal ρ * volume (τ P) := by
      intro P hP
      have hratio := (hP_geom P hP).2.2.1
      calc volume (σ P)
          ≤ volume (Set.Icc ((αOf P 0).re - rOf P) ((αOf P 0).re + rOf P)) :=
            measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal (2 * rOf P) := by rw [Real.volume_Icc]; congr 1; ring
        _ ≤ ENNReal.ofReal (ρ * (R0Of P / 2)) := by
            apply ENNReal.ofReal_le_ofReal
            dsimp [ρ]; linarith
        _ = ENNReal.ofReal ρ * ENNReal.ofReal (R0Of P / 2) := ENNReal.ofReal_mul hρ_nn
        _ ≤ ENNReal.ofReal ρ * volume (τ P) := mul_le_mul_right (hτ_len_ge P hP) _
    -- Coverage: every x ∈ Target belongs to σ P for its normalized polynomial P ∈ S
    have hTarget_sub : Target ⊆ ⋃ P ∈ S, σ P := by
      intro x hxT
      obtain ⟨hx_ab, P₀, hP₀_mem, hP₀_prim, hP₀_deg, hP₀_irr, α₀, hfac₀, hord₀, htight₀⟩ := hxT
      -- Normalize sign so leadingCoeff > 0
      let P : ℤ[X] := if 0 < P₀.leadingCoeff then P₀ else -P₀
      have hP_pos_lc : 0 < P.leadingCoeff := by
        dsimp [P]; split_ifs with h
        · exact h
        · rw [Polynomial.leadingCoeff_neg]
          have hne : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_irr.ne_zero
          omega
      have hP_mem : P ∈ (boundedPolys 3 Q).erase 0 := by
        dsimp [P]; split_ifs
        · exact hP₀_mem
        · refine Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hP₀_mem).1, ?_⟩
          have hm := mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₀_mem).2
          exact mem_boundedPolys_iff.mpr ⟨by rw [Polynomial.natDegree_neg]; exact hm.1, by
            rw [polyHeight_le_iff]; intro j; rw [Polynomial.coeff_neg, Int.natAbs_neg]
            exact (polyHeight_le_iff P₀ Q).mp hm.2 j⟩
      have hP_prim : P.IsPrimitive := by
        dsimp [P]; split_ifs
        · exact hP₀_prim
        · exact fun r hr => hP₀_prim r (dvd_neg.mp hr)
      have hP_deg : P.natDegree = 3 := by
        dsimp [P]; split_ifs
        · exact hP₀_deg
        · rwa [Polynomial.natDegree_neg]
      have hP_irr : Irreducible P := by
        dsimp [P]; split_ifs
        · exact hP₀_irr
        · exact (Associated.neg_left (Associated.refl P₀)).irreducible_iff.mpr hP₀_irr
      have hfac : P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α₀ j)) := by
        dsimp [P]; split_ifs
        · exact hfac₀
        · rw [Polynomial.map_neg, Polynomial.leadingCoeff_neg, Int.cast_neg, Polynomial.C_neg,
              neg_mul, hfac₀]
      have htight : |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α₀ 1‖ ^ 2 * ‖(x : ℂ) - α₀ 2‖ <
          (Q : ℝ) ^ (-(2 + η)) := by
        have hlc : |(P.leadingCoeff : ℝ)| = |(P₀.leadingCoeff : ℝ)| := by
          dsimp [P]; split_ifs
          · rfl
          · rw [Polynomial.leadingCoeff_neg, Int.cast_neg, abs_neg]
        rwa [hlc]
      have hP_in_S : P ∈ S := Finset.mem_filter.mpr
        ⟨hP_mem, hP_mem, hP_prim, hP_deg, hP_irr, hP_pos_lc, x,
          ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hP_irr, α₀, hfac, hord₀, htight⟩,
          α₀, hfac, hord₀, htight⟩
      -- Show αOf P 0 ∈ {α₀ 0, α₀ 1}
      have hroots_eq : (List.ofFn (αOf P) : Multiset ℂ) = (List.ofFn α₀ : Multiset ℂ) := by
        rw [← roots_eq_of_fac_fin3 hP_irr.ne_zero (hP_rep P hP_in_S).2.2.2.2.2.2.1,
            roots_eq_of_fac_fin3 hP_irr.ne_zero hfac]
      obtain ⟨j0, hj0⟩ := exists_mem_of_roots_eq_fin3 hroots_eq 0
      obtain ⟨j1, hj1⟩ := exists_mem_of_roots_eq_fin3 hroots_eq 1
      obtain ⟨_, _, h4d1_x⟩ := hdisc_conseq hP_mem hP_prim hP_deg hP_irr hfac hord₀ htight
      obtain ⟨_, _, h4d1_P⟩ := hdisc_conseq hP_mem hP_prim hP_deg hP_irr
        (hP_rep P hP_in_S).2.2.2.2.2.2.1 (hP_rep P hP_in_S).2.2.2.2.2.2.2.1
        (hP_rep P hP_in_S).2.2.2.2.2.2.2.2
      have hα0_le_d1 : ‖(x : ℂ) - αOf P 0‖ ≤ ‖(x : ℂ) - α₀ 1‖ := by
        rw [hj0]
        by_cases hj0_2 : j0 = 2
        · exfalso
          -- Since αOf P 0 = α₀ 2, the two close roots αOf P 0, αOf P 1 have distance ≤ 2*d1(xP)
          -- Wait: αOf P 0 = α₀ 2 is far from both α₀ 0 and α₀ 1!
          have hj0_eq : αOf P 0 = α₀ 2 := by rw [hj0, hj0_2]
          have htri_j : ∀ j : Fin 3, j ≠ 2 →
              (7 / 8 : ℝ) * ‖(x : ℂ) - α₀ 2‖ ≤ ‖α₀ 2 - α₀ j‖ := by
            intro j hj
            have hle1 : ‖(x : ℂ) - α₀ j‖ ≤ ‖(x : ℂ) - α₀ 1‖ := hord₀ j 1 (by fin_cases j <;> simp_all)
            have htri : ‖(x : ℂ) - α₀ 2‖ ≤ ‖(x : ℂ) - α₀ j‖ + ‖α₀ 2 - α₀ j‖ := by
              calc ‖(x : ℂ) - α₀ 2‖ = ‖((x : ℂ) - α₀ j) - (α₀ 2 - α₀ j)‖ := by congr 1; ring
                _ ≤ ‖(x : ℂ) - α₀ j‖ + ‖α₀ 2 - α₀ j‖ := norm_sub_le _ _
            linarith
          have h01_P : ‖αOf P 0 - αOf P 1‖ ≤ (1 / 4 : ℝ) * ‖(xOf P : ℂ) - αOf P 2‖ := by
            have htri : ‖αOf P 0 - αOf P 1‖ ≤
                ‖(xOf P : ℂ) - αOf P 0‖ + ‖(xOf P : ℂ) - αOf P 1‖ := by
              calc ‖αOf P 0 - αOf P 1‖
                  = ‖((xOf P : ℂ) - αOf P 1) - ((xOf P : ℂ) - αOf P 0)‖ := by congr 1; ring
                _ ≤ ‖(xOf P : ℂ) - αOf P 1‖ + ‖(xOf P : ℂ) - αOf P 0‖ := norm_sub_le _ _
                _ = ‖(xOf P : ℂ) - αOf P 0‖ + ‖(xOf P : ℂ) - αOf P 1‖ := add_comm _ _
            linarith [(hP_rep P hP_in_S).2.2.2.2.2.2.2.1 0 1 (by decide)]
          have h02_P : (7 / 8 : ℝ) * ‖(xOf P : ℂ) - αOf P 2‖ ≤ ‖αOf P 0 - αOf P 2‖ := by
            have htri : ‖(xOf P : ℂ) - αOf P 2‖ ≤
                ‖(xOf P : ℂ) - αOf P 0‖ + ‖αOf P 0 - αOf P 2‖ := by
              calc ‖(xOf P : ℂ) - αOf P 2‖
                  = ‖((xOf P : ℂ) - αOf P 0) + (αOf P 0 - αOf P 2)‖ := by congr 1; ring
                _ ≤ ‖(xOf P : ℂ) - αOf P 0‖ + ‖αOf P 0 - αOf P 2‖ := norm_add_le _ _
            linarith [(hP_rep P hP_in_S).2.2.2.2.2.2.2.1 0 1 (by decide)]
          have h12_P : (7 / 8 : ℝ) * ‖(xOf P : ℂ) - αOf P 2‖ ≤ ‖αOf P 1 - αOf P 2‖ := by
            have htri : ‖(xOf P : ℂ) - αOf P 2‖ ≤
                ‖(xOf P : ℂ) - αOf P 1‖ + ‖αOf P 1 - αOf P 2‖ := by
              calc ‖(xOf P : ℂ) - αOf P 2‖
                  = ‖((xOf P : ℂ) - αOf P 1) + (αOf P 1 - αOf P 2)‖ := by congr 1; ring
                _ ≤ ‖(xOf P : ℂ) - αOf P 1‖ + ‖αOf P 1 - αOf P 2‖ := norm_add_le _ _
            linarith
          have hj1_2 : j1 ≠ 2 := by
            intro heq
            have hne_01 : αOf P 0 ≠ αOf P 1 := by
              intro hsame
              have hres := one_le_abs_resultant_deriv_of_prim_irred hP_prim hP_irr (by omega)
              have hdup : 2 ≤ (P.map (Int.castRingHom ℂ)).roots.count (αOf P 0) := by
                rw [roots_eq_of_fac_fin3 hP_irr.ne_zero (hP_rep P hP_in_S).2.2.2.2.2.2.1]
                have hmem_l : (List.ofFn (αOf P) : Multiset ℂ) =
                    αOf P 0 ::ₘ αOf P 1 ::ₘ αOf P 2 ::ₘ 0 := by
                  simp [List.ofFn_succ]; rfl
                rw [hmem_l, hsame]; simp
              have hPc_ne : P.map (Int.castRingHom ℂ) ≠ 0 :=
                (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_irr.ne_zero
              have hsq : (Polynomial.X - Polynomial.C (αOf P 0)) ^ 2 ∣ P.map (Int.castRingHom ℂ) := by
                rw [← Polynomial.le_rootMultiplicity_iff hPc_ne]
                simpa [Polynomial.count_roots] using hdup
              rcases hsq with ⟨q, hq⟩
              have hd0 : Polynomial.eval (αOf P 0) (Polynomial.derivative (P.map (Int.castRingHom ℂ))) = 0 := by
                rw [hq]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
              have hncop : ¬ IsCoprime (P.map (Int.castRingHom ℂ))
                  ((Polynomial.derivative P).map (Int.castRingHom ℂ)) := by
                intro hc
                rcases hc with ⟨u, v, huv⟩
                have hev := congr_arg (Polynomial.eval (αOf P 0)) huv
                have hp0 : Polynomial.eval (αOf P 0) (P.map (Int.castRingHom ℂ)) = 0 := by
                  rw [hq]; simp
                have hdp0 : Polynomial.eval (αOf P 0)
                    ((Polynomial.derivative P).map (Int.castRingHom ℂ)) = 0 := by
                  rwa [← Polynomial.derivative_map]
                simp [hp0, hdp0] at hev
              have hres0 : (P.map (Int.castRingHom ℂ)).resultant
                  ((Polynomial.derivative P).map (Int.castRingHom ℂ)) = 0 :=
                Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hPc_ne, hncop⟩
              have hdeg_d : (Polynomial.derivative P).natDegree = 2 := by
                have hle := Polynomial.natDegree_derivative_le P
                have hcoeff : (Polynomial.derivative P).coeff 2 ≠ 0 := by
                  rw [Polynomial.coeff_derivative]
                  have hlc : P.coeff 3 ≠ 0 := by
                    have := Polynomial.leadingCoeff_ne_zero.mpr hP_irr.ne_zero
                    rwa [Polynomial.leadingCoeff, hP_deg] at this
                  exact mul_ne_zero hlc (by norm_num)
                exact le_antisymm (by omega) (Polynomial.le_natDegree_of_ne_zero hcoeff)
              have hcast := Polynomial.resultant_map_map (f := P) (g := Polynomial.derivative P)
                (m := 3) (n := 2) (φ := Int.castRingHom ℂ)
              have hresZ0 : Polynomial.resultant P (Polynomial.derivative P) = 0 := by
                have h1 : ((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ) = 0 := by
                  have hd1 : (P.map (Int.castRingHom ℂ)).natDegree = 3 := by
                    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
                  have hd2 : ((Polynomial.derivative P).map (Int.castRingHom ℂ)).natDegree = 2 := by
                    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg_d]
                  have hr : Polynomial.resultant P (Polynomial.derivative P) =
                      Polynomial.resultant P (Polynomial.derivative P) 3 2 := by
                    rw [hP_deg, hdeg_d]
                  have h1' : ((Polynomial.resultant P (Polynomial.derivative P) 3 2 : ℤ) : ℂ) = 0 := by
                    change (Int.castRingHom ℂ) (P.resultant (Polynomial.derivative P) 3 2) = 0
                    rw [← hcast, ← hd1, ← hd2]; exact hres0
                  rwa [hr]
                exact_mod_cast h1
              rw [hresZ0] at hres; norm_num at hres
            exact hne_01 (by rw [hj0_eq, hj1, heq])
          have hfar_01 : (7 / 8 : ℝ) * ‖(x : ℂ) - α₀ 2‖ ≤ ‖αOf P 0 - αOf P 1‖ := by
            rw [hj0_eq, hj1]; exact htri_j j1 hj1_2
          -- α₀ 2 has distance ≥ (7/8) d2(x) ≥ (7/32) Q^(-2/3) from α₀ 0, α₀ 1,
          -- while ‖αOf P 0 - αOf P 1‖ ≤ 2 * rOf P ≤ 2 * R0Of P ≤ (1/125) Q^(-2/3)
          have h01_tiny : ‖αOf P 0 - αOf P 1‖ ≤ (1 / 125 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) := by
            have h1 := (hP_geom P hP_in_S).2.2.2.2.2.2.1
            have h2 := (hP_geom P hP_in_S).2.2.2.1
            have hΛ_ge18 : (1 / 8 : ℝ) ≤ ΛOf P := by
              have hq1 : (1 : ℝ) ≤ (Q : ℝ) ^ (1 / 3 : ℝ) :=
                Real.one_le_rpow hQ_ge1R (by norm_num)
              linarith [(hP_geom P hP_in_S).2.1]
            have hsqrt_ge : (1 / 4 : ℝ) ≤ Real.sqrt (ΛOf P) := by
              have hsq : ((1 / 4 : ℝ)) ^ 2 ≤ (Real.sqrt (ΛOf P)) ^ 2 := by
                rw [Real.sq_sqrt (by linarith)]; norm_num; linarith
              nlinarith [Real.sqrt_nonneg (ΛOf P)]
            have hR0_le : R0Of P ≤ (1 / 250 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) := by
              dsimp [R0Of]
              rw [div_le_iff₀ (by linarith)]
              calc (1 / 1000 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4))
                  = (1 / 250 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) * (1 / 4 : ℝ) := by ring
                _ ≤ (1 / 250 : ℝ) * (Q : ℝ) ^ (-(1 + η / 4)) * Real.sqrt (ΛOf P) := by
                      gcongr
            have hq_le : (Q : ℝ) ^ (-(1 + η / 4)) ≤ (Q : ℝ) ^ (-(2 / 3 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
            linarith
          have hd2_big : (1 / 4 : ℝ) * (Q : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ‖(x : ℂ) - α₀ 2‖ :=
            (hdisc_conseq hP_mem hP_prim hP_deg hP_irr hfac hord₀ htight).2.1
          have hqpos : 0 < (Q : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hQ_pos _
          linarith
        · fin_cases j0
          · exact hord₀ 0 1 (by decide)
          · exact le_rfl
          · exact absurd rfl hj0_2
      have hre : |x - (αOf P 0).re| ≤ rOf P := by
        have hsep_ub : ‖αOf P 0 - αOf P 2‖ ≤ 2 * ‖(x : ℂ) - α₀ 2‖ := by
          calc ‖αOf P 0 - αOf P 2‖
              = ‖((x : ℂ) - αOf P 2) - ((x : ℂ) - αOf P 0)‖ := by congr 1; ring
            _ ≤ ‖(x : ℂ) - αOf P 2‖ + ‖(x : ℂ) - αOf P 0‖ := norm_sub_le _ _
            _ ≤ 2 * ‖(x : ℂ) - α₀ 2‖ := by
                have h2_le : ‖(x : ℂ) - αOf P 2‖ ≤ ‖(x : ℂ) - α₀ 2‖ := by
                  obtain ⟨j2, hj2⟩ := exists_mem_of_roots_eq_fin3 hroots_eq 2
                  rw [hj2]; exact hord₀ j2 2 (by fin_cases j2 <;> decide)
                linarith [h4d1_x, norm_nonneg ((x : ℂ) - α₀ 2)]
        have hΛ_pos : 0 < ΛOf P := lt_of_lt_of_le (by positivity) (hP_geom P hP_in_S).2.1
        have hsq : ΛOf P * ‖(x : ℂ) - αOf P 0‖ ^ 2 ≤ 2 * (Q : ℝ) ^ (-(2 + η)) := by
          dsimp [ΛOf]
          calc (|(P.leadingCoeff : ℝ)| * ‖αOf P 0 - αOf P 2‖) * ‖(x : ℂ) - αOf P 0‖ ^ 2
              ≤ (|(P.leadingCoeff : ℝ)| * (2 * ‖(x : ℂ) - α₀ 2‖)) *
                  ‖(x : ℂ) - α₀ 1‖ ^ 2 := by gcongr
            _ = 2 * (|(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α₀ 1‖ ^ 2 *
                  ‖(x : ℂ) - α₀ 2‖) := by ring
            _ ≤ 2 * (Q : ℝ) ^ (-(2 + η)) := by linarith
        have hsq_r : (rOf P) ^ 2 = 2 * (Q : ℝ) ^ (-(2 + η)) / ΛOf P := by
          dsimp [rOf]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sq_sqrt hΛ_pos.le, ← Real.rpow_natCast ((Q : ℝ) ^ (-(1 + η / 2))) 2,
              ← Real.rpow_mul hQ_pos.le]
          congr 3; push_cast; ring
        have hle_r : ‖(x : ℂ) - αOf P 0‖ ≤ rOf P := by
          have : ‖(x : ℂ) - αOf P 0‖ ^ 2 ≤ (rOf P) ^ 2 := by
            rw [hsq_r, le_div_iff₀ hΛ_pos]; linarith
          nlinarith [norm_nonneg ((x : ℂ) - αOf P 0), show 0 ≤ rOf P by dsimp [rOf]; positivity]
        have hre_eq : |x - (αOf P 0).re| = |((x : ℂ) - αOf P 0).re| := by simp
        rw [hre_eq]
        exact (Complex.abs_re_le_norm _).trans hle_r
      have hre_R0 : |x - (αOf P 0).re| ≤ R0Of P := hre.trans (hP_geom P hP_in_S).2.2.2.1
      refine Set.mem_biUnion hP_in_S ⟨?_, ?_⟩
      · rw [abs_le] at hre; exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
      · rw [hτ_eq]; rw [abs_le] at hre_R0
        exact ⟨max_le hx_ab.1 (by linarith [hre_R0.2]), le_min hx_ab.2 (by linarith [hre_R0.1])⟩
    -- Apply measure_union_intervals_by_pointwise_mult with M = 1!
    have hvit := measure_union_intervals_by_pointwise_mult S 1 hab.le hρ_nn hROf_nn
      (fun _ _ => Set.inter_subset_right) hτ_sub_ab hdens
    -- Show E_high = ∅ via cubic_resultant_upper_bound!
    have hE_empty : {y ∈ Set.Icc a b | 1 < (S.filter (fun P => y ∈ τ P)).card} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hcard⟩
      obtain ⟨P₁, hP₁_f, P₂, hP₂_f, hne⟩ := Finset.one_lt_card.mp hcard
      have hP₁ : P₁ ∈ S := (Finset.mem_filter.mp hP₁_f).1
      have hP₂ : P₂ ∈ S := (Finset.mem_filter.mp hP₂_f).1
      have hy₁ : y ∈ τ P₁ := (Finset.mem_filter.mp hP₁_f).2
      have hy₂ : y ∈ τ P₂ := (Finset.mem_filter.mp hP₂_f).2
      have hcontra : ∀ {P R : ℤ[X]}, P ∈ S → R ∈ S → P ≠ R → y ∈ τ P → y ∈ τ R →
          R0Of P ≤ R0Of R → False := by
        intro P R hP hR hPR hyP hyR hR0_le
        obtain ⟨hPm, hPp, hPd, hPi, hPlc, _, hfacP, _, _⟩ := hP_rep P hP
        obtain ⟨hRm, hRp, hRd, hRi, hRlc, _, hfacR, _, _⟩ := hP_rep R hR
        obtain ⟨_, _, _, hrP_le, _, _, h01P, himP⟩ := hP_geom P hP
        obtain ⟨_, hΛR_ge, _, hrR_le, _, h6R0R, h01R, himR⟩ := hP_geom R hR
        have hnot_assoc := not_associated_of_ne_of_pos_leadingCoeff hPlc hRlc hPR
        have hreP : |y - (αOf P 0).re| ≤ R0Of P := by
          rw [hτ_eq] at hyP; rw [abs_le]
          exact ⟨by linarith [(le_max_right _ _).trans hyP.1],
                 by linarith [hyP.2.trans (min_le_right _ _)]⟩
        have hreR : |y - (αOf R 0).re| ≤ R0Of R := by
          rw [hτ_eq] at hyR; rw [abs_le]
          exact ⟨by linarith [(le_max_right _ _).trans hyR.1],
                 by linarith [hyR.2.trans (min_le_right _ _)]⟩
        have h00 : ‖αOf P 0 - αOf R 0‖ ≤ 4 * R0Of R := by
          have hre_diff : |(αOf P 0 - αOf R 0).re| ≤ 2 * R0Of R := by
            simp only [Complex.sub_re]
            calc |(αOf P 0).re - (αOf R 0).re|
                = |(y - (αOf R 0).re) - (y - (αOf P 0).re)| := by congr 1; ring
              _ ≤ |y - (αOf R 0).re| + |y - (αOf P 0).re| := abs_sub _ _
              _ ≤ R0Of R + R0Of P := add_le_add hreR hreP
              _ ≤ 2 * R0Of R := by linarith
          have him_diff : |(αOf P 0 - αOf R 0).im| ≤ 2 * R0Of R := by
            simp only [Complex.sub_im]
            calc |(αOf P 0).im - (αOf R 0).im|
                ≤ |(αOf P 0).im| + |(αOf R 0).im| := abs_sub _ _
              _ ≤ rOf P + rOf R := add_le_add himP himR
              _ ≤ R0Of P + R0Of R := add_le_add hrP_le hrR_le
              _ ≤ 2 * R0Of R := by linarith
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
        have hΛ_pos : 0 < ΛOf R :=
          lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hQ_pos _)) hΛR_ge
        have hR0R_nn : 0 ≤ R0Of R := by
          dsimp [R0Of]; positivity
        have hres_ub := cubic_resultant_upper_bound hPm hRm hPp hRp hPi hRi hPd hRd hnot_assoc
          hfacP hfacR hR0R_nn h00 (h01P.trans (by linarith)) (h01R.trans (by linarith)) h6R0R
        have hprod_eq : |(R.leadingCoeff : ℝ)| * ‖αOf R 0 - αOf R 2‖ * R0Of R ^ 2 =
            (1 / 1000000 : ℝ) * (Q : ℝ) ^ (-(2 + η / 2)) := by
          change ΛOf R * R0Of R ^ 2 = _
          dsimp [R0Of]
          rw [div_pow, mul_pow, Real.sq_sqrt hΛ_pos.le,
              ← Real.rpow_natCast ((Q : ℝ) ^ (-(1 + η / 4))) 2, ← Real.rpow_mul hQ_pos.le]
          have heq : -(1 + η / 4) * ((2 : ℕ) : ℝ) = -(2 + η / 2) := by push_cast; ring
          rw [heq]; field_simp [hΛ_pos.ne']; ring
        rw [hprod_eq, mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ (-(2 + η / 2))) 2,
            ← Real.rpow_mul hQ_pos.le] at hres_ub
        have heq2 : -(2 + η / 2) * ((2 : ℕ) : ℝ) = -(4 + η) := by push_cast; ring
        rw [heq2] at hres_ub
        have hq4 : (Q : ℝ) ^ 4 * (Q : ℝ) ^ (-(4 + η)) = (Q : ℝ) ^ (-η) := by
          rw [← Real.rpow_natCast (Q : ℝ) 4, ← Real.rpow_add hQ_pos]; congr 1; push_cast; ring
        have hlt1 : 2048 * (128 : ℝ) ^ 2 * (Q : ℝ) ^ 4 *
            ((1 / 1000000 : ℝ) ^ 2 * (Q : ℝ) ^ (-(4 + η))) < 1 := by
          have hqle1 : (Q : ℝ) ^ (-η) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hQ_ge1R (by linarith)
          calc 2048 * (128 : ℝ) ^ 2 * (Q : ℝ) ^ 4 *
                  ((1 / 1000000 : ℝ) ^ 2 * (Q : ℝ) ^ (-(4 + η)))
              = (2048 * (128 : ℝ) ^ 2 * (1 / 1000000 : ℝ) ^ 2) *
                  ((Q : ℝ) ^ 4 * (Q : ℝ) ^ (-(4 + η))) := by ring
            _ = (2048 * (128 : ℝ) ^ 2 * (1 / 1000000 : ℝ) ^ 2) * (Q : ℝ) ^ (-η) := by rw [hq4]
            _ ≤ (2048 * (128 : ℝ) ^ 2 * (1 / 1000000 : ℝ) ^ 2) * 1 := by gcongr
            _ < 1 := by norm_num
        linarith
      rcases le_total (R0Of P₁) (R0Of P₂) with hle | hle
      · exact hcontra hP₁ hP₂ hne hy₁ hy₂ hle
      · exact hcontra hP₂ hP₁ hne.symm hy₂ hy₁ hle
    calc volume Target
        ≤ volume (⋃ P ∈ S, σ P) := measure_mono hTarget_sub
      _ ≤ ENNReal.ofReal (2 * (b - a) * (1 : ℝ) * ρ) +
            6 * volume {y ∈ Set.Icc a b | 1 < (S.filter (fun P => y ∈ τ P)).card} := by
          simpa only [Nat.cast_one] using hvit
      _ = ENNReal.ofReal (C' * (Q : ℝ) ^ (-(η / 4))) := by
            rw [hE_empty, measure_empty, mul_zero, add_zero]
            congr 1; dsimp [C', ρ]; ring
  · have hvol : volume (Set.Icc a b) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (by linarith)]
    refine ⟨1, 1, by norm_num, fun Q _ => ?_⟩
    exact (measure_mono (fun x hx => hx.1)).trans (by rw [hvol]; simp)

end ExactOrderAlgebraic.Beresnevich
