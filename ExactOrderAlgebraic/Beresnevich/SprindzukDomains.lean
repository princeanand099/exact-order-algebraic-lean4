import ExactOrderAlgebraic.Beresnevich.VerySmallDerivAllN
import ExactOrderAlgebraic.Beresnevich.Gelfond
import ExactOrderAlgebraic.Beresnevich.Proposition1
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Sprindžuk Domains: Root Separation & Degree Reduction for All `n ≥ 2`

This module builds directly on `ExactOrderAlgebraic.Beresnevich.VerySmallDerivAllN` (whose
`.olean` is built) and proves the core quantitative root-separation and degree-reduction
lemmas needed for the Bernik (1989) / Beresnevich (1999) Proposition 2 induction on `n ≥ 2`:

1. **`mahlerMeasure_map_int_le`**: for `P ∈ ℤ[X]` with `P.natDegree ≤ d` and `polyHeight P ≤ H`,
   `mahlerMeasure (P.map (Int.castRingHom ℂ)) ≤ (d + 1 : ℝ) * (H : ℝ)`.
2. **`norm_resultant_le_mahler_mul_root_dist`**: for nonzero `P, R ∈ ℤ[X]` of degrees `p, r`
   and complex roots `α` of `P` and `β` of `R`,
   `|(Polynomial.resultant P R : ℝ)| ≤ ‖α - β‖ * 2 ^ (p * r) * M(P) ^ r * M(R) ^ p`.
3. **`root_separation_of_prim_irred_not_assoc`**: quantitative Liouville root separation for any
   two primitive irreducible non-associate `P, R ∈ ℤ[X]` of positive degrees `p, r` and height
   `≤ H`:
   `((2 : ℝ) ^ (p * r) * (((p + 1 : ℝ) * H) ^ r) * (((r + 1 : ℝ) * H) ^ p))⁻¹ ≤ ‖α - β‖`.
4. **`associated_of_close_roots_prim_irred`**: if `x : ℝ` is close to a complex root `α` of `P`
   and a complex root `β` of `R` (with `‖(x : ℂ) - α‖ + ‖(x : ℂ) - β‖` below the Liouville gap),
   then `P` and `R` must be associates.
5. **`measure_very_small_deriv_deg_lt`**: for any `n ≥ 3`, assuming the `∀ η > 0`
   very-small-derivative bound for all `2 ≤ d < n`, the contribution of all nonzero polynomials
   of degree `< n` is at most `η` for all sufficiently large `Q`.
6. **`measure_close_complex_roots_le`**: for fixed nonzero `P ∈ ℤ[X]` and `r > 0`, the measure
   of `{x : ℝ | ∃ α : ℂ, Polynomial.aeval α P = 0 ∧ ‖(x : ℂ) - α‖ ≤ r}` is at most
   `2 * P.natDegree * r`.

## Status for `n ≥ 3`
The full `measure_very_small_deriv_all_n` for arbitrary `n ≥ 3` (closing the primitive
irreducible exact-degree `n` case via Sprindžuk's essential/inessential domains and the
reducible exact-degree `n` case) is not yet closed in this module.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Mahler measure bound in terms of degree and height -/

/-- Upper bound on the complex Mahler measure of an integer polynomial in terms of its degree
and height: `M(P) ≤ (d + 1) * H`. -/
lemma mahlerMeasure_map_int_le {P : ℤ[X]} {d H : ℕ}
    (hdeg : P.natDegree ≤ d) (hH : polyHeight P ≤ H) :
    mahlerMeasure (P.map (Int.castRingHom ℂ)) ≤ ((d + 1 : ℕ) : ℝ) * (H : ℝ) := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have h1 : mahlerMeasure Pc ≤ Real.sqrt (∑ j ∈ Finset.range (Pc.natDegree + 1), ‖Pc.coeff j‖ ^ 2) :=
    mahlerMeasure_le_sqrt_sum_sq Pc
  have hPc_deg : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hsum : ∑ j ∈ Finset.range (Pc.natDegree + 1), ‖Pc.coeff j‖ ^ 2 ≤
      (((d + 1 : ℕ) : ℝ) * (H : ℝ)) ^ 2 := by
    calc ∑ j ∈ Finset.range (Pc.natDegree + 1), ‖Pc.coeff j‖ ^ 2
        ≤ ∑ _j ∈ Finset.range (Pc.natDegree + 1), (H : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcoeff : ‖Pc.coeff j‖ ≤ (H : ℝ) := by
            have hc : Pc.coeff j = ((P.coeff j : ℤ) : ℂ) := Polynomial.coeff_map _ _
            rw [hc, Complex.norm_intCast]
            have hle : (P.coeff j).natAbs ≤ H := (polyHeight_le_iff P H).mp hH j
            rw [← Int.cast_abs, ← Int.natCast_natAbs]
            exact_mod_cast hle
          exact pow_le_pow_left₀ (norm_nonneg _) hcoeff 2
      _ = ((Pc.natDegree + 1 : ℕ) : ℝ) * (H : ℝ) ^ 2 := by simp
      _ ≤ ((d + 1 : ℕ) : ℝ) * (H : ℝ) ^ 2 := by
          have : Pc.natDegree + 1 ≤ d + 1 := by omega
          gcongr
      _ ≤ (((d + 1 : ℕ) : ℝ) * (H : ℝ)) ^ 2 := by
          have h1d : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          have hsq : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          calc ((d + 1 : ℕ) : ℝ) * (H : ℝ) ^ 2
              ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * (H : ℝ) ^ 2 := by gcongr
            _ = (((d + 1 : ℕ) : ℝ) * (H : ℝ)) ^ 2 := by ring
  refine h1.trans ?_
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsum⟩

/-! ### 2. Mahler-measure upper bound on `|resultant P R|` via root distance -/

/-- Auxiliary bound on `‖z - w‖ ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖`. -/
private lemma norm_sub_le_two_max_mul (z w : ℂ) :
    ‖z - w‖ ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖ := by
  have hz1 : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hw1 : 1 ≤ max 1 ‖w‖ := le_max_left _ _
  have hzn : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
  have hwn : ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
  calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    _ ≤ max 1 ‖z‖ + max 1 ‖w‖ := add_le_add hzn hwn
    _ ≤ max 1 ‖z‖ * max 1 ‖w‖ + max 1 ‖z‖ * max 1 ‖w‖ := by
        gcongr
        · exact le_mul_of_one_le_right (by linarith) hw1
        · exact le_mul_of_one_le_left (by linarith) hz1
    _ = 2 * max 1 ‖z‖ * max 1 ‖w‖ := by ring

/-- Auxiliary multiset norm of product. -/
private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  refine Multiset.induction_on s (by simp) fun a t ih => ?_
  simp [ih]

/-- Auxiliary bound: `∏_{w ∈ s} ‖z - w‖ ≤ (2 * max 1 ‖z‖) ^ s.card * ∏_{w ∈ s} max 1 ‖w‖`. -/
private lemma prod_norm_sub_le_mahler (z : ℂ) (s : Multiset ℂ) :
    (s.map (fun w : ℂ => ‖z - w‖)).prod ≤
      (2 * max 1 ‖z‖) ^ s.card * (s.map (fun w : ℂ => max 1 ‖w‖)).prod := by
  refine Multiset.induction_on s (by simp) fun w t ih => ?_
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
  have h1 : ‖z - w‖ ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖ := norm_sub_le_two_max_mul z w
  have hnn : 0 ≤ (t.map (fun u : ℂ => ‖z - u‖)).prod :=
    Multiset.prod_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩
      exact norm_nonneg _
  have h2nn : 0 ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖ := by positivity
  calc ‖z - w‖ * (t.map (fun u : ℂ => ‖z - u‖)).prod
      ≤ (2 * max 1 ‖z‖ * max 1 ‖w‖) *
          ((2 * max 1 ‖z‖) ^ t.card * (t.map (fun u : ℂ => max 1 ‖u‖)).prod) :=
        mul_le_mul h1 ih hnn h2nn
    _ = 2 * max 1 ‖z‖ * (2 * max 1 ‖z‖) ^ t.card *
          (max 1 ‖w‖ * (t.map (fun u : ℂ => max 1 ‖u‖)).prod) := by ring

/-- For any two nonzero integer polynomials `P, R ∈ ℤ[X]` of degrees `p, r` and any complex
roots `α` of `P` and `β` of `R`,
`|(Polynomial.resultant P R : ℝ)| ≤ ‖α - β‖ * 2 ^ (p * r) * M(P) ^ r * M(R) ^ p`. -/
lemma abs_resultant_le_mahler_mul_root_dist {P R : ℤ[X]} (hP : P ≠ 0) (hR : R ≠ 0)
    {α β : ℂ} (hα : Polynomial.aeval α P = 0) (hβ : Polynomial.aeval β R = 0) :
    |((Polynomial.resultant P R : ℤ) : ℝ)| ≤
      ‖α - β‖ * (2 : ℝ) ^ (P.natDegree * R.natDegree) *
        mahlerMeasure (P.map (Int.castRingHom ℂ)) ^ R.natDegree *
        mahlerMeasure (R.map (Int.castRingHom ℂ)) ^ P.natDegree := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Rc : ℂ[X] := R.map (Int.castRingHom ℂ)
  have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
  have hRc_ne : Rc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hR
  have hPc_deg : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hRc_deg : Rc.natDegree = R.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective R
  have hPc_splits : Pc.Splits := IsAlgClosed.splits Pc
  have hRc_splits : Rc.Splits := IsAlgClosed.splits Rc
  have hPc_card : Pc.roots.card = P.natDegree := by
    rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp hPc_splits
  have hRc_card : Rc.roots.card = R.natDegree := by
    rw [← hRc_deg]; exact Polynomial.splits_iff_card_roots.mp hRc_splits
  have hα_mem : α ∈ Pc.roots := (Polynomial.mem_roots hPc_ne).mpr <| by
    simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using hα
  have hβ_mem : β ∈ Rc.roots := (Polynomial.mem_roots hRc_ne).mpr <| by
    simpa [Rc, Polynomial.aeval_def, Polynomial.eval_map] using hβ
  have hres_cast : ((Polynomial.resultant P R : ℤ) : ℂ) = Polynomial.resultant Pc Rc := by
    have h := Polynomial.resultant_map_map (f := P) (g := R) (m := P.natDegree) (n := R.natDegree)
      (Int.castRingHom ℂ)
    simp [Pc, Rc, hPc_deg, hRc_deg]
  have hres_prod : Polynomial.resultant Pc Rc =
      Pc.leadingCoeff ^ R.natDegree * (Pc.roots.map Rc.eval).prod := by
    have h := Polynomial.resultant_eq_prod_eval Pc Rc Rc.natDegree le_rfl hPc_splits
    simpa [hRc_deg] using h
  have hres_norm : |((Polynomial.resultant P R : ℤ) : ℝ)| =
      ‖Pc.leadingCoeff‖ ^ R.natDegree * (Pc.roots.map (fun z => ‖Rc.eval z‖)).prod := by
    have hlhs : |((Polynomial.resultant P R : ℤ) : ℝ)| = ‖((Polynomial.resultant P R : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
    rw [hlhs, hres_cast, hres_prod, norm_mul, norm_pow, norm_multiset_prod_complex,
      Multiset.map_map]
    rfl
  have hRc_eval_norm : ∀ z : ℂ,
      ‖Rc.eval z‖ = ‖Rc.leadingCoeff‖ * (Rc.roots.map (fun w => ‖z - w‖)).prod := fun z => by
    have hfac := hRc_splits.eq_prod_roots
    have hev : Rc.eval z = Rc.leadingCoeff * (Rc.roots.map (fun w => z - w)).prod := by
      conv_lhs => rw [hfac]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [hev, norm_mul, norm_multiset_prod_complex, Multiset.map_map]
    rfl
  -- Bound `‖Rc.eval z‖` for arbitrary `z`.
  have hRc_bound : ∀ z : ℂ, ‖Rc.eval z‖ ≤
      (2 * max 1 ‖z‖) ^ R.natDegree * mahlerMeasure Rc := fun z => by
    rw [hRc_eval_norm z]
    calc ‖Rc.leadingCoeff‖ * (Rc.roots.map (fun w => ‖z - w‖)).prod
        ≤ ‖Rc.leadingCoeff‖ *
            ((2 * max 1 ‖z‖) ^ Rc.roots.card * (Rc.roots.map (fun w => max 1 ‖w‖)).prod) :=
          mul_le_mul_of_nonneg_left (prod_norm_sub_le_mahler z Rc.roots) (norm_nonneg _)
      _ = (2 * max 1 ‖z‖) ^ R.natDegree * mahlerMeasure Rc := by
          rw [hRc_card, mahlerMeasure]; ring
  -- Tighter bound at `z = α` peeling off the factor `‖α - β‖`.
  have hRc_bound_alpha : ‖Rc.eval α‖ ≤
      ‖α - β‖ * (2 * max 1 ‖α‖) ^ R.natDegree * mahlerMeasure Rc := by
    rw [hRc_eval_norm α]
    have hRc_eq : Rc.roots = β ::ₘ Rc.roots.erase β := (Multiset.cons_erase hβ_mem).symm
    conv_lhs => rw [hRc_eq]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ht_bound := prod_norm_sub_le_mahler α (Rc.roots.erase β)
    have ht_card : (Rc.roots.erase β).card + 1 = R.natDegree := by
      have := Multiset.card_erase_add_one hβ_mem; omega
    have ht_nn : 0 ≤ ((Rc.roots.erase β).map (fun w => max 1 ‖w‖)).prod :=
      Multiset.prod_nonneg fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; linarith [le_max_left (1 : ℝ) ‖w‖]
    have hprod_erase_le : ((Rc.roots.erase β).map (fun w => max 1 ‖w‖)).prod ≤
        (Rc.roots.map (fun w => max 1 ‖w‖)).prod := by
      conv_rhs => rw [hRc_eq]
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact le_mul_of_one_le_left ht_nn (le_max_left 1 ‖β‖)
    have hpow_le : (2 * max 1 ‖α‖) ^ (Rc.roots.erase β).card ≤ (2 * max 1 ‖α‖) ^ R.natDegree :=
      pow_le_pow_right₀ (by linarith [le_max_left (1 : ℝ) ‖α‖]) (by omega)
    calc ‖Rc.leadingCoeff‖ * (‖α - β‖ * ((Rc.roots.erase β).map (fun w => ‖α - w‖)).prod)
        = ‖α - β‖ * (‖Rc.leadingCoeff‖ * ((Rc.roots.erase β).map (fun w => ‖α - w‖)).prod) := by
          ring
      _ ≤ ‖α - β‖ * (‖Rc.leadingCoeff‖ *
            ((2 * max 1 ‖α‖) ^ (Rc.roots.erase β).card *
              ((Rc.roots.erase β).map (fun w => max 1 ‖w‖)).prod)) := by
          gcongr
      _ ≤ ‖α - β‖ * (‖Rc.leadingCoeff‖ *
            ((2 * max 1 ‖α‖) ^ R.natDegree * (Rc.roots.map (fun w => max 1 ‖w‖)).prod)) := by
          gcongr
      _ = ‖α - β‖ * (2 * max 1 ‖α‖) ^ R.natDegree * mahlerMeasure Rc := by
          rw [mahlerMeasure]; ring
  -- Bound product over `Pc.roots.erase α`.
  have hprod_tP : ∀ s : Multiset ℂ,
      (s.map (fun z => ‖Rc.eval z‖)).prod ≤
        ((s.map (fun z => 2 * max 1 ‖z‖)).prod) ^ R.natDegree * mahlerMeasure Rc ^ s.card := by
    intro s
    refine Multiset.induction_on s (by simp) fun z t ih => ?_
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have h1 := hRc_bound z
    have hnn : 0 ≤ (t.map (fun u => ‖Rc.eval u‖)).prod :=
      Multiset.prod_nonneg fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩; exact norm_nonneg _
    have hMnn : 0 ≤ mahlerMeasure Rc := mahlerMeasure_nonneg Rc
    calc ‖Rc.eval z‖ * (t.map (fun u => ‖Rc.eval u‖)).prod
        ≤ ((2 * max 1 ‖z‖) ^ R.natDegree * mahlerMeasure Rc) *
            (((t.map (fun u => 2 * max 1 ‖u‖)).prod) ^ R.natDegree * mahlerMeasure Rc ^ t.card) :=
          mul_le_mul h1 ih hnn (by positivity)
      _ = (2 * max 1 ‖z‖ * (t.map (fun u => 2 * max 1 ‖u‖)).prod) ^ R.natDegree *
            (mahlerMeasure Rc * mahlerMeasure Rc ^ t.card) := by rw [mul_pow]; ring
  have hPc_eq : Pc.roots = α ::ₘ Pc.roots.erase α := (Multiset.cons_erase hα_mem).symm
  have hprod_two : ∀ s : Multiset ℂ,
      (s.map (fun z => 2 * max 1 ‖z‖)).prod =
        (2 : ℝ) ^ s.card * (s.map (fun z => max 1 ‖z‖)).prod := by
    intro s
    refine Multiset.induction_on s (by simp) fun z t ih => ?_
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]; ring
  rw [hres_norm]
  conv_lhs => rw [hPc_eq]
  simp only [Multiset.map_cons, Multiset.prod_cons]
  have hMR_nn : 0 ≤ mahlerMeasure Rc := mahlerMeasure_nonneg Rc
  have hPc_erase_card : (Pc.roots.erase α).card + 1 = P.natDegree := by
    have := Multiset.card_erase_add_one hα_mem; omega
  have hM_mul : mahlerMeasure Rc * mahlerMeasure Rc ^ (Pc.roots.erase α).card =
      mahlerMeasure Rc ^ P.natDegree := by
    rw [← pow_succ', hPc_erase_card]
  calc ‖Pc.leadingCoeff‖ ^ R.natDegree *
          (‖Rc.eval α‖ * ((Pc.roots.erase α).map (fun z => ‖Rc.eval z‖)).prod)
      ≤ ‖Pc.leadingCoeff‖ ^ R.natDegree *
          ((‖α - β‖ * (2 * max 1 ‖α‖) ^ R.natDegree * mahlerMeasure Rc) *
            ((((Pc.roots.erase α).map (fun z => 2 * max 1 ‖z‖)).prod) ^ R.natDegree *
              mahlerMeasure Rc ^ (Pc.roots.erase α).card)) := by
        have h1 := hRc_bound_alpha
        have h2 := hprod_tP (Pc.roots.erase α)
        have hnn2 : 0 ≤ ((Pc.roots.erase α).map (fun z => ‖Rc.eval z‖)).prod :=
          Multiset.prod_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩; exact norm_nonneg _
        gcongr
    _ = ‖α - β‖ *
          ((2 * max 1 ‖α‖ * ((Pc.roots.erase α).map (fun z => 2 * max 1 ‖z‖)).prod) ^ R.natDegree *
            ‖Pc.leadingCoeff‖ ^ R.natDegree) *
          (mahlerMeasure Rc * mahlerMeasure Rc ^ (Pc.roots.erase α).card) := by
        rw [mul_pow]; ring
    _ = ‖α - β‖ *
          (((Pc.roots.map (fun z => 2 * max 1 ‖z‖)).prod) ^ R.natDegree *
            ‖Pc.leadingCoeff‖ ^ R.natDegree) *
          mahlerMeasure Rc ^ P.natDegree := by
        rw [hM_mul]
        congr 3
        conv_rhs => rw [hPc_eq]
        simp
    _ = ‖α - β‖ * (2 : ℝ) ^ (P.natDegree * R.natDegree) *
          mahlerMeasure Pc ^ R.natDegree * mahlerMeasure Rc ^ P.natDegree := by
        rw [hprod_two Pc.roots, hPc_card, mul_pow, ← pow_mul]
        rw [show mahlerMeasure Pc = ‖Pc.leadingCoeff‖ * (Pc.roots.map (fun z => max 1 ‖z‖)).prod from rfl,
            mul_pow]
        ring

/-! ### 3. Quantitative Liouville root separation -/

/-- Quantitative Liouville separation between any complex root `α` of `P` and any complex root
`β` of `R` when `P, R ∈ ℤ[X]` are primitive, irreducible, non-associate, of positive degrees
`p, r`, and height at most `H`. -/
theorem root_separation_of_prim_irred_not_assoc {P R : ℤ[X]} {H : ℕ}
    (hP_prim : P.IsPrimitive) (hR_prim : R.IsPrimitive)
    (hP_irr : Irreducible P) (hR_irr : Irreducible R)
    (hP_deg : 0 < P.natDegree) (hR_deg : 0 < R.natDegree)
    (hP_h : polyHeight P ≤ H) (hR_h : polyHeight R ≤ H)
    (hnot_assoc : ¬ Associated P R)
    {α β : ℂ} (hα : Polynomial.aeval α P = 0) (hβ : Polynomial.aeval β R = 0) :
    ((2 : ℝ) ^ (P.natDegree * R.natDegree) *
      (((P.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ R.natDegree *
      (((R.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ P.natDegree)⁻¹ ≤ ‖α - β‖ := by
  have hH_pos : 0 < H := by
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_irr.ne_zero
    have h1 : 1 ≤ (P.coeff P.natDegree).natAbs := Int.natAbs_pos.mpr hlc
    exact lt_of_lt_of_le (by omega) ((polyHeight_le_iff P H).mp hP_h P.natDegree)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (P.natDegree * R.natDegree) *
      (((P.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ R.natDegree *
      (((R.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ P.natDegree := by positivity
  rw [inv_le_iff_one_le_mul₀' hden_pos]
  have hres1 : (1 : ℝ) ≤ |((Polynomial.resultant P R : ℤ) : ℝ)| := by
    exact_mod_cast one_le_abs_resultant_of_prim_irred_not_assoc
      hP_prim hR_prim hP_irr hR_irr hP_deg hR_deg hnot_assoc
  have hres_le := abs_resultant_le_mahler_mul_root_dist hP_irr.ne_zero hR_irr.ne_zero hα hβ
  have hMP : mahlerMeasure (P.map (Int.castRingHom ℂ)) ≤ ((P.natDegree + 1 : ℕ) : ℝ) * (H : ℝ) :=
    mahlerMeasure_map_int_le le_rfl hP_h
  have hMR : mahlerMeasure (R.map (Int.castRingHom ℂ)) ≤ ((R.natDegree + 1 : ℕ) : ℝ) * (H : ℝ) :=
    mahlerMeasure_map_int_le le_rfl hR_h
  have hMP_nn := mahlerMeasure_nonneg (P.map (Int.castRingHom ℂ))
  have hMR_nn := mahlerMeasure_nonneg (R.map (Int.castRingHom ℂ))
  calc (1 : ℝ) ≤ |((Polynomial.resultant P R : ℤ) : ℝ)| := hres1
    _ ≤ ‖α - β‖ * (2 : ℝ) ^ (P.natDegree * R.natDegree) *
          mahlerMeasure (P.map (Int.castRingHom ℂ)) ^ R.natDegree *
          mahlerMeasure (R.map (Int.castRingHom ℂ)) ^ P.natDegree := hres_le
    _ ≤ ‖α - β‖ * (2 : ℝ) ^ (P.natDegree * R.natDegree) *
          (((P.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ R.natDegree *
          (((R.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ P.natDegree := by gcongr
    _ = (2 : ℝ) ^ (P.natDegree * R.natDegree) *
          (((P.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ R.natDegree *
          (((R.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ P.natDegree * ‖α - β‖ := by ring

/-- If a real point `x` lies within `r₁` of a complex root of `P` and within `r₂` of a complex
root of `R` (both primitive, irreducible, of positive degree, height `≤ H`), and `r₁ + r₂` is
strictly below the Liouville separation bound, then `P` and `R` are associates. -/
lemma associated_of_close_roots_prim_irred {P R : ℤ[X]} {H : ℕ} {x r₁ r₂ : ℝ}
    (hP_prim : P.IsPrimitive) (hR_prim : R.IsPrimitive)
    (hP_irr : Irreducible P) (hR_irr : Irreducible R)
    (hP_deg : 0 < P.natDegree) (hR_deg : 0 < R.natDegree)
    (hP_h : polyHeight P ≤ H) (hR_h : polyHeight R ≤ H)
    {α β : ℂ} (hα : Polynomial.aeval α P = 0) (hβ : Polynomial.aeval β R = 0)
    (h1 : ‖(x : ℂ) - α‖ ≤ r₁) (h2 : ‖(x : ℂ) - β‖ ≤ r₂)
    (hsmall : r₁ + r₂ <
      ((2 : ℝ) ^ (P.natDegree * R.natDegree) *
        (((P.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ R.natDegree *
        (((R.natDegree + 1 : ℕ) : ℝ) * (H : ℝ)) ^ P.natDegree)⁻¹) :
    Associated P R := by
  by_contra hnot
  have hsep := root_separation_of_prim_irred_not_assoc
    hP_prim hR_prim hP_irr hR_irr hP_deg hR_deg hP_h hR_h hnot hα hβ
  have htri : ‖α - β‖ ≤ ‖(x : ℂ) - α‖ + ‖(x : ℂ) - β‖ := by
    have : α - β = ((x : ℂ) - β) - ((x : ℂ) - α) := by ring
    rw [this]; linarith [norm_sub_le ((x : ℂ) - β) ((x : ℂ) - α)]
  linarith

/-! ### 4. Measure of real points close to complex roots of a fixed polynomial -/

/-- For any nonzero `P ∈ ℤ[X]` and `r > 0`, the Lebesgue measure of real points within distance
`r` of some complex root of `P` is at most `2 * P.natDegree * r`. -/
lemma measure_close_complex_roots_le {P : ℤ[X]} (hP : P ≠ 0) {r : ℝ} (_hr : 0 < r) :
    volume {x : ℝ | ∃ α : ℂ, Polynomial.aeval α P = 0 ∧ ‖(x : ℂ) - α‖ ≤ r} ≤
      ENNReal.ofReal (2 * (P.natDegree : ℝ) * r) := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
  have hPc_deg : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hsub : {x : ℝ | ∃ α : ℂ, Polynomial.aeval α P = 0 ∧ ‖(x : ℂ) - α‖ ≤ r} ⊆
      ⋃ α ∈ Pc.roots.toFinset, Set.Icc (α.re - r) (α.re + r) := by
    intro x ⟨α, hα, hdist⟩
    have hmem : α ∈ Pc.roots.toFinset := Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots hPc_ne).mpr <| by
        simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using hα
    have hre : |x - α.re| ≤ r := by
      have : ((x - α.re : ℝ)) = ((x : ℂ) - α).re := by simp
      rw [this]
      exact (Complex.abs_re_le_norm _).trans hdist
    refine Set.mem_biUnion hmem ?_
    rw [abs_le] at hre
    exact ⟨by linarith, by linarith⟩
  calc volume {x : ℝ | ∃ α : ℂ, Polynomial.aeval α P = 0 ∧ ‖(x : ℂ) - α‖ ≤ r}
      ≤ volume (⋃ α ∈ Pc.roots.toFinset, Set.Icc (α.re - r) (α.re + r)) := measure_mono hsub
    _ ≤ ∑ α ∈ Pc.roots.toFinset, volume (Set.Icc (α.re - r) (α.re + r)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _α ∈ Pc.roots.toFinset, ENNReal.ofReal (2 * r) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Real.volume_Icc]; congr 1; ring
    _ = (Pc.roots.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by simp
    _ ≤ (P.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
        have hcard : Pc.roots.toFinset.card ≤ P.natDegree :=
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Pc).trans hPc_deg.le)
        gcongr
    _ = ENNReal.ofReal (2 * (P.natDegree : ℝ) * r) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### 5. Inductive degree-`< n` reduction -/

/-- For any `n ≥ 3`, if the `∀ η > 0` very-small-derivative bound holds for every degree
`2 ≤ d < n`, then the contribution of all nonzero polynomials of degree `< n` to the
very-small-derivative set for `n` is at most `η` for all sufficiently large `Q`. -/
theorem measure_very_small_deriv_deg_lt (n : ℕ) (hn : 3 ≤ n)
    {a b Cε m₀ η : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hη : 0 < η)
    (hIH : ∀ d : ℕ, 2 ≤ d → d < n →
      ∀ {η' : ℝ}, 0 < η' →
        ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
          volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys d Q).erase 0,
            |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ d ∧ |derivR P x| < m₀} ≤
            ENNReal.ofReal η') :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.natDegree < n ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal η := by
  let η₁ : ℝ := η / (n : ℝ)
  have hη₁ : 0 < η₁ := div_pos hη (by exact_mod_cast (by omega : 0 < n))
  obtain ⟨Q₁, hQ₁⟩ := measure_very_small_deriv_deg_le_one n (by omega) hab hCε hm₀ hη₁
  have hstep : ∀ d ∈ Finset.Ico 2 n,
      ∃ Qd : ℕ, ∀ Q : ℕ, Qd ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys d Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ d ∧ |derivR P x| < m₀} ≤
          ENNReal.ofReal η₁ := fun d hd =>
    hIH d (Finset.mem_Ico.mp hd).1 (Finset.mem_Ico.mp hd).2 hη₁
  choose Qfn hQfn using hstep
  let Q₀ : ℕ := max 1 (max Q₁ ((Finset.Ico 2 n).attach.sup fun d => Qfn d.1 d.2))
  refine ⟨Q₀, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_Q₁ : Q₁ ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  let E1 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.natDegree ≤ 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  let Ed (d : ℕ) := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys d Q).erase 0,
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ d ∧ |derivR P x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.natDegree < n ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ⊆
      E1 ∪ ⋃ d ∈ Finset.Ico 2 n, Ed d := by
    intro x ⟨hx, P, hP, hdeg, hPx, hPdx⟩
    by_cases hle1 : P.natDegree ≤ 1
    · exact Or.inl ⟨hx, P, hP, hle1, hPx, hPdx⟩
    · refine Or.inr (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨by omega, hdeg⟩) ?_)
      have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
      have hPh : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
      have hPmem : P ∈ (boundedPolys P.natDegree Q).erase 0 :=
        Finset.mem_erase.mpr ⟨hP0, mem_boundedPolys_iff.mpr ⟨le_rfl, hPh⟩⟩
      have hpow_le : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ ^ P.natDegree := by
        have hQinv_le1 : (Q : ℝ)⁻¹ ≤ 1 := by
          have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
          exact inv_le_one_of_one_le₀ this
        exact pow_le_pow_of_le_one (by positivity) hQinv_le1 hdeg.le
      exact ⟨hx, P, hPmem, hPx.trans (by gcongr), hPdx⟩
  have hsum_d : volume (⋃ d ∈ Finset.Ico 2 n, Ed d) ≤
      ((Finset.Ico 2 n).card : ℝ≥0∞) * ENNReal.ofReal η₁ := by
    calc volume (⋃ d ∈ Finset.Ico 2 n, Ed d)
        ≤ ∑ d ∈ Finset.Ico 2 n, volume (Ed d) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _d ∈ Finset.Ico 2 n, ENNReal.ofReal η₁ := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hQd : Qfn d hd ≤ Q := by
            have hle_sup : Qfn d hd ≤ (Finset.Ico 2 n).attach.sup (fun x => Qfn x.1 x.2) :=
              Finset.le_sup (f := fun x => Qfn x.1 x.2) (Finset.mem_attach _ ⟨d, hd⟩)
            exact hle_sup.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hQ)
          exact hQfn d hd Q hQd
      _ = ((Finset.Ico 2 n).card : ℝ≥0∞) * ENNReal.ofReal η₁ := by simp
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.natDegree < n ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
      ≤ volume (E1 ∪ ⋃ d ∈ Finset.Ico 2 n, Ed d) := measure_mono hsub
    _ ≤ volume E1 + volume (⋃ d ∈ Finset.Ico 2 n, Ed d) := measure_union_le _ _
    _ ≤ ENNReal.ofReal η₁ + ((Finset.Ico 2 n).card : ℝ≥0∞) * ENNReal.ofReal η₁ :=
        add_le_add (hQ₁ Q hQ_ge_Q₁) hsum_d
    _ = ((1 + (Finset.Ico 2 n).card : ℕ) : ℝ≥0∞) * ENNReal.ofReal η₁ := by
        push_cast; ring
    _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal η₁ := by
        have hcard : 1 + (Finset.Ico 2 n).card ≤ n := by
          rw [Nat.card_Ico]; omega
        gcongr
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [η₁]
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]

end ExactOrderAlgebraic.Beresnevich
