import ExactOrderAlgebraic.Beresnevich.SprindzukDomains
import ExactOrderAlgebraic.Beresnevich.Gelfond
import ExactOrderAlgebraic.Beresnevich.Proposition1
import Mathlib.Tactic

/-!
# Sprindžuk Essential Domains & Reducible Small-Factor Measure Bound (`n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukDomains` (whose
`.olean` is built) and proves core lemmas for the Bernik (1989) / Beresnevich (1999)
Proposition 2 inductive step for `n ≥ 3`:

1. **`exists_prim_factor_of_not_irred`**: every nonzero primitive `P ∈ ℤ[X]` with
   `1 ≤ P.natDegree` and `¬ Irreducible P` factors as `P = P₁ * P₂` with `1 ≤ deg P₁, deg P₂`,
   `deg P₁ + deg P₂ = deg P`, both primitive, and Gelfond height bounds
   `polyHeight Pᵢ ≤ 2 ^ deg Pᵢ * (deg P + 1) * polyHeight P`.
2. **`deriv_eval_eq_lc_mul_prod_roots`**: for any nonzero `P ∈ ℤ[X]` and complex root `α₁` of
   `P`, `‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ = |(P.leadingCoeff : ℝ)| *
   ∏_{β ∈ Pc.roots.erase α₁} ‖α₁ - β‖`.
3. **`exists_closest_root_sprindzuk_ineq`**: Bernik/Sprindžuk Lemma 1: for any nonzero
   `P ∈ ℤ[X]` of degree `d ≥ 1` and `x : ℝ`, there exists a complex root `α₁` of `P` such that
   - `∀ β ∈ Pc.roots.erase α₁, ‖(x : ℂ) - α₁‖ ≤ ‖(x : ℂ) - β‖`,
   - `‖(x : ℂ) - α₁‖ * ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ≤ 2 ^ (d - 1) * |evalR P x|`.
4. **`norm_sub_root_le_of_deriv_at_root_ge`**: immediate consequence when
   `0 < m ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖`.
5. **`measure_biUnion_essential_le`**: Sprindžuk essential-domain packing bound: if `σ i ⊆ [a, b]`
   are pairwise disjoint on a finset `F` and `volume (E i) ≤ ENNReal.ofReal ρ * volume (σ i)`
   with `E i ⊆ σ i`, then `volume (⋃ i ∈ F, E i) ≤ ENNReal.ofReal (ρ * (b - a))`.
6. **`measure_small_poly_factor_le`**: for `1 ≤ d`, `H_mult ≥ 1`, `δ > 0`, `η > 0`, and
   `-(1/2 : ℝ) ≤ a < b ≤ 1/2`, assuming the `∀ η' > 0` very-small-derivative bound at `d`
   (when `d ≥ 2`), the measure of
   `{x ∈ [a, b] | ∃ P₁ ∈ (boundedPolys d (H_mult * Q)).erase 0, |evalR P₁ x| ≤ Q⁻¹ ^ d * Q⁻¹ ^ δ}`
   is at most `ENNReal.ofReal η` for all sufficiently large `Q` (via `Proposition1.measure_B1_le`
   for large derivative and `IH` / `measure_very_small_deriv_deg_le_one` for small derivative).

## Status for `n ≥ 3`
The full `measure_very_small_deriv_all_n` for arbitrary `n ≥ 3` (closing the boundary case for
reducible `P = P₁ * P₂` where `|Pᵢ(x)| > Q^{-dᵢ - δ}` for both factors, and the full Sprindžuk
exponent-partition / inessential-domain covering for primitive irreducible `P` of degree `n`)
is not yet closed in this module.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Primitive factorization with Gelfond height bounds -/

/-- Every nonzero primitive integer polynomial `P` of positive degree that is not irreducible
factors as `P = P₁ * P₂` into two primitive integer polynomials of strictly smaller positive
degrees, each satisfying Gelfond's height bound. -/
lemma exists_prim_factor_of_not_irred {P : ℤ[X]}
    (hP_prim : P.IsPrimitive) (hP_deg : 1 ≤ P.natDegree) (hP_ni : ¬ Irreducible P) :
    ∃ P₁ P₂ : ℤ[X],
      P = P₁ * P₂ ∧
      P₁.IsPrimitive ∧ P₂.IsPrimitive ∧
      1 ≤ P₁.natDegree ∧ 1 ≤ P₂.natDegree ∧
      P₁.natDegree + P₂.natDegree = P.natDegree ∧
      polyHeight P₁ ≤ 2 ^ P₁.natDegree * (P.natDegree + 1) * polyHeight P ∧
      polyHeight P₂ ≤ 2 ^ P₂.natDegree * (P.natDegree + 1) * polyHeight P := by
  have hP0 : P ≠ 0 := by
    intro h0; subst h0; simp at hP_deg
  have hP_nu : ¬ IsUnit P := by
    intro hu
    have : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  -- Since `¬ Irreducible P` and `¬ IsUnit P`, there exists a nontrivial factorization `P = P₁ * P₂`.
  have hfac : ∃ P₁ P₂ : ℤ[X], P = P₁ * P₂ ∧ ¬ IsUnit P₁ ∧ ¬ IsUnit P₂ := by
    by_contra hall
    push Not at hall
    apply hP_ni
    refine ⟨hP_nu, fun a b hab => ?_⟩
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · exact Or.inr (hall a b hab ha)
  rcases hfac with ⟨P₁, P₂, hmul, h1_nu, h2_nu⟩
  have h1_ne : P₁ ≠ 0 := fun h0 => hP0 (by rw [hmul, h0, zero_mul])
  have h2_ne : P₂ ≠ 0 := fun h0 => hP0 (by rw [hmul, h0, mul_zero])
  have h1_prim : P₁.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    exact (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP_prim) r
      (hr.trans ⟨P₂, hmul⟩)
  have h2_prim : P₂.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    exact (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP_prim) r
      (hr.trans ⟨P₁, by rw [hmul, mul_comm]⟩)
  have h1_deg : 1 ≤ P₁.natDegree := by
    by_contra h
    have hd0 : P₁.natDegree = 0 := by omega
    have hC : P₁ = Polynomial.C (P₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc_dvd : Polynomial.C (P₁.coeff 0) ∣ P₁ := ⟨1, by simp [← hC]⟩
    have hu_c : IsUnit (P₁.coeff 0) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp h1_prim) (P₁.coeff 0) hc_dvd
    exact h1_nu (by rw [hC]; exact hu_c.map Polynomial.C)
  have h2_deg : 1 ≤ P₂.natDegree := by
    by_contra h
    have hd0 : P₂.natDegree = 0 := by omega
    have hC : P₂ = Polynomial.C (P₂.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc_dvd : Polynomial.C (P₂.coeff 0) ∣ P₂ := ⟨1, by simp [← hC]⟩
    have hu_c : IsUnit (P₂.coeff 0) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp h2_prim) (P₂.coeff 0) hc_dvd
    exact h2_nu (by rw [hC]; exact hu_c.map Polynomial.C)
  have hdeg_sum : P₁.natDegree + P₂.natDegree = P.natDegree := by
    rw [hmul, Polynomial.natDegree_mul h1_ne h2_ne]
  have hH1 : polyHeight P₁ ≤ 2 ^ P₁.natDegree * (P.natDegree + 1) * polyHeight P :=
    polyHeight_dvd_le hP0 ⟨P₂, hmul⟩
  have hH2 : polyHeight P₂ ≤ 2 ^ P₂.natDegree * (P.natDegree + 1) * polyHeight P :=
    polyHeight_dvd_le hP0 ⟨P₁, by rw [hmul, mul_comm]⟩
  exact ⟨P₁, P₂, hmul, h1_prim, h2_prim, h1_deg, h2_deg, hdeg_sum, hH1, hH2⟩

/-! ### 2. Bernik–Sprindžuk root-product derivative identity & Lemma 1 -/

/-- Auxiliary multiset norm of product. -/
private lemma norm_mprod_c (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  refine Multiset.induction_on s (by simp) fun a t ih => ?_
  simp [ih]

/-- For any nonzero `P ∈ ℤ[X]` and complex root `α₁` of `P`, the modulus of `P'(α₁)` equals
`|P.leadingCoeff| * ∏_{β ∈ Pc.roots.erase α₁} ‖α₁ - β‖`. -/
lemma norm_deriv_at_root_eq_prod {P : ℤ[X]} (hP : P ≠ 0) {α₁ : ℂ}
    (hα₁ : Polynomial.aeval α₁ P = 0) :
    ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ =
      |(P.leadingCoeff : ℝ)| *
        (((P.map (Int.castRingHom ℂ)).roots.erase α₁).map (fun β => ‖α₁ - β‖)).prod := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
  have hsplits : Pc.Splits := IsAlgClosed.splits Pc
  have hmem : α₁ ∈ Pc.roots := (Polynomial.mem_roots hPc_ne).mpr <| by
    simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using hα₁
  have hPc_eq : Pc.roots = α₁ ::ₘ Pc.roots.erase α₁ := (Multiset.cons_erase hmem).symm
  let Q : ℂ[X] := ((Pc.roots.erase α₁).map (fun β => Polynomial.X - Polynomial.C β)).prod
  have hfac : Pc = Polynomial.C Pc.leadingCoeff * ((Polynomial.X - Polynomial.C α₁) * Q) := by
    have h0 := hsplits.eq_prod_roots
    rw [hPc_eq] at h0
    simpa [Q] using h0
  have hd_eq : Polynomial.derivative Pc =
      Polynomial.C Pc.leadingCoeff * (Q + (Polynomial.X - Polynomial.C α₁) * Polynomial.derivative Q) := by
    conv_lhs => rw [hfac]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
  have hderiv_map : (Polynomial.derivative P).map (Int.castRingHom ℂ) = Polynomial.derivative Pc := by
    dsimp [Pc]; exact (Polynomial.derivative_map P (Int.castRingHom ℂ)).symm
  have hev : Polynomial.aeval α₁ (Polynomial.derivative P) = Pc.leadingCoeff * Q.eval α₁ := by
    have h1 : Polynomial.aeval α₁ (Polynomial.derivative P) = (Polynomial.derivative Pc).eval α₁ := by
      rw [← hderiv_map, Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [h1, hd_eq]
    simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub]
  rw [hev, norm_mul]
  congr 1
  · have hlc : Pc.leadingCoeff = ((P.leadingCoeff : ℝ) : ℂ) := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; simp
    rw [hlc, Complex.norm_real, Real.norm_eq_abs]
  · dsimp [Q]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, norm_mprod_c, Multiset.map_map]
    simp [Pc]

/-- **Bernik–Sprindžuk Lemma 1**: for any nonzero `P ∈ ℤ[X]` of degree `d ≥ 1` and `x : ℝ`,
there exists a complex root `α₁` of `P` minimizing `‖(x : ℂ) - α‖` among all roots of `P` and
satisfying `‖(x : ℂ) - α₁‖ * ‖P'(α₁)‖ ≤ 2 ^ (d - 1) * |evalR P x|`. -/
theorem exists_closest_root_sprindzuk_ineq {P : ℤ[X]} (hP : P ≠ 0) (hdeg : 1 ≤ P.natDegree)
    (x : ℝ) :
    ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
      (∀ β ∈ (P.map (Int.castRingHom ℂ)).roots, ‖(x : ℂ) - α₁‖ ≤ ‖(x : ℂ) - β‖) ∧
      ‖(x : ℂ) - α₁‖ * ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ≤
        (2 : ℝ) ^ (P.natDegree - 1) * |evalR P x| := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
  have hPc_deg : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hsplits : Pc.Splits := IsAlgClosed.splits Pc
  have hcard : Pc.roots.card = P.natDegree := by
    rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp hsplits
  have hne_roots : Pc.roots ≠ 0 := fun h0 => by
    have : P.natDegree = 0 := by rw [← hcard, h0]; simp
    omega
  obtain ⟨α₁, hα₁_mem, hα₁_min⟩ :=
    Finset.exists_min_image Pc.roots.toFinset (fun β : ℂ => ‖(x : ℂ) - β‖)
      (by
        rcases Multiset.exists_mem_of_ne_zero hne_roots with ⟨β, hβ⟩
        exact ⟨β, Multiset.mem_toFinset.mpr hβ⟩)
  have hα₁_root : Polynomial.aeval α₁ P = 0 := by
    have h1 : Pc.eval α₁ = 0 := (Polynomial.mem_roots hPc_ne).mp (Multiset.mem_toFinset.mp hα₁_mem)
    simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using h1
  have hmin_all : ∀ β ∈ Pc.roots, ‖(x : ℂ) - α₁‖ ≤ ‖(x : ℂ) - β‖ := fun β hβ =>
    hα₁_min β (Multiset.mem_toFinset.mpr hβ)
  have hPc_mem : α₁ ∈ Pc.roots := Multiset.mem_toFinset.mp hα₁_mem
  have hPc_eq : Pc.roots = α₁ ::ₘ Pc.roots.erase α₁ := (Multiset.cons_erase hPc_mem).symm
  have herase_card : (Pc.roots.erase α₁).card = P.natDegree - 1 := by
    have := Multiset.card_erase_add_one hPc_mem; omega
  have heval_prod : |evalR P x| =
      |(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α₁‖ *
        ((Pc.roots.erase α₁).map (fun β => ‖(x : ℂ) - β‖)).prod) := by
    have h1 : Pc.eval (x : ℂ) = ((evalR P x : ℝ) : ℂ) := by
      have h2 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x P
      have h3 : Polynomial.aeval x P = evalR P x := by
        rw [Polynomial.aeval_def, evalR, Polynomial.eval_map]; rfl
      have h4 : Polynomial.aeval (x : ℂ) P = Pc.eval (x : ℂ) := by
        rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
      change Polynomial.eval (x : ℂ) Pc = ((evalR P x : ℝ) : ℂ)
      rw [← h4]
      change Polynomial.aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) x) P = _
      rw [h2, h3]; rfl
    have hnorm_ev : |evalR P x| = ‖Pc.eval (x : ℂ)‖ := by
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have hfac := hsplits.eq_prod_roots
    have hprod : Pc.eval (x : ℂ) =
        Pc.leadingCoeff * (Pc.roots.map (fun β => (x : ℂ) - β)).prod := by
      conv_lhs => rw [hfac]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [hnorm_ev, hprod, norm_mul, norm_mprod_c, Multiset.map_map]
    congr 1
    · have hlc : Pc.leadingCoeff = ((P.leadingCoeff : ℝ) : ℂ) := by
        rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; simp
      rw [hlc, Complex.norm_real, Real.norm_eq_abs]
    · conv_lhs => rw [hPc_eq]
      simp
  have hprod_le : ((Pc.roots.erase α₁).map (fun β => ‖α₁ - β‖)).prod ≤
      (2 : ℝ) ^ (Pc.roots.erase α₁).card *
        ((Pc.roots.erase α₁).map (fun β => ‖(x : ℂ) - β‖)).prod := by
    have hgen : ∀ s : Multiset ℂ, (∀ β ∈ s, ‖α₁ - β‖ ≤ 2 * ‖(x : ℂ) - β‖) →
        (s.map (fun β => ‖α₁ - β‖)).prod ≤
          (2 : ℝ) ^ s.card * (s.map (fun β => ‖(x : ℂ) - β‖)).prod := by
      intro s
      refine Multiset.induction_on s (by simp) fun β t ih hle => ?_
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      have h1 : ‖α₁ - β‖ ≤ 2 * ‖(x : ℂ) - β‖ := hle β (Multiset.mem_cons_self β t)
      have h2 := ih fun γ hγ => hle γ (Multiset.mem_cons_of_mem hγ)
      have hnn : 0 ≤ (t.map (fun γ => ‖α₁ - γ‖)).prod :=
        Multiset.prod_nonneg fun y hy => by
          rcases Multiset.mem_map.mp hy with ⟨γ, _, rfl⟩; exact norm_nonneg _
      calc ‖α₁ - β‖ * (t.map (fun γ => ‖α₁ - γ‖)).prod
          ≤ (2 * ‖(x : ℂ) - β‖) * ((2 : ℝ) ^ t.card * (t.map (fun γ => ‖(x : ℂ) - γ‖)).prod) :=
            mul_le_mul h1 h2 hnn (by positivity)
        _ = 2 * (2 : ℝ) ^ t.card * (‖(x : ℂ) - β‖ * (t.map (fun γ => ‖(x : ℂ) - γ‖)).prod) := by
            ring
    refine hgen (Pc.roots.erase α₁) fun β hβ => ?_
    have hβ_mem : β ∈ Pc.roots := Multiset.mem_of_mem_erase hβ
    have htri : ‖α₁ - β‖ ≤ ‖(x : ℂ) - α₁‖ + ‖(x : ℂ) - β‖ := by
      have : α₁ - β = ((x : ℂ) - β) - ((x : ℂ) - α₁) := by ring
      rw [this]; linarith [norm_sub_le ((x : ℂ) - β) ((x : ℂ) - α₁)]
    linarith [hmin_all β hβ_mem]
  refine ⟨α₁, hα₁_root, hmin_all, ?_⟩
  rw [norm_deriv_at_root_eq_prod hP hα₁_root, heval_prod]
  calc ‖(x : ℂ) - α₁‖ *
          (|(P.leadingCoeff : ℝ)| *
            ((Pc.roots.erase α₁).map (fun β => ‖α₁ - β‖)).prod)
      ≤ ‖(x : ℂ) - α₁‖ *
          (|(P.leadingCoeff : ℝ)| *
            ((2 : ℝ) ^ (Pc.roots.erase α₁).card *
              ((Pc.roots.erase α₁).map (fun β => ‖(x : ℂ) - β‖)).prod)) := by gcongr
    _ = (2 : ℝ) ^ (P.natDegree - 1) *
          (|(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α₁‖ *
            ((Pc.roots.erase α₁).map (fun β => ‖(x : ℂ) - β‖)).prod)) := by
        rw [herase_card]; ring

/-- Immediate distance bound from Bernik–Sprindžuk Lemma 1 when `‖P'(α₁)‖ ≥ m > 0`. -/
lemma norm_sub_root_le_of_deriv_at_root_ge {P : ℤ[X]} (hP : P ≠ 0) (hdeg : 1 ≤ P.natDegree)
    {x m : ℝ} (hm : 0 < m)
    (hge : ∀ α : ℂ, Polynomial.aeval α P = 0 →
      m ≤ ‖Polynomial.aeval α (Polynomial.derivative P)‖) :
    ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
      ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (P.natDegree - 1) * |evalR P x| / m := by
  obtain ⟨α₁, hα₁, _, hineq⟩ := exists_closest_root_sprindzuk_ineq hP hdeg x
  refine ⟨α₁, hα₁, ?_⟩
  rw [le_div_iff₀ hm]
  calc ‖(x : ℂ) - α₁‖ * m
      ≤ ‖(x : ℂ) - α₁‖ * ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ :=
        mul_le_mul_of_nonneg_left (hge α₁ hα₁) (norm_nonneg _)
    _ ≤ (2 : ℝ) ^ (P.natDegree - 1) * |evalR P x| := hineq

/-! ### 3. Sprindžuk essential-domain packing bound -/

/-- **Sprindžuk essential-domain packing lemma**: if a finite family of measurable subsets
`σ i ⊆ [a, b]` is pairwise disjoint on `F`, and each bad subset `E i ⊆ σ i` has relative density
at most `ρ ≥ 0`, then `volume (⋃ i ∈ F, E i) ≤ ENNReal.ofReal (ρ * (b - a))`. -/
theorem measure_biUnion_essential_le {ι : Type*} (F : Finset ι)
    {σ E : ι → Set ℝ} {a b ρ : ℝ} (hρ : 0 ≤ ρ)
    (hσ_sub : ∀ i ∈ F, σ i ⊆ Set.Icc a b)
    (hσ_meas : ∀ i ∈ F, MeasurableSet (σ i))
    (hσ_disj : (F : Set ι).PairwiseDisjoint σ)
    (_hE_sub : ∀ i ∈ F, E i ⊆ σ i)
    (hE_dens : ∀ i ∈ F, volume (E i) ≤ ENNReal.ofReal ρ * volume (σ i)) :
    volume (⋃ i ∈ F, E i) ≤ ENNReal.ofReal (ρ * (b - a)) := by
  calc volume (⋃ i ∈ F, E i)
      ≤ ∑ i ∈ F, volume (E i) := measure_biUnion_finset_le F E
    _ ≤ ∑ i ∈ F, ENNReal.ofReal ρ * volume (σ i) := Finset.sum_le_sum hE_dens
    _ = ENNReal.ofReal ρ * ∑ i ∈ F, volume (σ i) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal ρ * volume (⋃ i ∈ F, σ i) := by
        rw [measure_biUnion_finset hσ_disj hσ_meas]
    _ ≤ ENNReal.ofReal ρ * volume (Set.Icc a b) := by
        gcongr
        exact Set.iUnion₂_subset hσ_sub
    _ = ENNReal.ofReal ρ * ENNReal.ofReal (b - a) := by rw [Real.volume_Icc]
    _ = ENNReal.ofReal (ρ * (b - a)) := (ENNReal.ofReal_mul hρ).symm

/-! ### 4. Small-factor measure bound for reducible exact-degree `n` -/

/-- For any `d ≥ 1`, `H_mult ≥ 1`, `δ > 0`, `η > 0`, and `[a, b] ⊆ [-1/2, 1/2]` with `a < b`,
assuming the `∀ η' > 0` very-small-derivative bound at `d` (only needed when `d ≥ 2`), the
measure of real points `x ∈ [a, b]` admitting a nonzero polynomial `P₁` of degree `≤ d` and
height `≤ H_mult * Q` with `|evalR P₁ x| ≤ Q⁻¹ ^ d * Q⁻¹ ^ δ` is at most `ENNReal.ofReal η` for
all sufficiently large `Q`. -/
theorem measure_small_poly_factor_le (d H_mult : ℕ) (hd : 1 ≤ d) (hHm : 1 ≤ H_mult)
    {a b δ η : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hδ : 0 < δ) (hη : 0 < η)
    (hIH : 2 ≤ d → ∀ {Cε m₀ η' : ℝ}, 0 < Cε → 0 < m₀ → 0 < η' →
      ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys d H).erase 0,
          |evalR P x| ≤ Cε * (H : ℝ)⁻¹ ^ d ∧ |derivR P x| < m₀} ≤
          ENNReal.ofReal η') :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (H_mult * Q)).erase 0,
        |evalR P₁ x| ≤ (Q : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ δ} ≤
        ENNReal.ofReal η := by
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hm₀ : 0 < m₀ := by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  let Cε : ℝ := (H_mult : ℝ) ^ d
  have hCε : 0 < Cε := by
    have : (0 : ℝ) < (H_mult : ℝ) := by exact_mod_cast (by omega : 0 < H_mult)
    positivity
  -- Small-derivative part (`|derivR P₁ x| < m₀`).
  have hsmall_deriv : ∃ Q₁ : ℕ, ∀ Q : ℕ, Q₁ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (H_mult * Q)).erase 0,
        |evalR P₁ x| ≤ Cε * ((H_mult * Q : ℕ) : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀} ≤
        ENNReal.ofReal (η / 2) := by
    by_cases hd2 : 2 ≤ d
    · obtain ⟨H₀, hH₀⟩ := hIH hd2 hCε hm₀ (half_pos hη)
      refine ⟨H₀, fun Q hQ => ?_⟩
      apply hH₀ (H_mult * Q)
      calc H₀ ≤ Q := hQ
        _ = 1 * Q := by ring
        _ ≤ H_mult * Q := Nat.mul_le_mul_right Q hHm
    · have hd1 : d = 1 := by omega
      subst hd1
      obtain ⟨H₀, hH₀⟩ := measure_very_small_deriv_deg_zero 1 (by omega)
        (a := a) (b := b) (m₀ := m₀) hCε
      let A₁ : Finset ℤ := (Finset.Icc (-(Nat.floor m₀ : ℤ)) (Nat.floor m₀ : ℤ)).erase 0
      let M_const : ℝ := (A₁.card : ℝ) *
        (2 * (Nat.ceil (2 * m₀ + Cε) : ℝ) + 1) * (2 * Cε)
      refine ⟨max H₀ (Nat.ceil (M_const / (η / 2)) + 1), fun Q hQ => ?_⟩
      let H : ℕ := H_mult * Q
      have hH_ge_Q : Q ≤ H := by
        calc Q = 1 * Q := by ring
          _ ≤ H_mult * Q := Nat.mul_le_mul_right Q hHm
      have hH_ge_H₀ : H₀ ≤ H := (le_max_left _ _).trans (hQ.trans hH_ge_Q)
      let E0 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 H).erase 0,
        P₁.natDegree = 0 ∧ |evalR P₁ x| ≤ Cε * (H : ℝ)⁻¹ ^ 1 ∧ |derivR P₁ x| < m₀}
      let E1 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 H).erase 0,
        P₁.natDegree = 1 ∧ |evalR P₁ x| ≤ Cε * (H : ℝ)⁻¹ ^ 1 ∧ |derivR P₁ x| < m₀}
      have hsub : {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 H).erase 0,
          |evalR P₁ x| ≤ Cε * (H : ℝ)⁻¹ ^ 1 ∧ |derivR P₁ x| < m₀} ⊆ E0 ∪ E1 := by
        intro x ⟨hx, P₁, hP₁, hPx, hPdx⟩
        have hdeg : P₁.natDegree ≤ 1 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
        have : P₁.natDegree = 0 ∨ P₁.natDegree = 1 := by omega
        rcases this with h | h
        · exact Or.inl ⟨hx, P₁, hP₁, h, hPx, hPdx⟩
        · exact Or.inr ⟨hx, P₁, hP₁, h, hPx, hPdx⟩
      have hE0 : volume E0 = 0 := hH₀ H hH_ge_H₀
      -- For `deg P₁ = 1`, `P₁ = a₁ X + a₀` with `1 ≤ |a₁| < m₀` and `|x + a₀/a₁| ≤ Cε/(|a₁| H)`.
      have hE1 : volume E1 ≤ ENNReal.ofReal (η / 2) := by
        have hH_pos : (0 : ℝ) < (H : ℝ) := by
          have h1 : 1 ≤ H := lt_of_lt_of_le (by omega) ((le_max_right _ _).trans (hQ.trans hH_ge_Q))
          exact_mod_cast h1
        let A₀ (a₁ : ℤ) : Finset ℤ :=
          Finset.Icc (-(Nat.ceil (2 * (|a₁| : ℝ) + Cε) : ℤ))
                     (Nat.ceil (2 * (|a₁| : ℝ) + Cε) : ℤ)
        have hE1_sub : E1 ⊆ ⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
            Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)
                    (-(a₀ : ℝ) / (a₁ : ℝ) + Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|) := by
          intro x ⟨hx, P₁, hP₁, hdeg1, hPx, hPdx⟩
          have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
          let a₁ : ℤ := P₁.coeff 1
          let a₀ : ℤ := P₁.coeff 0
          have ha₁_ne : a₁ ≠ 0 := by
            have := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
            simpa [Polynomial.leadingCoeff, hdeg1, a₁] using this
          have hP₁_eq : P₁ = Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
            ext k
            match k with
            | 0 => simp [a₀]
            | 1 =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
                mul_one, Polynomial.coeff_C_succ, add_zero, a₁]
            | k + 2 =>
              have := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₁.natDegree < k + 2)
              simp only [this, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                show 1 ≠ k + 2 by omega, ↓reduceIte, mul_zero, Polynomial.coeff_C_succ, add_zero]
          have hev : evalR P₁ x = (a₁ : ℝ) * x + (a₀ : ℝ) := by
            simp [evalR, hP₁_eq, Polynomial.eval_add, Polynomial.eval_mul]
          have hdv : derivR P₁ x = (a₁ : ℝ) := by
            simp [derivR, hP₁_eq, Polynomial.derivative_add, Polynomial.derivative_mul]
          have ha₁_lt : |(a₁ : ℝ)| < m₀ := by rwa [hdv] at hPdx
          have ha₁_mem : a₁ ∈ A₁ := by
            refine Finset.mem_erase.mpr ⟨ha₁_ne, Finset.mem_Icc.mpr ?_⟩
            have hna : a₁.natAbs ≤ Nat.floor m₀ := Nat.le_floor <| by
              have : ((a₁.natAbs : ℕ) : ℝ) = |(a₁ : ℝ)| := by
                rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
              rw [this]; exact ha₁_lt.le
            omega
          have hx_abs : |x| ≤ 1 := by
            rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have ha₀_mem : a₀ ∈ A₀ a₁ := by
            refine Finset.mem_Icc.mpr ?_
            have hpx' : |(a₁ : ℝ) * x + (a₀ : ℝ)| ≤ Cε := by
              rw [hev] at hPx
              have hinv1 : (H : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ H))
              have : Cε * (H : ℝ)⁻¹ ^ 1 ≤ Cε * 1 := by gcongr; simpa using hinv1
              linarith
            have ha₀_abs : |(a₀ : ℝ)| ≤ 2 * |(a₁ : ℝ)| + Cε := by
              have h1 : |(a₀ : ℝ)| ≤ |(a₁ : ℝ) * x + (a₀ : ℝ)| + |(a₁ : ℝ) * x| := by
                have := abs_add_le ((a₁ : ℝ) * x + (a₀ : ℝ)) (-((a₁ : ℝ) * x))
                simpa using this
              have h2 : |(a₁ : ℝ) * x| ≤ |(a₁ : ℝ)| := by
                rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx_abs
              linarith [abs_nonneg (a₁ : ℝ)]
            have hna : a₀.natAbs ≤ Nat.ceil (2 * (|a₁| : ℝ) + Cε) := by
              have hcast : ((a₀.natAbs : ℕ) : ℝ) ≤ 2 * (|a₁| : ℝ) + Cε := by
                have : ((a₀.natAbs : ℕ) : ℝ) = |(a₀ : ℝ)| := by
                  rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
                rw [this]; exact_mod_cast ha₀_abs
              exact_mod_cast (hcast.trans (Nat.le_ceil _))
            omega
          have ha₁_pos : 0 < |(a₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast ha₁_ne)
          have hdist : |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)| := by
            rw [hev] at hPx
            have : (a₁ : ℝ) * (x - (-(a₀ : ℝ) / (a₁ : ℝ))) = (a₁ : ℝ) * x + (a₀ : ℝ) := by
              field_simp [show (a₁ : ℝ) ≠ 0 by exact_mod_cast ha₁_ne]; ring
            have hmul : |(a₁ : ℝ)| * |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ Cε * (H : ℝ)⁻¹ := by
              rw [← abs_mul, this]; simpa using hPx
            exact (le_div_iff₀' ha₁_pos).mpr hmul
          refine Set.mem_biUnion ha₁_mem (Set.mem_biUnion ha₀_mem ?_)
          rw [abs_le] at hdist
          exact ⟨by linarith, by linarith⟩
        have hvol_le : volume E1 ≤
            ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|) := by
          calc volume E1
              ≤ volume (⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
                  Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)
                          (-(a₀ : ℝ) / (a₁ : ℝ) + Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)) :=
                measure_mono hE1_sub
            _ ≤ ∑ a₁ ∈ A₁, volume (⋃ a₀ ∈ A₀ a₁,
                  Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)
                          (-(a₀ : ℝ) / (a₁ : ℝ) + Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)) :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ a₁ ∈ A₁, ∑ a₀ ∈ A₀ a₁,
                  volume (Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)
                                  (-(a₀ : ℝ) / (a₁ : ℝ) + Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)) :=
                Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
            _ = ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|) := by
                refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₀ _ => ?_
                rw [Real.volume_Icc]; congr 1; ring
        have hsum_real : ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|) ≤
            ENNReal.ofReal (M_const * (H : ℝ)⁻¹) := by
          have hstep : ∀ a₁ ∈ A₁,
              ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|) ≤
                ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + Cε) : ℝ) + 1) * (2 * Cε) * (H : ℝ)⁻¹) := by
            intro a₁ ha₁
            have ha₁_ne : a₁ ≠ 0 := (Finset.mem_erase.mp ha₁).1
            have ha₁_ge1 : (1 : ℝ) ≤ |(a₁ : ℝ)| := by exact_mod_cast Int.one_le_abs ha₁_ne
            have ha₁_le_m : (|a₁| : ℝ) ≤ m₀ := by
              have hmem := Finset.mem_Icc.mp (Finset.mem_erase.mp ha₁).2
              have hna : a₁.natAbs ≤ Nat.floor m₀ := by omega
              have h1 : (a₁.natAbs : ℝ) ≤ (Nat.floor m₀ : ℝ) := by exact_mod_cast hna
              have h2 : (Nat.floor m₀ : ℝ) ≤ m₀ := Nat.floor_le hm₀.le
              have h3 : (|a₁| : ℝ) = (a₁.natAbs : ℝ) := by
                rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
              linarith
            have hcard0 : ((A₀ a₁).card : ℝ) ≤ 2 * (Nat.ceil (2 * m₀ + Cε) : ℝ) + 1 := by
              have hce : Nat.ceil (2 * (|a₁| : ℝ) + Cε) ≤ Nat.ceil (2 * m₀ + Cε) :=
                Nat.ceil_mono (by linarith)
              have hc_nat : (A₀ a₁).card = 2 * Nat.ceil (2 * (|a₁| : ℝ) + Cε) + 1 := by
                dsimp [A₀]; rw [Int.card_Icc]; omega
              rw [hc_nat]; push_cast; exact_mod_cast (by omega : 2 * Nat.ceil (2 * (|a₁| : ℝ) + Cε) + 1 ≤
                2 * Nat.ceil (2 * m₀ + Cε) + 1)
            calc ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)
                = ((A₀ a₁).card : ℝ≥0∞) * ENNReal.ofReal (2 * Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|) := by simp
              _ ≤ ((A₀ a₁).card : ℝ≥0∞) * ENNReal.ofReal (2 * Cε * (H : ℝ)⁻¹) := by
                  gcongr
                  exact div_le_self (by positivity) ha₁_ge1
              _ = ENNReal.ofReal (((A₀ a₁).card : ℝ) * (2 * Cε * (H : ℝ)⁻¹)) := by
                  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              _ ≤ ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + Cε) : ℝ) + 1) * (2 * Cε) * (H : ℝ)⁻¹) := by
                  apply ENNReal.ofReal_le_ofReal
                  calc ((A₀ a₁).card : ℝ) * (2 * Cε * (H : ℝ)⁻¹)
                      ≤ (2 * (Nat.ceil (2 * m₀ + Cε) : ℝ) + 1) * (2 * Cε * (H : ℝ)⁻¹) := by gcongr
                    _ = (2 * (Nat.ceil (2 * m₀ + Cε) : ℝ) + 1) * (2 * Cε) * (H : ℝ)⁻¹ := by ring
          calc ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * Cε * (H : ℝ)⁻¹ / |(a₁ : ℝ)|)
              ≤ ∑ _a₁ ∈ A₁, ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + Cε) : ℝ) + 1) * (2 * Cε) * (H : ℝ)⁻¹) :=
                Finset.sum_le_sum hstep
            _ = (A₁.card : ℝ≥0∞) *
                  ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + Cε) : ℝ) + 1) * (2 * Cε) * (H : ℝ)⁻¹) := by simp
            _ = ENNReal.ofReal (M_const * (H : ℝ)⁻¹) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; dsimp [M_const]; ring
        refine hvol_le.trans (hsum_real.trans ?_)
        apply ENNReal.ofReal_le_ofReal
        have hH_ge : M_const / (η / 2) ≤ (H : ℝ) := by
          have h1 : Nat.ceil (M_const / (η / 2)) ≤ H :=
            ((by omega : Nat.ceil (M_const / (η / 2)) ≤ Nat.ceil (M_const / (η / 2)) + 1).trans
              (le_max_right _ _)).trans (hQ.trans hH_ge_Q)
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        rw [show M_const * (H : ℝ)⁻¹ = M_const / (H : ℝ) from (div_eq_mul_inv _ _).symm]
        exact (div_le_iff₀ hH_pos).mpr <| by
          have := (div_le_iff₀ (half_pos hη)).mp hH_ge
          linarith
      calc volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 H).erase 0,
              |evalR P₁ x| ≤ Cε * (H : ℝ)⁻¹ ^ 1 ∧ |derivR P₁ x| < m₀}
          ≤ volume (E0 ∪ E1) := measure_mono hsub
        _ ≤ volume E0 + volume E1 := measure_union_le _ _
        _ ≤ 0 + ENNReal.ofReal (η / 2) := add_le_add hE0.le hE1
        _ = ENNReal.ofReal (η / 2) := zero_add _
  -- Large-derivative part (`|derivR P₁ x| ≥ 2 * (b - a)⁻¹`), via `Proposition1.measure_B1_le`.
  obtain ⟨Q₁, hQ₁⟩ := hsmall_deriv
  let K_B1 : ℝ := (4 + 32 * (d : ℝ) * (3 * (H_mult : ℝ)) ^ d) * (b - a)
  have hK_B1_pos : 0 < K_B1 := by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  let K_small : ℝ := 4 * (d : ℝ) ^ 4 * (H_mult : ℝ) * (b - a) ^ 2
  let Q_small : ℕ := Nat.ceil (K_small ^ (1 / δ)) + 2
  let Q_B1 : ℕ := Nat.ceil ((K_B1 / (η / 2)) ^ (1 / δ)) + 2
  refine ⟨max Q₁ (max Q_small Q_B1), fun Q hQ => ?_⟩
  have hQ_ge_Q₁ : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_small : Q_small ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge_B1 : Q_B1 ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let H : ℕ := H_mult * Q
  let ε : ℝ := (Q : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ δ
  have hε_pos : 0 < ε := by positivity
  have hQ_pow_delta_small : K_small * (Q : ℝ)⁻¹ ^ (d - 1) * (Q : ℝ)⁻¹ ^ δ ≤ 1 := by
    have h1 : (Q : ℝ)⁻¹ ^ (d - 1) ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1))
    have h2 : K_small ≤ (Q : ℝ) ^ δ := by
      have hle : K_small ^ (1 / δ) ≤ (Q : ℝ) := by
        have := Nat.le_ceil (K_small ^ (1 / δ))
        have hq : (Nat.ceil (K_small ^ (1 / δ)) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : _ ≤ Q)
        linarith
      calc K_small = (K_small ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by positivity : 0 ≤ K_small), one_div_mul_cancel hδ.ne',
                  Real.rpow_one]
        _ ≤ (Q : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hle hδ.le
    calc K_small * (Q : ℝ)⁻¹ ^ (d - 1) * (Q : ℝ)⁻¹ ^ δ
        ≤ K_small * 1 * (Q : ℝ)⁻¹ ^ δ := by gcongr
      _ = K_small / (Q : ℝ) ^ δ := by rw [mul_one, Real.inv_rpow hQ_pos.le]; ring
      _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hQ_pos δ)).mpr h2
  have hsmall_B1 : 4 * (d : ℝ) ^ 4 * (H : ℝ) * (b - a) ^ 2 * ε ≤ 1 := by
    have hH_cast : (H : ℝ) = (H_mult : ℝ) * (Q : ℝ) := by dsimp [H]; push_cast; rfl
    have hpow : (Q : ℝ) * (Q : ℝ)⁻¹ ^ d = (Q : ℝ)⁻¹ ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rhs; rw [hd1, pow_succ']
      rw [← mul_assoc, mul_inv_cancel₀ hQ_pos.ne', one_mul]
    rw [hH_cast]
    calc 4 * (d : ℝ) ^ 4 * ((H_mult : ℝ) * (Q : ℝ)) * (b - a) ^ 2 *
            ((Q : ℝ)⁻¹ ^ d * (Q : ℝ)⁻¹ ^ δ)
        = K_small * ((Q : ℝ) * (Q : ℝ)⁻¹ ^ d) * (Q : ℝ)⁻¹ ^ δ := by dsimp [K_small]; ring
      _ = K_small * (Q : ℝ)⁻¹ ^ (d - 1) * (Q : ℝ)⁻¹ ^ δ := by rw [hpow]
      _ ≤ 1 := hQ_pow_delta_small
  let S_small := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
    |evalR P₁ x| ≤ Cε * (H : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀}
  let S_large := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
    |evalR P₁ x| ≤ ε ∧ 2 * (b - a)⁻¹ ≤ |derivR P₁ x|}
  have hsub : {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
      |evalR P₁ x| ≤ ε} ⊆ S_small ∪ S_large := by
    intro x ⟨hx, P₁, hP₁, hPx⟩
    by_cases hdv : |derivR P₁ x| < m₀
    · refine Or.inl ⟨hx, P₁, hP₁, ?_, hdv⟩
      have hH_cast : (H : ℝ) = (H_mult : ℝ) * (Q : ℝ) := by dsimp [H]; push_cast; rfl
      have hQinv_delta : (Q : ℝ)⁻¹ ^ δ ≤ 1 :=
        Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)) hδ.le
      have hCe_eq : Cε * (H : ℝ)⁻¹ ^ d = (Q : ℝ)⁻¹ ^ d := by
        rw [hH_cast, mul_inv, mul_pow]; dsimp [Cε]
        have hHm_ne : (H_mult : ℝ) ≠ 0 := by exact_mod_cast (by omega : H_mult ≠ 0)
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hHm_ne, one_pow, one_mul]
      rw [hCe_eq]
      exact hPx.trans (mul_le_of_le_one_right (by positivity) hQinv_delta)
    · exact Or.inr ⟨hx, P₁, hP₁, hPx, le_of_not_gt hdv⟩
  have hvol_large : volume S_large ≤ ENNReal.ofReal (η / 2) := by
    refine (measure_B1_le hd ha hab hb hε_pos hsmall_B1).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h2H1 : ((2 * H + 1 : ℕ) : ℝ) ≤ 3 * (H_mult : ℝ) * (Q : ℝ) := by
      have h1 : (1 : ℝ) ≤ (H_mult : ℝ) * (Q : ℝ) := by
        have : 1 ≤ H_mult * Q := Nat.mul_pos hHm hQ_ge1
        exact_mod_cast this
      have hH_cast : (H : ℝ) = (H_mult : ℝ) * (Q : ℝ) := by dsimp [H]; push_cast; rfl
      push_cast; linarith
    have hpow_le : ((2 * H + 1 : ℕ) : ℝ) ^ d * (Q : ℝ)⁻¹ ^ d ≤ (3 * (H_mult : ℝ)) ^ d := by
      calc ((2 * H + 1 : ℕ) : ℝ) ^ d * (Q : ℝ)⁻¹ ^ d
          ≤ (3 * (H_mult : ℝ) * (Q : ℝ)) ^ d * (Q : ℝ)⁻¹ ^ d := by gcongr
        _ = (3 * (H_mult : ℝ)) ^ d * ((Q : ℝ) * (Q : ℝ)⁻¹) ^ d := by rw [mul_pow, mul_pow]; ring
        _ = (3 * (H_mult : ℝ)) ^ d := by rw [mul_inv_cancel₀ hQ_pos.ne', one_pow, mul_one]
    have hinv_d : (Q : ℝ)⁻¹ ^ d ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1))
    have hQ_delta_le : K_B1 * (Q : ℝ)⁻¹ ^ δ ≤ η / 2 := by
      have hle : (K_B1 / (η / 2)) ^ (1 / δ) ≤ (Q : ℝ) := by
        have := Nat.le_ceil ((K_B1 / (η / 2)) ^ (1 / δ))
        have hq : (Nat.ceil ((K_B1 / (η / 2)) ^ (1 / δ)) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (by omega : _ ≤ Q)
        linarith
      have hpow : K_B1 / (η / 2) ≤ (Q : ℝ) ^ δ := by
        calc K_B1 / (η / 2) = ((K_B1 / (η / 2)) ^ (1 / δ)) ^ δ := by
                rw [← Real.rpow_mul (by positivity : 0 ≤ K_B1 / (η / 2)),
                    one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (Q : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hle hδ.le
      rw [Real.inv_rpow hQ_pos.le]
      rw [show K_B1 * ((Q : ℝ) ^ δ)⁻¹ = K_B1 / (Q : ℝ) ^ δ from div_eq_mul_inv _ _ |>.symm]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos δ)).mpr <| by
        have := (div_le_iff₀ (half_pos hη)).mp hpow
        linarith
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    calc (4 + 32 * (d : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ d) * ε * (b - a)
        = (4 * (Q : ℝ)⁻¹ ^ d + 32 * (d : ℝ) * (((2 * H + 1 : ℕ) : ℝ) ^ d * (Q : ℝ)⁻¹ ^ d)) *
            (b - a) * (Q : ℝ)⁻¹ ^ δ := by dsimp [ε]; ring
      _ ≤ (4 * 1 + 32 * (d : ℝ) * (3 * (H_mult : ℝ)) ^ d) * (b - a) * (Q : ℝ)⁻¹ ^ δ := by
          gcongr
      _ = K_B1 * (Q : ℝ)⁻¹ ^ δ := by dsimp [K_B1]; ring
      _ ≤ η / 2 := hQ_delta_le
  calc volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0, |evalR P₁ x| ≤ ε}
      ≤ volume (S_small ∪ S_large) := measure_mono hsub
    _ ≤ volume S_small + volume S_large := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add (hQ₁ Q hQ_ge_Q₁) hvol_large
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]; congr 1; ring

end ExactOrderAlgebraic.Beresnevich
