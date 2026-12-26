import ChallengeDefs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.Basic.Complex.BigOperators

/-!
# Basic Algebraic Number Theory, Local Counting, and Complex Root Separation

This module establishes the foundational definitions and lemmas from Sections 2.2, 2.3, and 5.1 of
Prince Anand, *Hausdorff Dimension and Exact Approximation Order by Algebraic Numbers*:

1. Existence and uniqueness of the minimal defining integer polynomial `minDefPoly α`, and its
   compatibility with `naiveHeight α`.
2. Real algebraic sets `RealAlgDeg`, `RealAlgDegLe`, and `RealAlgDegLeH`.
3. Lemma 2.4 (Local Counting): uniform upper bounds on `#(A_{≤n}(H) ∩ [a, b])` for `[a, b] ⊆ [-1, 2]`.
4. Global counting and finiteness for algebraic numbers of bounded degree and height.
5. Lemma 2.5 (Complex Root Separation): lower bounds on `‖ξ - β‖` for non-real algebraic `β` via
   `Polynomial.discr` and Landau's inequality `Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`.
-/

open scoped Polynomial BigOperators
open Polynomial

namespace ExactOrderAlgebraic

/-! ## Section 1: Minimal defining integer polynomial and naive height -/

section MinDefPoly

private lemma aeval_map_intCast_rat {α : ℂ} (P : ℤ[X]) :
    Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = Polynomial.aeval α P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

private lemma exists_int_poly_of_rat_poly (f : ℚ[X]) :
    ∃ (d : ℕ) (g : ℤ[X]), 0 < d ∧ g.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * f := by
  let d : ℕ := f.support.prod fun i => (f.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (f.coeff i).den_pos
  have hd_dvd : ∀ i ∈ f.support, (f.coeff i).den ∣ d := fun i hi => Finset.dvd_prod_of_mem _ hi
  let g : ℤ[X] := ∑ i ∈ f.support, Polynomial.monomial i
    ((f.coeff i).num * ((d / (f.coeff i).den : ℕ) : ℤ))
  refine ⟨d, g, hd_pos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  change ((∑ j ∈ f.support, Polynomial.monomial j
    ((f.coeff j).num * ((d / (f.coeff j).den : ℕ) : ℤ))).coeff i : ℚ) = (d : ℚ) * f.coeff i
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
      set q : ℚ := f.coeff i
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have hmul : ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hd_dvd i hi)
      have hnum : (q.num : ℚ) = q * (q.den : ℚ) := by
        have := Rat.num_div_den q
        exact (eq_div_iff hden_ne).mp this.symm |>.symm
      rw [hnum, mul_assoc, mul_comm (q.den : ℚ) _, hmul, mul_comm]
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro h; exact (h hi).elim
  · have hzero : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hzero, mul_zero]
    rw [Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [Polynomial.coeff_monomial, hji]

private lemma isMinimalIntPoly_map_rat_associated_minpoly {α : ℂ} {P : ℤ[X]}
    (hP : IsMinimalIntPoly α P) :
    Associated (P.map (Int.castRingHom ℚ)) (minpoly ℚ α) := by
  obtain ⟨hprim, hirr, hlc, haeval⟩ := hP
  have hPne : P ≠ 0 := fun h => by simp [h] at hlc
  have hQne : P.map (Int.castRingHom ℚ) ≠ 0 :=
    fun h => hPne (Polynomial.map_injective _ Int.cast_injective (by simpa using h))
  have hirrQ : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  have haevalQ : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_map_intCast_rat, haeval]
  have hdvd : minpoly ℚ α ∣ P.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α haevalQ
  have hα : IsAlgebraic ℚ α := ⟨P.map (Int.castRingHom ℚ), hQne, haevalQ⟩
  have hmin_irr : Irreducible (minpoly ℚ α) := minpoly.irreducible (isAlgebraic_iff_isIntegral.mp hα)
  obtain ⟨c, hc⟩ := hdvd
  rcases hirrQ.isUnit_or_isUnit hc with hu | hu
  · exact (hmin_irr.not_isUnit hu).elim
  · exact ⟨hu.unit⁻¹, by
      calc P.map (Int.castRingHom ℚ) * ((hu.unit⁻¹ : ℚ[X]ˣ) : ℚ[X])
          = minpoly ℚ α * (hu.unit : ℚ[X]) * ((hu.unit⁻¹ : ℚ[X]ˣ) : ℚ[X]) := by rw [hc]; rfl
        _ = minpoly ℚ α * ((hu.unit * hu.unit⁻¹ : ℚ[X]ˣ) : ℚ[X]) := by rw [mul_assoc, Units.val_mul]
        _ = minpoly ℚ α := by simp⟩

/-- Every algebraic number `α ∈ ℂ` has a unique minimal defining integer polynomial `P ∈ ℤ[X]`:
primitive, irreducible over `ℤ`, positive leading coefficient, and vanishing at `α`. -/
theorem exists_unique_isMinimalIntPoly {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ∃! P : ℤ[X], IsMinimalIntPoly α P := by
  have hint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hα
  let f : ℚ[X] := minpoly ℚ α
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_irr : Irreducible f := minpoly.irreducible hint
  obtain ⟨d, g, hd_pos, hdg⟩ := exists_int_poly_of_rat_poly f
  have hd_qpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have hg_lc_q : (g.leadingCoeff : ℚ) = (d : ℚ) := by
    have h1 : (g.map (Int.castRingHom ℚ)).leadingCoeff =
        (Polynomial.C (d : ℚ) * f).leadingCoeff := congrArg Polynomial.leadingCoeff hdg
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hf_monic.leadingCoeff, mul_one] at h1
    simpa using h1
  have hg_lc_pos : 0 < g.leadingCoeff := by
    have : (0 : ℚ) < (g.leadingCoeff : ℚ) := by rw [hg_lc_q]; exact hd_qpos
    exact_mod_cast this
  have hg_ne : g ≠ 0 := fun h => by simp [h] at hg_lc_pos
  let P0 : ℤ[X] := g.primPart
  have hP0_prim : P0.IsPrimitive := Polynomial.isPrimitive_primPart g
  have hcont_mul0 : Polynomial.C g.content * P0 = g := (Polynomial.eq_C_content_mul_primPart g).symm
  have hcont_ne : g.content ≠ 0 := by
    intro h0
    have : g = 0 := by rw [← hcont_mul0, h0]; simp
    exact hg_ne this
  obtain ⟨c, hc_pos, P, hP_prim, hcont_mul⟩ :
      ∃ (c : ℤ), 0 < c ∧ ∃ P : ℤ[X], P.IsPrimitive ∧ Polynomial.C c * P = g := by
    rcases lt_or_gt_of_ne hcont_ne with hlt | hgt
    · refine ⟨-g.content, by linarith, -P0, ?_, by rw [map_neg, mul_neg, neg_mul, neg_neg, hcont_mul0]⟩
      intro r hr
      exact hP0_prim r (dvd_neg.mp hr)
    · exact ⟨g.content, hgt, P0, hP0_prim, hcont_mul0⟩
  have hcont_ne' : c ≠ 0 := hc_pos.ne'
  have hP_lc_pos : 0 < P.leadingCoeff := by
    have hlc : c * P.leadingCoeff = g.leadingCoeff := by
      have := congrArg Polynomial.leadingCoeff hcont_mul
      rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at this
    nlinarith
  have hP_aeval : Polynomial.aeval α P = 0 := by
    have hg_aeval : Polynomial.aeval α g = 0 := by
      have : Polynomial.aeval α (g.map (Int.castRingHom ℚ)) = 0 := by
        rw [hdg, map_mul, Polynomial.aeval_C, minpoly.aeval ℚ α, mul_zero]
      rw [aeval_map_intCast_rat] at this
      exact this
    rw [← hcont_mul, map_mul, Polynomial.aeval_C] at hg_aeval
    have hcast_ne : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne'
    exact (mul_eq_zero.mp hg_aeval).resolve_left (by simpa using hcast_ne)
  have hP_map_eq : P.map (Int.castRingHom ℚ) =
      Polynomial.C ((d : ℚ) / (c : ℚ)) * f := by
    have h1 : Polynomial.C (c : ℚ) * (P.map (Int.castRingHom ℚ)) =
        Polynomial.C (d : ℚ) * f := by
      calc Polynomial.C (c : ℚ) * (P.map (Int.castRingHom ℚ))
          = (Polynomial.C c * P).map (Int.castRingHom ℚ) := by simp [Polynomial.map_mul]
        _ = g.map (Int.castRingHom ℚ) := by rw [hcont_mul]
        _ = Polynomial.C (d : ℚ) * f := hdg
    have hqc_ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne'
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hqc_ne)
    rw [h1, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hqc_ne]
  have hP_map_irr : Irreducible (P.map (Int.castRingHom ℚ)) := by
    rw [hP_map_eq]
    have hunit : IsUnit (Polynomial.C ((d : ℚ) / (c : ℚ))) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (div_ne_zero hd_qpos.ne'
        (Int.cast_ne_zero.mpr hcont_ne')))
    exact (associated_unit_mul_left f _ hunit).irreducible_iff.mpr hf_irr
  have hP_irr : Irreducible P :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_prim).mpr hP_map_irr
  refine ⟨P, ⟨hP_prim, hP_irr, hP_lc_pos, hP_aeval⟩, ?_⟩
  intro Q hQ
  have hPass := isMinimalIntPoly_map_rat_associated_minpoly ⟨hP_prim, hP_irr, hP_lc_pos, hP_aeval⟩
  have hQass := isMinimalIntPoly_map_rat_associated_minpoly hQ
  have hQPass_q : Associated (Q.map (Int.castRingHom ℚ)) (P.map (Int.castRingHom ℚ)) :=
    hQass.trans hPass.symm
  obtain ⟨u, hu⟩ := hQPass_q
  have hdvdQP : Q.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := ⟨(u : ℚ[X]), hu.symm⟩
  have hdvdPQ : P.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) :=
    ⟨((u⁻¹ : ℚ[X]ˣ) : ℚ[X]), by
      calc Q.map (Int.castRingHom ℚ)
          = Q.map (Int.castRingHom ℚ) * ((u * u⁻¹ : ℚ[X]ˣ) : ℚ[X]) := by simp
        _ = (Q.map (Int.castRingHom ℚ) * (u : ℚ[X])) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) := by
            rw [Units.val_mul, mul_assoc]
        _ = P.map (Int.castRingHom ℚ) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) := by rw [hu]⟩
  have hdivQP_int : Q ∣ P :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q P hQ.1).mpr hdvdQP
  have hdivPQ_int : P ∣ Q :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P Q hP_prim).mpr hdvdPQ
  have hass_int : Associated Q P := associated_of_dvd_dvd hdivQP_int hdivPQ_int
  obtain ⟨v, hv⟩ := hass_int
  have hv_eq : (v : ℤ[X]) = 1 := by
    obtain ⟨a, ha_unit, ha_eq⟩ := Polynomial.isUnit_iff.mp v.isUnit
    have hlc := congrArg Polynomial.leadingCoeff hv
    rw [← ha_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlc
    have hQlc : 0 < Q.leadingCoeff := hQ.2.2.1
    have hPlc : 0 < P.leadingCoeff := hP_lc_pos
    have ha_pos : 0 < a := by nlinarith
    have ha_one : a = 1 := by
      rcases Int.isUnit_iff.mp ha_unit with h | h
      · exact h
      · linarith
    rw [← ha_eq, ha_one, map_one]
  simpa [hv_eq] using hv

/-- The minimal defining integer polynomial of `α ∈ ℂ` (matching `naiveHeight`). -/
noncomputable def minDefPoly (α : ℂ) : ℤ[X] := by
  classical
  exact if h : ∃ P : ℤ[X], IsMinimalIntPoly α P then h.choose else 0

lemma minDefPoly_spec {α : ℂ} (hα : IsAlgebraic ℚ α) :
    IsMinimalIntPoly α (minDefPoly α) := by
  classical
  have hex : ∃ P : ℤ[X], IsMinimalIntPoly α P := (exists_unique_isMinimalIntPoly hα).exists
  simpa [minDefPoly, hex] using hex.choose_spec

lemma minDefPoly_eq_of_isMinimalIntPoly {α : ℂ} {P : ℤ[X]} (hP : IsMinimalIntPoly α P) :
    minDefPoly α = P := by
  have hQne : P.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h
    have hP0 : P = 0 := Polynomial.map_injective _ Int.cast_injective (by simpa using h)
    have hlc := hP.2.2.1
    simp [hP0] at hlc
  have haevalQ : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_map_intCast_rat, hP.2.2.2]
  have hα : IsAlgebraic ℚ α := ⟨P.map (Int.castRingHom ℚ), hQne, haevalQ⟩
  exact (exists_unique_isMinimalIntPoly hα).unique (minDefPoly_spec hα) hP

lemma natDegree_minDefPoly {α : ℂ} (hα : IsAlgebraic ℚ α) :
    (minDefPoly α).natDegree = (minpoly ℚ α).natDegree := by
  have hspec := minDefPoly_spec hα
  have hass := isMinimalIntPoly_map_rat_associated_minpoly hspec
  obtain ⟨u, hu⟩ := hass
  obtain ⟨q, hq_unit, hq_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hdeg : ((minDefPoly α).map (Int.castRingHom ℚ)).natDegree = (minpoly ℚ α).natDegree := by
    rw [← hu, ← hq_eq, Polynomial.natDegree_mul_C hq_unit.ne_zero]
  rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hdeg

lemma naiveHeight_eq_polyHeight {α : ℂ} (hα : IsAlgebraic ℚ α) :
    naiveHeight α = polyHeight (minDefPoly α) := by
  classical
  have hex : ∃ P : ℤ[X], IsMinimalIntPoly α P := (exists_unique_isMinimalIntPoly hα).exists
  simp [naiveHeight, minDefPoly, hex]

lemma polyHeight_pos_of_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ polyHeight P := by
  have hmem : P.natDegree ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hle : (P.coeff P.natDegree).natAbs ≤ polyHeight P :=
    Finset.le_sup (f := fun j => (P.coeff j).natAbs) hmem
  have hpos : 1 ≤ (P.coeff P.natDegree).natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  exact hpos.trans hle

lemma coeff_natAbs_le_polyHeight (P : ℤ[X]) (j : ℕ) : (P.coeff j).natAbs ≤ polyHeight P := by
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun k => (P.coeff k).natAbs) hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    exact Nat.zero_le _

lemma naiveHeight_pos {α : ℂ} (hα : IsAlgebraic ℚ α) : 1 ≤ naiveHeight α := by
  rw [naiveHeight_eq_polyHeight hα]
  have hspec := minDefPoly_spec hα
  have hne : minDefPoly α ≠ 0 := by
    intro h
    have hlc := hspec.2.2.1
    simp [h] at hlc
  exact polyHeight_pos_of_ne_zero hne

end MinDefPoly

/-! ## Section 2: Real algebraic sets -/

/-- The set `𝔸_n` of real algebraic numbers of exact degree `n`. -/
def RealAlgDeg (n : ℕ) : Set ℝ :=
  {x : ℝ | IsAlgebraic ℚ (x : ℂ) ∧ (minpoly ℚ (x : ℂ)).natDegree = n}

/-- The set `𝔸_{≤n}` of real algebraic numbers of degree at most `n`. -/
def RealAlgDegLe (n : ℕ) : Set ℝ :=
  {x : ℝ | IsAlgebraic ℚ (x : ℂ) ∧ (minpoly ℚ (x : ℂ)).natDegree ≤ n}

/-- The set `𝔸_{≤n}(H)` of real algebraic numbers of degree at most `n` and naive height at most
`H`. -/
def RealAlgDegLeH (n : ℕ) (H : ℝ) : Set ℝ :=
  {x ∈ RealAlgDegLe n | (naiveHeight (x : ℂ) : ℝ) ≤ H}

/-! ## Section 3: Finite sets of bounded integer polynomials -/

section BoundedIntPolys

/-- The finite set of integers in `[-M, M]`. -/
private def intBox (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)

private lemma card_intBox (M : ℕ) : (intBox M).card = 2 * M + 1 := by
  simp [intBox, Int.card_Icc]
  omega

private lemma mem_intBox_iff (M : ℕ) (z : ℤ) : z ∈ intBox M ↔ z.natAbs ≤ M := by
  simp only [intBox, Finset.mem_Icc]
  omega

/-- Construct an integer polynomial of degree at most `n` from its coefficient vector. -/
private noncomputable def polyOfCoeffs (n : ℕ) (a : Fin (n + 1) → ℤ) : ℤ[X] :=
  ∑ i : Fin (n + 1), Polynomial.monomial (i : ℕ) (a i)

private lemma coeff_polyOfCoeffs (n : ℕ) (a : Fin (n + 1) → ℤ) (j : ℕ) :
    (polyOfCoeffs n a).coeff j = if hj : j < n + 1 then a ⟨j, hj⟩ else 0 := by
  simp only [polyOfCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j < n + 1
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hj, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro b _
    have : (b : ℕ) ≠ j := by omega
    simp [this]

private lemma natDegree_polyOfCoeffs_le (n : ℕ) (a : Fin (n + 1) → ℤ) :
    (polyOfCoeffs n a).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_polyOfCoeffs]
  simp [show ¬ j < n + 1 by omega]

private lemma eq_polyOfCoeffs_of_natDegree_le {n : ℕ} {P : ℤ[X]} (hdeg : P.natDegree ≤ n) :
    P = polyOfCoeffs n (fun i => P.coeff i) := by
  ext j
  rw [coeff_polyOfCoeffs]
  by_cases hj : j < n + 1
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The finite set of all nonzero integer polynomials of degree at most `n` and height at most
`M`. -/
private noncomputable def intPolysDegLeH (n M : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset (fun _ : Fin (n + 1) => intBox M)).image (polyOfCoeffs n) |>.erase 0

private lemma mem_intPolysDegLeH_of {n M : ℕ} {P : ℤ[X]} (hPne : P ≠ 0)
    (hdeg : P.natDegree ≤ n) (hh : polyHeight P ≤ M) :
    P ∈ intPolysDegLeH n M := by
  rw [intPolysDegLeH, Finset.mem_erase]
  refine ⟨hPne, Finset.mem_image.mpr ⟨fun i => P.coeff i, ?_, (eq_polyOfCoeffs_of_natDegree_le hdeg).symm⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_intBox_iff]
  exact (coeff_natAbs_le_polyHeight P i).trans hh

private lemma card_intPolysDegLeH_le (n M : ℕ) :
    (intPolysDegLeH n M).card ≤ (2 * M + 1) ^ (n + 1) := by
  calc (intPolysDegLeH n M).card
      ≤ ((Fintype.piFinset (fun _ : Fin (n + 1) => intBox M)).image (polyOfCoeffs n)).card :=
        Finset.card_erase_le
    _ ≤ (Fintype.piFinset (fun _ : Fin (n + 1) => intBox M)).card :=
        Finset.card_image_le
    _ = ∏ _ : Fin (n + 1), (intBox M).card := Fintype.card_piFinset _
    _ = (2 * M + 1) ^ (n + 1) := by simp [card_intBox]

private lemma card_int_in_Icc_real (c R : ℝ) (hR : 0 ≤ R) :
    ((Finset.Icc ⌈c - R⌉ ⌊c + R⌋).card : ℝ) ≤ 1 + 2 * R := by
  rw [Int.card_Icc]
  by_cases hle : ⌈c - R⌉ ≤ ⌊c + R⌋ + 1
  · have hcast : (((⌊c + R⌋ + 1 - ⌈c - R⌉).toNat : ℕ) : ℝ) = ((⌊c + R⌋ + 1 - ⌈c - R⌉ : ℤ) : ℝ) := by
      have : 0 ≤ ⌊c + R⌋ + 1 - ⌈c - R⌉ := by omega
      exact_mod_cast Int.toNat_of_nonneg this
    rw [hcast]
    push_cast
    have hfl : (⌊c + R⌋ : ℝ) ≤ c + R := Int.floor_le _
    have hcl : c - R ≤ (⌈c - R⌉ : ℝ) := Int.le_ceil _
    linarith
  · have : (⌊c + R⌋ + 1 - ⌈c - R⌉).toNat = 0 := by omega
    rw [this]; push_cast; linarith

private lemma sum_j_mul_two_pow_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (2 : ℝ) ^ (j - 1) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    rw [hpow]
    calc ((k : ℝ) + 1) * (2 : ℝ) ^ k + ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (2 : ℝ) ^ (j - 1)
        ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ k + (k : ℝ) * (2 : ℝ) ^ k := add_le_add_right ih _
      _ ≤ ((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k) := by linarith

private lemma aeval_eq_eval_map_real (P : ℤ[X]) (x : ℝ) :
    Polynomial.eval x (P.map (Int.castRingHom ℝ)) =
      (Polynomial.aeval (x : ℂ) P).re := by
  have hcast : ((Polynomial.eval x (P.map (Int.castRingHom ℝ)) : ℝ) : ℂ) =
      Polynomial.aeval (x : ℂ) P := by
    rw [Polynomial.aeval_def, Polynomial.eval_map]
    change (Complex.ofRealHom (Polynomial.eval₂ (Int.castRingHom ℝ) x P)) =
      Polynomial.eval₂ (Int.castRingHom ℂ) (x : ℂ) P
    rw [Polynomial.hom_eval₂]
    rfl
  rw [← hcast]
  simp only [Complex.ofReal_re]

private lemma natAbs_coeff_zero_bound_of_root_in_Icc {n : ℕ} (hn : 1 ≤ n) {a b H : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 2) (hH : 0 ≤ H)
    {P : ℤ[X]} (hdeg : P.natDegree ≤ n) (hh : (polyHeight P : ℝ) ≤ H)
    {x : ℝ} (hx : x ∈ Set.Icc a b) (hroot : Polynomial.eval x (P.map (Int.castRingHom ℝ)) = 0) :
    |(P.coeff 0 : ℝ) + ∑ j ∈ Finset.Icc 1 n, (P.coeff j : ℝ) * ((a + b) / 2) ^ j| ≤
      (n : ℝ) * (2 : ℝ) ^ n * H * (b - a) / 2 := by
  set x0 : ℝ := (a + b) / 2
  set p : ℝ[X] := P.map (Int.castRingHom ℝ)
  have heval_x0 : p.eval x0 = (P.coeff 0 : ℝ) + ∑ j ∈ Finset.Icc 1 n, (P.coeff j : ℝ) * x0 ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hdeg))]
    rw [Finset.sum_range_succ']
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIcc, Finset.sum_image (by intro i _ j _ h; dsimp at h; omega)]
    simp [Polynomial.coeff_map, add_comm]
  rw [← heval_x0]
  by_cases hxeq : x = x0
  · subst hxeq
    rw [hroot, abs_zero]
    have hab : 0 ≤ b - a := by linarith [hx.1, hx.2]
    positivity
  · have hdiff : Differentiable ℝ (fun t => p.eval t) := p.differentiable
    have hx0_le : x0 ≤ b := by dsimp only [x0]; linarith [hx.1, hx.2]
    have ha_le_x0 : a ≤ x0 := by dsimp only [x0]; linarith [hx.1, hx.2]
    obtain ⟨η, hη_mem, hη_eq⟩ : ∃ η ∈ Set.Icc a b,
        p.eval x0 - p.eval x = p.derivative.eval η * (x0 - x) := by
      rcases lt_or_gt_of_ne hxeq with hlt | hgt
      · obtain ⟨η, hη_ioo, hslope⟩ := exists_deriv_eq_slope (fun t => p.eval t) hlt
          hdiff.continuous.continuousOn hdiff.differentiableOn
        refine ⟨η, ⟨by linarith [hx.1, hη_ioo.1], by linarith [hx0_le, hη_ioo.2]⟩, ?_⟩
        rw [Polynomial.deriv] at hslope
        have hne : x0 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        exact ((eq_div_iff hne).mp hslope).symm
      · obtain ⟨η, hη_ioo, hslope⟩ := exists_deriv_eq_slope (fun t => p.eval t) hgt
          hdiff.continuous.continuousOn hdiff.differentiableOn
        refine ⟨η, ⟨by linarith [ha_le_x0, hη_ioo.1], by linarith [hx.2, hη_ioo.2]⟩, ?_⟩
        rw [Polynomial.deriv] at hslope
        have hne : x - x0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        have hmul : p.derivative.eval η * (x - x0) = p.eval x - p.eval x0 :=
          (eq_div_iff hne).mp hslope
        linarith
    have hη_abs : |η| ≤ 2 := abs_le.mpr ⟨by linarith [hη_mem.1], by linarith [hη_mem.2]⟩
    have hx0_sub : |x0 - x| ≤ (b - a) / 2 := abs_le.mpr
      ⟨by dsimp [x0]; linarith [hx.1, hx.2], by dsimp [x0]; linarith [hx.1, hx.2]⟩
    have hderiv_bound : |p.derivative.eval η| ≤ (n : ℝ) * (2 : ℝ) ^ n * H := by
      have hdeg_d : p.derivative.natDegree < n := by
        have h1 : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
        have h2 : p.natDegree ≤ n := Polynomial.natDegree_map_le.trans hdeg
        omega
      rw [Polynomial.eval_eq_sum_range' hdeg_d]
      calc |∑ i ∈ Finset.range n, p.derivative.coeff i * η ^ i|
          ≤ ∑ i ∈ Finset.range n, |p.derivative.coeff i * η ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) * |(P.coeff (i + 1) : ℝ)| * |η| ^ i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Polynomial.coeff_derivative, abs_mul, abs_mul, abs_pow]
            simp only [p, Polynomial.coeff_map, Int.coe_castRingHom]
            have : |((i : ℝ) + 1)| = ((i + 1 : ℕ) : ℝ) := by push_cast; exact abs_of_pos (by positivity)
            rw [this]
            ring
        _ ≤ ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) * H * (2 : ℝ) ^ i := by
            apply Finset.sum_le_sum
            intro i _
            have hcoeff : |(P.coeff (i + 1) : ℝ)| ≤ H := by
              calc |(P.coeff (i + 1) : ℝ)|
                  = ((P.coeff (i + 1)).natAbs : ℝ) := by
                    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                _ ≤ (polyHeight P : ℝ) := Nat.cast_le.mpr (coeff_natAbs_le_polyHeight P (i + 1))
                _ ≤ H := hh
            have hpow : |η| ^ i ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ (abs_nonneg η) hη_abs i
            gcongr
        _ = H * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (2 : ℝ) ^ (j - 1) := by
            have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
              · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
              · rintro ⟨k, hk, rfl⟩; omega
            rw [hIcc, Finset.sum_image (by intro i _ j _ h; dsimp at h; omega), Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp only [Nat.add_sub_cancel]
            ring
        _ ≤ H * ((n : ℝ) * (2 : ℝ) ^ n) := by
            exact mul_le_mul_of_nonneg_left (sum_j_mul_two_pow_le n) hH
        _ = (n : ℝ) * (2 : ℝ) ^ n * H := by ring
    rw [hroot, sub_zero] at hη_eq
    rw [hη_eq, abs_mul]
    calc |p.derivative.eval η| * |x0 - x|
        ≤ ((n : ℝ) * (2 : ℝ) ^ n * H) * ((b - a) / 2) :=
          mul_le_mul hderiv_bound hx0_sub (abs_nonneg _) (by positivity)
      _ = (n : ℝ) * (2 : ℝ) ^ n * H * (b - a) / 2 := by ring

end BoundedIntPolys

/-! ## Section 4: Lemma 2.4 (Local Counting) -/

/-- Explicit constant `C_n := n² · 6ⁿ` in Lemma 2.4 (Local Counting). -/
def localCountConst (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * 6 ^ n

/-- The finite set of nonzero integer polynomials of degree at most `n` and height at most `H`
that admit a real root in `[a, b]`. -/
private noncomputable def localIntPolys (n : ℕ) (a b H : ℝ) : Finset ℤ[X] := by
  classical
  exact (intPolysDegLeH n ⌊H⌋₊).filter fun P =>
    ∃ x ∈ Set.Icc a b, Polynomial.eval x (P.map (Int.castRingHom ℝ)) = 0

private lemma card_localIntPolys_le (n : ℕ) (hn : 1 ≤ n) (a b H : ℝ)
    (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 2) (hH : 1 ≤ H) :
    ((localIntPolys n a b H).card : ℝ) ≤
      (3 * H) ^ n * (1 + (n : ℝ) * (2 : ℝ) ^ n * H * (b - a)) := by
  classical
  set M : ℕ := ⌊H⌋₊
  set R : ℝ := (n : ℝ) * (2 : ℝ) ^ n * H * (b - a) / 2
  set x0 : ℝ := (a + b) / 2
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  have hM_le_H : (M : ℝ) ≤ H := Nat.floor_le (by linarith)
  let tailSet : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => intBox M
  let validCoeffs : Finset (Fin (n + 1) → ℤ) :=
    tailSet.biUnion fun t =>
      let c : ℝ := -(∑ j : Fin n, (t j : ℝ) * x0 ^ ((j : ℕ) + 1))
      (Finset.Icc ⌈c - R⌉ ⌊c + R⌋).image fun a0 => Fin.cons a0 t
  have hsub : localIntPolys n a b H ⊆ validCoeffs.image (polyOfCoeffs n) := by
    intro P hP
    rw [localIntPolys, Finset.mem_filter] at hP
    obtain ⟨hP_mem, x, hx, hroot⟩ := hP
    rw [intPolysDegLeH, Finset.mem_erase] at hP_mem
    obtain ⟨_, hP_img⟩ := hP_mem
    rw [Finset.mem_image] at hP_img
    obtain ⟨a_vec, ha_mem, ha_eq⟩ := hP_img
    rw [Fintype.mem_piFinset] at ha_mem
    refine Finset.mem_image.mpr ⟨a_vec, ?_, ha_eq⟩
    let t : Fin n → ℤ := fun j => a_vec j.succ
    have ht_mem : t ∈ tailSet := by
      rw [Fintype.mem_piFinset]
      intro j
      exact ha_mem j.succ
    refine Finset.mem_biUnion.mpr ⟨t, ht_mem, Finset.mem_image.mpr ⟨a_vec 0, ?_, ?_⟩⟩
    · have hPdeg : P.natDegree ≤ n := by
        rw [← ha_eq]; exact natDegree_polyOfCoeffs_le n a_vec
      have hPh : (polyHeight P : ℝ) ≤ H := by
        have hnat : polyHeight P ≤ M := by
          unfold polyHeight
          apply Finset.sup_le
          intro j _
          rw [← ha_eq, coeff_polyOfCoeffs]
          by_cases hj : j < n + 1
          · simp only [hj, ↓reduceDIte]
            exact (mem_intBox_iff M _).mp (ha_mem ⟨j, hj⟩)
          · simp [hj]
        exact (Nat.cast_le.mpr hnat).trans hM_le_H
      have hbound := natAbs_coeff_zero_bound_of_root_in_Icc hn ha hb (by linarith) hPdeg hPh hx hroot
      have hcoeff_eq : ∀ j (hj : j < n + 1), P.coeff j = a_vec ⟨j, hj⟩ := by
        intro j hj
        rw [← ha_eq, coeff_polyOfCoeffs]
        simp [hj]
      have hsum_eq : ∑ j ∈ Finset.Icc 1 n, (P.coeff j : ℝ) * x0 ^ j =
          ∑ j : Fin n, (t j : ℝ) * x0 ^ ((j : ℕ) + 1) := by
        symm
        apply Finset.sum_bij (fun (j : Fin n) _ => (j : ℕ) + 1)
        · intro j _; rw [Finset.mem_Icc]; omega
        · intro i _ j _ h; exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_Icc] at hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro j _
          have hj_lt : (j : ℕ) + 1 < n + 1 := by omega
          rw [hcoeff_eq ((j : ℕ) + 1) hj_lt]
          rfl
      have h0_eq : P.coeff 0 = a_vec 0 := hcoeff_eq 0 (Nat.zero_lt_succ n)
      rw [h0_eq, hsum_eq] at hbound
      rw [abs_le] at hbound
      rw [Finset.mem_Icc]
      refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩ <;>
        (dsimp only [R, x0] at hbound ⊢; linarith [hbound.1, hbound.2])
    · ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp [t]
  have hcard_le : (localIntPolys n a b H).card ≤ validCoeffs.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hvalid_le : (validCoeffs.card : ℝ) ≤ (tailSet.card : ℝ) * (1 + 2 * R) := by
    calc (validCoeffs.card : ℝ)
        ≤ ((∑ t ∈ tailSet,
            (Finset.Icc ⌈-(∑ j : Fin n, (t j : ℝ) * x0 ^ ((j : ℕ) + 1)) - R⌉
              ⌊-(∑ j : Fin n, (t j : ℝ) * x0 ^ ((j : ℕ) + 1)) + R⌋).card) : ℕ) := by
          exact_mod_cast (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      _ = ∑ t ∈ tailSet,
            ((Finset.Icc ⌈-(∑ j : Fin n, (t j : ℝ) * x0 ^ ((j : ℕ) + 1)) - R⌉
              ⌊-(∑ j : Fin n, (t j : ℝ) * x0 ^ ((j : ℕ) + 1)) + R⌋).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ _t ∈ tailSet, (1 + 2 * R) := by
          apply Finset.sum_le_sum
          intro t _
          exact card_int_in_Icc_real _ R hR_nn
      _ = (tailSet.card : ℝ) * (1 + 2 * R) := by simp; ring
  have htail_le : (tailSet.card : ℝ) ≤ (3 * H) ^ n := by
    have h1 : tailSet.card = (2 * M + 1) ^ n := by
      simp [tailSet, Fintype.card_piFinset, card_intBox]
    rw [h1]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc ((localIntPolys n a b H).card : ℝ)
      ≤ (validCoeffs.card : ℝ) := Nat.cast_le.mpr hcard_le
    _ ≤ (tailSet.card : ℝ) * (1 + 2 * R) := hvalid_le
    _ ≤ (3 * H) ^ n * (1 + 2 * R) := mul_le_mul_of_nonneg_right htail_le (by linarith)
    _ = (3 * H) ^ n * (1 + (n : ℝ) * (2 : ℝ) ^ n * H * (b - a)) := by
        dsimp only [R]; ring

private noncomputable def realRootsFinset (P : ℤ[X]) : Finset ℝ := by
  classical
  exact (P.map (Int.castRingHom ℝ)).roots.toFinset

private lemma realAlgDegLeH_inter_Icc_subset (n : ℕ) (a b H : ℝ) :
    RealAlgDegLeH n H ∩ Set.Icc a b ⊆
      ((localIntPolys n a b H).biUnion realRootsFinset : Set ℝ) := by
  classical
  intro x ⟨⟨⟨hα, hdeg⟩, hh⟩, hx⟩
  rw [Finset.mem_coe, Finset.mem_biUnion]
  let P := minDefPoly (x : ℂ)
  have hspec := minDefPoly_spec hα
  have hPne : P ≠ 0 := by
    intro h; have hlc := hspec.2.2.1; change 0 < P.leadingCoeff at hlc; simp [h] at hlc
  have hPdeg : P.natDegree ≤ n := by
    rw [natDegree_minDefPoly hα]
    exact hdeg
  have hPh : polyHeight P ≤ ⌊H⌋₊ := by
    have h1 : (polyHeight P : ℝ) ≤ H := by
      rw [← naiveHeight_eq_polyHeight hα]
      exact hh
    exact Nat.le_floor h1
  have hroot : Polynomial.eval x (P.map (Int.castRingHom ℝ)) = 0 := by
    rw [aeval_eq_eval_map_real, hspec.2.2.2, Complex.zero_re]
  refine ⟨P, ?_, ?_⟩
  · rw [localIntPolys, Finset.mem_filter]
    exact ⟨mem_intPolysDegLeH_of hPne hPdeg hPh, x, hx, hroot⟩
  · rw [realRootsFinset, Multiset.mem_toFinset, Polynomial.mem_roots]
    · exact hroot
    · exact fun h => hPne (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rw [Polynomial.map_zero]; exact h))

/-- The set `𝔸_{≤n}(H) ∩ [a, b]` is finite for every `n ≥ 1`, `[a, b] ⊆ [-1, 2]`, and `H ≥ 1`. -/
theorem finite_realAlgDegLeH_inter_Icc (n : ℕ) (_hn : 1 ≤ n) (a b H : ℝ)
    (_hab : a ≤ b) (_ha : -1 ≤ a) (_hb : b ≤ 2) (_hH : 1 ≤ H) :
    (RealAlgDegLeH n H ∩ Set.Icc a b).Finite :=
  ((localIntPolys n a b H).biUnion realRootsFinset).finite_toSet.subset
    (realAlgDegLeH_inter_Icc_subset n a b H)

private lemma card_realRootsFinset_le {n : ℕ} {P : ℤ[X]} (hdeg : P.natDegree ≤ n) :
    (realRootsFinset P).card ≤ n := by
  classical
  calc (realRootsFinset P).card
      ≤ (P.map (Int.castRingHom ℝ)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P.map (Int.castRingHom ℝ)).natDegree := Polynomial.card_roots' _
    _ ≤ P.natDegree := Polynomial.natDegree_map_le
    _ ≤ n := hdeg

/-- **Lemma 2.4 (Local Counting)** (manuscript p. 6): for every `n ≥ 1`, every interval
`[a, b] ⊆ [-1, 2]`, and every real `H ≥ 1`,
`#(𝔸_{≤n}(H) ∩ [a, b]) ≤ n² · 6ⁿ · (Hⁿ + Hⁿ⁺¹ · (b - a))`. -/
theorem lemma_2_4_local_counting (n : ℕ) (hn : 1 ≤ n) (a b H : ℝ)
    (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 2) (hH : 1 ≤ H) :
    ((RealAlgDegLeH n H ∩ Set.Icc a b).ncard : ℝ) ≤
      localCountConst n * (H ^ n + H ^ (n + 1) * (b - a)) := by
  classical
  have hsub := realAlgDegLeH_inter_Icc_subset n a b H
  have hncard_le : (RealAlgDegLeH n H ∩ Set.Icc a b).ncard ≤
      ((localIntPolys n a b H).biUnion realRootsFinset).card := by
    calc (RealAlgDegLeH n H ∩ Set.Icc a b).ncard
        ≤ (((localIntPolys n a b H).biUnion realRootsFinset : Set ℝ)).ncard :=
          Set.ncard_le_ncard hsub ((localIntPolys n a b H).biUnion realRootsFinset).finite_toSet
      _ = ((localIntPolys n a b H).biUnion realRootsFinset).card := Set.ncard_coe_finset _
  have hbi_le : ((localIntPolys n a b H).biUnion realRootsFinset).card ≤
      n * (localIntPolys n a b H).card := by
    calc ((localIntPolys n a b H).biUnion realRootsFinset).card
        ≤ ∑ P ∈ localIntPolys n a b H, (realRootsFinset P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ localIntPolys n a b H, n := by
          apply Finset.sum_le_sum
          intro P hP
          rw [localIntPolys, Finset.mem_filter, intPolysDegLeH, Finset.mem_erase] at hP
          obtain ⟨⟨_, hP_img⟩, _⟩ := hP
          rw [Finset.mem_image] at hP_img
          obtain ⟨a_vec, _, ha_eq⟩ := hP_img
          apply card_realRootsFinset_le
          rw [← ha_eq]; exact natDegree_polyOfCoeffs_le n a_vec
      _ = n * (localIntPolys n a b H).card := by simp [mul_comm]
  have hpoly := card_localIntPolys_le n hn a b H hab ha hb hH
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3_le_6 : (3 : ℝ) ^ n ≤ (6 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hHn_nn : 0 ≤ H ^ n := pow_nonneg (by linarith) n
  calc ((RealAlgDegLeH n H ∩ Set.Icc a b).ncard : ℝ)
      ≤ (n : ℝ) * ((localIntPolys n a b H).card : ℝ) := by
        exact_mod_cast hncard_le.trans hbi_le
    _ ≤ (n : ℝ) * ((3 * H) ^ n * (1 + (n : ℝ) * (2 : ℝ) ^ n * H * (b - a))) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (n : ℝ) * (3 : ℝ) ^ n * H ^ n +
        (n : ℝ) ^ 2 * (6 : ℝ) ^ n * (H ^ (n + 1) * (b - a)) := by
        have h36 : (3 : ℝ) ^ n * (2 : ℝ) ^ n = (6 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        rw [mul_pow, pow_succ]
        calc (n : ℝ) * ((3 : ℝ) ^ n * H ^ n * (1 + (n : ℝ) * (2 : ℝ) ^ n * H * (b - a)))
            = (n : ℝ) * (3 : ℝ) ^ n * H ^ n +
              (n : ℝ) ^ 2 * ((3 : ℝ) ^ n * (2 : ℝ) ^ n) * (H ^ n * H * (b - a)) := by ring
          _ = (n : ℝ) * (3 : ℝ) ^ n * H ^ n +
              (n : ℝ) ^ 2 * (6 : ℝ) ^ n * (H ^ n * H * (b - a)) := by rw [h36]
    _ ≤ (n : ℝ) ^ 2 * (6 : ℝ) ^ n * H ^ n +
        (n : ℝ) ^ 2 * (6 : ℝ) ^ n * (H ^ (n + 1) * (b - a)) := by
        have h1 : (n : ℝ) * (3 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * (6 : ℝ) ^ n := by
          have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul this h3_le_6 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_right h1 hHn_nn
        linarith
    _ = localCountConst n * (H ^ n + H ^ (n + 1) * (b - a)) := by
        unfold localCountConst; ring

/-- Corollary to **Lemma 2.4**: when `1 ≤ H * (b - a)`,
`#(𝔸_{≤n}(H) ∩ [a, b]) ≤ 2 · C_n · Hⁿ⁺¹ · (b - a)`. -/
theorem lemma_2_4_cor (n : ℕ) (hn : 1 ≤ n) (a b H : ℝ)
    (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 2) (hH : 1 ≤ H) (hHJ : 1 ≤ H * (b - a)) :
    ((RealAlgDegLeH n H ∩ Set.Icc a b).ncard : ℝ) ≤
      2 * localCountConst n * H ^ (n + 1) * (b - a) := by
  have hbase := lemma_2_4_local_counting n hn a b H hab ha hb hH
  have hHn_nn : 0 ≤ H ^ n := pow_nonneg (by linarith) n
  have hterm : H ^ n ≤ H ^ (n + 1) * (b - a) := by
    rw [pow_succ, mul_assoc]
    exact le_mul_of_one_le_right hHn_nn hHJ
  have hC_nn : 0 ≤ localCountConst n := by unfold localCountConst; positivity
  calc ((RealAlgDegLeH n H ∩ Set.Icc a b).ncard : ℝ)
      ≤ localCountConst n * (H ^ n + H ^ (n + 1) * (b - a)) := hbase
    _ ≤ localCountConst n * (H ^ (n + 1) * (b - a) + H ^ (n + 1) * (b - a)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add_left hterm _) hC_nn
    _ = 2 * localCountConst n * H ^ (n + 1) * (b - a) := by ring

/-! ## Section 5: Global counting and finiteness -/

/-- Only finitely many complex algebraic numbers have degree at most `n` and naive height at most
`H`. -/
theorem finite_algebraicOfDegLe_height_le (n : ℕ) (H : ℝ) :
    {α ∈ AlgebraicOfDegLe n | (naiveHeight α : ℝ) ≤ H}.Finite := by
  classical
  let rootsC : ℤ[X] → Finset ℂ := fun P => (P.map (Int.castRingHom ℂ)).roots.toFinset
  let S : Finset ℂ := (intPolysDegLeH n ⌊H⌋₊).biUnion rootsC
  refine S.finite_toSet.subset ?_
  intro α ⟨⟨hα, hdeg⟩, hh⟩
  rw [Finset.mem_coe, Finset.mem_biUnion]
  let P := minDefPoly α
  have hspec := minDefPoly_spec hα
  have hPne : P ≠ 0 := by
    intro h; have hlc := hspec.2.2.1; change 0 < P.leadingCoeff at hlc; simp [h] at hlc
  have hPdeg : P.natDegree ≤ n := by rw [natDegree_minDefPoly hα]; exact hdeg
  have hPh : polyHeight P ≤ ⌊H⌋₊ := by
    have : (polyHeight P : ℝ) ≤ H := by rw [← naiveHeight_eq_polyHeight hα]; exact hh
    exact Nat.le_floor this
  refine ⟨P, mem_intPolysDegLeH_of hPne hPdeg hPh, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots]
  · change Polynomial.eval α (P.map (Int.castRingHom ℂ)) = 0
    have := hspec.2.2.2
    rw [Polynomial.aeval_def] at this
    simpa [Polynomial.eval_map] using this
  · exact fun h => hPne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by rw [Polynomial.map_zero]; exact h))

/-- Global counting bound (manuscript Section 5.1, p. 17): for every `n ≥ 1` and `H ≥ 1`,
`#𝔸_{≤n}(H) ≤ n · (3H)ⁿ⁺¹`. -/
theorem ncard_realAlgDegLeH_le (n : ℕ) (_hn : 1 ≤ n) (H : ℝ) (hH : 1 ≤ H) :
    ((RealAlgDegLeH n H).ncard : ℝ) ≤ (n : ℝ) * (3 * H) ^ (n + 1) := by
  classical
  set M : ℕ := ⌊H⌋₊
  let S : Finset ℝ := (intPolysDegLeH n M).biUnion realRootsFinset
  have hsub : RealAlgDegLeH n H ⊆ (S : Set ℝ) := by
    intro x ⟨⟨hα, hdeg⟩, hh⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    let P := minDefPoly (x : ℂ)
    have hspec := minDefPoly_spec hα
    have hPne : P ≠ 0 := by
      intro h; have hlc := hspec.2.2.1; change 0 < P.leadingCoeff at hlc; simp [h] at hlc
    have hPdeg : P.natDegree ≤ n := by rw [natDegree_minDefPoly hα]; exact hdeg
    have hPh : polyHeight P ≤ M := by
      have : (polyHeight P : ℝ) ≤ H := by rw [← naiveHeight_eq_polyHeight hα]; exact hh
      exact Nat.le_floor this
    refine ⟨P, mem_intPolysDegLeH_of hPne hPdeg hPh, ?_⟩
    rw [realRootsFinset, Multiset.mem_toFinset, Polynomial.mem_roots]
    · change Polynomial.eval x (P.map (Int.castRingHom ℝ)) = 0
      rw [aeval_eq_eval_map_real, hspec.2.2.2, Complex.zero_re]
    · exact fun h => hPne (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rw [Polynomial.map_zero]; exact h))
  have hncard_le : (RealAlgDegLeH n H).ncard ≤ S.card := by
    calc (RealAlgDegLeH n H).ncard
        ≤ (S : Set ℝ).ncard := Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
  have hS_le : S.card ≤ n * (intPolysDegLeH n M).card := by
    calc S.card
        ≤ ∑ P ∈ intPolysDegLeH n M, (realRootsFinset P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ intPolysDegLeH n M, n := by
          apply Finset.sum_le_sum
          intro P hP
          rw [intPolysDegLeH, Finset.mem_erase] at hP
          obtain ⟨_, hP_img⟩ := hP
          rw [Finset.mem_image] at hP_img
          obtain ⟨a_vec, _, ha_eq⟩ := hP_img
          apply card_realRootsFinset_le
          rw [← ha_eq]; exact natDegree_polyOfCoeffs_le n a_vec
      _ = n * (intPolysDegLeH n M).card := by simp [mul_comm]
  have hcard_polys : (intPolysDegLeH n M).card ≤ (2 * M + 1) ^ (n + 1) :=
    card_intPolysDegLeH_le n M
  have hM_le_H : (M : ℝ) ≤ H := Nat.floor_le (by linarith)
  calc ((RealAlgDegLeH n H).ncard : ℝ)
      ≤ (n : ℝ) * (((2 * M + 1) ^ (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast hncard_le.trans (hS_le.trans (Nat.mul_le_mul_left n hcard_polys))
    _ = (n : ℝ) * (2 * (M : ℝ) + 1) ^ (n + 1) := by push_cast; rfl
    _ ≤ (n : ℝ) * (3 * H) ^ (n + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        linarith

/-! ## Section 6: Lemma 2.5 (Complex Root Separation) -/

/-- Explicit constant `c_0(n) := 2^{-C(n, 2)} · (n + 1)^{-(n - 1)/2}` in Lemma 2.5. -/
noncomputable def complexSepConst (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((Nat.choose n 2 : ℕ) : ℝ)) * ((n : ℝ) + 1) ^ (-(((n : ℝ) - 1) / 2))

lemma complexSepConst_pos (n : ℕ) : 0 < complexSepConst n := by
  unfold complexSepConst
  positivity

private lemma norm_sub_le_two_mul_max (z w : ℂ) :
    ‖z - w‖ ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖ := by
  have hz1 : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hw1 : 1 ≤ max 1 ‖w‖ := le_max_left _ _
  have hz : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
  have hw : ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
  calc ‖z - w‖
      ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    _ ≤ max 1 ‖z‖ * max 1 ‖w‖ + max 1 ‖z‖ * max 1 ‖w‖ := by
        apply add_le_add
        · exact hz.trans (le_mul_of_one_le_right (by linarith) hw1)
        · exact hw.trans (le_mul_of_one_le_left (by linarith) hz1)
    _ = 2 * max 1 ‖z‖ * max 1 ‖w‖ := by ring

private lemma norm_discr_eq_prod_roots {f : ℂ[X]} (hf : 0 < f.degree)
    {d : ℕ} (hd : f.natDegree = d)
    (r : Fin d → ℂ) (hroots : f.roots = Multiset.map r Finset.univ.val) :
    ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * d - 2) *
      ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hres1 := Polynomial.resultant_deriv hf
  have hres2 := Polynomial.resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
    (Polynomial.natDegree_derivative_le f) hsplits
  have heq : (-1 : ℂ) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr =
      f.leadingCoeff ^ (f.natDegree - 1) * (f.roots.map f.derivative.eval).prod :=
    hres1.symm.trans hres2
  have hf_ne : f ≠ 0 := fun h => by simp [h] at hf
  have ha_ne : ‖f.leadingCoeff‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  have hf_factor : f = Polynomial.C f.leadingCoeff * ∏ j : Fin d, (Polynomial.X - Polynomial.C (r j)) := by
    have h1 := hsplits.eq_prod_roots
    rw [hroots, Multiset.map_map] at h1
    simpa [Finset.prod_eq_multiset_prod, Function.comp_def] using h1
  have hderiv_eval : ∀ i : Fin d,
      ‖f.derivative.eval (r i)‖ = ‖f.leadingCoeff‖ * ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
    intro i
    have h1 : f = Polynomial.C f.leadingCoeff *
        ((Polynomial.X - Polynomial.C (r i)) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j))) := by
      conv_lhs => rw [hf_factor]
      congr 1
      exact (Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (r j))
        (Finset.mem_univ i)).symm
    have hder : f.derivative.eval (r i) =
        f.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
      conv_lhs => rw [h1]
      simp [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.eval_prod]
    rw [hder, norm_mul, norm_prod]
  have hnorm_eq := congrArg (fun z : ℂ => ‖z‖) heq
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hd] at hnorm_eq
  have hprod_norm : ‖(f.roots.map f.derivative.eval).prod‖ =
      ‖f.leadingCoeff‖ ^ d * ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
    rw [hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod, norm_prod]
    simp only [Function.comp_def, hderiv_eval, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hprod_norm] at hnorm_eq
  have hpow_eq : ‖f.leadingCoeff‖ ^ (d - 1) * ‖f.leadingCoeff‖ ^ d =
      ‖f.leadingCoeff‖ * ‖f.leadingCoeff‖ ^ (2 * d - 2) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    have hd1 : 1 ≤ d := by
      rw [← hd]
      exact Polynomial.natDegree_pos_iff_degree_pos.mpr hf
    omega
  apply mul_left_cancel₀ ha_ne
  rw [hnorm_eq, ← mul_assoc, hpow_eq, mul_assoc]

private lemma prod_offdiag_bound {d : ℕ} (hd : 2 ≤ d) (r : Fin d → ℂ)
    {i0 i1 : Fin d} (hne : i0 ≠ i1) :
    ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ ≤
      ‖r i0 - r i1‖ ^ 2 *
        (4 : ℝ) ^ (Nat.choose d 2 - 1) *
        (∏ k : Fin d, max 1 ‖r k‖) ^ (2 * d - 2) := by
  let allPairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 ≠ p.2
  let badPairs : Finset (Fin d × Fin d) := {(i0, i1), (i1, i0)}
  let restPairs : Finset (Fin d × Fin d) := allPairs \ badPairs
  have hbad_sub : badPairs ⊆ allPairs := by
    intro p hp
    simp only [badPairs, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp with rfl | rfl
    · exact hne
    · exact hne.symm
  have hprod_eq : ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ =
      ∏ p ∈ allPairs, ‖r p.1 - r p.2‖ := by
    rw [Finset.prod_sigma']
    apply Finset.prod_bij (fun (p : (_ : Fin d) × Fin d) _ => (p.1, p.2))
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at h
      simp [allPairs, Ne.symm h.1]
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      cases h; rfl
    · intro ⟨i, j⟩ h
      simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨⟨i, j⟩, by simp [Ne.symm h], rfl⟩
    · intro ⟨i, j⟩ _; rfl
  rw [hprod_eq]
  have hsplit : ∏ p ∈ allPairs, ‖r p.1 - r p.2‖ =
      (∏ p ∈ badPairs, ‖r p.1 - r p.2‖) * (∏ p ∈ restPairs, ‖r p.1 - r p.2‖) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hbad_sub]
  rw [hsplit]
  have hbad_prod : ∏ p ∈ badPairs, ‖r p.1 - r p.2‖ = ‖r i0 - r i1‖ ^ 2 := by
    have hpair_ne : (i0, i1) ≠ (i1, i0) := fun h => hne (congrArg Prod.fst h)
    simp only [badPairs, Finset.prod_pair hpair_ne]
    rw [norm_sub_rev (r i1) (r i0), sq]
  rw [hbad_prod]
  have hcard_all : allPairs.card = d * (d - 1) := by
    have heq : allPairs = (Finset.univ : Finset (Fin d)).offDiag := by
      ext ⟨i, j⟩; simp [allPairs, Finset.mem_offDiag]
    rw [heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases d with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring_nf; omega
  have hcard_bad : badPairs.card = 2 := by
    have hpair_ne : (i0, i1) ≠ (i1, i0) := fun h => hne (congrArg Prod.fst h)
    simp [badPairs, Finset.card_pair hpair_ne]
  have hcard_rest : restPairs.card = 2 * (Nat.choose d 2 - 1) := by
    have h1 : restPairs.card = allPairs.card - badPairs.card := by
      simp [restPairs, Finset.card_sdiff, Finset.inter_eq_left.mpr hbad_sub]
    rw [h1, hcard_all, hcard_bad]
    have hchoose : 2 * Nat.choose d 2 = d * (d - 1) := by
      have := Nat.choose_two_right d
      have hdvd : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
      omega
    omega
  have hsub_rest : restPairs ⊆ allPairs := Finset.sdiff_subset
  have hone_le_prod_aux : ∀ (U : Finset (Fin d × Fin d)) (f : Fin d × Fin d → ℝ),
      (∀ p ∈ U, 1 ≤ f p) → 1 ≤ ∏ p ∈ U, f p := by
    intro U f hf
    induction U using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have h1 : 1 ≤ f a := hf a (Finset.mem_cons_self _ _)
      have h2 : 1 ≤ ∏ p ∈ s, f p := ih (fun p hp => hf p (Finset.mem_cons_of_mem hp))
      nlinarith
  have hone_le_prod : ∀ S T : Finset (Fin d × Fin d), S ⊆ T →
      ∀ f : Fin d × Fin d → ℝ, (∀ p, 1 ≤ f p) → ∏ p ∈ S, f p ≤ ∏ p ∈ T, f p := by
    intro S T hST f hf
    rw [← Finset.prod_sdiff hST]
    have h1 : 1 ≤ ∏ p ∈ T \ S, f p := hone_le_prod_aux (T \ S) f (fun p _ => hf p)
    have h2 : 0 ≤ ∏ p ∈ S, f p := Finset.prod_nonneg fun p _ => le_trans zero_le_one (hf p)
    nlinarith
  have hprod_le_prod_aux : ∀ (U : Finset (Fin d × Fin d)) (f g : Fin d × Fin d → ℝ),
      (∀ p ∈ U, 0 ≤ f p) → (∀ p ∈ U, f p ≤ g p) → ∏ p ∈ U, f p ≤ ∏ p ∈ U, g p := by
    intro U f g hf hfg
    induction U using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have h1 : 0 ≤ f a := hf a (Finset.mem_cons_self _ _)
      have h2 : f a ≤ g a := hfg a (Finset.mem_cons_self _ _)
      have h3 : 0 ≤ ∏ p ∈ s, f p := Finset.prod_nonneg fun p hp => hf p (Finset.mem_cons_of_mem hp)
      have h4 : ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p :=
        ih (fun p hp => hf p (Finset.mem_cons_of_mem hp)) (fun p hp => hfg p (Finset.mem_cons_of_mem hp))
      exact mul_le_mul h2 h4 h3 (h1.trans h2)
  have hrest_le : ∏ p ∈ restPairs, ‖r p.1 - r p.2‖ ≤
      (4 : ℝ) ^ (Nat.choose d 2 - 1) * (∏ k : Fin d, max 1 ‖r k‖) ^ (2 * d - 2) := by
    calc ∏ p ∈ restPairs, ‖r p.1 - r p.2‖
        ≤ ∏ p ∈ restPairs, (2 * max 1 ‖r p.1‖ * max 1 ‖r p.2‖) :=
          hprod_le_prod_aux restPairs _ _ (fun _ _ => norm_nonneg _)
            (fun p _ => norm_sub_le_two_mul_max (r p.1) (r p.2))
      _ = (2 : ℝ) ^ restPairs.card *
          ((∏ p ∈ restPairs, max 1 ‖r p.1‖) * (∏ p ∈ restPairs, max 1 ‖r p.2‖)) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
      _ ≤ (2 : ℝ) ^ restPairs.card *
          ((∏ p ∈ allPairs, max 1 ‖r p.1‖) * (∏ p ∈ allPairs, max 1 ‖r p.2‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := hone_le_prod restPairs allPairs hsub_rest (fun p => max 1 ‖r p.1‖)
            (fun _ => le_max_left _ _)
          have h2 := hone_le_prod restPairs allPairs hsub_rest (fun p => max 1 ‖r p.2‖)
            (fun _ => le_max_left _ _)
          exact mul_le_mul h1 h2
            (Finset.prod_nonneg fun _ _ => (le_max_left 1 _).trans' zero_le_one)
            (Finset.prod_nonneg fun _ _ => (le_max_left 1 _).trans' zero_le_one)
      _ = (4 : ℝ) ^ (Nat.choose d 2 - 1) * (∏ k : Fin d, max 1 ‖r k‖) ^ (2 * d - 2) := by
          have h24 : (2 : ℝ) ^ restPairs.card = (4 : ℝ) ^ (Nat.choose d 2 - 1) := by
            rw [hcard_rest, pow_mul]; norm_num
          have hfst : ∏ p ∈ allPairs, max 1 ‖r p.1‖ = (∏ k : Fin d, max 1 ‖r k‖) ^ (d - 1) := by
            have hbij : ∏ p ∈ allPairs, max 1 ‖r p.1‖ =
                ∏ i : Fin d, ∏ _j ∈ Finset.univ.erase i, max 1 ‖r i‖ := by
              rw [Finset.prod_sigma']
              apply Finset.prod_bij (fun p _ => (⟨p.1, p.2⟩ : (_ : Fin d) × Fin d))
              · intro ⟨i, j⟩ h
                simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h
                simp [Ne.symm h]
              · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
                cases h; rfl
              · intro ⟨i, j⟩ h
                simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at h
                exact ⟨(i, j), by simp [allPairs, Ne.symm h.1], rfl⟩
              · intro p _; rfl
            rw [hbij]
            simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
          have hsnd : ∏ p ∈ allPairs, max 1 ‖r p.2‖ = (∏ k : Fin d, max 1 ‖r k‖) ^ (d - 1) := by
            have hswap : ∏ p ∈ allPairs, max 1 ‖r p.2‖ = ∏ p ∈ allPairs, max 1 ‖r p.1‖ := by
              apply Finset.prod_bij (fun p _ => (p.2, p.1))
              · intro ⟨i, j⟩ h
                simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
                exact Ne.symm h
              · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h; cases h; rfl
              · intro ⟨i, j⟩ h
                simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h
                exact ⟨(j, i), by simp [allPairs, Ne.symm h], rfl⟩
              · intro p _; rfl
            rw [hswap, hfst]
          rw [h24, hfst, hsnd, ← pow_add]
          congr 2; omega
  calc ‖r i0 - r i1‖ ^ 2 * ∏ p ∈ restPairs, ‖r p.1 - r p.2‖
      ≤ ‖r i0 - r i1‖ ^ 2 *
          ((4 : ℝ) ^ (Nat.choose d 2 - 1) * (∏ k : Fin d, max 1 ‖r k‖) ^ (2 * d - 2)) :=
        mul_le_mul_of_nonneg_left hrest_le (sq_nonneg _)
    _ = ‖r i0 - r i1‖ ^ 2 * (4 : ℝ) ^ (Nat.choose d 2 - 1) *
          (∏ k : Fin d, max 1 ‖r k‖) ^ (2 * d - 2) := by ring

/-- **Lemma 2.5 (Complex Root Separation)** (manuscript p. 7): for every `n ≥ 1`, every non-real
algebraic number `β ∈ ℚ̄ \ ℝ` of degree at most `n`, and every real number `ξ ∈ ℝ`,
`c_0(n) · H(β)^{-(n - 1)} ≤ ‖ξ - β‖`. -/
theorem lemma_2_5_complex_root_sep (n : ℕ) (_hn : 1 ≤ n) (β : ℂ)
    (hβ : β ∈ AlgebraicOfDegLe n) (him : β.im ≠ 0) (ξ : ℝ) :
    complexSepConst n * (naiveHeight β : ℝ) ^ (-((n : ℝ) - 1)) ≤ ‖(ξ : ℂ) - β‖ := by
  obtain ⟨hα, hdeg_le⟩ := hβ
  let P : ℤ[X] := minDefPoly β
  have hspec := minDefPoly_spec hα
  have hPne : P ≠ 0 := by
    intro h; have hlc := hspec.2.2.1; change 0 < P.leadingCoeff at hlc; simp [h] at hlc
  let f : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hf_ne : f ≠ 0 := fun h => hPne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by rw [Polynomial.map_zero]; exact h))
  set d : ℕ := P.natDegree
  have hd_eq_f : f.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hd_le_n : d ≤ n := by
    change (minDefPoly β).natDegree ≤ n
    rw [natDegree_minDefPoly hα]
    exact hdeg_le
  have hβ_root : f.IsRoot β := by
    change Polynomial.eval β (P.map (Int.castRingHom ℂ)) = 0
    have := hspec.2.2.2
    rw [Polynomial.aeval_def] at this
    simpa [Polynomial.eval_map] using this
  have hconj_root : f.IsRoot (starRingEnd ℂ β) := by
    change Polynomial.eval (starRingEnd ℂ β) (P.map (Int.castRingHom ℂ)) = 0
    have h1 : (starRingEnd ℂ) (Polynomial.eval β (P.map (Int.castRingHom ℂ))) =
        Polynomial.eval (starRingEnd ℂ β) (P.map (Int.castRingHom ℂ)) := by
      have hmap : (P.map (Int.castRingHom ℂ)).map (starRingEnd ℂ) =
          P.map (Int.castRingHom ℂ) := by
        rw [Polynomial.map_map]
        congr 1; ext z; simp
      rw [← hmap, Polynomial.eval_map, Polynomial.hom_eval₂]
      simp [Polynomial.eval_map]
    rw [← h1, hβ_root, map_zero]
  have hβ_ne_conj : β ≠ starRingEnd ℂ β := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    exact him (by linarith)
  have hP_sep : (P.map (Int.castRingHom ℚ)).Separable :=
    ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hspec.1).mp hspec.2.1).separable
  have hf_sep : f.Separable := by
    have heq : f = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      simp only [f, Polynomial.map_map]
      congr 1
    rw [heq]
    exact hP_sep.map
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hf_sep
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard_roots : f.roots.card = d := by
    rw [← hd_eq_f]
    exact hsplits.natDegree_eq_card_roots.symm
  -- Index the roots of `f` by `Fin d`
  let rList : List ℂ := f.roots.toList
  have hrList_len : rList.length = d := by
    rw [Multiset.length_toList, hcard_roots]
  let r : Fin d → ℂ := fun i => rList.get (i.cast hrList_len.symm)
  have hroots_eq : f.roots = Multiset.map r Finset.univ.val := by
    have h1 : f.roots = (rList : Multiset ℂ) := (Multiset.coe_toList _).symm
    rw [h1]
    have h2 : rList = (List.finRange d).map r := by
      apply List.ext_getElem
      · simp [hrList_len]
      · intro i hi1 hi2
        simp [r]
    rw [h2, ← Multiset.map_coe]
    rfl
  have hr_inj : Function.Injective r := by
    have hnd : rList.Nodup := by
      rw [← Multiset.coe_nodup, Multiset.coe_toList]
      exact hnodup
    intro i j hij
    exact Fin.ext (by
      have := hnd.get_inj_iff.mp hij
      simpa using congrArg Fin.val this)
  have hβ_mem : β ∈ f.roots := (Polynomial.mem_roots hf_ne).mpr hβ_root
  have hconj_mem : starRingEnd ℂ β ∈ f.roots := (Polynomial.mem_roots hf_ne).mpr hconj_root
  rw [hroots_eq, Multiset.mem_map] at hβ_mem hconj_mem
  obtain ⟨i0, _, hi0⟩ := hβ_mem
  obtain ⟨i1, _, hi1⟩ := hconj_mem
  have hi01_ne : i0 ≠ i1 := by
    intro h
    apply hβ_ne_conj
    calc β = r i0 := hi0.symm
      _ = r i1 := congrArg r h
      _ = starRingEnd ℂ β := hi1
  have hd_ge_2 : 2 ≤ d := by
    have := Fintype.card_le_of_injective (fun b : Bool => if b then i0 else i1) (by
      intro b1 b2 h
      cases b1 <;> cases b2 <;> simp_all)
    simpa using this
  have hf_deg_pos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hdiscr_eq := norm_discr_eq_prod_roots hf_deg_pos hd_eq_f r hroots_eq
  -- Discriminant is a nonzero integer, so `1 ≤ ‖f.discr‖`
  have hdiscr_int : f.discr = (P.discr : ℂ) := by
    have hres_map : Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) =
        ((Polynomial.resultant P P.derivative P.natDegree (P.natDegree - 1) : ℤ) : ℂ) := by
      have hf_der : f.derivative = P.derivative.map (Int.castRingHom ℂ) :=
        Polynomial.derivative_map P _
      rw [hf_der, hd_eq_f]
      exact Polynomial.resultant_map_map (f := P) (g := P.derivative)
        (m := P.natDegree) (n := P.natDegree - 1) (Int.castRingHom ℂ)
    have h1 := Polynomial.resultant_deriv hf_deg_pos
    have hP_deg_pos : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    have h2 := Polynomial.resultant_deriv hP_deg_pos
    rw [h1, h2] at hres_map
    have hlc_map : f.leadingCoeff = (P.leadingCoeff : ℂ) := by
      exact Polynomial.leadingCoeff_map_of_injective Int.cast_injective P
    rw [hd_eq_f, hlc_map] at hres_map
    push_cast at hres_map
    have hmul_ne : ((-1 : ℂ) ^ (d * (d - 1) / 2) * (P.leadingCoeff : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ (by norm_num)
      · exact Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne)
    exact mul_left_cancel₀ hmul_ne (by simpa [mul_assoc, d] using hres_map)
  have hdiscr_ne_zero : f.discr ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hdiscr_eq
    have ha_pos : 0 < ‖f.leadingCoeff‖ ^ (2 * d - 2) :=
      pow_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)) _
    have hprod_pos : 0 < ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
      apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j hj
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hr_inj h.symm))
    linarith [mul_pos ha_pos hprod_pos]
  have hdiscr_ge_one : 1 ≤ ‖f.discr‖ := by
    rw [hdiscr_int]
    have hne : P.discr ≠ 0 := by
      intro h; apply hdiscr_ne_zero; rw [hdiscr_int, h]; simp
    have h1 : 1 ≤ P.discr.natAbs := Int.natAbs_pos.mpr hne
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1
  -- Apply the pair product bound and identify the Mahler measure
  have hmahler_eq : f.mahlerMeasure = ‖f.leadingCoeff‖ * ∏ k : Fin d, max 1 ‖r k‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hroots_eq,
      Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    rfl
  have hprod_bound := prod_offdiag_bound hd_ge_2 r hi01_ne
  have him_norm : ‖r i0 - r i1‖ = 2 * |β.im| := by
    rw [hi0, hi1]
    have hdiff : β - starRingEnd ℂ β = (2 * β.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmain_sq : 1 ≤ (|β.im| * (2 : ℝ) ^ (Nat.choose d 2) * f.mahlerMeasure ^ (d - 1)) ^ 2 := by
    have h1 : 1 ≤ ‖r i0 - r i1‖ ^ 2 * (4 : ℝ) ^ (Nat.choose d 2 - 1) *
        f.mahlerMeasure ^ (2 * d - 2) := by
      calc (1 : ℝ)
          ≤ ‖f.discr‖ := hdiscr_ge_one
        _ = ‖f.leadingCoeff‖ ^ (2 * d - 2) *
              ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := hdiscr_eq
        _ ≤ ‖f.leadingCoeff‖ ^ (2 * d - 2) *
              (‖r i0 - r i1‖ ^ 2 * (4 : ℝ) ^ (Nat.choose d 2 - 1) *
                (∏ k : Fin d, max 1 ‖r k‖) ^ (2 * d - 2)) :=
            mul_le_mul_of_nonneg_left hprod_bound (pow_nonneg (norm_nonneg _) _)
        _ = ‖r i0 - r i1‖ ^ 2 * (4 : ℝ) ^ (Nat.choose d 2 - 1) *
              (‖f.leadingCoeff‖ * ∏ k : Fin d, max 1 ‖r k‖) ^ (2 * d - 2) := by
            rw [mul_pow]; ring
        _ = ‖r i0 - r i1‖ ^ 2 * (4 : ℝ) ^ (Nat.choose d 2 - 1) *
              f.mahlerMeasure ^ (2 * d - 2) := by rw [hmahler_eq]
    rw [him_norm] at h1
    have hchoose_pos : 1 ≤ Nat.choose d 2 := Nat.choose_pos hd_ge_2
    have h4 : (4 : ℝ) * (4 : ℝ) ^ (Nat.choose d 2 - 1) = ((2 : ℝ) ^ (Nat.choose d 2)) ^ 2 := by
      rw [← pow_succ', Nat.sub_add_cancel hchoose_pos, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have hpow_m : f.mahlerMeasure ^ (2 * d - 2) = (f.mahlerMeasure ^ (d - 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    calc (1 : ℝ)
        ≤ (2 * |β.im|) ^ 2 * (4 : ℝ) ^ (Nat.choose d 2 - 1) * f.mahlerMeasure ^ (2 * d - 2) := h1
      _ = |β.im| ^ 2 * (4 * (4 : ℝ) ^ (Nat.choose d 2 - 1)) * f.mahlerMeasure ^ (2 * d - 2) := by
          ring
      _ = |β.im| ^ 2 * ((2 : ℝ) ^ (Nat.choose d 2)) ^ 2 * (f.mahlerMeasure ^ (d - 1)) ^ 2 := by
          rw [h4, hpow_m]
      _ = (|β.im| * (2 : ℝ) ^ (Nat.choose d 2) * f.mahlerMeasure ^ (d - 1)) ^ 2 := by ring
  have hmain : 1 ≤ |β.im| * (2 : ℝ) ^ (Nat.choose d 2) * f.mahlerMeasure ^ (d - 1) := by
    have hnn : 0 ≤ |β.im| * (2 : ℝ) ^ (Nat.choose d 2) * f.mahlerMeasure ^ (d - 1) := by
      have := f.mahlerMeasure_nonneg
      positivity
    nlinarith
  -- Apply Landau's inequality: `M(f) ≤ √(d + 1) * H(β)`
  set H : ℝ := (naiveHeight β : ℝ)
  have hH_ge_1 : 1 ≤ H := by
    dsimp only [H]
    exact_mod_cast naiveHeight_pos hα
  have hlandau : f.mahlerMeasure ≤ Real.sqrt ((d : ℝ) + 1) * H := by
    have hraw := f.mahlerMeasure_le_sqrt_sum_sq_norm_coeff
    have hraw' : f.mahlerMeasure ≤ Real.sqrt (∑ j ∈ Finset.range (f.natDegree + 1), ‖f.coeff j‖ ^ 2) :=
      hraw.trans (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj)))
        (fun _ _ _ => sq_nonneg _)))
    have hsum_le : ∑ j ∈ Finset.range (f.natDegree + 1), ‖f.coeff j‖ ^ 2 ≤
        ((d : ℝ) + 1) * H ^ 2 := by
      rw [hd_eq_f]
      calc ∑ j ∈ Finset.range (d + 1), ‖f.coeff j‖ ^ 2
          ≤ ∑ _j ∈ Finset.range (d + 1), H ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            have hc : ‖f.coeff j‖ ≤ H := by
              have h1 : ‖f.coeff j‖ = ((P.coeff j).natAbs : ℝ) := by
                simp only [f, Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
                rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
              rw [h1]
              have h2 : (P.coeff j).natAbs ≤ naiveHeight β := by
                rw [naiveHeight_eq_polyHeight hα]
                exact coeff_natAbs_le_polyHeight P j
              dsimp only [H]
              exact_mod_cast h2
            exact pow_le_pow_left₀ (norm_nonneg _) hc 2
        _ = ((d : ℝ) + 1) * H ^ 2 := by simp [Finset.sum_const, Finset.card_range]
    calc f.mahlerMeasure
        ≤ Real.sqrt (∑ j ∈ Finset.range (f.natDegree + 1), ‖f.coeff j‖ ^ 2) := hraw'
      _ ≤ Real.sqrt (((d : ℝ) + 1) * H ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt ((d : ℝ) + 1) * H := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have hbound_d : 1 ≤ |β.im| * (2 : ℝ) ^ (Nat.choose d 2) *
      (Real.sqrt ((d : ℝ) + 1)) ^ (d - 1) * H ^ (d - 1) := by
    calc (1 : ℝ)
        ≤ |β.im| * (2 : ℝ) ^ (Nat.choose d 2) * f.mahlerMeasure ^ (d - 1) := hmain
      _ ≤ |β.im| * (2 : ℝ) ^ (Nat.choose d 2) * (Real.sqrt ((d : ℝ) + 1) * H) ^ (d - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ f.mahlerMeasure_nonneg hlandau (d - 1)
      _ = |β.im| * (2 : ℝ) ^ (Nat.choose d 2) *
            (Real.sqrt ((d : ℝ) + 1)) ^ (d - 1) * H ^ (d - 1) := by
          rw [mul_pow]; ring
  have hbound_n : 1 ≤ |β.im| * (2 : ℝ) ^ (Nat.choose n 2) *
      ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * H ^ ((n : ℝ) - 1) := by
    have hsqrt_rpow : (Real.sqrt ((d : ℝ) + 1)) ^ (d - 1) =
        ((d : ℝ) + 1) ^ (((d : ℝ) - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [this]; ring
    have hH_rpow : H ^ (d - 1) = H ^ ((d : ℝ) - 1) := by
      rw [← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hsqrt_rpow, hH_rpow] at hbound_d
    have h2_le : (2 : ℝ) ^ (Nat.choose d 2) ≤ (2 : ℝ) ^ (Nat.choose n 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.choose_le_choose 2 hd_le_n)
    have hdp_le : ((d : ℝ) + 1) ^ (((d : ℝ) - 1) / 2) ≤ ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) := by
      have hd_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hd_le_n
      have hd_sub_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_2
        linarith
      calc ((d : ℝ) + 1) ^ (((d : ℝ) - 1) / 2)
          ≤ ((n : ℝ) + 1) ^ (((d : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) hd_sub_nn
        _ ≤ ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hH_le : H ^ ((d : ℝ) - 1) ≤ H ^ ((n : ℝ) - 1) := by
      have hd_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hd_le_n
      exact Real.rpow_le_rpow_of_exponent_le hH_ge_1 (by linarith)
    calc (1 : ℝ)
        ≤ |β.im| * (2 : ℝ) ^ (Nat.choose d 2) *
            ((d : ℝ) + 1) ^ (((d : ℝ) - 1) / 2) * H ^ ((d : ℝ) - 1) := hbound_d
      _ ≤ |β.im| * (2 : ℝ) ^ (Nat.choose n 2) *
            ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * H ^ ((n : ℝ) - 1) := by
          gcongr
  have hconst_le_im : complexSepConst n * H ^ (-((n : ℝ) - 1)) ≤ |β.im| := by
    unfold complexSepConst
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by positivity), Real.rpow_neg (by linarith),
      Real.rpow_natCast]
    have hden_pos : 0 < (2 : ℝ) ^ (Nat.choose n 2) * ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) *
        H ^ ((n : ℝ) - 1) := by positivity
    rw [show ((2 : ℝ) ^ (Nat.choose n 2))⁻¹ * (((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2))⁻¹ *
        (H ^ ((n : ℝ) - 1))⁻¹ =
        1 / ((2 : ℝ) ^ (Nat.choose n 2) * ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) *
          H ^ ((n : ℝ) - 1)) by ring]
    rw [div_le_iff₀ hden_pos]
    linarith
  have him_le_norm : |β.im| ≤ ‖(ξ : ℂ) - β‖ := by
    calc |β.im|
        = |((ξ : ℂ) - β).im| := by simp
      _ ≤ ‖(ξ : ℂ) - β‖ := Complex.abs_im_le_norm _
  exact hconst_le_im.trans him_le_norm

end ExactOrderAlgebraic
