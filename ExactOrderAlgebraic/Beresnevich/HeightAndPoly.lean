import ChallengeDefs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Polynomial Height and Minimal Integer Polynomials (Beresnevich helper module)

Self-contained lemmas for `polyHeight`, `IsMinimalIntPoly`, `naiveHeight`,
integer shifts, reflections, and rational numbers.
-/

open scoped Polynomial

namespace ExactOrderAlgebraic.Beresnevich

/-! ### Basic properties of `polyHeight` -/

lemma coeff_natAbs_le_polyHeight (P : ℤ[X]) (j : ℕ) :
    (P.coeff j).natAbs ≤ polyHeight P := by
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun i => (P.coeff i).natAbs) hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp

lemma polyHeight_le_iff (P : ℤ[X]) (H : ℕ) :
    polyHeight P ≤ H ↔ ∀ j : ℕ, (P.coeff j).natAbs ≤ H := by
  unfold polyHeight
  rw [Finset.sup_le_iff]
  constructor
  · intro h j
    by_cases hj : j ∈ P.support
    · exact h j hj
    · rw [Polynomial.notMem_support_iff.mp hj]
      simp
  · intro h j _
    exact h j

lemma polyHeight_zero : polyHeight 0 = 0 := by
  simp [polyHeight]

lemma polyHeight_pos_of_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : 0 < polyHeight P := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hlc) (coeff_natAbs_le_polyHeight P P.natDegree)

lemma polyHeight_neg (P : ℤ[X]) : polyHeight (-P) = polyHeight P := by
  apply le_antisymm
  · rw [polyHeight_le_iff]
    intro j
    simpa [Polynomial.coeff_neg] using coeff_natAbs_le_polyHeight P j
  · rw [polyHeight_le_iff]
    intro j
    simpa [Polynomial.coeff_neg] using coeff_natAbs_le_polyHeight (-P) j

lemma polyHeight_primPart_le {P : ℤ[X]} (hP : P ≠ 0) :
    polyHeight P.primPart ≤ polyHeight P := by
  rw [polyHeight_le_iff]
  intro j
  have heq : P = Polynomial.C P.content * P.primPart :=
    Polynomial.eq_C_content_mul_primPart P
  have hcoeff : P.coeff j = P.content * P.primPart.coeff j := by
    conv_lhs => rw [heq]
    rw [Polynomial.coeff_C_mul]
  have hc_ne : P.content ≠ 0 := by
    intro hc
    exact hP (Polynomial.content_eq_zero_iff.mp hc)
  have hc_pos : 0 < P.content.natAbs := Int.natAbs_pos.mpr hc_ne
  calc (P.primPart.coeff j).natAbs
      ≤ P.content.natAbs * (P.primPart.coeff j).natAbs :=
        Nat.le_mul_of_pos_left _ hc_pos
    _ = (P.content * P.primPart.coeff j).natAbs := (Int.natAbs_mul _ _).symm
    _ = (P.coeff j).natAbs := by rw [← hcoeff]
    _ ≤ polyHeight P := coeff_natAbs_le_polyHeight P j

lemma polyHeight_comp_neg_X (P : ℤ[X]) :
    polyHeight (P.comp (-Polynomial.X)) = polyHeight P := by
  have coeff_comp_neg : ∀ (Q : ℤ[X]) (j : ℕ),
      (Q.comp (-Polynomial.X)).coeff j = (-1) ^ j * Q.coeff j := by
    intro Q j
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
    | monomial k a =>
      rw [Polynomial.monomial_comp, neg_pow,
        show Polynomial.C a * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ k) =
          Polynomial.C (a * (-1) ^ k) * Polynomial.X ^ k by
            rw [map_mul, map_pow, map_neg, map_one]; ring,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases h : k = j
      · subst h; simp [mul_comm]
      · simp [h, Ne.symm h]
  apply le_antisymm
  · rw [polyHeight_le_iff]
    intro j
    rw [coeff_comp_neg, Int.natAbs_mul, Int.natAbs_pow,
      show (-1 : ℤ).natAbs = 1 by rfl, one_pow, one_mul]
    exact coeff_natAbs_le_polyHeight P j
  · rw [polyHeight_le_iff]
    intro j
    have h := coeff_natAbs_le_polyHeight (P.comp (-Polynomial.X)) j
    rwa [coeff_comp_neg, Int.natAbs_mul, Int.natAbs_pow,
      show (-1 : ℤ).natAbs = 1 by rfl, one_pow, one_mul] at h

/-- Height bound under integer shift `X ↦ X - k`. -/
lemma polyHeight_comp_X_sub_C_le (P : ℤ[X]) (k : ℤ) :
    polyHeight (P.comp (Polynomial.X - Polynomial.C k)) ≤
      (P.natDegree + 1) * polyHeight P * (1 + k.natAbs) ^ P.natDegree := by
  rw [polyHeight_le_iff]
  intro j
  have hcomp : P.comp (Polynomial.X - Polynomial.C k) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff i) * (Polynomial.X - Polynomial.C k) ^ i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [hcomp, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
      ((Polynomial.C (P.coeff i) * (Polynomial.X - Polynomial.C k) ^ i).coeff j).natAbs ≤
        polyHeight P * (1 + k.natAbs) ^ P.natDegree := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, Int.natAbs_mul]
    have hpow : (Polynomial.X - Polynomial.C k) ^ i =
        ∑ m ∈ Finset.range (i + 1),
          Polynomial.X ^ m * (Polynomial.C (-k)) ^ (i - m) * (i.choose m : ℤ[X]) := by
      rw [sub_eq_add_neg, ← map_neg Polynomial.C k, add_pow]
    rw [hpow, Polynomial.finsetSum_coeff]
    have hcj_bound :
        (∑ m ∈ Finset.range (i + 1),
          ((Polynomial.X : ℤ[X]) ^ m * Polynomial.C (-k) ^ (i - m) * (i.choose m : ℤ[X])).coeff j).natAbs ≤
          (1 + k.natAbs) ^ i := by
      calc (∑ m ∈ Finset.range (i + 1),
            ((Polynomial.X : ℤ[X]) ^ m * Polynomial.C (-k) ^ (i - m) * (i.choose m : ℤ[X])).coeff j).natAbs
          ≤ ∑ m ∈ Finset.range (i + 1),
            (((Polynomial.X : ℤ[X]) ^ m * Polynomial.C (-k) ^ (i - m) * (i.choose m : ℤ[X])).coeff j).natAbs :=
            Int.natAbs_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range (i + 1), i.choose m * k.natAbs ^ (i - m) := by
            apply Finset.sum_le_sum
            intro m _
            rw [show (Polynomial.X : ℤ[X]) ^ m * Polynomial.C (-k) ^ (i - m) * (i.choose m : ℤ[X]) =
                Polynomial.C ((-k) ^ (i - m) * (i.choose m : ℤ)) * Polynomial.X ^ m by
                  simp only [map_mul, map_pow, map_natCast]; ring,
                Polynomial.coeff_C_mul_X_pow]
            split_ifs
            · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast, mul_comm]
            · simp
        _ = (1 + k.natAbs) ^ i := by
            rw [add_pow]
            apply Finset.sum_congr rfl
            intro m _
            simp only [one_pow, mul_comm, Nat.cast_id]
            ring
    calc (P.coeff i).natAbs *
          (∑ m ∈ Finset.range (i + 1),
            ((Polynomial.X : ℤ[X]) ^ m * Polynomial.C (-k) ^ (i - m) * (i.choose m : ℤ[X])).coeff j).natAbs
        ≤ polyHeight P * (1 + k.natAbs) ^ i :=
          Nat.mul_le_mul (coeff_natAbs_le_polyHeight P i) hcj_bound
      _ ≤ polyHeight P * (1 + k.natAbs) ^ P.natDegree :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc (∑ i ∈ Finset.range (P.natDegree + 1),
        (Polynomial.C (P.coeff i) * (Polynomial.X - Polynomial.C k) ^ i).coeff j).natAbs
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
        ((Polynomial.C (P.coeff i) * (Polynomial.X - Polynomial.C k) ^ i).coeff j).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), polyHeight P * (1 + k.natAbs) ^ P.natDegree :=
        Finset.sum_le_sum (f := fun i =>
          ((Polynomial.C (P.coeff i) * (Polynomial.X - Polynomial.C k) ^ i).coeff j).natAbs) hterm
    _ = (P.natDegree + 1) * polyHeight P * (1 + k.natAbs) ^ P.natDegree := by
        simp [mul_assoc]

/-! ### Properties of `IsMinimalIntPoly` and `naiveHeight` -/

lemma isMinimalIntPoly_ne_zero {α : ℂ} {P : ℤ[X]} (hP : IsMinimalIntPoly α P) : P ≠ 0 := by
  intro h0
  have := hP.2.2.1
  simp [h0] at this

lemma isMinimalIntPoly_map_eq_minpoly_mul {α : ℂ} {P : ℤ[X]} (hP : IsMinimalIntPoly α P) :
    P.map (Int.castRingHom ℚ) =
      Polynomial.C (P.leadingCoeff : ℚ) * minpoly ℚ α := by
  have hne : P ≠ 0 := isMinimalIntPoly_ne_zero hP
  have hmap_ne : P.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective)).mpr hne
  have hlc : (P.map (Int.castRingHom ℚ)).leadingCoeff = (P.leadingCoeff : ℚ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    rfl
  have hlc_ne : (P.leadingCoeff : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hP.2.2.1)
  have hmonic_eq : Polynomial.C ((P.leadingCoeff : ℚ)⁻¹) * P.map (Int.castRingHom ℚ) =
      minpoly ℚ α := by
    apply minpoly.unique ℚ α
    · rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hlc, inv_mul_cancel₀ hlc_ne]
    · rw [map_mul, Polynomial.aeval_C, show P.map (Int.castRingHom ℚ) =
          P.map (algebraMap ℤ ℚ) from rfl, Polynomial.aeval_map_algebraMap, hP.2.2.2, mul_zero]
    · intro q hq_monic hq_eval
      have hirr_q : Irreducible (P.map (Int.castRingHom ℚ)) :=
        (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP.1).mp hP.2.1
      have hdiv : minpoly ℚ α ∣ P.map (Int.castRingHom ℚ) := by
        apply minpoly.dvd
        show Polynomial.aeval α (P.map (algebraMap ℤ ℚ)) = 0
        rw [Polynomial.aeval_map_algebraMap, hP.2.2.2]
      have hdiv_q : minpoly ℚ α ∣ q := minpoly.dvd ℚ α hq_eval
      have hdeg_eq : (minpoly ℚ α).natDegree = (P.map (Int.castRingHom ℚ)).natDegree := by
        have hunit : IsUnit (minpoly ℚ α) ∨ Associated (P.map (Int.castRingHom ℚ)) (minpoly ℚ α) :=
          hirr_q.dvd_iff.mp hdiv
        rcases hunit with hu | ha
        · exfalso
          have hpos : 0 < (minpoly ℚ α).natDegree :=
            minpoly.natDegree_pos ⟨Polynomial.C ((P.leadingCoeff : ℚ)⁻¹) * P.map (Int.castRingHom ℚ),
              by rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
                   hlc, inv_mul_cancel₀ hlc_ne],
              by change Polynomial.aeval α (Polynomial.C ((P.leadingCoeff : ℚ)⁻¹) * P.map (Int.castRingHom ℚ)) = 0
                 rw [map_mul, Polynomial.aeval_C, show P.map (Int.castRingHom ℚ) =
                   P.map (algebraMap ℤ ℚ) from rfl, Polynomial.aeval_map_algebraMap, hP.2.2.2, mul_zero]⟩
          have h0 : (minpoly ℚ α).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        · rcases ha with ⟨u, hu⟩
          have hune : (u : ℚ[X]) ≠ 0 := u.ne_zero
          have hudeg : (u : ℚ[X]).natDegree = 0 :=
            Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
          rw [← hu, Polynomial.natDegree_mul hmap_ne hune, hudeg, add_zero]
      have hdeg_le : (minpoly ℚ α).natDegree ≤ q.natDegree :=
        Polynomial.natDegree_le_of_dvd hdiv_q hq_monic.ne_zero
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero (by simp [hlc_ne]) hmap_ne),
        Polynomial.degree_eq_natDegree hq_monic.ne_zero,
        Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)]
      exact_mod_cast (hdeg_eq ▸ hdeg_le)
  calc P.map (Int.castRingHom ℚ)
      = Polynomial.C (P.leadingCoeff : ℚ) *
          (Polynomial.C ((P.leadingCoeff : ℚ)⁻¹) * P.map (Int.castRingHom ℚ)) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]
    _ = Polynomial.C (P.leadingCoeff : ℚ) * minpoly ℚ α := by rw [hmonic_eq]

lemma natDegree_eq_minpoly_of_isMinimalIntPoly {α : ℂ} {P : ℤ[X]} (hP : IsMinimalIntPoly α P) :
    P.natDegree = (minpoly ℚ α).natDegree := by
  have h := isMinimalIntPoly_map_eq_minpoly_mul hP
  have hlc_ne : (P.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hP.2.2.1)
  have h1 : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by
      show (P.leadingCoeff : ℚ) ≠ 0; exact hlc_ne)
  rw [← h1, h, Polynomial.natDegree_C_mul hlc_ne]

lemma isMinimalIntPoly_unique {α : ℂ} {P Q : ℤ[X]}
    (hP : IsMinimalIntPoly α P) (hQ : IsMinimalIntPoly α Q) : P = Q := by
  have hmapP := isMinimalIntPoly_map_eq_minpoly_mul hP
  have hmapQ := isMinimalIntPoly_map_eq_minpoly_mul hQ
  have heqZ : Polynomial.C (Q.leadingCoeff : ℤ) * P = Polynomial.C (P.leadingCoeff : ℤ) * Q := by
    have heq : (Polynomial.C (Q.leadingCoeff : ℤ) * P).map (Int.castRingHom ℚ) =
        (Polynomial.C (P.leadingCoeff : ℤ) * Q).map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        hmapP, hmapQ]
      change Polynomial.C (Q.leadingCoeff : ℚ) * (Polynomial.C (P.leadingCoeff : ℚ) * minpoly ℚ α) =
        Polynomial.C (P.leadingCoeff : ℚ) * (Polynomial.C (Q.leadingCoeff : ℚ) * minpoly ℚ α)
      ring
    exact Polynomial.map_injective _ Int.cast_injective heq
  have hcontent : Q.leadingCoeff = P.leadingCoeff := by
    have hc := congr_arg Polynomial.content heqZ
    rw [Polynomial.content_C_mul, Polynomial.content_C_mul,
      Polynomial.isPrimitive_iff_content_eq_one.mp hP.1,
      Polynomial.isPrimitive_iff_content_eq_one.mp hQ.1, mul_one, mul_one] at hc
    have hnormP : normalize P.leadingCoeff = P.leadingCoeff :=
      Int.normalize_of_nonneg (le_of_lt hP.2.2.1)
    have hnormQ : normalize Q.leadingCoeff = Q.leadingCoeff :=
      Int.normalize_of_nonneg (le_of_lt hQ.2.2.1)
    rw [hnormP, hnormQ] at hc
    exact hc
  rw [hcontent] at heqZ
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (ne_of_gt hP.2.2.1)) heqZ

lemma naiveHeight_eq_polyHeight_of_isMinimalIntPoly {α : ℂ} {P : ℤ[X]}
    (hP : IsMinimalIntPoly α P) : naiveHeight α = polyHeight P := by
  classical
  have hex : ∃ Q : ℤ[X], IsMinimalIntPoly α Q := ⟨P, hP⟩
  unfold naiveHeight
  rw [dite_eq_left hex]
  congr 1
  exact isMinimalIntPoly_unique hex.choose_spec hP

/-- From any nonzero irreducible integer polynomial `P` vanishing at `α`,
normalize to `IsMinimalIntPoly α` without increasing `polyHeight` or changing `natDegree`. -/
lemma isMinimalIntPoly_of_irreducible_eval_zero {α : ℂ} {P : ℤ[X]}
    (hirr : Irreducible P) (heval : Polynomial.aeval α P = 0) :
    ∃ Q : ℤ[X], IsMinimalIntPoly α Q ∧ Q.natDegree = P.natDegree ∧
      polyHeight Q ≤ polyHeight P := by
  have hPne : P ≠ 0 := hirr.ne_zero
  have hprim : P.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨S, hS⟩
    rcases hirr.isUnit_or_isUnit hS with hCr | hSunit
    · exact Polynomial.isUnit_C.mp hCr
    · -- If S is a unit, then P = C r * u, contradicting irreducibility? No, r is a unit?
      -- Wait: a constant polynomial of degree 0 has no root unless it is 0.
      exfalso
      have hdeg0 : P.natDegree = 0 := by
        have h1 : (Polynomial.C r * S).natDegree = 0 := by
          rw [Polynomial.natDegree_C_mul (by
            intro hr0; simp [hr0] at hS; exact hPne hS)]
          exact Polynomial.natDegree_eq_zero_of_isUnit hSunit
        rwa [← hS] at h1
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at heval hPne
      simp only [eq_intCast, map_intCast] at heval
      have h0 : P.coeff 0 = 0 := Int.cast_eq_zero.mp heval
      exact hPne (by simp [h0])
  by_cases hlc : 0 < P.leadingCoeff
  · exact ⟨P, ⟨hprim, hirr, hlc, heval⟩, rfl, le_rfl⟩
  · have hlc_neg : P.leadingCoeff < 0 :=
      lt_of_le_of_ne (le_of_not_gt hlc) (Polynomial.leadingCoeff_ne_zero.mpr hPne)
    refine ⟨-P, ⟨?_, ?_, ?_, ?_⟩, Polynomial.natDegree_neg P, (polyHeight_neg P).le⟩
    · rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      exact Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim r (dvd_neg.mp hr)
    · exact Associated.irreducible ⟨-1, by simp⟩ hirr
    · rw [Polynomial.leadingCoeff_neg]; linarith
    · simp [heval]

/-- Integer translation preserves `IsMinimalIntPoly` and degree, and bounds naive height. -/
lemma isMinimalIntPoly_translate {α : ℂ} {P : ℤ[X]} (k : ℤ)
    (hP : IsMinimalIntPoly α P) :
    IsMinimalIntPoly (α + (k : ℂ)) (P.comp (Polynomial.X - Polynomial.C k)) := by
  let e : ℤ[X] ≃+* ℤ[X] :=
    { toFun := fun Q => Q.comp (Polynomial.X - Polynomial.C k)
      invFun := fun Q => Q.comp (Polynomial.X + Polynomial.C k)
      left_inv := fun Q => by simp [Polynomial.comp_assoc]
      right_inv := fun Q => by simp [Polynomial.comp_assoc]
      map_mul' := fun Q R => by simp [Polynomial.mul_comp]
      map_add' := fun Q R => by simp [Polynomial.add_comp] }
  have hQ_eq : e P = P.comp (Polynomial.X - Polynomial.C k) := rfl
  have hirr : Irreducible (e P) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hP.2.1
  have hprim : (e P).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨S, hS⟩
    have hinv : P = Polynomial.C r * e.symm S := by
      have h1 := congr_arg e.symm hS
      rw [e.symm_apply_apply, map_mul] at h1
      simpa [e, Polynomial.C_comp] using h1
    exact Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP.1 r ⟨e.symm S, hinv⟩
  have hlc : 0 < (e P).leadingCoeff := by
    have hdeg_lin : (Polynomial.X - Polynomial.C k : ℤ[X]).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C k
    have hlc_lin : (Polynomial.X - Polynomial.C k : ℤ[X]).leadingCoeff = 1 :=
      (Polynomial.monic_X_sub_C k).leadingCoeff
    rw [hQ_eq, Polynomial.leadingCoeff_comp (by omega), hlc_lin, one_pow, mul_one]
    exact hP.2.2.1
  have heval : Polynomial.aeval (α + (k : ℂ)) (e P) = 0 := by
    rw [hQ_eq, Polynomial.aeval_comp]
    simp [hP.2.2.2]
  exact ⟨hprim, hirr, hlc, heval⟩

/-- Reflection `α ↦ -α` preserves `IsMinimalIntPoly`, degree, and naive height. -/
lemma isMinimalIntPoly_neg_root {α : ℂ} {P : ℤ[X]} (hP : IsMinimalIntPoly α P) :
    ∃ Q : ℤ[X], IsMinimalIntPoly (-α) Q ∧ Q.natDegree = P.natDegree ∧
      polyHeight Q = polyHeight P := by
  let e : ℤ[X] ≃+* ℤ[X] :=
    { toFun := fun R => R.comp (-Polynomial.X)
      invFun := fun R => R.comp (-Polynomial.X)
      left_inv := fun R => by simp [Polynomial.comp_assoc]
      right_inv := fun R => by simp [Polynomial.comp_assoc]
      map_mul' := fun R S => by simp [Polynomial.mul_comp]
      map_add' := fun R S => by simp [Polynomial.add_comp] }
  have hirr : Irreducible (e P) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hP.2.1
  have heval : Polynomial.aeval (-α) (e P) = 0 := by
    show Polynomial.aeval (-α) (P.comp (-Polynomial.X)) = 0
    rw [Polynomial.aeval_comp]
    simp [hP.2.2.2]
  have hdeg : (e P).natDegree = P.natDegree := by
    show (P.comp (-Polynomial.X)).natDegree = P.natDegree
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  obtain ⟨Q, hQ, hQdeg, hQht⟩ := isMinimalIntPoly_of_irreducible_eval_zero hirr heval
  refine ⟨Q, hQ, hQdeg.trans hdeg, ?_⟩
  have h1 : Q = e P ∨ Q = -(e P) := by
    have hlc_ne : (e P).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    have hprim_e : (e P).IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      rcases hr with ⟨S, hS⟩
      have hinv : P = Polynomial.C r * e.symm S := by
        have h2 := congr_arg e.symm hS
        rw [e.symm_apply_apply, map_mul] at h2
        simpa [e, Polynomial.C_comp] using h2
      exact Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP.1 r ⟨e.symm S, hinv⟩
    by_cases hpos : 0 < (e P).leadingCoeff
    · left; exact isMinimalIntPoly_unique hQ ⟨hprim_e, hirr, hpos, heval⟩
    · right
      have hneg_min : IsMinimalIntPoly (-α) (-(e P)) :=
        ⟨by rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
            intro r hr
            exact Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim_e r (dvd_neg.mp hr),
         Associated.irreducible ⟨-1, by simp⟩ hirr,
         by rw [Polynomial.leadingCoeff_neg]
            linarith [lt_of_le_of_ne (le_of_not_gt hpos) hlc_ne],
         by simp [heval]⟩
      exact isMinimalIntPoly_unique hQ hneg_min
  rcases h1 with rfl | rfl
  · exact polyHeight_comp_neg_X P
  · rw [polyHeight_neg]; exact polyHeight_comp_neg_X P

/-- For any coprime `p : ℤ`, `q : ℕ` with `q ≥ 1`, the linear polynomial `q X - p`
is the minimal integer polynomial of `p / q`. -/
lemma isMinimalIntPoly_rat {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q) :
    IsMinimalIntPoly (((p : ℚ) / (q : ℚ) : ℚ) : ℂ)
      (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) := by
  set P : ℤ[X] := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p with hP_def
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  have hq_ne : (q : ℤ) ≠ 0 := ne_of_gt hq_pos
  have hdeg : P.natDegree = 1 := by
    rw [hP_def, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul hq_ne, Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hq_ne, Polynomial.natDegree_X]
      omega
  have hlc : P.leadingCoeff = (q : ℤ) := by
    rw [hP_def, Polynomial.leadingCoeff_sub_of_degree_lt]
    · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
    · rw [Polynomial.degree_C_mul_X hq_ne]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hprim : P.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hr_q : r ∣ (q : ℤ) := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r P).mp hr 1
      rw [hP_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_of_ne_zero (by omega), sub_zero] at this
      exact this
    have hr_p : r ∣ p := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r P).mp hr 0
      simpa [hP_def, dvd_neg] using this
    have hnat_q : r.natAbs ∣ q := by
      have := Int.natAbs_dvd_natAbs.mpr hr_q
      simpa using this
    have hnat_p : r.natAbs ∣ p.natAbs := Int.natAbs_dvd_natAbs.mpr hr_p
    have h1 : r.natAbs ∣ Nat.gcd p.natAbs q := Nat.dvd_gcd hnat_p hnat_q
    rw [hcop.gcd_eq_one] at h1
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h1)
  have hirr : Irreducible P := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have hdeg_sum : a.natDegree + b.natDegree = 1 := by
        have hane : a ≠ 0 := by intro ha; rw [ha, zero_mul] at hab; rw [hab] at hdeg; simp at hdeg
        have hbne : b ≠ 0 := by intro hb; rw [hb, mul_zero] at hab; rw [hab] at hdeg; simp at hdeg
        rw [← Polynomial.natDegree_mul hane hbne, ← hab, hdeg]
      have ha0_or_hb0 : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
      rcases ha0_or_hb0 with ha0 | hb0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at hab ⊢
        exact Polynomial.isUnit_C.mpr
          (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim (a.coeff 0) ⟨b, hab⟩)
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hab ⊢
        exact Polynomial.isUnit_C.mpr
          (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim (b.coeff 0)
            ⟨a, by rw [hab, mul_comm]⟩)
  have heval : Polynomial.aeval (((p : ℚ) / (q : ℚ) : ℚ) : ℂ) P = 0 := by
    rw [hP_def]
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have hqC : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    change ((q : ℤ) : ℂ) * (((p : ℚ) / (q : ℚ) : ℚ) : ℂ) - ((p : ℤ) : ℂ) = 0
    push_cast
    field_simp [hqC]
    ring
  exact ⟨hprim, hirr, by rw [hlc]; exact hq_pos, heval⟩

lemma naiveHeight_rat_eq {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q) :
    naiveHeight (((p : ℚ) / (q : ℚ) : ℚ) : ℂ) = max p.natAbs q := by
  have hmin := isMinimalIntPoly_rat hq hcop
  rw [naiveHeight_eq_polyHeight_of_isMinimalIntPoly hmin]
  set P : ℤ[X] := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
  have hP0 : P.coeff 0 = -p := by simp [P]
  have hP1 : P.coeff 1 = (q : ℤ) := by
    rw [show P = Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p from rfl,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_of_ne_zero (by omega)]
    simp
  apply le_antisymm
  · rw [polyHeight_le_iff]
    intro j
    match j with
    | 0 => simp [hP0]
    | 1 => simp [hP1]
    | j + 2 =>
      have : P.coeff (j + 2) = 0 := by
        rw [show P = Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p from rfl,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one (by omega),
          Polynomial.coeff_C_of_ne_zero (by omega)]
        simp
      simp [this]
  · apply max_le
    · simpa [hP0] using coeff_natAbs_le_polyHeight P 0
    · simpa [hP1] using coeff_natAbs_le_polyHeight P 1

lemma isAlgebraic_of_isMinimalIntPoly {α : ℂ} {P : ℤ[X]} (hP : IsMinimalIntPoly α P) :
    IsAlgebraic ℚ α := by
  refine ⟨P.map (Int.castRingHom ℚ),
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr (isMinimalIntPoly_ne_zero hP), ?_⟩
  show Polynomial.aeval α (P.map (algebraMap ℤ ℚ)) = 0
  rw [Polynomial.aeval_map_algebraMap, hP.2.2.2]

end ExactOrderAlgebraic.Beresnevich
