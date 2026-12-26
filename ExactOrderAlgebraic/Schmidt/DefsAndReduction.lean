import ChallengeDefs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Basic properties of minimal integer polynomials and reduction to linear forms

This file establishes self-contained basic properties of `IsMinimalIntPoly`, `polyHeight`,
and `naiveHeight` (from `ChallengeDefs`), and reduces Schmidt's theorem on algebraic
approximation (`schmidt_algebraic_approx`) to the linear-form consequence of Schmidt's
Subspace Theorem (`schmidt_linear_form`).
-/

open scoped Polynomial
open Filter Set

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### Self-contained basic properties of `IsMinimalIntPoly`, `polyHeight`, and `naiveHeight` -/

lemma polyHeight_pos_of_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : 0 < polyHeight P := by
  unfold polyHeight
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨j, hj⟩ := hne
  have hcoeff : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hcoeff)
    (Finset.le_sup (f := fun j => (P.coeff j).natAbs) hj)

lemma natAbs_coeff_le_polyHeight (P : ℤ[X]) (j : ℕ) : (P.coeff j).natAbs ≤ polyHeight P := by
  unfold polyHeight
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun j => (P.coeff j).natAbs) hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp

lemma abs_coeff_le_polyHeight_real (P : ℤ[X]) (j : ℕ) :
    |(P.coeff j : ℝ)| ≤ (polyHeight P : ℝ) := by
  have h := natAbs_coeff_le_polyHeight P j
  have h' : ((P.coeff j).natAbs : ℝ) ≤ (polyHeight P : ℝ) := Nat.cast_le.mpr h
  rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at h'

/-- Every algebraic complex number admits a minimal defining polynomial over `ℤ`. -/
lemma exists_isMinimalIntPoly {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ∃ P : ℤ[X], IsMinimalIntPoly α P := by
  classical
  have hq : IsIntegral ℚ α := hα.isIntegral
  set q : ℚ[X] := minpoly ℚ α
  have hq_monic : q.Monic := minpoly.monic hq
  have hq_irred : Irreducible q := minpoly.irreducible hq
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  -- Clear denominators using `q.num` or `IsFractionRing.commonDenom` / `lcm` of denominators
  let den : ℕ := q.support.lcm fun j => (q.coeff j).den
  have hden_pos : 0 < den := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨j, _, hj⟩ := h0
    exact (q.coeff j).den_nz hj
  let P0 : ℤ[X] := ∑ j ∈ q.support,
    Polynomial.C (((den : ℚ) * q.coeff j).num) * Polynomial.X ^ j
  have hP0_map : P0.map (Int.castRingHom ℚ) = Polynomial.C (den : ℚ) * q := by
    ext j
    simp only [P0, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j ∈ q.support
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one, Int.coe_castRingHom]
        have hdvd : (q.coeff j).den ∣ den := Finset.dvd_lcm hj
        have hden_eq : ((den : ℚ) * q.coeff j) = (((den / (q.coeff j).den : ℕ) * (q.coeff j).num : ℤ) : ℚ) := by
          have hqeq : q.coeff j = ((q.coeff j).num : ℚ) / ((q.coeff j).den : ℚ) := (Rat.num_div_den (q.coeff j)).symm
          have hnz : ((q.coeff j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff j).den_nz
          have hmul : (den : ℚ) = ((den / (q.coeff j).den : ℕ) : ℚ) * ((q.coeff j).den : ℚ) := by
            exact_mod_cast (Nat.div_mul_cancel hdvd).symm
          calc (den : ℚ) * q.coeff j
              = (((den / (q.coeff j).den : ℕ) : ℚ) * ((q.coeff j).den : ℚ)) * q.coeff j := by
                  rw [← hmul]
            _ = ((den / (q.coeff j).den : ℕ) : ℚ) * (((q.coeff j).den : ℚ) * q.coeff j) := by ring
            _ = ((den / (q.coeff j).den : ℕ) : ℚ) * ((q.coeff j).num : ℚ) := by
                  congr 1
                  have := congrArg (fun r : ℚ => ((q.coeff j).den : ℚ) * r) hqeq
                  simp at this ⊢
            _ = (((den / (q.coeff j).den : ℕ) * (q.coeff j).num : ℤ) : ℚ) := by push_cast; rfl
        rw [hden_eq, Rat.num_intCast]
      · intro b _ hb
        simp [hb.symm]
      · intro h; exact absurd hj h
    · rw [Polynomial.notMem_support_iff.mp hj, mul_zero, map_sum]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : j ≠ b := fun h => hj (h ▸ hb)
      simp [hne]
  have hP0_ne : P0 ≠ 0 := by
    intro h0
    have : Polynomial.C (den : ℚ) * q = 0 := by rw [← hP0_map, h0, Polynomial.map_zero]
    have hc : Polynomial.C (den : ℚ) ≠ 0 := by
      rw [Polynomial.C_ne_zero]
      exact Nat.cast_ne_zero.mpr hden_pos.ne'
    exact (mul_ne_zero hc hq_ne) this
  -- Divide out the content to make it primitive
  let P1 : ℤ[X] := P0.primPart
  have hP1_prim : P1.IsPrimitive := P0.isPrimitive_primPart
  have hP1_eq : P0 = Polynomial.C P0.content * P1 := (Polynomial.eq_C_content_mul_primPart P0)
  have hcontent_ne : P0.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP0_ne
  -- Fix the sign so leading coefficient is positive
  let P : ℤ[X] := if 0 < P1.leadingCoeff then P1 else -P1
  have hP_prim : P.IsPrimitive := by
    dsimp [P]
    split_ifs
    · exact hP1_prim
    · intro r hr
      exact hP1_prim r (dvd_neg.mp hr)
  have hP_ne : P ≠ 0 := hP_prim.ne_zero
  have hP_lc_pos : 0 < P.leadingCoeff := by
    dsimp [P]
    split_ifs with h
    · exact h
    · rw [Polynomial.leadingCoeff_neg]
      have hne : P1.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP1_prim.ne_zero
      omega
  have hP_map_assoc : Associated (P.map (Int.castRingHom ℚ)) q := by
    have h1 : P0.map (Int.castRingHom ℚ) =
        Polynomial.C (P0.content : ℚ) * P1.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [hP1_eq]
      rw [Polynomial.map_mul, Polynomial.map_C]
      simp
    have h2 : P1.map (Int.castRingHom ℚ) =
        Polynomial.C ((den : ℚ) / (P0.content : ℚ)) * q := by
      have hc_ne : (P0.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcontent_ne
      have hmul_eq : Polynomial.C (P0.content : ℚ)⁻¹ * P0.map (Int.castRingHom ℚ) =
          Polynomial.C (P0.content : ℚ)⁻¹ * (Polynomial.C (den : ℚ) * q) := by
        rw [hP0_map]
      rw [h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul,
        ← mul_assoc, ← map_mul] at hmul_eq
      simpa [div_eq_inv_mul] using hmul_eq
    have hu : IsUnit ((den : ℚ) / (P0.content : ℚ)) :=
      IsUnit.mk0 _ (div_ne_zero (Nat.cast_ne_zero.mpr hden_pos.ne') (Int.cast_ne_zero.mpr hcontent_ne))
    dsimp [P]
    split_ifs
    · rw [h2, mul_comm]
      obtain ⟨u, hu_eq⟩ := Polynomial.isUnit_C.mpr hu
      exact ⟨u⁻¹, by rw [← hu_eq, mul_assoc, Units.mul_inv, mul_one]⟩
    · rw [Polynomial.map_neg, h2]
      have hu' : IsUnit (-((den : ℚ) / (P0.content : ℚ))) := hu.neg
      obtain ⟨u', hu'_eq⟩ := Polynomial.isUnit_C.mpr hu'
      rw [show -(Polynomial.C ((den : ℚ) / (P0.content : ℚ)) * q) =
          q * Polynomial.C (-((den : ℚ) / (P0.content : ℚ))) by
            rw [map_neg, mul_neg, mul_comm]]
      exact ⟨u'⁻¹, by rw [← hu'_eq, mul_assoc, Units.mul_inv, mul_one]⟩
  have hP_map_irred : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (hP_map_assoc.symm.irreducible_iff).mp hq_irred
  have hP_irred : Irreducible P :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mpr hP_map_irred
  have hP_aeval : Polynomial.aeval α P = 0 := by
    have heq : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = Polynomial.aeval α P := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    rw [← heq]
    obtain ⟨u, hu⟩ := hP_map_assoc
    have : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) =
        Polynomial.aeval α q * Polynomial.aeval α ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) := by
      have h' : P.map (Int.castRingHom ℚ) = q * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [h', map_mul]
    rw [this, minpoly.aeval ℚ α, zero_mul]
  exact ⟨P, hP_prim, hP_irred, hP_lc_pos, hP_aeval⟩

lemma isMinimalIntPoly_unique {α : ℂ} {P Q : ℤ[X]}
    (hP : IsMinimalIntPoly α P) (hQ : IsMinimalIntPoly α Q) : P = Q := by
  have hP_ne : P ≠ 0 := hP.1.ne_zero
  have hQ_ne : Q ≠ 0 := hQ.1.ne_zero
  have hP_map_irred : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP.1).mp hP.2.1
  have hQ_map_irred : Irreducible (Q.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQ.1).mp hQ.2.1
  have hP_aeval : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hP.2.2.2
  have hQ_aeval : Polynomial.aeval α (Q.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hQ.2.2.2
  have hP_dvd : minpoly ℚ α ∣ P.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α hP_aeval
  have hQ_dvd : minpoly ℚ α ∣ Q.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α hQ_aeval
  have hα_int : IsIntegral ℚ α := by
    refine ⟨P.map (Int.castRingHom ℚ) * Polynomial.C (P.map (Int.castRingHom ℚ)).leadingCoeff⁻¹,
      ?_, ?_⟩
    · have hlc_ne : (P.map (Int.castRingHom ℚ)).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
        exact Int.cast_ne_zero.mpr hP.2.2.1.ne'
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        mul_inv_cancel₀ hlc_ne]
    · rw [Polynomial.eval₂_mul]
      exact mul_eq_zero_of_left hP_aeval _
  have hm_irred : Irreducible (minpoly ℚ α) := minpoly.irreducible hα_int
  have hPa : Associated (minpoly ℚ α) (P.map (Int.castRingHom ℚ)) :=
    hm_irred.associated_of_dvd hP_map_irred hP_dvd
  have hQa : Associated (minpoly ℚ α) (Q.map (Int.castRingHom ℚ)) :=
    hm_irred.associated_of_dvd hQ_map_irred hQ_dvd
  have hPQ_map : Associated (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) :=
    hPa.symm.trans hQa
  obtain ⟨u, hu⟩ := hPQ_map
  have hP_dvd_Q : P ∣ Q := by
    have hq_dvd : P.map (algebraMap ℤ ℚ) ∣ Q.map (algebraMap ℤ ℚ) := ⟨u, hu.symm⟩
    exact (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hP.1).mpr hq_dvd
  have hQ_dvd_P : Q ∣ P := by
    have hq_dvd : Q.map (algebraMap ℤ ℚ) ∣ P.map (algebraMap ℤ ℚ) :=
      ⟨(u⁻¹ : ℚ[X]ˣ), by
        have h1 : Q.map (algebraMap ℤ ℚ) = P.map (algebraMap ℤ ℚ) * (u : ℚ[X]) := hu.symm
        calc P.map (algebraMap ℤ ℚ)
            = P.map (algebraMap ℤ ℚ) * ((u : ℚ[X]) * (u⁻¹ : ℚ[X]ˣ)) := by simp
          _ = (P.map (algebraMap ℤ ℚ) * (u : ℚ[X])) * (u⁻¹ : ℚ[X]ˣ) := by rw [mul_assoc]
          _ = Q.map (algebraMap ℤ ℚ) * (u⁻¹ : ℚ[X]ˣ) := by rw [h1]⟩
    exact (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hQ.1).mpr hq_dvd
  have hPQ : Associated P Q := associated_of_dvd_dvd hP_dvd_Q hQ_dvd_P
  obtain ⟨v, hv⟩ := hPQ
  have hv_unit : (v : ℤ[X]) = 1 ∨ (v : ℤ[X]) = -1 := by
    have h := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit v.isUnit)
    have hcu : IsUnit ((v : ℤ[X]).coeff 0) := by
      rw [← Polynomial.isUnit_C, ← h]
      exact v.isUnit
    rcases Int.isUnit_iff.mp hcu with h1 | hm1
    · left; rw [h, h1, map_one]
    · right; rw [h, hm1, map_neg, map_one]
  rcases hv_unit with h1 | hm1
  · rw [← hv, h1, mul_one]
  · exfalso
    have hlc : Q.leadingCoeff = -P.leadingCoeff := by
      rw [← hv, hm1, mul_neg, mul_one, Polynomial.leadingCoeff_neg]
    linarith [hP.2.2.1, hQ.2.2.1]

lemma isMinimalIntPoly_natDegree_eq {α : ℂ} {P : ℤ[X]} (hP : IsMinimalIntPoly α P) :
    P.natDegree = (minpoly ℚ α).natDegree := by
  have hP_map_irred : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP.1).mp hP.2.1
  have hP_aeval : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hP.2.2.2
  have hα_int : IsIntegral ℚ α := by
    refine ⟨P.map (Int.castRingHom ℚ) * Polynomial.C (P.map (Int.castRingHom ℚ)).leadingCoeff⁻¹,
      ?_, ?_⟩
    · have hlc_ne : (P.map (Int.castRingHom ℚ)).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
        exact Int.cast_ne_zero.mpr hP.2.2.1.ne'
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        mul_inv_cancel₀ hlc_ne]
    · rw [Polynomial.eval₂_mul]
      exact mul_eq_zero_of_left hP_aeval _
  have hPa : Associated (minpoly ℚ α) (P.map (Int.castRingHom ℚ)) :=
    (minpoly.irreducible hα_int).associated_of_dvd hP_map_irred (minpoly.dvd ℚ α hP_aeval)
  have hdeg : (P.map (Int.castRingHom ℚ)).natDegree = (minpoly ℚ α).natDegree := by
    obtain ⟨u, hu⟩ := hPa
    have hu_deg : (u : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [← hu, Polynomial.natDegree_mul (minpoly.ne_zero hα_int) u.ne_zero, hu_deg, add_zero]
  rw [← hdeg, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]

lemma naiveHeight_eq_polyHeight {α : ℂ} {P : ℤ[X]} (hP : IsMinimalIntPoly α P) :
    naiveHeight α = polyHeight P := by
  classical
  have hex : ∃ Q : ℤ[X], IsMinimalIntPoly α Q := ⟨P, hP⟩
  unfold naiveHeight
  rw [dite_eq_left hex]
  exact congrArg polyHeight (isMinimalIntPoly_unique hex.choose_spec hP)

lemma naiveHeight_pos {α : ℂ} (hα : IsAlgebraic ℚ α) : 0 < naiveHeight α := by
  obtain ⟨P, hP⟩ := exists_isMinimalIntPoly hα
  rw [naiveHeight_eq_polyHeight hP]
  exact polyHeight_pos_of_ne_zero hP.1.ne_zero

/-- Finitely many algebraic numbers of degree `≤ n` have naive height `≤ M`. -/
lemma finite_algebraic_of_height_le (n M : ℕ) :
    {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧ naiveHeight α ≤ M}.Finite := by
  let S : Set ℤ[X] := {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧ polyHeight P ≤ M}
  have hS_fin : S.Finite := by
    let f : (Fin (n + 1) → ℤ) → ℤ[X] :=
      fun c => ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
    let box : Set (Fin (n + 1) → ℤ) :=
      Set.pi Set.univ fun _ => Set.Icc (-(M : ℤ)) (M : ℤ)
    have hbox_fin : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine (hbox_fin.image f).subset ?_
    intro P hP
    refine ⟨fun j => P.coeff j.1, ?_, ?_⟩
    · intro j _
      have h := natAbs_coeff_le_polyHeight P j.1
      have hle : (P.coeff j.1).natAbs ≤ M := h.trans hP.2.2
      have habs : |P.coeff j.1| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_le.mpr hle
      exact abs_le.mp habs
    · ext k
      simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k ≤ n
      · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
        · simp
        · intro b _ hb
          have : k ≠ b.1 := fun h => hb (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.2.1 (lt_of_not_ge hk))]
        apply Finset.sum_eq_zero
        intro b _
        have : k ≠ b.1 := by omega
        simp [this]
  have hsub : {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧ naiveHeight α ≤ M} ⊆
      ⋃ P ∈ S, {α : ℂ | Polynomial.aeval α P = 0} := by
    intro α ⟨hα_alg, hα_deg, hα_ht⟩
    obtain ⟨P, hP⟩ := exists_isMinimalIntPoly hα_alg
    refine Set.mem_iUnion₂.mpr ⟨P, ?_, hP.2.2.2⟩
    refine ⟨hP.1.ne_zero, ?_, ?_⟩
    · rwa [isMinimalIntPoly_natDegree_eq hP]
    · rwa [← naiveHeight_eq_polyHeight hP]
  refine (hS_fin.biUnion fun P hP => ?_).subset hsub
  have hP_map_ne : P.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h0
    have := Polynomial.map_eq_zero_iff Int.cast_injective |>.mp h0
    exact hP.1 this
  have hroots : {α : ℂ | Polynomial.aeval α P = 0} =
      ↑((P.map (Int.castRingHom ℂ)).roots.toFinset) := by
    ext α
    simp [Polynomial.mem_roots hP_map_ne, Polynomial.eval_map, Polynomial.aeval_def]
  rw [hroots]
  exact Finset.finite_toSet _

/-! ### Linear independence of `1, ξ, ..., ξ^n` when `deg(ξ) > n` -/

lemma linearIndependent_powers_of_lt_natDegree {n : ℕ} {ξ : ℝ}
    (hξ_deg : n < (minpoly ℚ (ξ : ℂ)).natDegree) :
    LinearIndependent ℚ (fun j : Fin (n + 1) => ξ ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let P : ℚ[X] := ∑ j : Fin (n + 1), Polynomial.C (g j) * Polynomial.X ^ (j : ℕ)
  have hP_aeval : Polynomial.aeval (ξ : ℂ) P = 0 := by
    have hreal : Polynomial.aeval ξ P = 0 := by
      simpa [P, map_sum, map_mul, map_pow, Rat.smul_def] using hg
    have hcast : ((Polynomial.aeval ξ P : ℝ) : ℂ) = Polynomial.aeval (ξ : ℂ) P := by
      simp [P, map_sum, map_mul, map_pow]
    rw [← hcast, hreal, Complex.ofReal_zero]
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg_le : P.natDegree ≤ n := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun j _ => ?_⟩
      refine (Polynomial.natDegree_C_mul_X_pow_le (g j) j.1).trans ?_
      exact Nat.lt_succ_iff.mp j.2
    have hmin_le : (minpoly ℚ (ξ : ℂ)).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ (ξ : ℂ) hP_aeval) hne
    omega
  intro j
  have hcoeff := congrArg (fun p : ℚ[X] => p.coeff j.1) hP_zero
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro b _ hb
    have : j.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ### Reduction of `schmidt_algebraic_approx` to `schmidt_linear_form` -/

/-- Polynomial mean-value / factorization bound: for `P ∈ ℤ[X]` of degree `≤ n` and
`ξ ∈ ℝ`, `α ∈ ℂ` with `‖(ξ : ℂ) - α‖ ≤ 1`,
`‖aeval (ξ : ℂ) P‖ ≤ polyHeight P * (∑_{j=1}^n j * (|ξ| + 1)^(j-1)) * ‖(ξ : ℂ) - α‖`. -/
lemma norm_aeval_sub_aeval_le (n : ℕ) (P : ℤ[X]) (hdeg : P.natDegree ≤ n)
    (ξ : ℝ) (α : ℂ) (hclose : ‖(ξ : ℂ) - α‖ ≤ 1) :
    ‖Polynomial.aeval (ξ : ℂ) P - Polynomial.aeval α P‖ ≤
      (polyHeight P : ℝ) * (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (|ξ| + 1) ^ (j - 1)) *
        ‖(ξ : ℂ) - α‖ := by
  have hξ_norm : ‖(ξ : ℂ)‖ ≤ |ξ| + 1 := by simp [Complex.norm_real]
  have hα_norm : ‖α‖ ≤ |ξ| + 1 := by
    have : ‖α‖ = ‖(ξ : ℂ) - ((ξ : ℂ) - α)‖ := by ring_nf
    rw [this]
    exact (norm_sub_le _ _).trans (by simp [Complex.norm_real]; linarith)
  have hrepr : ∀ (z : ℂ), Polynomial.aeval z P =
      ∑ j ∈ Finset.range (n + 1), (P.coeff j : ℂ) * z ^ j := by
    intro z
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Algebra.smul_def]
  rw [hrepr (ξ : ℂ), hrepr α, ← Finset.sum_sub_distrib]
  calc ‖∑ j ∈ Finset.range (n + 1), ((P.coeff j : ℂ) * (ξ : ℂ) ^ j - (P.coeff j : ℂ) * α ^ j)‖
      ≤ ∑ j ∈ Finset.range (n + 1), ‖(P.coeff j : ℂ) * ((ξ : ℂ) ^ j - α ^ j)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        apply Finset.sum_congr rfl; intro j _; ring_nf
    _ = ∑ j ∈ Finset.Icc 1 n, ‖(P.coeff j : ℂ)‖ * ‖(ξ : ℂ) ^ j - α ^ j‖ := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, sub_self, mul_zero, norm_zero, add_zero]
        have heq : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega
        rw [heq, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
        apply Finset.sum_congr rfl; intro j _; rw [norm_mul]
    _ ≤ ∑ j ∈ Finset.Icc 1 n,
          (polyHeight P : ℝ) * ((j : ℝ) * (|ξ| + 1) ^ (j - 1) * ‖(ξ : ℂ) - α‖) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul
        · have := abs_coeff_le_polyHeight_real P j
          simpa [Complex.norm_intCast] using this
        · have hfac : (ξ : ℂ) ^ j - α ^ j =
              ((ξ : ℂ) - α) * ∑ k ∈ Finset.range j, (ξ : ℂ) ^ k * α ^ (j - 1 - k) := by
            rw [mul_comm, geom_sum₂_mul (ξ : ℂ) α j]
          rw [hfac, norm_mul, mul_comm ‖(ξ : ℂ) - α‖]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          calc ‖∑ k ∈ Finset.range j, (ξ : ℂ) ^ k * α ^ (j - 1 - k)‖
              ≤ ∑ k ∈ Finset.range j, ‖(ξ : ℂ)‖ ^ k * ‖α‖ ^ (j - 1 - k) := by
                refine (norm_sum_le _ _).trans ?_
                apply Finset.sum_le_sum; intro k _; rw [norm_mul, norm_pow, norm_pow]
            _ ≤ ∑ k ∈ Finset.range j, (|ξ| + 1) ^ k * (|ξ| + 1) ^ (j - 1 - k) := by
                apply Finset.sum_le_sum; intro k _
                apply mul_le_mul
                · exact pow_le_pow_left₀ (norm_nonneg _) hξ_norm k
                · exact pow_le_pow_left₀ (norm_nonneg _) hα_norm (j - 1 - k)
                · exact pow_nonneg (norm_nonneg _) _
                · exact pow_nonneg (by positivity) _
            _ = ∑ _k ∈ Finset.range j, (|ξ| + 1) ^ (j - 1) := by
                apply Finset.sum_congr rfl; intro k hk
                rw [← pow_add]
                have hk' : k < j := Finset.mem_range.mp hk
                congr 1; omega
            _ = (j : ℝ) * (|ξ| + 1) ^ (j - 1) := by simp
        · exact norm_nonneg _
        · exact Nat.cast_nonneg _
    _ = (polyHeight P : ℝ) * (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (|ξ| + 1) ^ (j - 1)) *
          ‖(ξ : ℂ) - α‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring

/-- Reduction theorem: the linear-form consequence of Schmidt's Subspace Theorem implies
Schmidt's theorem on approximation of algebraic numbers by algebraic numbers of bounded degree. -/
theorem schmidt_algebraic_approx_of_linear_form
    (h_lf : ∀ (m : ℕ), 1 ≤ m → ∀ (α : Fin m → ℝ),
      (∀ i, IsAlgebraic ℚ (α i)) → LinearIndependent ℚ α →
      ∀ (ε : ℝ), 0 < ε →
      {x : Fin m → ℤ | x ≠ 0 ∧
        |∑ i, (x i : ℝ) * α i| <
          ((Finset.univ.sup fun i => (x i).natAbs : ℕ) : ℝ) ^ (-((m : ℝ) - 1) - ε)}.Finite)
    (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ)
    (hξ_alg : IsAlgebraic ℚ (ξ : ℂ)) (hξ_deg : n < (minpoly ℚ (ξ : ℂ)).natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧
      ‖(ξ : ℂ) - α‖ < (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε)}.Finite := by
  -- Constants
  let C : ℝ := ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (|ξ| + 1) ^ (j - 1)
  have hC_pos : 0 < C := by
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    refine lt_of_lt_of_le (by simp : (0 : ℝ) < ((1 : ℕ) : ℝ) * (|ξ| + 1) ^ (1 - 1)) ?_
    exact Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * (|ξ| + 1) ^ (j - 1))
      (fun j _ => by positivity) h1
  let M : ℕ := ⌈C ^ (2 / ε)⌉₊ + 1
  -- Split into small height `≤ M` (finitely many) and large height `> M`
  have hsmall : {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧
      naiveHeight α ≤ M}.Finite :=
    finite_algebraic_of_height_le n M
  -- For large height, apply `h_lf` to `m = n + 1`, `α_j = ξ^j`, `ε' = ε / 2`
  have hξ_real_alg : IsAlgebraic ℚ ξ := by
    obtain ⟨p, hp0, hp⟩ := hξ_alg
    refine ⟨p, hp0, ?_⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    have hcast : ((Polynomial.aeval ξ p : ℝ) : ℂ) = Polynomial.aeval (ξ : ℂ) p := by
      have := Polynomial.aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℚ) ξ p
      simpa using this.symm
    rw [hcast, hp]
  have hpow_alg : ∀ j : Fin (n + 1), IsAlgebraic ℚ (ξ ^ (j : ℕ)) := by
    intro j
    exact hξ_real_alg.isIntegral.pow j.1 |>.isAlgebraic
  have hpow_li : LinearIndependent ℚ (fun j : Fin (n + 1) => ξ ^ (j : ℕ)) :=
    linearIndependent_powers_of_lt_natDegree hξ_deg
  let X_fin : Set (Fin (n + 1) → ℤ) :=
    {x : Fin (n + 1) → ℤ | x ≠ 0 ∧
      |∑ i, (x i : ℝ) * ξ ^ (i : ℕ)| <
        ((Finset.univ.sup fun i => (x i).natAbs : ℕ) : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) - 1) - ε / 2)}
  have hX_fin : X_fin.Finite :=
    h_lf (n + 1) (Nat.succ_pos n) (fun j => ξ ^ (j : ℕ)) hpow_alg hpow_li (ε / 2) (by linarith)
  -- Each vector `x` gives a nonzero polynomial with finitely many roots in `ℂ`
  let polyOf : (Fin (n + 1) → ℤ) → ℤ[X] :=
    fun x => ∑ j : Fin (n + 1), Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)
  have hbig_sub :
      {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧
        M < naiveHeight α ∧
        ‖(ξ : ℂ) - α‖ < (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε)} ⊆
      ⋃ x ∈ X_fin, {α : ℂ | Polynomial.aeval α (polyOf x) = 0} := by
    intro α ⟨hα_alg, hα_deg, hM_lt, happrox⟩
    obtain ⟨P, hP⟩ := exists_isMinimalIntPoly hα_alg
    have hP_deg : P.natDegree ≤ n := by rwa [isMinimalIntPoly_natDegree_eq hP]
    have hH_eq : naiveHeight α = polyHeight P := naiveHeight_eq_polyHeight hP
    let x : Fin (n + 1) → ℤ := fun j => P.coeff j.1
    have hP_eq : polyOf x = P := by
      ext k
      simp only [polyOf, x, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hk : k ≤ n
      · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
        · simp
        · intro b _ hb
          have : k ≠ b.1 := fun h => hb (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg (lt_of_not_ge hk))]
        apply Finset.sum_eq_zero; intro b _
        have : k ≠ b.1 := by omega
        simp [this]
    have hsup_eq : (Finset.univ.sup fun i : Fin (n + 1) => (x i).natAbs) = polyHeight P := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => natAbs_coeff_le_polyHeight P i.1
      · unfold polyHeight
        refine Finset.sup_le fun k hk => ?_
        have hk_le : k ≤ n := (Polynomial.le_natDegree_of_mem_supp k hk).trans hP_deg
        exact Finset.le_sup (f := fun i : Fin (n + 1) => (x i).natAbs)
          (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk_le⟩)
    have hH_pos_nat : 0 < naiveHeight α := by omega
    have hH_ge_one : (1 : ℝ) ≤ (naiveHeight α : ℝ) := by exact_mod_cast hH_pos_nat
    have hclose : ‖(ξ : ℂ) - α‖ ≤ 1 := by
      refine happrox.le.trans ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos hH_ge_one (by linarith)
    have hlin := norm_aeval_sub_aeval_le n P hP_deg ξ α hclose
    rw [hP.2.2.2, sub_zero] at hlin
    have hP_ξ_real : ‖Polynomial.aeval (ξ : ℂ) P‖ = |∑ i : Fin (n + 1), (x i : ℝ) * ξ ^ (i : ℕ)| := by
      rw [← hP_eq]
      have hcast : Polynomial.aeval (ξ : ℂ) (polyOf x) =
          ((∑ i : Fin (n + 1), (x i : ℝ) * ξ ^ (i : ℕ) : ℝ) : ℂ) := by
        simp [polyOf, map_sum, map_mul, map_pow]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hC_lt : C < (naiveHeight α : ℝ) ^ (ε / 2) := by
      have h1 : C ^ (2 / ε) < (naiveHeight α : ℝ) := by
        calc C ^ (2 / ε) ≤ (⌈C ^ (2 / ε)⌉₊ : ℝ) := Nat.le_ceil _
          _ < (M : ℝ) := by dsimp [M]; push_cast; linarith
          _ < (naiveHeight α : ℝ) := Nat.cast_lt.mpr hM_lt
      calc C = (C ^ (2 / ε)) ^ (ε / 2) := by
            rw [← Real.rpow_mul hC_pos.le]
            have : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
            rw [this, Real.rpow_one]
        _ < (naiveHeight α : ℝ) ^ (ε / 2) :=
            Real.rpow_lt_rpow (by positivity) h1 (by linarith)
    have hH_pos : (0 : ℝ) < (naiveHeight α : ℝ) := by positivity
    refine Set.mem_iUnion₂.mpr ⟨x, ?_, by rw [Set.mem_ofPred_eq, hP_eq]; exact hP.2.2.2⟩
    refine ⟨?_, ?_⟩
    · intro hx0
      have : P = 0 := by rw [← hP_eq, hx0]; simp [polyOf]
      exact hP.1.ne_zero this
    · rw [hsup_eq, ← hH_eq, ← hP_ξ_real]
      have hexp : -(((n + 1 : ℕ) : ℝ) - 1) - ε / 2 = -(n : ℝ) - ε / 2 := by push_cast; ring
      rw [hexp]
      calc ‖Polynomial.aeval (ξ : ℂ) P‖
          ≤ (naiveHeight α : ℝ) * C * ‖(ξ : ℂ) - α‖ := by rwa [← hH_eq] at hlin
        _ < (naiveHeight α : ℝ) * C * (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε) := by
            gcongr
        _ < (naiveHeight α : ℝ) * (naiveHeight α : ℝ) ^ (ε / 2) *
              (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε) := by
            gcongr
        _ = (naiveHeight α : ℝ) ^ (-(n : ℝ) - ε / 2) := by
            rw [show (naiveHeight α : ℝ) * (naiveHeight α : ℝ) ^ (ε / 2) =
                (naiveHeight α : ℝ) ^ (1 : ℝ) * (naiveHeight α : ℝ) ^ (ε / 2)
                by rw [Real.rpow_one]]
            rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]
            congr 1; ring
  have hbig : {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧
      M < naiveHeight α ∧
      ‖(ξ : ℂ) - α‖ < (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε)}.Finite := by
    refine (hX_fin.biUnion fun x hx => ?_).subset hbig_sub
    have hpoly_ne : polyOf x ≠ 0 := by
      intro h0
      apply hx.1
      ext j
      have hc := congrArg (fun p : ℤ[X] => p.coeff j.1) h0
      simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa using hc
      · intro b _ hb
        have : j.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hmap_ne : (polyOf x).map (Int.castRingHom ℂ) ≠ 0 := by
      intro h0
      exact hpoly_ne ((Polynomial.map_eq_zero_iff Int.cast_injective).mp h0)
    have hroots : {α : ℂ | Polynomial.aeval α (polyOf x) = 0} =
        ↑(((polyOf x).map (Int.castRingHom ℂ)).roots.toFinset) := by
      ext α
      simp [Polynomial.mem_roots hmap_ne, Polynomial.eval_map, Polynomial.aeval_def]
    rw [hroots]
    exact Finset.finite_toSet _
  refine (hsmall.union hbig).subset ?_
  intro α ⟨h1, h2, h3⟩
  by_cases hM : naiveHeight α ≤ M
  · exact Or.inl ⟨h1, h2, hM⟩
  · exact Or.inr ⟨h1, h2, lt_of_not_ge hM, h3⟩

end Schmidt

end ExactOrderAlgebraic
