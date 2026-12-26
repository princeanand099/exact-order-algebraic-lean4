import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

/-!
# Multivariate Hasse Derivatives and Polynomial Index (towards Roth's Lemma)

Provides the multivariate Hasse derivative and index machinery used in Roth's Lemma
(Schmidt 1980, Ch. V) and the Index Theorem in Schmidt's Subspace Theorem:
- `mvHasseDeriv I P`: multi-index Hasse derivative on `MvPolynomial (Fin r) R`
- `mvHasseDeriv_zero`, `mvHasseDeriv_add`, `mvHasseDeriv_smul`, `mvHasseDeriv_map`
- `mvHasseDeriv_monomial` and height bound `mvPolyHeight_mvHasseDeriv_le`
- `mvIndexAt`: the weighted index `min { ∑ I_h / d_h | (D_I P)(ξ) ≠ 0 }`
- `mvIndexAt_add_ge_min`, `mvIndexAt_hasseDeriv_ge`
-/

open MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-- The multi-index binomial coefficient `∏ h : Fin r, Nat.choose (α h) (I h)`. -/
def mvChoose {r : ℕ} (α I : Fin r →₀ ℕ) : ℕ :=
  ∏ h : Fin r, Nat.choose (α h) (I h)

lemma mvChoose_zero {r : ℕ} (α : Fin r →₀ ℕ) : mvChoose α 0 = 1 := by
  simp [mvChoose]

lemma mvChoose_eq_zero_of_not_le {r : ℕ} {α I : Fin r →₀ ℕ} (h : ¬ I ≤ α) :
    mvChoose α I = 0 := by
  have ⟨i, hi⟩ : ∃ i : Fin r, α i < I i := by
    by_contra hall
    push Not at hall
    exact h hall
  unfold mvChoose
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- The multi-index Hasse derivative `D_I P` on `MvPolynomial (Fin r) R`. -/
noncomputable def mvHasseDeriv {r : ℕ} {R : Type*} [CommRing R]
    (I : Fin r →₀ ℕ) : MvPolynomial (Fin r) R →ₗ[R] MvPolynomial (Fin r) R where
  toFun P := ∑ α ∈ P.support,
    if I ≤ α then MvPolynomial.monomial (α - I) ((mvChoose α I : R) * P.coeff α) else 0
  map_add' P Q := by
    have hsum : ∀ (S : Finset (Fin r →₀ ℕ)) (f : MvPolynomial (Fin r) R),
        f.support ⊆ S →
        (∑ α ∈ f.support, if I ≤ α then MvPolynomial.monomial (α - I) ((mvChoose α I : R) * f.coeff α) else 0) =
        ∑ α ∈ S, if I ≤ α then MvPolynomial.monomial (α - I) ((mvChoose α I : R) * f.coeff α) else 0 := by
      intro S f hsub
      apply Finset.sum_subset hsub
      intro α _ hα
      have hc : f.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      simp [hc]
    let S := P.support ∪ Q.support
    rw [hsum S (P + Q) (MvPolynomial.support_add.trans subset_rfl),
      hsum S P Finset.subset_union_left,
      hsum S Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro α _
    split_ifs
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, map_add]
    · simp
  map_smul' c P := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • P).support ⊆ P.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro α _
      split_ifs
      · rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul]
        congr 1; ring
      · simp
    · intro α _ hα
      have hc : (c • P).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      split_ifs
      · rw [hc, mul_zero, map_zero]
      · rfl

lemma mvHasseDeriv_zero {r : ℕ} {R : Type*} [CommRing R] (P : MvPolynomial (Fin r) R) :
    mvHasseDeriv 0 P = P := by
  simp only [mvHasseDeriv, LinearMap.coe_mk, AddHom.coe_mk, zero_le, ↓reduceIte,
    tsub_zero, mvChoose_zero, Nat.cast_one, one_mul]
  exact P.as_sum.symm

lemma mvHasseDeriv_monomial {r : ℕ} {R : Type*} [CommRing R]
    (I α : Fin r →₀ ℕ) (c : R) :
    mvHasseDeriv I (MvPolynomial.monomial α c) =
      if I ≤ α then MvPolynomial.monomial (α - I) ((mvChoose α I : R) * c) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [mvHasseDeriv]
  · simp only [mvHasseDeriv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single α]
    · simp [MvPolynomial.coeff_monomial]
    · intro b _ hb
      simp [MvPolynomial.coeff_monomial, hb.symm]
    · intro h
      classical
      have hmem : α ∈ (MvPolynomial.monomial α c).support := by
        rw [MvPolynomial.support_monomial, ite_eq_right hc]
        exact Finset.mem_singleton_self α
      exact absurd hmem h

lemma mvHasseDeriv_coeff {r : ℕ} {R : Type*} [CommRing R]
    (I : Fin r →₀ ℕ) (P : MvPolynomial (Fin r) R) (β : Fin r →₀ ℕ) :
    (mvHasseDeriv I P).coeff β = (mvChoose (β + I) I : R) * P.coeff (β + I) := by
  simp only [mvHasseDeriv, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum]
  by_cases hmem : β + I ∈ P.support
  · rw [Finset.sum_eq_single (β + I)]
    · simp
    · intro α _ hα
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial]
        have hne : α - I ≠ β := by
          intro heq
          apply hα
          ext i
          have h1 : α i - I i = β i := congrFun (congrArg DFunLike.coe heq) i
          have h2 : I i ≤ α i := hle i
          change α i = β i + I i
          omega
        simp [hne]
      · simp
    · intro h; exact absurd hmem h
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
    apply Finset.sum_eq_zero; intro α hα
    split_ifs with hle
    · rw [MvPolynomial.coeff_monomial]
      have hne : α - I ≠ β := by
        intro heq
        apply hmem
        have : α = β + I := by
          ext i
          have h1 : α i - I i = β i := congrFun (congrArg DFunLike.coe heq) i
          have h2 : I i ≤ α i := hle i
          change α i = β i + I i
          omega
        exact this ▸ hα
      simp [hne]
    · simp

/-- `mvHasseDeriv` commutes with ring homomorphisms. -/
lemma mvHasseDeriv_map {r : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Fin r →₀ ℕ) (P : MvPolynomial (Fin r) R) :
    mvHasseDeriv I (MvPolynomial.map f P) = MvPolynomial.map f (mvHasseDeriv I P) := by
  ext β
  rw [mvHasseDeriv_coeff, MvPolynomial.coeff_map, MvPolynomial.coeff_map, mvHasseDeriv_coeff]
  simp [map_mul]

/-- The sup-norm height of a multivariate integer polynomial. -/
def mvPolyHeight {r : ℕ} (P : MvPolynomial (Fin r) ℤ) : ℕ :=
  P.support.sup fun α => (P.coeff α).natAbs

lemma natAbs_coeff_le_mvPolyHeight {r : ℕ} (P : MvPolynomial (Fin r) ℤ) (α : Fin r →₀ ℕ) :
    (P.coeff α).natAbs ≤ mvPolyHeight P := by
  unfold mvPolyHeight
  by_cases hα : α ∈ P.support
  · exact Finset.le_sup (f := fun α => (P.coeff α).natAbs) hα
  · rw [MvPolynomial.notMem_support_iff.mp hα]
    simp

/-- Height bound for multi-index Hasse derivatives:
if `∀ α ∈ P.support, ∀ h, α h ≤ d h`, then
`mvPolyHeight (mvHasseDeriv I P) ≤ (∏ h, 2 ^ d h) * mvPolyHeight P`. -/
lemma mvPolyHeight_mvHasseDeriv_le {r : ℕ} (P : MvPolynomial (Fin r) ℤ)
    (d : Fin r → ℕ) (hd : ∀ α ∈ P.support, ∀ h : Fin r, α h ≤ d h)
    (I : Fin r →₀ ℕ) :
    mvPolyHeight (mvHasseDeriv I P) ≤ (∏ h : Fin r, 2 ^ d h) * mvPolyHeight P := by
  unfold mvPolyHeight
  refine Finset.sup_le fun β hβ => ?_
  rw [mvHasseDeriv_coeff, Int.natAbs_mul]
  have hne : P.coeff (β + I) ≠ 0 := by
    intro h0
    apply MvPolynomial.mem_support_iff.mp hβ
    rw [mvHasseDeriv_coeff, h0, mul_zero]
  have hmem : β + I ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  apply Nat.mul_le_mul
  · simp only [Int.natAbs_natCast, mvChoose]
    apply Finset.prod_le_prod
    intro h _
    calc Nat.choose ((β + I) h) (I h)
        ≤ ∑ k ∈ Finset.range ((β + I) h + 1), Nat.choose ((β + I) h) k := by
          by_cases hle : I h ≤ (β + I) h
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hle)]; exact Nat.zero_le _
      _ = 2 ^ ((β + I) h) := Nat.sum_range_choose _
      _ ≤ 2 ^ d h := Nat.pow_le_pow_right (by norm_num) (hd (β + I) hmem h)
  · exact natAbs_coeff_le_mvPolyHeight P (β + I)

/-- Multi-index weight `∑ h : Fin r, (I h : ℝ) / (d h : ℝ)` relative to degree bounds `d`. -/
noncomputable def mvWeight {r : ℕ} (d : Fin r → ℕ) (I : Fin r →₀ ℕ) : ℝ :=
  ∑ h : Fin r, (I h : ℝ) / (d h : ℝ)

lemma mvWeight_nonneg {r : ℕ} (d : Fin r → ℕ) (I : Fin r →₀ ℕ) : 0 ≤ mvWeight d I :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Predicate: `P` vanishes to weighted index `≥ θ` at `ξ : Fin r → R` with respect to `d`. -/
def hasMvIndexGe {r : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin r) R) (ξ : Fin r → R) (d : Fin r → ℕ) (θ : ℝ) : Prop :=
  ∀ I : Fin r →₀ ℕ, mvWeight d I < θ → MvPolynomial.eval ξ (mvHasseDeriv I P) = 0

lemma hasMvIndexGe_zero_poly {r : ℕ} {R : Type*} [CommRing R]
    (ξ : Fin r → R) (d : Fin r → ℕ) (θ : ℝ) :
    hasMvIndexGe (0 : MvPolynomial (Fin r) R) ξ d θ := by
  intro I _; simp

lemma hasMvIndexGe_add {r : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin r) R} {ξ : Fin r → R} {d : Fin r → ℕ} {θ : ℝ}
    (hP : hasMvIndexGe P ξ d θ) (hQ : hasMvIndexGe Q ξ d θ) :
    hasMvIndexGe (P + Q) ξ d θ := by
  intro I hI
  rw [map_add, map_add, hP I hI, hQ I hI, add_zero]

lemma hasMvIndexGe_smul {r : ℕ} {R : Type*} [CommRing R]
    (c : R) {P : MvPolynomial (Fin r) R} {ξ : Fin r → R} {d : Fin r → ℕ} {θ : ℝ}
    (hP : hasMvIndexGe P ξ d θ) :
    hasMvIndexGe (c • P) ξ d θ := by
  intro I hI
  rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, hP I hI, mul_zero]

lemma hasMvIndexGe_mono {r : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin r) R} {ξ : Fin r → R} {d : Fin r → ℕ} {θ₁ θ₂ : ℝ}
    (h : θ₁ ≤ θ₂) (hP : hasMvIndexGe P ξ d θ₂) :
    hasMvIndexGe P ξ d θ₁ :=
  fun I hI => hP I (lt_of_lt_of_le hI h)

/-- The finite set `{J : Fin r →₀ ℕ | J ≤ I}`. -/
noncomputable def mvIic {r : ℕ} (I : Fin r →₀ ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun h : Fin r => Finset.range (I h + 1)).image
    (Finsupp.equivFunOnFinite.symm)

lemma mem_mvIic {r : ℕ} {I J : Fin r →₀ ℕ} : J ∈ mvIic I ↔ J ≤ I := by
  simp only [mvIic, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩ h
    have := hf h
    change f h ≤ I h; omega
  · intro hJI
    refine ⟨J, fun h => ?_, by ext h; simp [Finsupp.equivFunOnFinite]⟩
    have := hJI h; omega

/-- Multi-index Vandermonde identity:
`mvChoose (α + β) I = ∑ J ∈ mvIic I, mvChoose α J * mvChoose β (I - J)`. -/
lemma mvChoose_add {r : ℕ} (α β I : Fin r →₀ ℕ) :
    mvChoose (α + β) I = ∑ J ∈ mvIic I, mvChoose α J * mvChoose β (I - J) := by
  unfold mvChoose
  have hvand : ∀ h : Fin r,
      Nat.choose (α h + β h) (I h) =
      ∑ k ∈ Finset.range (I h + 1), Nat.choose (α h) k * Nat.choose (β h) (I h - k) := by
    intro h
    rw [Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Nat.choose (α h) i * Nat.choose (β h) j) (I h)]
  have h1 : (∏ h : Fin r, Nat.choose ((α + β) h) (I h)) =
      ∏ h : Fin r, ∑ k ∈ Finset.range (I h + 1),
        Nat.choose (α h) k * Nat.choose (β h) (I h - k) := by
    apply Finset.prod_congr rfl; intro h _
    simpa [Finsupp.coe_add, Pi.add_apply] using hvand h
  rw [h1, Finset.prod_sum, mvIic, Finset.sum_image]
  · refine Finset.sum_nbij'
      (fun g h => g h (Finset.mem_univ h))
      (fun f h _ => f h)
      ?_ ?_ ?_ ?_ ?_
    · intro g hg
      rw [Fintype.mem_piFinset]
      intro h
      exact (Finset.mem_pi.mp hg) h (Finset.mem_univ h)
    · intro f hf
      rw [Finset.mem_pi]
      intro h _
      exact (Fintype.mem_piFinset.mp hf) h
    · intro g _; funext h _; rfl
    · intro f _; rfl
    · intro g _
      rw [← Finset.prod_mul_distrib]
      have h1 : ∏ x ∈ Finset.univ.attach,
          (α x.1).choose (g x.1 x.2) * (β x.1).choose (I x.1 - g x.1 x.2) =
          ∏ x : Fin r,
            (α x).choose (g x (Finset.mem_univ x)) *
              (β x).choose (I x - g x (Finset.mem_univ x)) :=
        Finset.prod_attach Finset.univ (fun h =>
          (α h).choose (g h (Finset.mem_univ h)) *
            (β h).choose (I h - g h (Finset.mem_univ h)))
      rw [h1]
      apply Finset.prod_congr rfl; intro h _
      simp [Finsupp.equivFunOnFinite, Finsupp.tsub_apply]
      rfl
  · intro a _ b _ h
    exact Finsupp.equivFunOnFinite.symm.injective h

/-- **Leibniz rule** for multivariate Hasse derivatives:
`mvHasseDeriv I (P * Q) = ∑ J ∈ mvIic I, mvHasseDeriv J P * mvHasseDeriv (I - J) Q`. -/
theorem mvHasseDeriv_mul {r : ℕ} {R : Type*} [CommRing R]
    (I : Fin r →₀ ℕ) (P Q : MvPolynomial (Fin r) R) :
    mvHasseDeriv I (P * Q) =
      ∑ J ∈ mvIic I, mvHasseDeriv J P * mvHasseDeriv (I - J) Q := by
  induction P using MvPolynomial.induction_on' with
  | add P1 P2 h1 h2 =>
    rw [add_mul, map_add, h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro J _
    rw [map_add, add_mul]
  | monomial α a =>
    induction Q using MvPolynomial.induction_on' with
    | add Q1 Q2 h1 h2 =>
      rw [mul_add, map_add, h1, h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro J _
      rw [map_add, mul_add]
    | monomial β b =>
      rw [MvPolynomial.monomial_mul_monomial, mvHasseDeriv_monomial]
      have hterm : ∀ J ∈ mvIic I,
          mvHasseDeriv J (MvPolynomial.monomial α a) *
            mvHasseDeriv (I - J) (MvPolynomial.monomial β b) =
          if I ≤ α + β then
            MvPolynomial.monomial (α + β - I) ((mvChoose α J * mvChoose β (I - J) : ℕ) * (a * b))
          else 0 := by
        intro J hJ
        have hJI : J ≤ I := mem_mvIic.mp hJ
        rw [mvHasseDeriv_monomial, mvHasseDeriv_monomial]
        by_cases h1 : J ≤ α
        · by_cases h2 : I - J ≤ β
          · have h12 : I ≤ α + β := by
              intro h; have h1h := h1 h; have h2h := h2 h; have hJIh := hJI h
              simp only [Finsupp.tsub_apply] at h2h
              simp only [Finsupp.add_apply]
              omega
            have hsub : (α - J) + (β - (I - J)) = α + β - I := by
              ext h; have h1h := h1 h; have h2h := h2 h; have hJIh := hJI h
              simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h2h ⊢
              omega
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h12,
              MvPolynomial.monomial_mul_monomial, hsub]
            congr 1; push_cast; ring
          · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
            split_ifs
            · have hc0 : mvChoose β (I - J) = 0 := mvChoose_eq_zero_of_not_le h2
              simp [hc0]
            · rfl
        · rw [ite_eq_right h1, zero_mul]
          split_ifs
          · have hc0 : mvChoose α J = 0 := mvChoose_eq_zero_of_not_le h1
            simp [hc0]
          · rfl
      rw [Finset.sum_congr rfl hterm]
      by_cases hle : I ≤ α + β
      · simp only [ite_eq_left hle]
        rw [← map_sum, ← Finset.sum_mul, ← Nat.cast_sum, ← mvChoose_add]
      · simp [hle]

lemma mvWeight_add {r : ℕ} (d : Fin r → ℕ) (I J : Fin r →₀ ℕ) :
    mvWeight d (I + J) = mvWeight d I + mvWeight d J := by
  unfold mvWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro h _
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_div]

/-- **Index super-additivity**: if `P` has weighted index `≥ θ₁` at `ξ` and `Q` has
weighted index `≥ θ₂` at `ξ`, then `P * Q` has weighted index `≥ θ₁ + θ₂` at `ξ`. -/
theorem hasMvIndexGe_mul {r : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin r) R} {ξ : Fin r → R} {d : Fin r → ℕ} {θ₁ θ₂ : ℝ}
    (hP : hasMvIndexGe P ξ d θ₁) (hQ : hasMvIndexGe Q ξ d θ₂) :
    hasMvIndexGe (P * Q) ξ d (θ₁ + θ₂) := by
  intro I hI
  rw [mvHasseDeriv_mul, map_sum]
  apply Finset.sum_eq_zero
  intro J hJ
  have hJI : J ≤ I := mem_mvIic.mp hJ
  have hadd : J + (I - J) = I := by
    ext h; have hJIh := hJI h
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  have hw : mvWeight d J + mvWeight d (I - J) = mvWeight d I := by
    rw [← mvWeight_add, hadd]
  rw [map_mul]
  by_cases h1 : mvWeight d J < θ₁
  · rw [hP J h1, zero_mul]
  · have h2 : mvWeight d (I - J) < θ₂ := by linarith
    rw [hQ (I - J) h2, mul_zero]

end Schmidt

end ExactOrderAlgebraic
