import ExactOrderAlgebraic.Schmidt.RothsLemma
import ExactOrderAlgebraic.Schmidt.SiegelLemma
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalized Wronskian Vanishing Criterion and Roth's Lemma

Formalizes (Schmidt 1980, *Diophantine Approximation*, Ch. VI, §10–11; Roth 1955):
1. `generalized_wronskian_ne_zero`: For `k` polynomials `f : Fin k → MvPolynomial (Fin r) ℚ`
   that are `ℚ`-linearly independent, there exist multi-indices `α : Fin k → (Fin r →₀ ℕ)`
   with `∀ i, mvOrder (α i) ≤ i.val` such that
   `Matrix.det (fun i j => mvHasseDeriv (α i) (f j)) ≠ 0`.
2. `roths_lemma`: For every `m ≥ 1` and `σ > 0`, there exist `ω > 0` and `η > 0` such that
   every nonzero `P : MvPolynomial (Fin m) ℤ` with partial degrees `≤ r_h`,
   `r_{h+1} ≤ ω * r_h`, rational points `p_h / q_h` in lowest terms with `q_h ≥ 2`,
   `q_h^{r_h} ≥ q_0^{r_0}`, `H(P) ≤ q_0^{η * r_0}`, and `2^{1/η} ≤ q_0`
   satisfies `¬ hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) P) (fun h => (p h : ℚ) / (q h : ℚ)) r σ`.
-/

open MvPolynomial Matrix
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### Part 1: Relation between `mvHasseDeriv` and `pderiv`, and Generalized Wronskian -/

/-- Total order `∑ h, α h` of a multi-index `α : Fin r →₀ ℕ`. -/
def mvOrder {r : ℕ} (α : Fin r →₀ ℕ) : ℕ :=
  ∑ h : Fin r, α h

lemma mvOrder_zero {r : ℕ} : mvOrder (0 : Fin r →₀ ℕ) = 0 := by
  simp [mvOrder]

lemma mvOrder_single {r : ℕ} (h : Fin r) (n : ℕ) :
    mvOrder (Finsupp.single h n) = n := by
  unfold mvOrder
  rw [Finset.sum_eq_single h]
  · simp
  · intro b _ hb
    exact Finsupp.single_eq_of_ne hb
  · intro hh; exact absurd (Finset.mem_univ h) hh

lemma mvOrder_add {r : ℕ} (α β : Fin r →₀ ℕ) :
    mvOrder (α + β) = mvOrder α + mvOrder β := by
  unfold mvOrder
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro h _; simp

/-- Over a commutative ring, `pderiv h (mvHasseDeriv α f) = (α h + 1) • mvHasseDeriv (α + e_h) f`. -/
lemma pderiv_mvHasseDeriv {r : ℕ} {R : Type*} [CommRing R]
    (h : Fin r) (α : Fin r →₀ ℕ) (f : MvPolynomial (Fin r) R) :
    MvPolynomial.pderiv h (mvHasseDeriv α f) =
      ((α h + 1 : ℕ) : R) • mvHasseDeriv (α + Finsupp.single h 1) f := by
  ext β
  rw [MvPolynomial.coeff_pderiv, mvHasseDeriv_coeff, MvPolynomial.coeff_smul,
    smul_eq_mul, mvHasseDeriv_coeff]
  set α1 : Fin r →₀ ℕ := α + Finsupp.single h 1
  have hidx : β + Finsupp.single h 1 + α = β + α1 := by
    change β + Finsupp.single h 1 + α = β + (α + Finsupp.single h 1); abel
  rw [hidx]
  set γ : Fin r →₀ ℕ := β + α1
  have hnat : mvChoose γ α * (β h + 1) = (α h + 1) * mvChoose γ α1 := by
    unfold mvChoose
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
    have hrest : ∏ x ∈ Finset.univ.erase h, (γ x).choose (α x) =
        ∏ x ∈ Finset.univ.erase h, (γ x).choose (α1 x) := by
      apply Finset.prod_congr rfl; intro x hx
      have hxne : x ≠ h := (Finset.mem_erase.mp hx).1
      have hα1x : α1 x = α x := by
        simp [α1, Finsupp.add_apply, Finsupp.single_eq_of_ne hxne]
      rw [hα1x]
    rw [hrest]
    have hbase : (γ h).choose (α h) * (β h + 1) = (α h + 1) * (γ h).choose (α1 h) := by
      have h1 : γ h = β h + α h + 1 := by
        simp [γ, α1, Finsupp.add_apply]; omega
      have h2 : α1 h = α h + 1 := by
        simp [α1, Finsupp.add_apply]
      rw [h1, h2]
      have hkey := Nat.choose_succ_right_eq (β h + α h + 1) (α h)
      have hsub : β h + α h + 1 - α h = β h + 1 := by omega
      rw [hsub] at hkey
      linarith
    calc (γ h).choose (α h) * (∏ x ∈ Finset.univ.erase h, (γ x).choose (α1 x)) * (β h + 1)
        = ((γ h).choose (α h) * (β h + 1)) * ∏ x ∈ Finset.univ.erase h, (γ x).choose (α1 x) := by
          ring
      _ = ((α h + 1) * (γ h).choose (α1 h)) * ∏ x ∈ Finset.univ.erase h, (γ x).choose (α1 x) := by
          rw [hbase]
      _ = (α h + 1) * ((γ h).choose (α1 h) * ∏ x ∈ Finset.univ.erase h, (γ x).choose (α1 x)) := by
          ring
  have hchoose : (mvChoose γ α : R) * ((β h : R) + 1) =
      ((α h + 1 : ℕ) : R) * (mvChoose γ α1 : R) := by
    have := congrArg (fun n : ℕ => (n : R)) hnat
    simpa [Nat.cast_mul, Nat.cast_add] using this
  calc (mvChoose γ α : R) * f.coeff γ * ((β h : R) + 1)
      = ((mvChoose γ α : R) * ((β h : R) + 1)) * f.coeff γ := by ring
    _ = ((α h + 1 : ℕ) : R) * (mvChoose γ α1 : R) * f.coeff γ := by rw [hchoose]
    _ = ((α h + 1 : ℕ) : R) * ((mvChoose γ α1 : R) * f.coeff γ) := by ring

/-- In a polynomial ring over a field of characteristic 0, `p' * q = p * q'` with `q ≠ 0`
implies `∃ c, p = C c * q`. -/
private lemma poly_const_ratio {F : Type*} [Field F] [CharZero F]
    {p q : Polynomial F} (hq : q ≠ 0) (h : p.derivative * q = p * q.derivative) :
    ∃ c : F, p = Polynomial.C c * q := by
  classical
  set g := EuclideanDomain.gcd p q with hg_def
  have hg_ne : g ≠ 0 := fun hg0 => hq (by
    have := EuclideanDomain.gcd_dvd_right p q
    rw [← hg_def, hg0, zero_dvd_iff] at this
    exact this)
  obtain ⟨p1, hp1⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q1, hq1⟩ := EuclideanDomain.gcd_dvd_right p q
  rw [← hg_def] at hp1 hq1
  have hq1_ne : q1 ≠ 0 := fun h0 => hq (by rw [hq1, h0, mul_zero])
  have hcop : IsCoprime p1 q1 := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
    rw [← hg_def] at hbez
    have hbez' : g = g * p1 * EuclideanDomain.gcdA p q + g * q1 * EuclideanDomain.gcdB p q := by
      conv_rhs => rw [← hp1, ← hq1]
      exact hbez
    have h1 : 1 = p1 * EuclideanDomain.gcdA p q + q1 * EuclideanDomain.gcdB p q := by
      apply mul_left_cancel₀ hg_ne
      calc g * 1 = g := mul_one g
        _ = g * p1 * EuclideanDomain.gcdA p q + g * q1 * EuclideanDomain.gcdB p q := hbez'
        _ = g * (p1 * EuclideanDomain.gcdA p q + q1 * EuclideanDomain.gcdB p q) := by ring
    exact ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, by linear_combination -h1⟩
  have hred : p1.derivative * q1 = p1 * q1.derivative := by
    rw [hp1, hq1, Polynomial.derivative_mul, Polynomial.derivative_mul] at h
    have hcancel : g * g * (p1.derivative * q1) = g * g * (p1 * q1.derivative) := by
      linear_combination h
    exact mul_left_cancel₀ (mul_ne_zero hg_ne hg_ne) hcancel
  have hdvd : q1 ∣ q1.derivative := by
    have h1 : q1 ∣ p1 * q1.derivative := ⟨p1.derivative, by rw [← hred]; ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hq1_deriv : q1.derivative = 0 := by
    by_contra hne
    have hdeg_le : q1.natDegree ≤ q1.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg_pos : 0 < q1.natDegree := by
      by_contra h0
      have hdeg0 : q1.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      exact hne (Polynomial.derivative_eq_zero.mpr hdeg0)
    have hdeg_lt : q1.derivative.natDegree < q1.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega)
    omega
  have hp1_deriv : p1.derivative = 0 := by
    rw [hq1_deriv, mul_zero] at hred
    exact (mul_eq_zero.mp hred).resolve_right hq1_ne
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp
    (Polynomial.derivative_eq_zero.mp hp1_deriv)
  obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp
    (Polynomial.derivative_eq_zero.mp hq1_deriv)
  have hb_ne : b ≠ 0 := fun hb0 => hq1_ne (by rw [← hb, hb0, map_zero])
  refine ⟨a / b, ?_⟩
  rw [hp1, hq1, ← ha, ← hb]
  rw [show Polynomial.C a = Polynomial.C (a / b) * Polynomial.C b by
    rw [← map_mul, div_mul_cancel₀ a hb_ne]]
  ring

/-- `finSuccEquiv` intertwines `pderiv 0` with `Polynomial.derivative`. -/
private lemma finSuccEquiv_pderiv_zero_eq {r : ℕ} (p : MvPolynomial (Fin (r + 1)) ℚ) :
    MvPolynomial.finSuccEquiv ℚ r (MvPolynomial.pderiv 0 p) =
      (MvPolynomial.finSuccEquiv ℚ r p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [MvPolynomial.finSuccEquiv_apply, Polynomial.derivative_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        map_mul, Polynomial.derivative_mul, hp]
    cases i using Fin.cases with
    | zero =>
      simp [MvPolynomial.finSuccEquiv_X_zero]; ring
    | succ j =>
      simp [MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j)]
      ring

/-- Constant criterion for multivariate polynomials over `ℚ`:
if `p, q : MvPolynomial (Fin r) ℚ` with `q ≠ 0` satisfy `pderiv h p * q = p * pderiv h q`
for all `h : Fin r`, then `∃ c : ℚ, p = C c * q`. -/
private lemma mv_const_ratio : ∀ {r : ℕ} {p q : MvPolynomial (Fin r) ℚ},
    q ≠ 0 → (∀ h : Fin r, MvPolynomial.pderiv h p * q = p * MvPolynomial.pderiv h q) →
    ∃ c : ℚ, p = MvPolynomial.C c * q
  | 0, p, q, hq, _ => by
    have hp_eq : p = MvPolynomial.C (p.coeff 0) := by
      ext α; rw [Subsingleton.elim α 0, MvPolynomial.coeff_C]; simp
    have hq_eq : q = MvPolynomial.C (q.coeff 0) := by
      ext α; rw [Subsingleton.elim α 0, MvPolynomial.coeff_C]; simp
    have hq0 : q.coeff 0 ≠ 0 := fun h0 => hq (by rw [hq_eq, h0, map_zero])
    refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
    conv_lhs => rw [hp_eq]
    conv_rhs => rhs; rw [hq_eq]
    rw [← map_mul, div_mul_cancel₀ _ hq0]
  | r + 1, p, q, hq, hderiv => by
    let e := MvPolynomial.finSuccEquiv ℚ r
    let R := MvPolynomial (Fin r) ℚ
    let F := FractionRing R
    have : CharZero R :=
      charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin r) ℚ)
    have : CharZero F :=
      charZero_of_injective_algebraMap (IsFractionRing.injective R F)
    let pe : Polynomial R := e p
    let qe : Polynomial R := e q
    let pf : Polynomial F := pe.map (algebraMap R F)
    let qf : Polynomial F := qe.map (algebraMap R F)
    have hqe_ne : qe ≠ 0 := fun h0 => hq (e.injective (by simp [qe, h0]))
    have hqf_ne : qf ≠ 0 := by
      intro h0
      exact hqe_ne (Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
        (by simpa [qf] using h0))
    have hder0 : pe.derivative * qe = pe * qe.derivative := by
      have h0 := congrArg (MvPolynomial.finSuccEquiv ℚ r) (hderiv 0)
      rw [map_mul, map_mul, finSuccEquiv_pderiv_zero_eq, finSuccEquiv_pderiv_zero_eq] at h0
      exact h0
    have hder0_f : pf.derivative * qf = pf * qf.derivative := by
      have := congrArg (Polynomial.map (algebraMap R F)) hder0
      simpa only [Polynomial.map_mul, Polynomial.derivative_map, pf, qf] using this
    obtain ⟨cF, hcF⟩ := poly_const_ratio hqf_ne hder0_f
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors R) cF
    have hv_ne : (v : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp v.2
    have hvp : Polynomial.C (v : R) * pe = Polynomial.C u * qe := by
      apply Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
      simp only [Polynomial.map_mul, Polynomial.map_C]
      change Polynomial.C (algebraMap R F (v : R)) * pf = Polynomial.C (algebraMap R F u) * qf
      rw [hcF]
      have : algebraMap R F u = cF * algebraMap R F (v : R) := by
        simpa [mul_comm] using huv.symm
      rw [this, map_mul]
      ring
    have hder_uv : ∀ h : Fin r,
        MvPolynomial.pderiv h u * (v : R) = u * MvPolynomial.pderiv h (v : R) := by
      intro h
      let v' : MvPolynomial (Fin (r + 1)) ℚ := MvPolynomial.rename Fin.succ (v : R)
      let u' : MvPolynomial (Fin (r + 1)) ℚ := MvPolynomial.rename Fin.succ u
      have he_ren : ∀ f : R, e (MvPolynomial.rename Fin.succ f) = Polynomial.C f := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp [e, MvPolynomial.finSuccEquiv_apply]
        | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
        | mul_X a i ha =>
          rw [map_mul, MvPolynomial.rename_X, map_mul, ha, MvPolynomial.finSuccEquiv_X_succ,
            map_mul]
      have hvp_mv : v' * p = u' * q := by
        apply e.injective
        rw [map_mul, map_mul, he_ren, he_ren]
        exact hvp
      have hpd_mv := congrArg (MvPolynomial.pderiv h.succ) hvp_mv
      simp only [Derivation.leibniz, smul_eq_mul] at hpd_mv
      have hpd_ren : ∀ f : R,
          MvPolynomial.pderiv h.succ (MvPolynomial.rename Fin.succ f) =
            MvPolynomial.rename Fin.succ (MvPolynomial.pderiv h f) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul, ha]
          by_cases hi : i = h
          · subst hi; simp
          · simp [MvPolynomial.pderiv_X_of_ne hi,
              MvPolynomial.pderiv_X_of_ne ((Fin.succ_injective r).ne hi)]
      have hmul_eq : (MvPolynomial.rename Fin.succ (MvPolynomial.pderiv h u * (v : R) -
            u * MvPolynomial.pderiv h (v : R))) * q * q = 0 := by
        have h1 : MvPolynomial.pderiv h.succ u' * q + u' * MvPolynomial.pderiv h.succ q =
            MvPolynomial.pderiv h.succ v' * p + v' * MvPolynomial.pderiv h.succ p := by
          linear_combination -hpd_mv
        have h2 : MvPolynomial.pderiv h.succ p * q = p * MvPolynomial.pderiv h.succ q :=
          hderiv h.succ
        simp only [map_sub, map_mul, ← hpd_ren]
        change (MvPolynomial.pderiv h.succ u' * v' - u' * MvPolynomial.pderiv h.succ v') * q * q = 0
        calc (MvPolynomial.pderiv h.succ u' * v' - u' * MvPolynomial.pderiv h.succ v') * q * q
            = v' * (MvPolynomial.pderiv h.succ u' * q) * q -
              MvPolynomial.pderiv h.succ v' * (u' * q) * q := by ring
          _ = v' * (MvPolynomial.pderiv h.succ v' * p + v' * MvPolynomial.pderiv h.succ p -
                u' * MvPolynomial.pderiv h.succ q) * q -
              MvPolynomial.pderiv h.succ v' * (v' * p) * q := by
              rw [show MvPolynomial.pderiv h.succ u' * q =
                MvPolynomial.pderiv h.succ v' * p + v' * MvPolynomial.pderiv h.succ p -
                u' * MvPolynomial.pderiv h.succ q by linear_combination h1, ← hvp_mv]
          _ = v' * v' * (MvPolynomial.pderiv h.succ p * q) -
              (u' * q) * v' * MvPolynomial.pderiv h.succ q := by ring
          _ = v' * v' * (p * MvPolynomial.pderiv h.succ q) -
              (v' * p) * v' * MvPolynomial.pderiv h.succ q := by rw [h2, ← hvp_mv]
          _ = 0 := by ring
      have hren0 : MvPolynomial.rename Fin.succ (MvPolynomial.pderiv h u * (v : R) -
          u * MvPolynomial.pderiv h (v : R)) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_right hq)).resolve_right hq
      have : MvPolynomial.pderiv h u * (v : R) - u * MvPolynomial.pderiv h (v : R) = 0 :=
        MvPolynomial.rename_injective _ (Fin.succ_injective r) (by simpa using hren0)
      exact sub_eq_zero.mp this
    obtain ⟨c, hc⟩ := mv_const_ratio hv_ne hder_uv
    refine ⟨c, ?_⟩
    apply e.injective
    have : Polynomial.C (v : R) * pe = Polynomial.C (v : R) * (Polynomial.C (MvPolynomial.C c) * qe) := by
      rw [hvp, hc, map_mul]
      ring
    have hpe_eq : pe = Polynomial.C (MvPolynomial.C c) * qe :=
      mul_left_cancel₀ (by simp [hv_ne] : Polynomial.C (v : R) ≠ 0) this
    have hC_eq : e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      simp [e, MvPolynomial.finSuccEquiv_apply]
    rw [map_mul, hC_eq]
    exact hpe_eq

/-- Partial derivative extended as a derivation to `FractionRing (MvPolynomial (Fin r) ℚ)`. -/
private noncomputable def fracPDeriv {r : ℕ} (h : Fin r) :
    FractionRing (MvPolynomial (Fin r) ℚ) → FractionRing (MvPolynomial (Fin r) ℚ) :=
  fun x =>
    let R := MvPolynomial (Fin r) ℚ
    let num := (IsLocalization.sec (nonZeroDivisors R) x).1
    let den := (IsLocalization.sec (nonZeroDivisors R) x).2
    algebraMap R (FractionRing R) (MvPolynomial.pderiv h num * (den : R) - num * MvPolynomial.pderiv h (den : R)) /
    (algebraMap R (FractionRing R) (den : R)) ^ 2

private lemma fracPDeriv_eq {r : ℕ} (h : Fin r)
    (a b : MvPolynomial (Fin r) ℚ) (hb : b ≠ 0) :
    fracPDeriv h (algebraMap _ (FractionRing _) a / algebraMap _ (FractionRing _) b) =
      algebraMap _ (FractionRing _) (MvPolynomial.pderiv h a * b - a * MvPolynomial.pderiv h b) /
      (algebraMap _ (FractionRing _) b) ^ 2 := by
  let R := MvPolynomial (Fin r) ℚ
  let F := FractionRing R
  set s := IsLocalization.sec (nonZeroDivisors R) (algebraMap R F a / algebraMap R F b)
  let sn : R := s.1
  let sd : R := s.2.1
  have hs_den : sd ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2.2
  have hrel : sn * b = a * sd := by
    apply IsFractionRing.injective R F
    have h1 := IsLocalization.sec_spec (nonZeroDivisors R) (algebraMap R F a / algebraMap R F b)
    have hbF : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb
    change algebraMap R F (sn * b) = algebraMap R F (a * sd)
    rw [map_mul, map_mul]
    have h1' : algebraMap R F sn = (algebraMap R F a / algebraMap R F b) * algebraMap R F sd := by
      simpa [mul_comm, sn, sd] using h1.symm
    rw [h1', mul_right_comm, div_mul_cancel₀ _ hbF]
  have hpd := congrArg (MvPolynomial.pderiv h) hrel
  simp only [Derivation.leibniz, smul_eq_mul] at hpd
  have hsdF : algebraMap R F sd ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hs_den
  have hbF : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb
  have hsd_eq : MvPolynomial.pderiv h sn * b =
      MvPolynomial.pderiv h a * sd + a * MvPolynomial.pderiv h sd - sn * MvPolynomial.pderiv h b := by
    linear_combination hpd
  show algebraMap R F (MvPolynomial.pderiv h sn * sd - sn * MvPolynomial.pderiv h sd) /
      (algebraMap R F sd) ^ 2 =
    algebraMap R F (MvPolynomial.pderiv h a * b - a * MvPolynomial.pderiv h b) /
      (algebraMap R F b) ^ 2
  rw [div_eq_div_iff (pow_ne_zero 2 hsdF) (pow_ne_zero 2 hbF)]
  simp only [← map_pow, ← map_mul]
  congr 1
  calc (MvPolynomial.pderiv h sn * sd - sn * MvPolynomial.pderiv h sd) * b ^ 2
      = (MvPolynomial.pderiv h sn * b) * (b * sd) - (sn * b) * (b * MvPolynomial.pderiv h sd) := by ring
    _ = (MvPolynomial.pderiv h a * sd + a * MvPolynomial.pderiv h sd - sn * MvPolynomial.pderiv h b) *
          (b * sd) - (a * sd) * (b * MvPolynomial.pderiv h sd) := by
        rw [hrel, hsd_eq]
    _ = (MvPolynomial.pderiv h a * b - a * MvPolynomial.pderiv h b) * sd ^ 2 -
        (sn * b - a * sd) * MvPolynomial.pderiv h b * sd := by ring
    _ = (MvPolynomial.pderiv h a * b - a * MvPolynomial.pderiv h b) * sd ^ 2 := by
        rw [hrel, sub_self]; ring

private lemma fracPDeriv_algebraMap {r : ℕ} (h : Fin r) (a : MvPolynomial (Fin r) ℚ) :
    fracPDeriv h (algebraMap _ (FractionRing _) a) =
      algebraMap _ (FractionRing _) (MvPolynomial.pderiv h a) := by
  have := fracPDeriv_eq h a 1 one_ne_zero
  simpa using this

private lemma fracPDeriv_one {r : ℕ} (h : Fin r) :
    fracPDeriv h 1 = 0 := by
  simpa using fracPDeriv_algebraMap h 1

private lemma fracPDeriv_zero {r : ℕ} (h : Fin r) :
    fracPDeriv h 0 = 0 := by
  simpa using fracPDeriv_algebraMap h 0

private lemma fracPDeriv_add {r : ℕ} (h : Fin r)
    (x y : FractionRing (MvPolynomial (Fin r) ℚ)) :
    fracPDeriv h (x + y) = fracPDeriv h x + fracPDeriv h y := by
  let R := MvPolynomial (Fin r) ℚ
  let F := FractionRing R
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨⟨c, d⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors R) y
  have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hd : (d : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  have hbd : (b : R) * (d : R) ≠ 0 := mul_ne_zero hb hd
  have hbF : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb
  have hdF : algebraMap R F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hd
  have hx' : x = algebraMap R F a / algebraMap R F b := (eq_div_iff hbF).mpr hx
  have hy' : y = algebraMap R F c / algebraMap R F d := (eq_div_iff hdF).mpr hy
  rw [hx', hy', div_add_div _ _ hbF hdF, ← map_mul, ← map_mul, ← map_add, ← map_mul]
  rw [fracPDeriv_eq h _ _ hbd, fracPDeriv_eq h _ _ hb, fracPDeriv_eq h _ _ hd]
  simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

private lemma fracPDeriv_mul {r : ℕ} (h : Fin r)
    (x y : FractionRing (MvPolynomial (Fin r) ℚ)) :
    fracPDeriv h (x * y) = fracPDeriv h x * y + x * fracPDeriv h y := by
  let R := MvPolynomial (Fin r) ℚ
  let F := FractionRing R
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨⟨c, d⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors R) y
  have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hd : (d : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  have hbd : (b : R) * (d : R) ≠ 0 := mul_ne_zero hb hd
  have hbF : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb
  have hdF : algebraMap R F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hd
  have hx' : x = algebraMap R F a / algebraMap R F b := (eq_div_iff hbF).mpr hx
  have hy' : y = algebraMap R F c / algebraMap R F d := (eq_div_iff hdF).mpr hy
  rw [hx', hy', div_mul_div_comm, ← map_mul, ← map_mul]
  rw [fracPDeriv_eq h _ _ hbd, fracPDeriv_eq h _ _ hb, fracPDeriv_eq h _ _ hd]
  simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

private lemma fracPDeriv_sum {r : ℕ} {ι : Type*} (h : Fin r) (s : Finset ι)
    (f : ι → FractionRing (MvPolynomial (Fin r) ℚ)) :
    fracPDeriv h (∑ i ∈ s, f i) = ∑ i ∈ s, fracPDeriv h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fracPDeriv_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fracPDeriv_add, ih, Finset.sum_insert ha]

private lemma eq_rat_of_fracPDeriv_eq_zero {r : ℕ}
    (x : FractionRing (MvPolynomial (Fin r) ℚ))
    (hx : ∀ h : Fin r, fracPDeriv h x = 0) :
    ∃ c : ℚ, x = algebraMap (MvPolynomial (Fin r) ℚ) _ (MvPolynomial.C c) := by
  let R := MvPolynomial (Fin r) ℚ
  let F := FractionRing R
  obtain ⟨⟨a, b⟩, hxb⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hbF : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb
  have hx' : x = algebraMap R F a / algebraMap R F b := (eq_div_iff hbF).mpr hxb
  have hder : ∀ h : Fin r, MvPolynomial.pderiv h a * (b : R) = a * MvPolynomial.pderiv h (b : R) := by
    intro h
    have h0 := hx h
    rw [hx', fracPDeriv_eq h a (b : R) hb] at h0
    have hnum0 : algebraMap R F (MvPolynomial.pderiv h a * (b : R) - a * MvPolynomial.pderiv h (b : R)) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hbF)
    have : MvPolynomial.pderiv h a * (b : R) - a * MvPolynomial.pderiv h (b : R) = 0 :=
      IsFractionRing.injective R F (by simpa using hnum0)
    exact sub_eq_zero.mp this
  obtain ⟨c, hc⟩ := mv_const_ratio hb hder
  refine ⟨c, ?_⟩
  rw [hx', hc, map_mul, mul_div_cancel_right₀ _ hbF]

/-- **Generalized Wronskian Vanishing Criterion** (Schmidt 1980, Ch. VI, Lemma 10A):
For `k` polynomials `f : Fin k → MvPolynomial (Fin r) ℚ` that are `ℚ`-linearly independent,
there exist multi-indices `α : Fin k → (Fin r →₀ ℕ)` with `mvOrder (α i) ≤ i.val`
such that the generalized Wronskian determinant
`Matrix.det (fun i j => mvHasseDeriv (α i) (f j))` is nonzero. -/
theorem generalized_wronskian_ne_zero {r k : ℕ}
    (f : Fin k → MvPolynomial (Fin r) ℚ)
    (hli : LinearIndependent ℚ f) :
    ∃ α : Fin k → (Fin r →₀ ℕ),
      (∀ i : Fin k, mvOrder (α i) ≤ i.val) ∧
      Matrix.det (fun i j : Fin k => mvHasseDeriv (α i) (f j)) ≠ 0 := by
  classical
  let R := MvPolynomial (Fin r) ℚ
  let F := FractionRing R
  have : CharZero R :=
    charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin r) ℚ)
  have : CharZero F :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R F)
  let vec : (Fin r →₀ ℕ) → (Fin k → F) :=
    fun β j => algebraMap R F (mvHasseDeriv β (f j))
  let W : ℕ → Submodule F (Fin k → F) :=
    fun d => Submodule.span F { v | ∃ β : Fin r →₀ ℕ, mvOrder β ≤ d ∧ v = vec β }
  have hW_mono : ∀ {d1 d2 : ℕ}, d1 ≤ d2 → W d1 ≤ W d2 := by
    intro d1 d2 hd
    apply Submodule.span_mono
    rintro v ⟨β, hβ, rfl⟩
    exact ⟨β, hβ.trans hd, rfl⟩
  have hstep_vec : ∀ (h : Fin r) (β : Fin r →₀ ℕ),
      (fun j => fracPDeriv h (vec β j)) =
        ((β h + 1 : ℕ) : F) • vec (β + Finsupp.single h 1) := by
    intro h β; ext j
    change fracPDeriv h (algebraMap R F (mvHasseDeriv β (f j))) =
      ((β h + 1 : ℕ) : F) * algebraMap R F (mvHasseDeriv (β + Finsupp.single h 1) (f j))
    rw [fracPDeriv_algebraMap, pderiv_mvHasseDeriv, MvPolynomial.smul_eq_C_mul, map_mul]
    congr 1
    change algebraMap R F (MvPolynomial.C ((β h + 1 : ℕ) : ℚ)) = ((β h + 1 : ℕ) : F)
    rw [map_natCast, map_natCast]
  -- Key stability: if W d = W (d + 1), then vec β ∈ W d for ALL β
  have hW_stable : ∀ d : ℕ, W d = W (d + 1) → ∀ β : Fin r →₀ ℕ, vec β ∈ W d := by
    intro d heq
    have hpd_mem : ∀ (h : Fin r) (v : Fin k → F), v ∈ W d → (fun j => fracPDeriv h (v j)) ∈ W d := by
      intro h v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨β, hβ, rfl⟩
        rw [hstep_vec h β]
        apply Submodule.smul_mem
        rw [heq]
        apply Submodule.subset_span
        refine ⟨β + Finsupp.single h 1, ?_, rfl⟩
        rw [mvOrder_add, mvOrder_single]
        omega
      · have : (fun l : Fin k => fracPDeriv h ((0 : Fin k → F) l)) = 0 := by
          ext _; exact fracPDeriv_zero h
        rw [this]; exact (W d).zero_mem
      · intro x y _ _ hx hy
        have : (fun j => fracPDeriv h ((x + y) j)) =
            (fun j => fracPDeriv h (x j)) + (fun j => fracPDeriv h (y j)) := by
          ext j; exact fracPDeriv_add h (x j) (y j)
        rw [this]; exact (W d).add_mem hx hy
      · intro c x hx_mem hx
        have : (fun j => fracPDeriv h ((c • x) j)) =
            c • (fun j => fracPDeriv h (x j)) + (fracPDeriv h c) • x := by
          ext j
          change fracPDeriv h (c * x j) = c * fracPDeriv h (x j) + fracPDeriv h c * x j
          rw [fracPDeriv_mul]; ring
        rw [this]
        exact (W d).add_mem ((W d).smul_mem c hx) ((W d).smul_mem (fracPDeriv h c) hx_mem)
    intro β
    generalize hord : mvOrder β = n
    induction n generalizing β with
    | zero =>
      apply Submodule.subset_span
      exact ⟨β, by omega, rfl⟩
    | succ n ih =>
      obtain ⟨h, hh⟩ : ∃ h : Fin r, 0 < β h := by
        by_contra hall
        push Not at hall
        have : mvOrder β = 0 := Finset.sum_eq_zero fun h _ => Nat.eq_zero_of_le_zero (hall h)
        omega
      let β' := β - Finsupp.single h 1
      have hβ_eq : β = β' + Finsupp.single h 1 := by
        ext i
        by_cases hi : i = h
        · subst hi; simp [β']; omega
        · simp [β', Finsupp.single_eq_of_ne hi]
      have hβ'_ord : mvOrder β' = n := by
        have := congrArg mvOrder hβ_eq
        rw [mvOrder_add, mvOrder_single] at this
        omega
      have hmem' : vec β' ∈ W d := ih β' hβ'_ord
      have hpd := hpd_mem h (vec β') hmem'
      rw [hstep_vec h β', ← hβ_eq] at hpd
      have hc_ne : ((β' h + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have : vec β = ((β' h + 1 : ℕ) : F)⁻¹ • (((β' h + 1 : ℕ) : F) • vec β) := by
        rw [inv_smul_smul₀ hc_ne]
      rw [this]
      exact (W d).smul_mem _ hpd
  -- If W d = W (d + 1), then W d = ⊤
  have hW_top : ∀ d : ℕ, W d = W (d + 1) → W d = ⊤ := by
    intro d heq
    by_contra hne
    have hex : ∃ lam : Fin k → F, lam ≠ 0 ∧ ∀ v ∈ W d, ∑ j : Fin k, lam j * v j = 0 := by
      have hlt : Module.finrank F (W d) < Module.finrank F (Fin k → F) := by
        rw [← finrank_top F (Fin k → F)]
        exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      have hker_pos : 0 < Module.finrank F (LinearMap.ker (W d).subtype.dualMap) := by
        have hrr := LinearMap.finrank_range_add_finrank_ker (W d).subtype.dualMap
        have hdom : Module.finrank F (Module.Dual F (Fin k → F)) = Module.finrank F (Fin k → F) :=
          Subspace.dual_finrank_eq
        have hcod : Module.finrank F (Module.Dual F (W d)) = Module.finrank F (W d) :=
          Subspace.dual_finrank_eq
        have hrange_le : Module.finrank F (LinearMap.range (W d).subtype.dualMap) ≤
            Module.finrank F (Module.Dual F (W d)) := Submodule.finrank_le _
        omega
      have hker_ne : LinearMap.ker (W d).subtype.dualMap ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_pos
        omega
      obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      refine ⟨fun j => φ (Pi.single j 1), ?_, ?_⟩
      · intro h0
        apply hφ_ne
        ext v
        have hv : (Pi.single v (1 : F) : Fin k → F) = Pi.single v 1 := rfl
        have := congrFun h0 v
        simpa using this
      · intro v hv
        have hker : φ v = 0 := by
          have := LinearMap.mem_ker.mp hφ_mem
          exact congrArg (fun g => g ⟨v, hv⟩) this
        have hv_eq : v = ∑ j : Fin k, v j • Pi.single j 1 := by
          ext i; simp [Pi.single_apply]
        rw [hv_eq, map_sum] at hker
        simpa [map_smul, smul_eq_mul, mul_comm] using hker
    let suppSize (lam : Fin k → F) : ℕ := (Finset.univ.filter fun j => lam j ≠ 0).card
    let valid (n : ℕ) : Prop := ∃ lam : Fin k → F, lam ≠ 0 ∧ suppSize lam = n ∧
      ∀ v ∈ W d, ∑ j : Fin k, lam j * v j = 0
    have hex_n : ∃ n, valid n := by
      obtain ⟨lam, hne, horth⟩ := hex
      exact ⟨suppSize lam, lam, hne, rfl, horth⟩
    set nmin := Nat.find hex_n with hnmin_def
    obtain ⟨lam, hlam_ne, hlam_card, hlam_orth⟩ := Nat.find_spec hex_n
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin k, lam j0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hlam_ne (funext hall)
    let μ : Fin k → F := (lam j0)⁻¹ • lam
    have hμ_j0 : μ j0 = 1 := by simp [μ, inv_mul_cancel₀ hj0]
    have hμ_supp : suppSize μ = nmin := by
      rw [hnmin_def, ← hlam_card]
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ, Pi.smul_apply, smul_eq_mul,
        ne_eq, mul_eq_zero, inv_eq_zero, hj0, false_or]
    have hμ_orth : ∀ v ∈ W d, ∑ j : Fin k, μ j * v j = 0 := fun v hv => by
      calc ∑ j : Fin k, μ j * v j
          = (lam j0)⁻¹ * ∑ j : Fin k, lam j * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp [μ]; ring
        _ = 0 := by rw [hlam_orth v hv, mul_zero]
    have hμ_const : ∀ j : Fin k, ∃ c : ℚ, μ j = algebraMap R F (MvPolynomial.C c) := by
      intro j
      apply eq_rat_of_fracPDeriv_eq_zero
      intro h
      let dμ : Fin k → F := fun l => fracPDeriv h (μ l)
      have hdμ_orth : ∀ v ∈ W d, ∑ l : Fin k, dμ l * v l = 0 := by
        intro v hv
        have hpd_v : (fun l => fracPDeriv h (v l)) ∈ W d := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨β, _, rfl⟩
            rw [hstep_vec h β]
            exact (W d).smul_mem _ (hW_stable d heq (β + Finsupp.single h 1))
          · have : (fun l : Fin k => fracPDeriv h ((0 : Fin k → F) l)) = 0 := by
              ext _; exact fracPDeriv_zero h
            rw [this]; exact (W d).zero_mem
          · intro x y _ _ hx hy
            have : (fun l => fracPDeriv h ((x + y) l)) =
                (fun l => fracPDeriv h (x l)) + (fun l => fracPDeriv h (y l)) := by
              ext l; exact fracPDeriv_add h (x l) (y l)
            rw [this]; exact (W d).add_mem hx hy
          · intro c x hx_mem hx
            have : (fun l => fracPDeriv h ((c • x) l)) =
                c • (fun l => fracPDeriv h (x l)) + (fracPDeriv h c) • x := by
              ext l
              change fracPDeriv h (c * x l) = c * fracPDeriv h (x l) + fracPDeriv h c * x l
              rw [fracPDeriv_mul]; ring
            rw [this]
            exact (W d).add_mem ((W d).smul_mem c hx) ((W d).smul_mem (fracPDeriv h c) hx_mem)
        have h0 := congrArg (fracPDeriv h) (hμ_orth v hv)
        rw [fracPDeriv_sum, fracPDeriv_zero] at h0
        have h0' : ∑ l : Fin k, (dμ l * v l + μ l * fracPDeriv h (v l)) = 0 := by
          rw [← h0]
          apply Finset.sum_congr rfl; intro l _
          exact (fracPDeriv_mul h (μ l) (v l)).symm
        rw [Finset.sum_add_distrib] at h0'
        have hrest : ∑ l : Fin k, μ l * fracPDeriv h (v l) = 0 := hμ_orth _ hpd_v
        rw [hrest, add_zero] at h0'
        exact h0'
      have hdμ_zero : dμ = 0 := by
        by_contra hdμ_ne
        have hlt : suppSize dμ < nmin := by
          rw [← hμ_supp]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro l hl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
            intro hμl
            apply hl
            show fracPDeriv h (μ l) = 0
            rw [hμl, fracPDeriv_zero]
          · intro heq_s
            have hj0_mem : j0 ∈ Finset.univ.filter fun l => μ l ≠ 0 := by
              simp [hμ_j0]
            rw [← heq_s] at hj0_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dμ, hμ_j0] at hj0_mem
            exact hj0_mem (fracPDeriv_one h)
        exact Nat.find_min hex_n hlt ⟨dμ, hdμ_ne, rfl, hdμ_orth⟩
      exact congrFun hdμ_zero j
    choose c hc using hμ_const
    have hsum0 : ∑ j : Fin k, c j • f j = 0 := by
      have hv0 : vec 0 ∈ W d := Submodule.subset_span ⟨0, by simp [mvOrder], rfl⟩
      have h0 := hμ_orth (vec 0) hv0
      apply IsFractionRing.injective R F
      rw [map_zero, map_sum]
      calc ∑ j : Fin k, algebraMap R F (c j • f j)
          = ∑ j : Fin k, μ j * vec 0 j := by
            apply Finset.sum_congr rfl; intro j _
            rw [MvPolynomial.smul_eq_C_mul, map_mul, ← hc j]
            simp [vec, mvHasseDeriv_zero]
        _ = 0 := h0
    have hc0 : ∀ j : Fin k, c j = 0 := (Fintype.linearIndependent_iff.mp hli) c hsum0
    have : μ j0 = 0 := by rw [hc j0, hc0 j0, map_zero, map_zero]
    rw [hμ_j0] at this
    exact one_ne_zero this
  -- Build α : Fin k → (Fin r →₀ ℕ) greedily by induction on n ≤ k
  have hbuild : ∀ (n : ℕ), n ≤ k →
      ∃ α : Fin n → (Fin r →₀ ℕ),
        (∀ i : Fin n, mvOrder (α i) ≤ i.val) ∧
        LinearIndependent F (fun i : Fin n => vec (α i)) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
    | succ n ih =>
      obtain ⟨α, hord, hliα⟩ := ih (Nat.le_of_succ_le hn)
      let S := Submodule.span F (Set.range (fun i : Fin n => vec (α i)))
      have hS_finrank : Module.finrank F S = n := by
        rw [finrank_span_eq_card hliα, Fintype.card_fin]
      have hex_β : ∃ β : Fin r →₀ ℕ, mvOrder β ≤ n ∧ vec β ∉ S := by
        by_contra hall
        push Not at hall
        have hW_le_S : W n ≤ S := by
          apply Submodule.span_le.mpr
          rintro _ ⟨β, hβ, rfl⟩
          exact hall β hβ
        have hS_le_W : S ≤ W n := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          apply Submodule.subset_span
          exact ⟨α i, (hord i).trans (Nat.le_of_lt i.isLt), rfl⟩
        have hW_eq_S : W n = S := le_antisymm hW_le_S hS_le_W
        have hW_dim : ∀ d : ℕ, Module.finrank F (W d) < k → d + 1 ≤ Module.finrank F (W d) := by
          intro d hd
          induction d with
          | zero =>
            have hv0_ne : vec 0 ≠ 0 := by
              intro h0
              have hf0_ne : f ⟨0, by omega⟩ ≠ 0 := hli.ne_zero ⟨0, by omega⟩
              have := congrFun h0 ⟨0, by omega⟩
              simp only [vec, mvHasseDeriv_zero, Pi.zero_apply] at this
              exact hf0_ne (IsFractionRing.injective R F (by simpa using this))
            have hne_bot : W 0 ≠ ⊥ := by
              intro hbot
              have hmem : vec 0 ∈ W 0 := Submodule.subset_span ⟨0, by simp [mvOrder], rfl⟩
              rw [hbot, Submodule.mem_bot] at hmem
              exact hv0_ne hmem
            have h1 : 1 ≤ Module.finrank F (W 0) :=
              Nat.pos_of_ne_zero fun h0 => hne_bot (Submodule.finrank_eq_zero.mp h0)
            omega
          | succ d ihd =>
            have hlt_prev : Module.finrank F (W d) < k :=
              lt_of_le_of_lt (Submodule.finrank_mono (hW_mono (Nat.le_succ d))) hd
            have hne_eq : W d ≠ W (d + 1) := by
              intro heq
              have htop := hW_top d heq
              rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hlt_prev
              omega
            have hlt_dim : Module.finrank F (W d) < Module.finrank F (W (d + 1)) :=
              Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hW_mono (Nat.le_succ d)) hne_eq)
            have := ihd hlt_prev
            omega
        have hlt_k : Module.finrank F (W n) < k := by
          rw [hW_eq_S, hS_finrank]; omega
        have := hW_dim n hlt_k
        rw [hW_eq_S, hS_finrank] at this
        omega
      obtain ⟨β, hβ_ord, hβ_not⟩ := hex_β
      let α' : Fin (n + 1) → (Fin r →₀ ℕ) := Fin.snoc α β
      refine ⟨α', ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last => simpa [α'] using hβ_ord
        | cast j => simpa [α'] using hord j
      · have hfn_eq : (fun i : Fin (n + 1) => vec (α' i)) = Fin.snoc (fun i : Fin n => vec (α i)) (vec β) := by
          ext i; cases i using Fin.lastCases <;> simp [α']
        rw [hfn_eq]
        exact linearIndependent_finSnoc.mpr ⟨hliα, hβ_not⟩
  obtain ⟨α, hord, hliα⟩ := hbuild k le_rfl
  refine ⟨α, hord, ?_⟩
  intro hdet0
  let M_R : Matrix (Fin k) (Fin k) R := fun i j => mvHasseDeriv (α i) (f j)
  let M_F : Matrix (Fin k) (Fin k) F := (algebraMap R F).mapMatrix M_R
  have hdetF : M_F.det = 0 := by
    change ((algebraMap R F).mapMatrix M_R).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  have hdetF_T : M_Fᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetF_T
  have hsum : ∑ i : Fin k, c i • vec (α i) = 0 := by
    ext j
    have h0 := congrFun hc_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_F, RingHom.mapMatrix_apply,
      M_R] at h0
    change ∑ x : Fin k, (algebraMap R F) (mvHasseDeriv (α x) (f j)) * c x = 0 at h0
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vec, mul_comm] using h0
  exact hc_ne (funext ((Fintype.linearIndependent_iff.mp hliα) c hsum))

/-! ### Part 2: Multivariate `L¹` Norm and Height Bounds -/

/-- The `ℓ¹`-norm of a multivariate integer polynomial: sum of absolute values of coefficients. -/
def mvL1Norm {r : ℕ} (P : MvPolynomial (Fin r) ℤ) : ℕ :=
  ∑ α ∈ P.support, (P.coeff α).natAbs

lemma mvL1Norm_zero {r : ℕ} : mvL1Norm (0 : MvPolynomial (Fin r) ℤ) = 0 := by
  simp [mvL1Norm]

lemma mvL1Norm_eq_sum_subset {r : ℕ} (P : MvPolynomial (Fin r) ℤ) (S : Finset (Fin r →₀ ℕ))
    (hsub : P.support ⊆ S) :
    mvL1Norm P = ∑ α ∈ S, (P.coeff α).natAbs := by
  unfold mvL1Norm
  apply Finset.sum_subset hsub
  intro α _ hα
  simp [MvPolynomial.notMem_support_iff.mp hα]

lemma mvPolyHeight_le_mvL1Norm {r : ℕ} (P : MvPolynomial (Fin r) ℤ) :
    mvPolyHeight P ≤ mvL1Norm P := by
  unfold mvPolyHeight mvL1Norm
  apply Finset.sup_le; intro α hα
  exact Finset.single_le_sum (f := fun β => (P.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα

lemma mvL1Norm_monomial {r : ℕ} (α : Fin r →₀ ℕ) (c : ℤ) :
    mvL1Norm (MvPolynomial.monomial α c) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc; simp [mvL1Norm]
  · rw [mvL1Norm_eq_sum_subset _ {α} (by
      rw [MvPolynomial.support_monomial, ite_eq_right hc])]
    simp [MvPolynomial.coeff_monomial]

lemma mvL1Norm_add_le {r : ℕ} (P Q : MvPolynomial (Fin r) ℤ) :
    mvL1Norm (P + Q) ≤ mvL1Norm P + mvL1Norm Q := by
  classical
  let S := P.support ∪ Q.support
  rw [mvL1Norm_eq_sum_subset (P + Q) S MvPolynomial.support_add,
      mvL1Norm_eq_sum_subset P S Finset.subset_union_left,
      mvL1Norm_eq_sum_subset Q S Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro α _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact Int.natAbs_add_le _ _

lemma mvL1Norm_sum_le {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) :
    mvL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvL1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma mvL1Norm_smul_eq {r : ℕ} (c : ℤ) (P : MvPolynomial (Fin r) ℤ) :
    mvL1Norm (c • P) = c.natAbs * mvL1Norm P := by
  by_cases hc : c = 0
  · subst hc; simp [mvL1Norm_zero]
  · rw [mvL1Norm_eq_sum_subset (c • P) P.support MvPolynomial.support_smul,
        mvL1Norm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]

lemma mvL1Norm_mul_le {r : ℕ} (P Q : MvPolynomial (Fin r) ℤ) :
    mvL1Norm (P * Q) ≤ mvL1Norm P * mvL1Norm Q := by
  have hP : P = ∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α) := P.as_sum
  have hQ : Q = ∑ β ∈ Q.support, MvPolynomial.monomial β (Q.coeff β) := Q.as_sum
  calc mvL1Norm (P * Q)
      = mvL1Norm (∑ α ∈ P.support, ∑ β ∈ Q.support,
          MvPolynomial.monomial (α + β) (P.coeff α * Q.coeff β)) := by
        have hmul : P * Q = ∑ α ∈ P.support, ∑ β ∈ Q.support,
            MvPolynomial.monomial (α + β) (P.coeff α * Q.coeff β) := by
          calc P * Q
              = (∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α)) * Q :=
                congrArg (· * Q) hP
            _ = ∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α) * Q := Finset.sum_mul _ _ _
            _ = ∑ α ∈ P.support, ∑ β ∈ Q.support,
                  MvPolynomial.monomial (α + β) (P.coeff α * Q.coeff β) := by
                apply Finset.sum_congr rfl; intro α _
                rw [congrArg (MvPolynomial.monomial α (P.coeff α) * ·) hQ, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro β _
                rw [MvPolynomial.monomial_mul_monomial]
        exact congrArg mvL1Norm hmul
    _ ≤ ∑ α ∈ P.support, mvL1Norm (∑ β ∈ Q.support,
          MvPolynomial.monomial (α + β) (P.coeff α * Q.coeff β)) := mvL1Norm_sum_le _ _
    _ ≤ ∑ α ∈ P.support, ∑ β ∈ Q.support,
          mvL1Norm (MvPolynomial.monomial (α + β) (P.coeff α * Q.coeff β)) := by
        apply Finset.sum_le_sum; intro α _; exact mvL1Norm_sum_le _ _
    _ = ∑ α ∈ P.support, ∑ β ∈ Q.support, (P.coeff α).natAbs * (Q.coeff β).natAbs := by
        apply Finset.sum_congr rfl; intro α _
        apply Finset.sum_congr rfl; intro β _
        rw [mvL1Norm_monomial, Int.natAbs_mul]
    _ = mvL1Norm P * mvL1Norm Q := by
        unfold mvL1Norm
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro α _
        rw [← Finset.mul_sum]

lemma mvL1Norm_prod_le {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) :
    mvL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    have : (1 : MvPolynomial (Fin r) ℤ) = MvPolynomial.monomial 0 1 := by simp
    rw [this, mvL1Norm_monomial]; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mvL1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma mvL1Norm_le_prod_mul_height {r : ℕ} (P : MvPolynomial (Fin r) ℤ) (d : Fin r → ℕ)
    (hd : ∀ α ∈ P.support, ∀ h : Fin r, α h ≤ d h) :
    mvL1Norm P ≤ (∏ h : Fin r, (d h + 1)) * mvPolyHeight P := by
  let S : Finset (Fin r →₀ ℕ) :=
    (Fintype.piFinset fun h : Fin r => Finset.range (d h + 1)).image Finsupp.equivFunOnFinite.symm
  have hsub : P.support ⊆ S := by
    intro α hα
    simp only [S, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨α, fun h => Nat.lt_succ_of_le (hd α hα h), by ext h; simp [Finsupp.equivFunOnFinite]⟩
  calc mvL1Norm P
      ≤ ∑ _α ∈ P.support, mvPolyHeight P :=
        Finset.sum_le_sum fun α _ => natAbs_coeff_le_mvPolyHeight P α
    _ = P.support.card * mvPolyHeight P := by simp
    _ ≤ S.card * mvPolyHeight P := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (Fintype.piFinset fun h : Fin r => Finset.range (d h + 1)).card * mvPolyHeight P :=
        Nat.mul_le_mul_right _ Finset.card_image_le
    _ = (∏ h : Fin r, (d h + 1)) * mvPolyHeight P := by
        simp [Fintype.card_piFinset]

lemma mvL1Norm_mvHasseDeriv_le {r : ℕ} (P : MvPolynomial (Fin r) ℤ) (d : Fin r → ℕ)
    (hd : ∀ α ∈ P.support, ∀ h : Fin r, α h ≤ d h) (I : Fin r →₀ ℕ) :
    mvL1Norm (mvHasseDeriv I P) ≤ (∏ h : Fin r, 2 ^ d h) * mvL1Norm P := by
  have hP : P = ∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α) := P.as_sum
  calc mvL1Norm (mvHasseDeriv I P)
      = mvL1Norm (∑ α ∈ P.support, mvHasseDeriv I (MvPolynomial.monomial α (P.coeff α))) := by
        congr 1; conv_lhs => rw [hP]; rw [map_sum]
    _ ≤ ∑ α ∈ P.support, mvL1Norm (mvHasseDeriv I (MvPolynomial.monomial α (P.coeff α))) :=
        mvL1Norm_sum_le _ _
    _ ≤ ∑ α ∈ P.support, (∏ h : Fin r, 2 ^ d h) * (P.coeff α).natAbs := by
        apply Finset.sum_le_sum; intro α hα
        rw [mvHasseDeriv_monomial]
        split_ifs
        · rw [mvL1Norm_monomial, Int.natAbs_mul, Int.natAbs_natCast]
          apply Nat.mul_le_mul_right
          unfold mvChoose
          gcongr with h
          calc Nat.choose (α h) (I h)
              ≤ ∑ k ∈ Finset.range (α h + 1), Nat.choose (α h) k := by
                by_cases hle : I h ≤ α h
                · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                    (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
                · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hle)]; exact Nat.zero_le _
            _ = 2 ^ α h := Nat.sum_range_choose _
            _ ≤ 2 ^ d h := Nat.pow_le_pow_right (by norm_num) (hd α hα h)
        · rw [mvL1Norm_zero]; exact Nat.zero_le _
    _ = (∏ h : Fin r, 2 ^ d h) * mvL1Norm P := by
        rw [← Finset.mul_sum]; rfl

lemma mvL1Norm_det_le {r k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin r) ℤ))
    (B : ℕ) (hB : ∀ i j, mvL1Norm (M i j) ≤ B) :
    mvL1Norm M.det ≤ k.factorial * B ^ k := by
  rw [Matrix.det_apply]
  calc mvL1Norm (∑ σ : Equiv.Perm (Fin k),
          Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k),
          mvL1Norm (Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i) := mvL1Norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := by
        apply Finset.sum_le_sum; intro σ _
        have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
          cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
          | inl h => simp [h]
          | inr h => simp [h]
        change mvL1Norm ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin k, M (σ i) i) ≤ B ^ k
        rw [mvL1Norm_smul_eq, hsign, one_mul]
        calc mvL1Norm (∏ i : Fin k, M (σ i) i)
            ≤ ∏ i : Fin k, mvL1Norm (M (σ i) i) := mvL1Norm_prod_le _ _
          _ ≤ ∏ _i : Fin k, B := by gcongr with i; exact hB (σ i) i
          _ = B ^ k := by simp
    _ = k.factorial * B ^ k := by simp [Fintype.card_perm]

lemma mvDegree_mvHasseDeriv_le {r : ℕ} (P : MvPolynomial (Fin r) ℤ) (d : Fin r → ℕ)
    (hd : ∀ α ∈ P.support, ∀ h : Fin r, α h ≤ d h) (I : Fin r →₀ ℕ) :
    ∀ β ∈ (mvHasseDeriv I P).support, ∀ h : Fin r, β h ≤ d h := by
  intro β hβ h
  have hne : P.coeff (β + I) ≠ 0 := by
    intro h0
    apply MvPolynomial.mem_support_iff.mp hβ
    rw [mvHasseDeriv_coeff, h0, mul_zero]
  have hmem : β + I ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have := hd (β + I) hmem h
  simp only [Finsupp.add_apply] at this
  omega

lemma mvDegree_det_le {r k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin r) ℤ))
    (d : Fin r → ℕ) (hd : ∀ i j, ∀ α ∈ (M i j).support, ∀ h, α h ≤ d h) :
    ∀ α ∈ M.det.support, ∀ h, α h ≤ k * d h := by
  intro α hα h
  rw [Matrix.det_apply] at hα
  have hsum := MvPolynomial.support_sum hα
  rw [Finset.mem_biUnion] at hsum
  obtain ⟨σ, _, hσ⟩ := hsum
  have hsmul : α ∈ (∏ i : Fin k, M (σ i) i).support :=
    MvPolynomial.support_smul hσ
  have hprod : ∀ (s : Finset (Fin k)) (g : Fin k → MvPolynomial (Fin r) ℤ),
      (∀ i ∈ s, ∀ β ∈ (g i).support, β h ≤ d h) →
      ∀ β ∈ (∏ i ∈ s, g i).support, β h ≤ s.card * d h := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro β hβ
      rw [Finset.prod_empty] at hβ
      have : (1 : MvPolynomial (Fin r) ℤ) = MvPolynomial.monomial 0 1 := by simp
      rw [this, MvPolynomial.support_monomial, ite_eq_right (by norm_num)] at hβ
      rw [Finset.mem_singleton.mp hβ]; simp
    | insert a s ha ih =>
      intro β hβ
      rw [Finset.prod_insert ha] at hβ
      have hmul := MvPolynomial.support_mul (g a) (∏ i ∈ s, g i) hβ
      rw [Finset.mem_add] at hmul
      obtain ⟨α1, hα1, α2, hα2, rfl⟩ := hmul
      simp only [Finsupp.add_apply, Finset.card_insert_of_notMem ha, Nat.succ_mul]
      have h1 := hg a (Finset.mem_insert_self a s) α1 hα1
      have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) α2 hα2
      omega
  simpa using hprod Finset.univ (fun i => M (σ i) i) (fun i _ β hβ => hd (σ i) i β hβ h) α hsmul

/-! ### Part 3: Base Case `m = 1` of Roth's Lemma -/

/-- Algebra equivalence `MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R`. -/
noncomputable def mvFin1Equiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X))
    (Polynomial.aeval (MvPolynomial.X 0))
    (by
      apply Polynomial.algHom_ext
      simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [Subsingleton.elim i 0]
      simp)

private lemma mvFin1Equiv_monomial {R : Type*} [CommRing R] (α : Fin 1 →₀ ℕ) (c : R) :
    mvFin1Equiv R (MvPolynomial.monomial α c) = Polynomial.monomial (α 0) c := by
  change MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.monomial α c) =
    Polynomial.monomial (α 0) c
  rw [MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

private lemma mvFin1Equiv_coeff {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) (n : ℕ) :
    (mvFin1Equiv R P).coeff n = P.coeff (Finsupp.single 0 n) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp [map_add, hP, hQ]
  | monomial α c =>
    rw [mvFin1Equiv_monomial, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : α 0 = n ↔ α = Finsupp.single 0 n := by
      constructor
      · intro h; apply Finsupp.ext; intro i; rw [Subsingleton.elim i 0, h]; simp
      · intro h; rw [h]; simp
    simp [hiff]

private lemma mvFin1Equiv_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin 1) R) :
    mvFin1Equiv S (MvPolynomial.map f P) = (mvFin1Equiv R P).map f := by
  ext n
  rw [mvFin1Equiv_coeff, MvPolynomial.coeff_map, Polynomial.coeff_map, mvFin1Equiv_coeff]

private lemma hasseDeriv_fin1_eval (P : MvPolynomial (Fin 1) ℤ) (i : ℕ) (x : ℚ) :
    MvPolynomial.eval (fun _ => x) (mvHasseDeriv (Finsupp.single 0 i) (MvPolynomial.map (Int.castRingHom ℚ) P)) =
      (Polynomial.hasseDeriv i (mvFin1Equiv ℚ (MvPolynomial.map (Int.castRingHom ℚ) P))).eval x := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp [map_add, hP, hQ]
  | monomial α c =>
    simp only [MvPolynomial.map_monomial, mvHasseDeriv_monomial, mvFin1Equiv_monomial,
      Polynomial.hasseDeriv_monomial]
    have hle_iff : Finsupp.single (0 : Fin 1) i ≤ α ↔ i ≤ α 0 := by
      constructor
      · intro h; simpa using h 0
      · intro h j; rw [Subsingleton.elim j 0]; simpa using h
    have hch : mvChoose α (Finsupp.single 0 i) = (α 0).choose i := by
      unfold mvChoose
      rw [Finset.prod_eq_single 0]
      · simp
      · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    by_cases hi : i ≤ α 0
    · rw [ite_eq_left (hle_iff.mpr hi), MvPolynomial.eval_monomial,
          Polynomial.eval_monomial, hch]
      rw [Finsupp.prod_fintype _ _ (by simp)]
      simp [Finsupp.tsub_apply]
    · rw [ite_eq_right (fun h => hi (hle_iff.mp h)), map_zero,
          Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
      simp

/-- If `P : Polynomial ℤ` is nonzero, `gcd(p, q) = 1`, `q ≥ 1`, and
`∀ i < t, (Polynomial.hasseDeriv i (P.map (Int.castRingHom ℚ))).eval (p / q) = 0`,
then `q ^ t ≤ P.leadingCoeff.natAbs`. -/
private lemma poly_mult_bound {P : Polynomial ℤ} (hP : P ≠ 0) {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Int.gcd p q = 1) (t : ℕ)
    (hvan : ∀ i < t,
      (Polynomial.hasseDeriv i (P.map (Int.castRingHom ℚ))).eval ((p : ℚ) / (q : ℚ)) = 0) :
    q ^ t ≤ P.leadingCoeff.natAbs := by
  induction t generalizing P with
  | zero =>
    simp only [pow_zero]
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP))
  | succ t ih =>
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let lin : Polynomial ℤ := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
    have hlin_prim : lin.IsPrimitive := by
      intro c hc
      have hc_q : c ∣ (q : ℤ) := by
        have := (Polynomial.C_dvd_iff_dvd_coeff c lin).mp hc 1
        simp only [lin, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0), sub_zero] at this
        exact this
      have hc_p : c ∣ p := by
        have := (Polynomial.C_dvd_iff_dvd_coeff c lin).mp hc 0
        simpa [lin, Polynomial.coeff_C] using this
      have : c.natAbs ∣ Int.gcd p q :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hc_p) (by simpa using Int.natAbs_dvd_natAbs.mpr hc_q)
      rw [hcop] at this
      exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one this)
    have hlin_dvd_rat : lin.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
      have hroot : (P.map (Int.castRingHom ℚ)).eval ((p : ℚ) / (q : ℚ)) = 0 := by
        simpa [Polynomial.hasseDeriv_zero] using hvan 0 (Nat.zero_lt_succ t)
      have hX_dvd : (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ∣ P.map (Int.castRingHom ℚ) :=
        Polynomial.dvd_iff_isRoot.mpr hroot
      have hlin_eq : lin.map (Int.castRingHom ℚ) =
          Polynomial.C (q : ℚ) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) := by
        simp only [lin, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Int.coe_castRingHom, mul_sub, ← map_mul, mul_div_cancel₀ _ hq_ne]
        simp
      rw [hlin_eq]
      exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hq_ne)).mul_left_dvd.mpr hX_dvd
    have hlin_dvd_int : lin ∣ P :=
      (hlin_prim.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr hlin_dvd_rat
    obtain ⟨Q, hQ⟩ := hlin_dvd_int
    have hQ_ne : Q ≠ 0 := fun h0 => hP (by rw [hQ, h0, mul_zero])
    have hQ_van : ∀ i < t,
        (Polynomial.hasseDeriv i (Q.map (Int.castRingHom ℚ))).eval ((p : ℚ) / (q : ℚ)) = 0 := by
      intro i hi
      have h0 := hvan (i + 1) (Nat.succ_lt_succ hi)
      rw [hQ, Polynomial.map_mul, Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum] at h0
      have hlin_eval : (lin.map (Int.castRingHom ℚ)).eval ((p : ℚ) / (q : ℚ)) = 0 := by
        simp [lin, mul_div_cancel₀ _ hq_ne]
      have hlin_d1 : Polynomial.hasseDeriv 1 (lin.map (Int.castRingHom ℚ)) = Polynomial.C (q : ℚ) := by
        simp [lin, Polynomial.hasseDeriv_one, Polynomial.derivative_sub, Polynomial.derivative_mul]
      have hlin_dgt : ∀ k : ℕ, 2 ≤ k → Polynomial.hasseDeriv k (lin.map (Int.castRingHom ℚ)) = 0 := by
        intro k hk
        apply Polynomial.ext; intro n
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
        have hcoeff0 : (lin.map (Int.castRingHom ℚ)).coeff (n + k) = 0 := by
          have h1 : 1 ≠ n + k := by omega
          have h2 : n + k ≠ 0 := by omega
          simp only [lin, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_of_ne_zero h2]
          simp [h1]
        simp [hcoeff0]
      rw [Finset.sum_eq_single (1, i)] at h0
      · simp only [Polynomial.eval_mul, hlin_d1, Polynomial.eval_C] at h0
        exact (mul_eq_zero.mp h0).resolve_left hq_ne
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        simp only [Polynomial.eval_mul]
        by_cases ha0 : a = 0
        · rw [ha0, Polynomial.hasseDeriv_zero, LinearMap.id_apply, hlin_eval, zero_mul]
        · by_cases ha1 : a = 1
          · subst ha1
            have hb : b = i := by omega
            subst hb
            exact absurd rfl hne
          · have ha2 : 2 ≤ a := by omega
            rw [hlin_dgt a ha2, Polynomial.eval_zero, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
    have hQ_bd := ih hQ_ne hQ_van
    have hlin_deg : lin.natDegree = 1 := by
      have hq0 : (q : ℤ) ≠ 0 := by omega
      have h1 : (Polynomial.C (q : ℤ) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul_X _ hq0]
      have h2 : (Polynomial.C p).natDegree < (Polynomial.C (q : ℤ) * Polynomial.X).natDegree := by
        rw [Polynomial.natDegree_C, h1]; norm_num
      exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2).trans h1
    have hlin_lc : lin.leadingCoeff = (q : ℤ) := by
      rw [Polynomial.leadingCoeff, hlin_deg]
      simp only [lin, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0), sub_zero]
    rw [hQ, Polynomial.leadingCoeff_mul, hlin_lc, Int.natAbs_mul, Int.natAbs_natCast, pow_succ']
    exact Nat.mul_le_mul_left q hQ_bd

/-- Base case `m = 1` of Roth's Lemma:
if `P : MvPolynomial (Fin 1) ℤ` is nonzero, `gcd(p 0, q 0) = 1`, `q 0 ≥ 2`,
and `H(P) < q_0^{σ * r_0}`, then `¬ hasMvIndexGe P (fun h => p h / q h) r σ`. -/
private lemma roths_lemma_one {P : MvPolynomial (Fin 1) ℤ} (hP : P ≠ 0)
    (r : Fin 1 → ℕ) (hr : 1 ≤ r 0)
    (p : Fin 1 → ℤ) (q : Fin 1 → ℕ)
    (hcop : Int.gcd (p 0) (q 0) = 1) (hq : 2 ≤ q 0)
    {σ : ℝ} (_hσ : 0 < σ)
    (hH : (mvPolyHeight P : ℝ) < (q 0 : ℝ) ^ (σ * (r 0 : ℝ))) :
    ¬ hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) P)
        (fun h => (p h : ℚ) / (q h : ℚ)) r σ := by
  intro hidx
  let Ppoly : Polynomial ℤ := mvFin1Equiv ℤ P
  have hPpoly_ne : Ppoly ≠ 0 :=
    fun h0 => hP ((mvFin1Equiv ℤ).injective (by simpa [Ppoly] using h0))
  let t : ℕ := ⌈σ * (r 0 : ℝ)⌉₊
  have hvan : ∀ i < t,
      (Polynomial.hasseDeriv i (Ppoly.map (Int.castRingHom ℚ))).eval ((p 0 : ℚ) / (q 0 : ℚ)) = 0 := by
    intro i hi
    have hi_lt : (i : ℝ) < σ * (r 0 : ℝ) := Nat.lt_ceil.mp hi
    have hwt : mvWeight r (Finsupp.single 0 i) < σ := by
      unfold mvWeight
      rw [Finset.sum_eq_single 0]
      · simp only [Finsupp.single_eq_same]
        exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr hi_lt
      · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hev := hidx (Finsupp.single 0 i) hwt
    rw [← mvFin1Equiv_map (Int.castRingHom ℚ) P, ← hasseDeriv_fin1_eval P i ((p 0 : ℚ) / (q 0 : ℚ))]
    have hξ : (fun _ : Fin 1 => (p 0 : ℚ) / (q 0 : ℚ)) = (fun h : Fin 1 => (p h : ℚ) / (q h : ℚ)) := by
      ext h; rw [Subsingleton.elim h 0]
    rw [hξ]; exact hev
  have hbd : q 0 ^ t ≤ Ppoly.leadingCoeff.natAbs := poly_mult_bound hPpoly_ne (by omega) hcop t hvan
  have hlc_le : Ppoly.leadingCoeff.natAbs ≤ mvPolyHeight P := by
    rw [Polynomial.leadingCoeff, mvFin1Equiv_coeff]
    exact natAbs_coeff_le_mvPolyHeight P _
  have hqt_le : ((q 0 : ℝ) ^ (σ * (r 0 : ℝ))) ≤ (mvPolyHeight P : ℝ) := by
    calc (q 0 : ℝ) ^ (σ * (r 0 : ℝ))
        ≤ (q 0 : ℝ) ^ (t : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ q 0 by omega))
          exact Nat.le_ceil _
      _ = ((q 0 ^ t : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (mvPolyHeight P : ℝ) := Nat.cast_le.mpr (hbd.trans hlc_le)
  linarith

/-! ### Part 4: Elementary Index Sum Lower Bound & Product Splitting -/

/-- Elementary lower bound used in the inductive step of Roth's Lemma:
for `0 < α ≤ 1`, `r_m ≥ 1`, and `1 ≤ k ≤ r_m + 1`,
`(1 / k) * ∑ l ∈ Finset.range k, max 0 (α - l / r_m) ≥ α ^ 2 / 4`. -/
private lemma index_sum_lower_bound {k r_m : ℕ} (hk : 1 ≤ k) (hrm : 1 ≤ r_m)
    (hkr : k ≤ r_m + 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    α ^ 2 / 4 ≤ (1 / (k : ℝ)) * ∑ l ∈ Finset.range k, max (0 : ℝ) (α - (l : ℝ) / (r_m : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm_pos : (0 : ℝ) < (r_m : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : ℕ := min k (⌊α * (r_m : ℝ)⌋₊ + 1)
  have hL_le_k : L ≤ k := min_le_left _ _
  have hL_pos : 1 ≤ L := le_min hk (Nat.succ_pos _)
  have hsum_ge : ∑ l ∈ Finset.range L, (α - (l : ℝ) / (r_m : ℝ)) ≤
      ∑ l ∈ Finset.range k, max (0 : ℝ) (α - (l : ℝ) / (r_m : ℝ)) := by
    calc ∑ l ∈ Finset.range L, (α - (l : ℝ) / (r_m : ℝ))
        ≤ ∑ l ∈ Finset.range L, max (0 : ℝ) (α - (l : ℝ) / (r_m : ℝ)) :=
          Finset.sum_le_sum fun _ _ => le_max_right _ _
      _ ≤ ∑ l ∈ Finset.range k, max (0 : ℝ) (α - (l : ℝ) / (r_m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono hL_le_k) (fun _ _ _ => le_max_left _ _)
  have hsum_eval : ∑ l ∈ Finset.range L, (α - (l : ℝ) / (r_m : ℝ)) =
      (L : ℝ) * α - ((L : ℝ) * ((L : ℝ) - 1)) / (2 * (r_m : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div]
    have hnat : (∑ l ∈ Finset.range L, (l : ℝ)) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have := Finset.sum_range_id L
      have hcast : ((∑ l ∈ Finset.range L, l : ℕ) : ℝ) = ((L * (L - 1) / 2 : ℕ) : ℝ) :=
        congrArg Nat.cast this
      push_cast at hcast
      rw [hcast]
      have hdvd : 2 ∣ L * (L - 1) := (Nat.even_mul_pred_self L).two_dvd
      rw [Nat.cast_div hdvd (by norm_num)]
      push_cast [Nat.cast_sub hL_pos]
      rfl
    rw [hnat]
    ring
  have hLm1_le : (L : ℝ) - 1 ≤ α * (r_m : ℝ) := by
    have : L ≤ ⌊α * (r_m : ℝ)⌋₊ + 1 := min_le_right _ _
    have h1 : (L : ℝ) ≤ (⌊α * (r_m : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast this
    have h2 : (⌊α * (r_m : ℝ)⌋₊ : ℝ) ≤ α * (r_m : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hsum_half : (L : ℝ) * α / 2 ≤ ∑ l ∈ Finset.range L, (α - (l : ℝ) / (r_m : ℝ)) := by
    rw [hsum_eval]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have : ((L : ℝ) * ((L : ℝ) - 1)) / (2 * (r_m : ℝ)) ≤ ((L : ℝ) * (α * (r_m : ℝ))) / (2 * (r_m : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hLm1_le hL_nn
    have hsimp : ((L : ℝ) * (α * (r_m : ℝ))) / (2 * (r_m : ℝ)) = (L : ℝ) * α / 2 := by
      field_simp
    linarith
  have hLk_ge : α / 2 ≤ (L : ℝ) / (k : ℝ) := by
    by_cases hcase : k ≤ ⌊α * (r_m : ℝ)⌋₊ + 1
    · have hLk : L = k := min_eq_left hcase
      rw [hLk, div_self hk_pos.ne']
      linarith
    · push Not at hcase
      have hL_eq : L = ⌊α * (r_m : ℝ)⌋₊ + 1 := min_eq_right hcase.le
      have hL_gt : α * (r_m : ℝ) < (L : ℝ) := by
        rw [hL_eq]; push_cast; exact Nat.lt_floor_add_one _
      have hk_le_2rm : (k : ℝ) ≤ 2 * (r_m : ℝ) := by
        have : k ≤ 2 * r_m := by omega
        exact_mod_cast this
      calc α / 2 = (α * (r_m : ℝ)) / (2 * (r_m : ℝ)) := by field_simp
        _ ≤ (L : ℝ) / (2 * (r_m : ℝ)) := div_le_div_of_nonneg_right hL_gt.le (by positivity)
        _ ≤ (L : ℝ) / (k : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg L) hk_pos hk_le_2rm
  calc α ^ 2 / 4 = (α / 2) * (α / 2) := by ring
    _ ≤ ((L : ℝ) / (k : ℝ)) * (α / 2) := mul_le_mul_of_nonneg_right hLk_ge (by positivity)
    _ = (1 / (k : ℝ)) * ((L : ℝ) * α / 2) := by ring
    _ ≤ (1 / (k : ℝ)) * ∑ l ∈ Finset.range k, max (0 : ℝ) (α - (l : ℝ) / (r_m : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum_half.trans hsum_ge) (by positivity)

/-! ### Part 5: Split Multi-Index Helpers & Roth's Lemma -/

private lemma mapDomain_castSucc_apply {m : ℕ} (α : Fin m →₀ ℕ) (h : Fin m) :
    (Finsupp.mapDomain Fin.castSucc α) h.castSucc = α h := by
  rw [Finsupp.mapDomain_apply]
  unfold Finsupp.sum
  by_cases hh : h ∈ α.support
  · rw [Finset.sum_eq_single h]
    · simp
    · intro a _ ha
      exact Finsupp.single_eq_of_ne (fun heq => ha (Fin.castSucc_injective m heq.symm))
    · intro hnot; exact absurd hh hnot
  · rw [Finsupp.notMem_support_iff.mp hh]
    apply Finset.sum_eq_zero; intro a ha
    have : a ≠ h := fun heq => hh (heq ▸ ha)
    exact Finsupp.single_eq_of_ne (fun heq => this (Fin.castSucc_injective m heq.symm))

private lemma mapDomain_castSucc_last {m : ℕ} (α : Fin m →₀ ℕ) :
    (Finsupp.mapDomain Fin.castSucc α) (Fin.last m) = 0 :=
  Finsupp.mapDomain_of_notMem_range α (Fin.last m) (by
    rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)

private lemma mapDomain_last_apply {m : ℕ} (β : Fin 1 →₀ ℕ) :
    (Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) β) (Fin.last m) = β 0 := by
  rw [Finsupp.mapDomain_apply]
  unfold Finsupp.sum
  by_cases hh : (0 : Fin 1) ∈ β.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha; exact absurd (Subsingleton.elim a 0) ha
    · intro hnot; exact absurd hh hnot
  · rw [Finsupp.notMem_support_iff.mp hh]
    apply Finset.sum_eq_zero; intro a ha
    exact absurd (Subsingleton.elim a 0 ▸ ha) hh

private lemma mapDomain_last_castSucc {m : ℕ} (β : Fin 1 →₀ ℕ) (h : Fin m) :
    (Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) β) h.castSucc = 0 :=
  Finsupp.mapDomain_of_notMem_range β h.castSucc (by
    rintro ⟨_, hj⟩; exact Fin.castSucc_ne_last h hj.symm)

private lemma comap_mapDomain_castSucc {m : ℕ} (α : Fin m →₀ ℕ) (n : ℕ) :
    (Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last m) n).comapDomain
      Fin.castSucc (Fin.castSucc_injective m).injOn = α := by
  ext h
  simp [Finsupp.comapDomain_apply, mapDomain_castSucc_apply,
    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]

/-- Hasse derivative of a split product `u(X_0, ..., X_{m-1}) * v(X_m)` factors completely. -/
private lemma mvHasseDeriv_split_mul {m : ℕ} {R : Type*} [CommRing R]
    (I : Fin (m + 1) →₀ ℕ)
    (u : MvPolynomial (Fin m) R) (v : MvPolynomial (Fin 1) R) :
    mvHasseDeriv I (MvPolynomial.rename Fin.castSucc u *
        MvPolynomial.rename (fun _ => Fin.last m) v) =
      MvPolynomial.rename Fin.castSucc
        (mvHasseDeriv (I.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) u) *
      MvPolynomial.rename (fun _ => Fin.last m)
        (mvHasseDeriv (Finsupp.single 0 (I (Fin.last m))) v) := by
  let I1 : Fin m →₀ ℕ := I.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
  let I2 : Fin 1 →₀ ℕ := Finsupp.single 0 (I (Fin.last m))
  change mvHasseDeriv I (MvPolynomial.rename Fin.castSucc u *
      MvPolynomial.rename (fun _ => Fin.last m) v) =
    MvPolynomial.rename Fin.castSucc (mvHasseDeriv I1 u) *
    MvPolynomial.rename (fun _ => Fin.last m) (mvHasseDeriv I2 v)
  induction u using MvPolynomial.induction_on' with
  | add u1 u2 h1 h2 =>
    simp only [map_add, add_mul, h1, h2]
  | monomial α a =>
    induction v using MvPolynomial.induction_on' with
    | add v1 v2 h1 h2 =>
      simp only [map_add, mul_add, h1, h2]
    | monomial β b =>
      simp only [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        mvHasseDeriv_monomial]
      set α' := Finsupp.mapDomain Fin.castSucc α
      set β' := Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) β
      have hle_iff : I ≤ α' + β' ↔ I1 ≤ α ∧ I2 ≤ β := by
        constructor
        · intro h
          refine ⟨fun i => ?_, fun i => ?_⟩
          · have hi := h i.castSucc
            simp only [Finsupp.add_apply, mapDomain_castSucc_apply,
              mapDomain_last_castSucc, add_zero, α', β'] at hi
            simpa [I1] using hi
          · rw [Subsingleton.elim i 0]
            have hi := h (Fin.last m)
            simp only [Finsupp.add_apply, mapDomain_castSucc_last,
              mapDomain_last_apply, zero_add, α', β'] at hi
            simpa [I2] using hi
        · rintro ⟨h1, h2⟩ i
          cases i using Fin.lastCases with
          | last =>
            simp only [Finsupp.add_apply, mapDomain_castSucc_last,
              mapDomain_last_apply, zero_add, α', β']
            simpa [I2] using h2 0
          | cast j =>
            simp only [Finsupp.add_apply, mapDomain_castSucc_apply,
              mapDomain_last_castSucc, add_zero, α', β']
            simpa [I1] using h1 j
      have hchoose : mvChoose (α' + β') I = mvChoose α I1 * mvChoose β I2 := by
        unfold mvChoose
        rw [Fin.prod_univ_castSucc]
        simp only [Finsupp.add_apply, mapDomain_castSucc_apply, mapDomain_last_castSucc,
          add_zero, mapDomain_castSucc_last, mapDomain_last_apply, zero_add, α', β']
        rw [show (∏ h : Fin 1, (β h).choose (I2 h)) = (β 0).choose (I (Fin.last m)) by
          rw [Finset.prod_eq_single (0 : Fin 1)]
          · simp [I2]
          · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
          · intro h0; exact absurd (Finset.mem_univ (0 : Fin 1)) h0]
        rfl
      by_cases h1 : I1 ≤ α
      · by_cases h2 : I2 ≤ β
        · have h12 : I ≤ α' + β' := hle_iff.mpr ⟨h1, h2⟩
          rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2]
          simp only [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial]
          have hsupp_eq : α' + β' - I =
              Finsupp.mapDomain Fin.castSucc (α - I1) +
                Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) (β - I2) := by
            apply Finsupp.ext; intro i
            cases i using Fin.lastCases with
            | last =>
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, mapDomain_castSucc_last,
                mapDomain_last_apply, zero_add, α', β']
              simp [I2]
            | cast j =>
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, mapDomain_castSucc_apply,
                mapDomain_last_castSucc, add_zero, α', β']
              simp [I1]
          rw [hsupp_eq, hchoose]; push_cast; ring_nf
        · have hnot : ¬ I ≤ α' + β' := fun h => h2 (hle_iff.mp h).2
          rw [ite_eq_right hnot, ite_eq_left h1, ite_eq_right h2, map_zero, mul_zero]
      · have hnot : ¬ I ≤ α' + β' := fun h => h1 (hle_iff.mp h).1
        rw [ite_eq_right hnot, ite_eq_right h1, map_zero, zero_mul]

/-- Coefficient of a split product `rename W1 * rename W2`. -/
private lemma coeff_split_mul {m : ℕ} {R : Type*} [CommRing R]
    (W1 : MvPolynomial (Fin m) R) (W2 : MvPolynomial (Fin 1) R)
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    (MvPolynomial.rename Fin.castSucc W1 * MvPolynomial.rename (fun _ => Fin.last m) W2).coeff
        (Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last m) (β 0)) =
      W1.coeff α * W2.coeff β := by
  induction W1 using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp [map_add, add_mul, hP, hQ]
  | monomial α' a =>
    induction W2 using MvPolynomial.induction_on' with
    | add P Q hP hQ =>
      simp [map_add, mul_add, hP, hQ]
    | monomial β' b =>
      simp only [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.coeff_monomial]
      have hlast_eq : Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) β =
          Finsupp.single (Fin.last m) (β 0) := by
        apply Finsupp.ext; intro i
        cases i using Fin.lastCases with
        | last => simp [mapDomain_last_apply]
        | cast h => simp [mapDomain_last_castSucc, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]
      have hiff : Finsupp.mapDomain Fin.castSucc α' +
            Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) β' =
            Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last m) (β 0) ↔
          α' = α ∧ β' = β := by
        constructor
        · intro heq
          refine ⟨?_, ?_⟩
          · apply Finsupp.ext; intro h
            have := congrFun (congrArg DFunLike.coe heq) h.castSucc
            simpa [mapDomain_castSucc_apply, mapDomain_last_castSucc,
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)] using this
          · apply Finsupp.ext; intro h
            rw [Subsingleton.elim h 0]
            have := congrFun (congrArg DFunLike.coe heq) (Fin.last m)
            simpa [mapDomain_castSucc_last, mapDomain_last_apply] using this
        · rintro ⟨rfl, rfl⟩
          rw [hlast_eq]
      by_cases h1 : α' = α
      · by_cases h2 : β' = β
        · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
        · have hnot : ¬ (α' = α ∧ β' = β) := fun h => h2 h.2
          rw [ite_eq_right (mt hiff.mp hnot), ite_eq_right h2, mul_zero]
      · have hnot : ¬ (α' = α ∧ β' = β) := fun h => h1 h.1
        rw [ite_eq_right (mt hiff.mp hnot), ite_eq_right h1, zero_mul]

/-- If `W = W_1(X_0, ..., X_{m-1}) * W_2(X_m)` over `ℚ`, and neither `W_1` has index `≥ σ_1`
nor `W_2` has index `≥ σ_2`, then `W` does not have index `≥ σ_1 + σ_2`. -/
private lemma not_hasMvIndexGe_split_mul {m : ℕ}
    (W1 : MvPolynomial (Fin m) ℚ) (W2 : MvPolynomial (Fin 1) ℚ)
    (ξ : Fin (m + 1) → ℚ) (r : Fin (m + 1) → ℕ) {σ1 σ2 : ℝ}
    (h1 : ¬ hasMvIndexGe W1 (fun h => ξ h.castSucc) (fun h => r h.castSucc) σ1)
    (h2 : ¬ hasMvIndexGe W2 (fun _ => ξ (Fin.last m)) (fun _ => r (Fin.last m)) σ2) :
    ¬ hasMvIndexGe
        (MvPolynomial.rename Fin.castSucc W1 * MvPolynomial.rename (fun _ => Fin.last m) W2)
        ξ r (σ1 + σ2) := by
  unfold hasMvIndexGe at h1 h2
  push Not at h1 h2
  obtain ⟨I1, hI1_wt, hI1_ne⟩ := h1
  obtain ⟨I2, hI2_wt, hI2_ne⟩ := h2
  let I : Fin (m + 1) →₀ ℕ :=
    Finsupp.mapDomain Fin.castSucc I1 + Finsupp.single (Fin.last m) (I2 0)
  intro hW
  have hI_wt : mvWeight r I < σ1 + σ2 := by
    unfold mvWeight at hI1_wt hI2_wt ⊢
    rw [Fin.sum_univ_castSucc]
    have hsum1 : ∑ h : Fin m, (I h.castSucc : ℝ) / (r h.castSucc : ℝ) =
        ∑ h : Fin m, (I1 h : ℝ) / (r h.castSucc : ℝ) := by
      apply Finset.sum_congr rfl; intro h _
      have : I h.castSucc = I1 h := by
        simp [I, mapDomain_castSucc_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]
      rw [this]
    have hlast : I (Fin.last m) = I2 0 := by
      simp [I, mapDomain_castSucc_last]
    have hsum2 : ∑ h : Fin 1, (I2 h : ℝ) / (r (Fin.last m) : ℝ) =
        (I2 0 : ℝ) / (r (Fin.last m) : ℝ) := by
      rw [Finset.sum_eq_single (0 : Fin 1)]
      · intro h _ hh; exact absurd (Subsingleton.elim h 0) hh
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin 1)) h0
    rw [hsum1, hlast]
    rw [hsum2] at hI2_wt
    linarith
  have hev := hW I hI_wt
  rw [mvHasseDeriv_split_mul, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hev
  have hI1_eq : I.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn = I1 :=
    comap_mapDomain_castSucc I1 (I2 0)
  have hI2_eq : Finsupp.single (0 : Fin 1) (I (Fin.last m)) = I2 := by
    apply Finsupp.ext; intro j; rw [Subsingleton.elim j 0]
    simp [I, mapDomain_castSucc_last]
  rw [hI1_eq, hI2_eq] at hev
  have hξ1 : ξ ∘ Fin.castSucc = fun h : Fin m => ξ h.castSucc := rfl
  have hξ2 : ξ ∘ (fun _ : Fin 1 => Fin.last m) = fun _ : Fin 1 => ξ (Fin.last m) := rfl
  rw [hξ1, hξ2] at hev
  exact (mul_ne_zero hI1_ne hI2_ne) hev

/-- **Roth's Lemma** (Schmidt 1980, Ch. VI, Theorem 10B / Roth 1955):
For every `m ≥ 1` and `σ > 0`, there exist positive parameters `ω` and `η` such that
for any nonzero `P : MvPolynomial (Fin m) ℤ` with partial degrees `≤ r h` (where `r h ≥ 1`
and `r_{h+1} ≤ ω * r_h`), and any rational points `p h / q h` in lowest terms with `q h ≥ 2`,
`q_h^{r_h} ≥ q_0^{r_0}`, `H(P) ≤ q_0^{η * r_0}`, and `2^{1/η} ≤ q_0`,
the weighted index of `P` at `(p h / q h)` with respect to `r` is `< σ`. -/
theorem roths_lemma (m : ℕ) (hm : 1 ≤ m) (σ : ℝ) (hσ : 0 < σ) :
    ∃ ω η : ℝ, 0 < ω ∧ 0 < η ∧
      ∀ (P : MvPolynomial (Fin m) ℤ), P ≠ 0 →
      ∀ (r : Fin m → ℕ), (∀ h, 1 ≤ r h) →
        (∀ α ∈ P.support, ∀ h, α h ≤ r h) →
        (∀ (h : Fin m) (hh : h.val + 1 < m), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
      ∀ (p : Fin m → ℤ) (q : Fin m → ℕ),
        (∀ h, Int.gcd (p h) (q h) = 1) →
        (∀ h, 2 ≤ q h) →
        (∀ h, (q ⟨0, hm⟩ : ℝ) ^ (r ⟨0, hm⟩) ≤ (q h : ℝ) ^ (r h)) →
        (mvPolyHeight P : ℝ) ≤ (q ⟨0, hm⟩ : ℝ) ^ (η * (r ⟨0, hm⟩ : ℝ)) →
        (2 : ℝ) ^ (1 / η) ≤ (q ⟨0, hm⟩ : ℝ) →
        ¬ hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) P)
            (fun h => (p h : ℚ) / (q h : ℚ)) r σ := by
  classical
  induction m generalizing σ with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · -- Base case: m + 1 = 1
      subst hm0
      refine ⟨1 / 2, min (σ / 2) 1, by norm_num, by positivity, ?_⟩
      intro P hP r hr _ _ p q hcop hq _ hH _
      apply roths_lemma_one hP r (hr 0) p q (hcop 0) (hq 0) hσ
      have hq_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (show 1 < q 0 by have := hq 0; omega)
      have hlt_exp : min (σ / 2) 1 * (r 0 : ℝ) < σ * (r 0 : ℝ) := by
        apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr (by have := hr 0; omega))
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact lt_of_le_of_lt hH (Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hlt_exp)
    · -- Inductive step: m ≥ 1, prove for m + 1
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      let σ' : ℝ := min σ 1
      have hσ'_pos : 0 < σ' := lt_min hσ one_pos
      have hσ'_le1 : σ' ≤ 1 := min_le_right σ 1
      have hσ'_le : σ' ≤ σ := min_le_left σ 1
      let σ1 : ℝ := σ' ^ 2 / 32
      let σ2 : ℝ := σ' ^ 2 / 32
      have hσ1_pos : 0 < σ1 := by positivity
      obtain ⟨ω1, η1, hω1_pos, hη1_pos, hIH⟩ := ih hm1 σ1 hσ1_pos
      let ω : ℝ := min (min ω1 (1 / 2)) (σ' / 2)
      let η : ℝ := (1 / 7) * min (min η1 σ2) 1
      have hω_pos : 0 < ω := lt_min (lt_min hω1_pos (by norm_num)) (by positivity)
      have hη_pos : 0 < η := by positivity
      have hω_le_ω1 : ω ≤ ω1 := (min_le_left _ _).trans (min_le_left _ _)
      have hω_le_half : ω ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hω_le_σ' : ω ≤ σ' / 2 := min_le_right _ _
      have h6η_le_η1 : 6 * η ≤ η1 := by
        have : min (min η1 σ2) 1 ≤ η1 := (min_le_left _ _).trans (min_le_left _ _)
        change 6 * ((1 / 7) * min (min η1 σ2) 1) ≤ η1
        linarith
      have h6η_lt_σ2 : 6 * η < σ2 := by
        have : min (min η1 σ2) 1 ≤ σ2 := (min_le_left _ _).trans (min_le_right _ _)
        have hσ2_pos : 0 < σ2 := by positivity
        change 6 * ((1 / 7) * min (min η1 σ2) 1) < σ2
        linarith
      refine ⟨ω, η, hω_pos, hη_pos, ?_⟩
      intro P hP r hr hdeg hratio p q hcop hq hq_mono hH hq0_big hidx_σ
      have hidx : hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) P)
          (fun h => (p h : ℚ) / (q h : ℚ)) r σ' :=
        hasMvIndexGe_mono hσ'_le hidx_σ
      let ξ : Fin (m + 1) → ℚ := fun h => (p h : ℚ) / (q h : ℚ)
      let Pq : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.map (Int.castRingHom ℚ) P
      -- Decompose Pq = ∑_{j=0}^{k-1} u_j(X_0, ..., X_{m-1}) * v_j(X_m) with minimal k
      let canDecomp (k : ℕ) : Prop :=
        ∃ (u : Fin k → MvPolynomial (Fin m) ℚ) (v : Fin k → MvPolynomial (Fin 1) ℚ),
          Pq = ∑ j : Fin k,
            MvPolynomial.rename Fin.castSucc (u j) *
            MvPolynomial.rename (fun _ => Fin.last m) (v j)
      have hex_decomp : canDecomp (r (Fin.last m) + 1) := by
        let coeff_d (d : Fin (r (Fin.last m) + 1)) : MvPolynomial (Fin m) ℚ :=
          ∑ γ ∈ Pq.support, if γ (Fin.last m) = d.val then
            MvPolynomial.monomial (γ.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) (Pq.coeff γ)
          else 0
        refine ⟨coeff_d, fun d => MvPolynomial.X 0 ^ d.val, ?_⟩
        have hcalc : Pq = ∑ d : Fin (r (Fin.last m) + 1),
            MvPolynomial.rename Fin.castSucc (coeff_d d) *
            MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) (MvPolynomial.X 0 ^ d.val) := by
          calc Pq = ∑ γ ∈ Pq.support, MvPolynomial.monomial γ (Pq.coeff γ) := Pq.as_sum
            _ = ∑ γ ∈ Pq.support, ∑ d : Fin (r (Fin.last m) + 1),
                  if γ (Fin.last m) = d.val then
                    MvPolynomial.rename Fin.castSucc
                      (MvPolynomial.monomial (γ.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) (Pq.coeff γ)) *
                    MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) (MvPolynomial.X 0 ^ d.val)
                  else 0 := by
                apply Finset.sum_congr rfl; intro γ hγ
                have hγ_lt : γ (Fin.last m) < r (Fin.last m) + 1 := by
                  have hmem_P : γ ∈ P.support := by
                    by_contra hnot
                    exact MvPolynomial.mem_support_iff.mp hγ (by
                      change (MvPolynomial.map (Int.castRingHom ℚ) P).coeff γ = 0
                      rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
                  exact Nat.lt_succ_of_le (hdeg γ hmem_P (Fin.last m))
                rw [Finset.sum_eq_single ⟨γ (Fin.last m), hγ_lt⟩]
                · simp only [↓reduceIte, MvPolynomial.rename_monomial,
                    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
                  have hγ_eq : γ =
                      Finsupp.mapDomain Fin.castSucc (γ.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) +
                        Finsupp.single (Fin.last m) (γ (Fin.last m)) := by
                    apply Finsupp.ext; intro i
                    cases i using Fin.lastCases with
                    | last => simp [mapDomain_castSucc_last]
                    | cast h => simp [mapDomain_castSucc_apply, Finsupp.comapDomain_apply]
                  simp only [Finsupp.mapDomain_single]
                  exact congrArg (fun x => MvPolynomial.monomial x (Pq.coeff γ)) hγ_eq
                · intro d _ hd
                  have : γ (Fin.last m) ≠ d.val := fun heq => hd (Fin.ext heq.symm)
                  simp [this]
                · intro h0; exact absurd (Finset.mem_univ _) h0
            _ = ∑ d : Fin (r (Fin.last m) + 1),
                  MvPolynomial.rename Fin.castSucc (coeff_d d) *
                  MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) (MvPolynomial.X 0 ^ d.val) := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro d _
                simp only [coeff_d, map_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro γ _
                split_ifs <;> simp
        exact hcalc
      let k : ℕ := Nat.find ⟨r (Fin.last m) + 1, hex_decomp⟩
      have hk_le : k ≤ r (Fin.last m) + 1 := Nat.find_min' _ hex_decomp
      obtain ⟨u, v, hPq_eq⟩ := Nat.find_spec ⟨r (Fin.last m) + 1, hex_decomp⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hPq0 : Pq = 0 := by
          rw [hPq_eq]
          apply Finset.sum_eq_zero; intro j _
          exact absurd j.isLt (by omega)
        exact hP (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
          (by simpa [Pq] using hPq0))
      -- Helper to shrink a decomposition when one component is linearly dependent
      have shrink_u : ∀ (u' : Fin k → MvPolynomial (Fin m) ℚ) (v' : Fin k → MvPolynomial (Fin 1) ℚ),
          Pq = ∑ j : Fin k, MvPolynomial.rename Fin.castSucc (u' j) * MvPolynomial.rename (fun _ => Fin.last m) (v' j) →
          LinearIndependent ℚ u' := by
        intro u' v' hEq
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hne; push Not at hne
        obtain ⟨j0, hj0⟩ := hne
        have huj0 : u' j0 = - ∑ j ∈ Finset.univ.erase j0, (c j / c j0) • u' j := by
          have h1 : c j0 • u' j0 + ∑ j ∈ Finset.univ.erase j0, c j • u' j = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun j => c j • u' j) (Finset.mem_univ j0)]
            exact hc
          have h2 : c j0 • u' j0 = - ∑ j ∈ Finset.univ.erase j0, c j • u' j :=
            eq_neg_of_add_eq_zero_left h1
          have h3 := congrArg ((c j0)⁻¹ • ·) h2
          rw [inv_smul_smul₀ hj0, smul_neg, Finset.smul_sum] at h3
          rw [h3]; congr 1; apply Finset.sum_congr rfl; intro j _
          rw [smul_smul, div_eq_inv_mul]
        let e : Fin (k - 1) → Fin k :=
          fun i => if i.val < j0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have he_inj : Function.Injective e := fun a b hab => by
          ext; dsimp only [e] at hab
          split_ifs at hab <;> simp only [Fin.mk.injEq] at hab <;> omega
        have hrange : Finset.univ.image e = Finset.univ.erase j0 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨i, rfl⟩ heq
            dsimp only [e] at heq
            split_ifs at heq <;> simp only [Fin.ext_iff] at heq <;> omega
          · intro hx
            by_cases hlt : x.val < j0.val
            · exact ⟨⟨x.val, by omega⟩, by simp [e, hlt]⟩
            · have hgt : j0.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hx (Fin.ext h.symm))
              refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
              have hnot : ¬ x.val - 1 < j0.val := by omega
              apply Fin.ext
              dsimp only [e]
              rw [ite_eq_right hnot]
              dsimp only
              omega
        have hsmall : canDecomp (k - 1) := by
          refine ⟨fun i => u' (e i),
            fun i => v' (e i) - (c (e i) / c j0) • v' j0, ?_⟩
          rw [hEq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0), huj0]
          rw [map_neg, map_sum, neg_mul, Finset.sum_mul]
          rw [show -(∑ j ∈ Finset.univ.erase j0,
              MvPolynomial.rename Fin.castSucc ((c j / c j0) • u' j) *
              MvPolynomial.rename (fun _ => Fin.last m) (v' j0)) =
            ∑ j ∈ Finset.univ.erase j0,
              -(MvPolynomial.rename Fin.castSucc ((c j / c j0) • u' j) *
              MvPolynomial.rename (fun _ => Fin.last m) (v' j0)) from by rw [Finset.sum_neg_distrib]]
          rw [← Finset.sum_add_distrib]
          rw [← hrange, Finset.sum_image (fun a _ b _ hab => he_inj hab)]
          apply Finset.sum_congr rfl; intro i _
          simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_sub, MvPolynomial.rename_C]
          ring
        exact Nat.find_min ⟨r (Fin.last m) + 1, hex_decomp⟩ (by omega : k - 1 < k) hsmall
      have hu_li : LinearIndependent ℚ u := shrink_u u v hPq_eq
      have hv_li : LinearIndependent ℚ v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hne; push Not at hne
        obtain ⟨j0, hj0⟩ := hne
        have hvj0 : v j0 = - ∑ j ∈ Finset.univ.erase j0, (c j / c j0) • v j := by
          have h1 : c j0 • v j0 + ∑ j ∈ Finset.univ.erase j0, c j • v j = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ j0)]
            exact hc
          have h2 : c j0 • v j0 = - ∑ j ∈ Finset.univ.erase j0, c j • v j :=
            eq_neg_of_add_eq_zero_left h1
          have h3 := congrArg ((c j0)⁻¹ • ·) h2
          rw [inv_smul_smul₀ hj0, smul_neg, Finset.smul_sum] at h3
          rw [h3]; congr 1; apply Finset.sum_congr rfl; intro j _
          rw [smul_smul, div_eq_inv_mul]
        let e : Fin (k - 1) → Fin k :=
          fun i => if i.val < j0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have he_inj : Function.Injective e := fun a b hab => by
          ext; dsimp only [e] at hab
          split_ifs at hab <;> simp only [Fin.mk.injEq] at hab <;> omega
        have hrange : Finset.univ.image e = Finset.univ.erase j0 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨i, rfl⟩ heq
            dsimp only [e] at heq
            split_ifs at heq <;> simp only [Fin.ext_iff] at heq <;> omega
          · intro hx
            by_cases hlt : x.val < j0.val
            · exact ⟨⟨x.val, by omega⟩, by simp [e, hlt]⟩
            · have hgt : j0.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hx (Fin.ext h.symm))
              refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
              have hnot : ¬ x.val - 1 < j0.val := by omega
              apply Fin.ext
              dsimp only [e]
              rw [ite_eq_right hnot]
              dsimp only
              omega
        have hsmall : canDecomp (k - 1) := by
          refine ⟨fun i => u (e i) - (c (e i) / c j0) • u j0,
            fun i => v (e i), ?_⟩
          rw [hPq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0), hvj0]
          rw [map_neg, map_sum, mul_neg, Finset.mul_sum,
            show -∑ j ∈ Finset.univ.erase j0,
                MvPolynomial.rename Fin.castSucc (u j0) *
                MvPolynomial.rename (fun _ => Fin.last m) ((c j / c j0) • v j) =
              ∑ j ∈ Finset.univ.erase j0,
                -(MvPolynomial.rename Fin.castSucc (u j0) *
                MvPolynomial.rename (fun _ => Fin.last m) ((c j / c j0) • v j)) from by
              rw [Finset.sum_neg_distrib],
            ← Finset.sum_add_distrib, ← hrange,
            Finset.sum_image (fun a _ b _ hab => he_inj hab)]
          apply Finset.sum_congr rfl; intro i _
          simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_sub, MvPolynomial.rename_C]
          ring
        exact Nat.find_min ⟨r (Fin.last m) + 1, hex_decomp⟩ (by omega : k - 1 < k) hsmall
      -- Apply Generalized Wronskian to u and v
      obtain ⟨α, hα_ord, hW1_ne⟩ := generalized_wronskian_ne_zero u hu_li
      obtain ⟨β, hβ_ord, hW2_ne⟩ := generalized_wronskian_ne_zero v hv_li
      let W1 : MvPolynomial (Fin m) ℚ := Matrix.det (fun i j : Fin k => mvHasseDeriv (α i) (u j))
      let W2 : MvPolynomial (Fin 1) ℚ := Matrix.det (fun i j : Fin k => mvHasseDeriv (β i) (v j))
      -- Construct integer matrix M_{i, l} = D_{(α i, β l)} P
      let γ (i l : Fin k) : Fin (m + 1) →₀ ℕ :=
        Finsupp.mapDomain Fin.castSucc (α i) + Finsupp.single (Fin.last m) (β l 0)
      let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (m + 1)) ℤ) :=
        fun i l => mvHasseDeriv (γ i l) P
      let W : MvPolynomial (Fin (m + 1)) ℤ := M.det
      -- Show map ℚ W = rename W1 * rename W2
      have hW_eq : MvPolynomial.map (Int.castRingHom ℚ) W =
          MvPolynomial.rename Fin.castSucc W1 * MvPolynomial.rename (fun _ => Fin.last m) W2 := by
        let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (m + 1)) ℚ) :=
          fun i j => MvPolynomial.rename Fin.castSucc (mvHasseDeriv (α i) (u j))
        let B : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (m + 1)) ℚ) :=
          fun l j => MvPolynomial.rename (fun _ => Fin.last m) (mvHasseDeriv (β l) (v j))
        have hM_map : (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix M = A * Bᵀ := by
          apply Matrix.ext; intro i l
          change MvPolynomial.map (Int.castRingHom ℚ) (mvHasseDeriv (γ i l) P) = ∑ j : Fin k, A i j * B l j
          rw [← mvHasseDeriv_map]
          change mvHasseDeriv (γ i l) Pq = ∑ j : Fin k, A i j * B l j
          rw [hPq_eq, map_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [mvHasseDeriv_split_mul]
          have h1 : (γ i l).comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn = α i :=
            comap_mapDomain_castSucc (α i) (β l 0)
          have h2 : Finsupp.single (0 : Fin 1) (γ i l (Fin.last m)) = β l := by
            apply Finsupp.ext; intro x; rw [Subsingleton.elim x 0]
            simp [γ, mapDomain_castSucc_last]
          rw [h1, h2]
        have hdet_eq : MvPolynomial.map (Int.castRingHom ℚ) W = A.det * B.det := by
          have := congrArg Matrix.det hM_map
          rw [Matrix.det_mul, Matrix.det_transpose] at this
          simpa [W, RingHom.map_det] using this
        rw [hdet_eq]
        have hA : A.det = MvPolynomial.rename Fin.castSucc W1 := by
          let M1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℚ) :=
            fun i j => mvHasseDeriv (α i) (u j)
          have hA_eq : A = (MvPolynomial.rename Fin.castSucc).toRingHom.mapMatrix M1 := rfl
          rw [hA_eq, ← RingHom.map_det]; rfl
        have hB : B.det = MvPolynomial.rename (fun _ => Fin.last m) W2 := by
          let M2 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 1) ℚ) :=
            fun l j => mvHasseDeriv (β l) (v j)
          have hB_eq : B = (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m)).toRingHom.mapMatrix M2 := rfl
          rw [hB_eq, ← RingHom.map_det]; rfl
        rw [hA, hB]
      -- Bound W's partial degrees and height
      let r' : Fin (m + 1) → ℕ := fun h => k * r h
      have hW_deg : ∀ α' ∈ W.support, ∀ h, α' h ≤ r' h :=
        mvDegree_det_le M r (fun i l => mvDegree_mvHasseDeriv_le P r hdeg (γ i l))
      have hW_height : (mvPolyHeight W : ℝ) ≤ ((q 0 : ℝ) ^ (r 0)) ^ (6 * η * (k : ℝ)) := by
        have hsum_r : ∑ h : Fin (m + 1), r h ≤ 2 * r 0 := by
          have hgeom : ∀ (n : ℕ) (hn : n < m + 1),
              (r ⟨n, hn⟩ : ℝ) ≤ (1 / 2 : ℝ) ^ n * (r 0 : ℝ) := by
            intro n hn
            induction n with
            | zero => simp
            | succ n ihn =>
              have hstep := hratio ⟨n, by omega⟩ hn
              have hprev := ihn (by omega)
              calc (r ⟨n + 1, hn⟩ : ℝ)
                  ≤ ω * (r ⟨n, by omega⟩ : ℝ) := hstep
                _ ≤ (1 / 2) * (r ⟨n, by omega⟩ : ℝ) :=
                    mul_le_mul_of_nonneg_right hω_le_half (Nat.cast_nonneg _)
                _ ≤ (1 / 2) * ((1 / 2) ^ n * (r 0 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hprev (by norm_num)
                _ = (1 / 2) ^ (n + 1) * (r 0 : ℝ) := by ring
          have hsum_real : (∑ h : Fin (m + 1), (r h : ℝ)) ≤ 2 * (r 0 : ℝ) := by
            calc ∑ h : Fin (m + 1), (r h : ℝ)
                ≤ ∑ h : Fin (m + 1), (1 / 2 : ℝ) ^ h.val * (r 0 : ℝ) :=
                  Finset.sum_le_sum fun h _ => hgeom h.val h.isLt
              _ = (∑ n ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ n) * (r 0 : ℝ) := by
                  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n => (1 / 2 : ℝ) ^ n)]
              _ ≤ 2 * (r 0 : ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
                  have hden : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
                  rw [hden]
                  linarith
          exact_mod_cast hsum_real
        have hB : ∀ i l, mvL1Norm (M i l) ≤ 4 ^ (2 * r 0) * mvPolyHeight P := by
          intro i l
          calc mvL1Norm (mvHasseDeriv (γ i l) P)
              ≤ (∏ h : Fin (m + 1), 2 ^ r h) * mvL1Norm P := mvL1Norm_mvHasseDeriv_le P r hdeg _
            _ ≤ (∏ h : Fin (m + 1), 2 ^ r h) * ((∏ h : Fin (m + 1), (r h + 1)) * mvPolyHeight P) :=
                Nat.mul_le_mul_left _ (mvL1Norm_le_prod_mul_height P r hdeg)
            _ = (∏ h : Fin (m + 1), 2 ^ r h * (r h + 1)) * mvPolyHeight P := by
                rw [← mul_assoc, ← Finset.prod_mul_distrib]
            _ ≤ (∏ h : Fin (m + 1), 4 ^ r h) * mvPolyHeight P := by
                apply Nat.mul_le_mul_right
                gcongr with h
                have h2 : r h + 1 ≤ 2 ^ r h := Nat.succ_le_of_lt Nat.lt_two_pow_self
                calc 2 ^ r h * (r h + 1) ≤ 2 ^ r h * 2 ^ r h := Nat.mul_le_mul_left _ h2
                  _ = 4 ^ r h := by rw [← mul_pow]; norm_num
            _ = 4 ^ (∑ h : Fin (m + 1), r h) * mvPolyHeight P := by
                rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ 4 ^ (2 * r 0) * mvPolyHeight P :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hsum_r)
        have hfact : k.factorial ≤ (2 ^ r 0) ^ k := by
          have hk_le_2 : k ≤ 2 ^ r 0 := by
            have hnoninc : ∀ n (hn : n < m + 1), r ⟨n, hn⟩ ≤ r 0 := by
              intro n hn
              induction n with
              | zero => exact le_rfl
              | succ n ihn =>
                have hs := hratio ⟨n, by omega⟩ hn
                have : (r ⟨n + 1, hn⟩ : ℝ) ≤ (r ⟨n, by omega⟩ : ℝ) :=
                  hs.trans (by
                    have := mul_le_mul_of_nonneg_right hω_le_half (Nat.cast_nonneg (r ⟨n, by omega⟩))
                    linarith)
                exact (Nat.cast_le.mp this).trans (ihn (by omega))
            have hrm_le : r (Fin.last m) ≤ r 0 := hnoninc m (by omega)
            calc k ≤ r (Fin.last m) + 1 := hk_le
              _ ≤ r 0 + 1 := Nat.add_le_add_right hrm_le 1
              _ ≤ 2 ^ r 0 := Nat.succ_le_of_lt Nat.lt_two_pow_self
          calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
            _ ≤ (2 ^ r 0) ^ k := Nat.pow_le_pow_left hk_le_2 k
        have hW_nat : mvPolyHeight W ≤ (32 ^ r 0 * mvPolyHeight P) ^ k := by
          calc mvPolyHeight W
              ≤ mvL1Norm W := mvPolyHeight_le_mvL1Norm W
            _ ≤ k.factorial * (4 ^ (2 * r 0) * mvPolyHeight P) ^ k := mvL1Norm_det_le M _ hB
            _ ≤ (2 ^ r 0) ^ k * (4 ^ (2 * r 0) * mvPolyHeight P) ^ k :=
                Nat.mul_le_mul_right _ hfact
            _ = (2 ^ r 0 * (4 ^ (2 * r 0) * mvPolyHeight P)) ^ k := by rw [← mul_pow]
            _ = (32 ^ r 0 * mvPolyHeight P) ^ k := by
                congr 1; rw [← mul_assoc]
                congr 1
                rw [show (4 : ℕ) ^ (2 * r 0) = 16 ^ r 0 by rw [pow_mul]; norm_num, ← mul_pow]
                norm_num
        have h32 : (32 : ℝ) ≤ (q 0 : ℝ) ^ (5 * η) := by
          calc (32 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ (5 * η) := by
                rw [← Real.rpow_mul (by norm_num)]
                have : (1 / η) * (5 * η) = 5 := by field_simp
                rw [this]; norm_num
            _ ≤ (q 0 : ℝ) ^ (5 * η) := Real.rpow_le_rpow (by positivity) hq0_big (by positivity)
        have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := by
          have := hq 0; exact_mod_cast (by omega : 0 < q 0)
        calc (mvPolyHeight W : ℝ)
            ≤ (((32 : ℝ) ^ r 0) * (mvPolyHeight P : ℝ)) ^ k := by exact_mod_cast hW_nat
          _ ≤ ((((q 0 : ℝ) ^ (5 * η)) ^ r 0) * ((q 0 : ℝ) ^ (η * (r 0 : ℝ)))) ^ k := by
              apply pow_le_pow_left₀ (by positivity)
              apply mul_le_mul (pow_le_pow_left₀ (by norm_num) h32 _) hH (Nat.cast_nonneg _) (by positivity)
          _ = ((q 0 : ℝ) ^ (6 * η * (r 0 : ℝ))) ^ (k : ℝ) := by
              rw [← Real.rpow_natCast ((q 0 : ℝ) ^ (5 * η)), ← Real.rpow_mul hq0_pos.le,
                  ← Real.rpow_add hq0_pos, ← Real.rpow_natCast]
              congr 2; ring
          _ = ((q 0 : ℝ) ^ (r 0)) ^ (6 * η * (k : ℝ)) := by
              rw [← Real.rpow_mul hq0_pos.le, ← Real.rpow_natCast (q 0 : ℝ),
                  ← Real.rpow_mul hq0_pos.le]
              congr 1; ring
      -- Extract integer polynomials U(X_0, ..., X_{m-1}) and V(X_m) as coefficients of W
      obtain ⟨β0, hβ0_mem⟩ : ∃ β0, β0 ∈ W2.support :=
        MvPolynomial.support_nonempty.mpr hW2_ne
      obtain ⟨α0, hα0_mem⟩ : ∃ α0, α0 ∈ W1.support :=
        MvPolynomial.support_nonempty.mpr hW1_ne
      let c2 : ℚ := W2.coeff β0
      let c1 : ℚ := W1.coeff α0
      have hc2_ne : c2 ≠ 0 := MvPolynomial.mem_support_iff.mp hβ0_mem
      have hc1_ne : c1 ≠ 0 := MvPolynomial.mem_support_iff.mp hα0_mem
      let U : MvPolynomial (Fin m) ℤ :=
        ∑ γ' ∈ W.support,
          if γ' (Fin.last m) = β0 0 then
            MvPolynomial.monomial (γ'.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) (W.coeff γ')
          else 0
      let V : MvPolynomial (Fin 1) ℤ :=
        ∑ γ' ∈ W.support,
          if γ'.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn = α0 then
            MvPolynomial.monomial (Finsupp.single 0 (γ' (Fin.last m))) (W.coeff γ')
          else 0
      have hU_coeff : ∀ α' : Fin m →₀ ℕ,
          U.coeff α' = W.coeff (Finsupp.mapDomain Fin.castSucc α' + Finsupp.single (Fin.last m) (β0 0)) := by
        intro α'
        let target := Finsupp.mapDomain Fin.castSucc α' + Finsupp.single (Fin.last m) (β0 0)
        simp only [U, MvPolynomial.coeff_sum]
        by_cases hmem : target ∈ W.support
        · rw [Finset.sum_eq_single target]
          · have hlast : target (Fin.last m) = β0 0 := by simp [target, mapDomain_castSucc_last]
            rw [ite_eq_left hlast, comap_mapDomain_castSucc α' (β0 0), MvPolynomial.coeff_monomial,
              ite_eq_left rfl]
          · intro γ' _ hne
            split_ifs with hlast
            · rw [MvPolynomial.coeff_monomial]
              have hne_c : γ'.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn ≠ α' := by
                intro heq
                apply hne; ext i
                cases i using Fin.lastCases with
                | last => simp [target, mapDomain_castSucc_last, hlast]
                | cast h =>
                  have hh := congrFun (congrArg DFunLike.coe heq) h
                  simp only [Finsupp.comapDomain_apply] at hh
                  simp [target, mapDomain_castSucc_apply,
                    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h), hh]
              simp [hne_c]
            · rfl
          · intro h0; exact absurd hmem h0
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          apply Finset.sum_eq_zero; intro γ' hγ'
          split_ifs with hlast
          · rw [MvPolynomial.coeff_monomial]
            have hne_c : γ'.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn ≠ α' := by
              intro heq
              apply hmem
              have : target = γ' := by
                ext i
                cases i using Fin.lastCases with
                | last => simp [target, mapDomain_castSucc_last, hlast]
                | cast h =>
                  have hh := congrFun (congrArg DFunLike.coe heq) h
                  simp only [Finsupp.comapDomain_apply] at hh
                  simp [target, mapDomain_castSucc_apply,
                    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h), hh]
              rwa [this]
            simp [hne_c]
          · rfl
      have hV_coeff : ∀ β' : Fin 1 →₀ ℕ,
          V.coeff β' = W.coeff (Finsupp.mapDomain Fin.castSucc α0 + Finsupp.single (Fin.last m) (β' 0)) := by
        intro β'
        let target := Finsupp.mapDomain Fin.castSucc α0 + Finsupp.single (Fin.last m) (β' 0)
        simp only [V, MvPolynomial.coeff_sum]
        by_cases hmem : target ∈ W.support
        · rw [Finset.sum_eq_single target]
          · have hcom : target.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn = α0 :=
              comap_mapDomain_castSucc α0 (β' 0)
            rw [ite_eq_left hcom, MvPolynomial.coeff_monomial]
            have hlast : Finsupp.single (0 : Fin 1) (target (Fin.last m)) = β' := by
              apply Finsupp.ext; intro j; rw [Subsingleton.elim j 0]; simp [target, mapDomain_castSucc_last]
            rw [ite_eq_left hlast]
          · intro γ' _ hne
            split_ifs with hcom
            · rw [MvPolynomial.coeff_monomial]
              have hne_s : Finsupp.single (0 : Fin 1) (γ' (Fin.last m)) ≠ β' := by
                intro heq
                apply hne; ext i
                cases i using Fin.lastCases with
                | last =>
                  have := congrFun (congrArg DFunLike.coe heq) 0
                  simp at this
                  simp [target, mapDomain_castSucc_last, this]
                | cast h =>
                  have hh := congrFun (congrArg DFunLike.coe hcom) h
                  simp only [Finsupp.comapDomain_apply] at hh
                  simp [target, mapDomain_castSucc_apply,
                    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h), hh]
              simp [hne_s]
            · rfl
          · intro h0; exact absurd hmem h0
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          apply Finset.sum_eq_zero; intro γ' hγ'
          split_ifs with hcom
          · rw [MvPolynomial.coeff_monomial]
            have hne_s : Finsupp.single (0 : Fin 1) (γ' (Fin.last m)) ≠ β' := by
              intro heq
              apply hmem
              have : target = γ' := by
                ext i
                cases i using Fin.lastCases with
                | last =>
                  have := congrFun (congrArg DFunLike.coe heq) 0
                  simp at this
                  simp [target, mapDomain_castSucc_last, this]
                | cast h =>
                  have hh := congrFun (congrArg DFunLike.coe hcom) h
                  simp only [Finsupp.comapDomain_apply] at hh
                  simp [target, mapDomain_castSucc_apply,
                    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h), hh]
              rwa [this]
            simp [hne_s]
          · rfl
      have hU_eq : MvPolynomial.map (Int.castRingHom ℚ) U = c2 • W1 := by
        ext α'
        rw [MvPolynomial.coeff_map, hU_coeff, ← MvPolynomial.coeff_map, hW_eq,
          coeff_split_mul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
      have hV_eq : MvPolynomial.map (Int.castRingHom ℚ) V = c1 • W2 := by
        ext β'
        rw [MvPolynomial.coeff_map, hV_coeff, ← MvPolynomial.coeff_map, hW_eq,
          coeff_split_mul, MvPolynomial.coeff_smul, smul_eq_mul]
      have hU_ne : U ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hU_eq
        exact (smul_ne_zero hc2_ne hW1_ne) hU_eq.symm
      have hV_ne : V ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hV_eq
        exact (smul_ne_zero hc1_ne hW2_ne) hV_eq.symm
      have hU_height : mvPolyHeight U ≤ mvPolyHeight W := by
        unfold mvPolyHeight
        apply Finset.sup_le; intro α' _
        rw [hU_coeff]
        exact natAbs_coeff_le_mvPolyHeight W _
      have hV_height : mvPolyHeight V ≤ mvPolyHeight W := by
        unfold mvPolyHeight
        apply Finset.sup_le; intro β' _
        rw [hV_coeff]
        exact natAbs_coeff_le_mvPolyHeight W _
      have hU_deg : ∀ α' ∈ U.support, ∀ h : Fin m, α' h ≤ r' h.castSucc := by
        intro α' hα' h
        have hmem : Finsupp.mapDomain Fin.castSucc α' + Finsupp.single (Fin.last m) (β0 0) ∈ W.support := by
          rw [MvPolynomial.mem_support_iff, ← hU_coeff]
          exact MvPolynomial.mem_support_iff.mp hα'
        have := hW_deg _ hmem h.castSucc
        simpa [mapDomain_castSucc_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)] using this
      -- Apply IH to U
      have hU_not_idx : ¬ hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) U)
          (fun h => ξ h.castSucc) (fun h => r' h.castSucc) σ1 := by
        apply hIH U hU_ne (fun h => r' h.castSucc)
        · intro h; exact Nat.mul_pos hk_pos (hr h.castSucc)
        · exact hU_deg
        · intro h hh
          have := hratio h.castSucc (by dsimp only [Fin.val_castSucc]; omega)
          calc (r' ⟨h.val + 1, by omega⟩ : ℝ)
              = (k : ℝ) * (r ⟨h.val + 1, by omega⟩ : ℝ) := by simp [r']
            _ ≤ (k : ℝ) * (ω * (r h.castSucc : ℝ)) :=
                mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k)
            _ = ω * (r' h.castSucc : ℝ) := by simp [r']; ring
            _ ≤ ω1 * (r' h.castSucc : ℝ) :=
                mul_le_mul_of_nonneg_right hω_le_ω1 (Nat.cast_nonneg _)
        · intro h; exact hcop h.castSucc
        · intro h; exact hq h.castSucc
        · intro h
          have := hq_mono h.castSucc
          calc (q ⟨0, hm⟩ : ℝ) ^ (r' ⟨0, hm⟩)
              = ((q ⟨0, hm⟩ : ℝ) ^ (r ⟨0, hm⟩)) ^ k := by simp [r', pow_mul']
            _ ≤ ((q h.castSucc : ℝ) ^ (r h.castSucc)) ^ k := pow_le_pow_left₀ (by positivity) this k
            _ = (q h.castSucc : ℝ) ^ (r' h.castSucc) := by simp [r', pow_mul']
        · calc (mvPolyHeight U : ℝ)
              ≤ (mvPolyHeight W : ℝ) := Nat.cast_le.mpr hU_height
            _ ≤ ((q 0 : ℝ) ^ (r 0)) ^ (6 * η * (k : ℝ)) := hW_height
            _ ≤ ((q 0 : ℝ) ^ (r 0)) ^ (η1 * (k : ℝ)) := by
                apply Real.rpow_le_rpow_of_exponent_le
                  (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q 0 by have := hq 0; omega)))
                exact mul_le_mul_of_nonneg_right h6η_le_η1 (Nat.cast_nonneg k)
            _ = (q 0 : ℝ) ^ (η1 * (r' 0 : ℝ)) := by
                rw [← Real.rpow_natCast (q 0 : ℝ), ← Real.rpow_mul (by positivity)]
                simp [r']; ring_nf
        · calc (2 : ℝ) ^ (1 / η1)
              ≤ (2 : ℝ) ^ (1 / η) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                exact one_div_le_one_div_of_le hη_pos (by linarith)
            _ ≤ (q 0 : ℝ) := hq0_big
      -- Apply base case m = 1 to V
      have hV_not_idx : ¬ hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) V)
          (fun _ => ξ (Fin.last m)) (fun _ => r' (Fin.last m)) σ2 := by
        apply roths_lemma_one hV_ne (fun _ => r' (Fin.last m))
          (Nat.mul_pos hk_pos (hr (Fin.last m)))
          (fun _ => p (Fin.last m)) (fun _ => q (Fin.last m))
          (hcop (Fin.last m)) (hq (Fin.last m)) (by positivity)
        have hq_base : (q 0 : ℝ) ^ (r 0) ≤ (q (Fin.last m) : ℝ) ^ (r (Fin.last m)) :=
          hq_mono (Fin.last m)
        have hqm_gt1 : (1 : ℝ) < (q (Fin.last m) : ℝ) ^ (r' (Fin.last m)) := by
          apply one_lt_pow₀
          · exact_mod_cast (show 1 < q (Fin.last m) by have := hq (Fin.last m); omega)
          · exact Nat.ne_of_gt (Nat.mul_pos hk_pos (hr (Fin.last m)))
        calc (mvPolyHeight V : ℝ)
            ≤ (mvPolyHeight W : ℝ) := Nat.cast_le.mpr hV_height
          _ ≤ ((q 0 : ℝ) ^ (r 0)) ^ (6 * η * (k : ℝ)) := hW_height
          _ ≤ ((q (Fin.last m) : ℝ) ^ (r (Fin.last m))) ^ (6 * η * (k : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hq_base (by positivity)
          _ = ((q (Fin.last m) : ℝ) ^ (r' (Fin.last m))) ^ (6 * η) := by
              rw [← Real.rpow_natCast _ (r (Fin.last m)), ← Real.rpow_mul (by positivity),
                  ← Real.rpow_natCast _ (r' (Fin.last m)), ← Real.rpow_mul (by positivity)]
              congr 1; simp [r']; ring
          _ < ((q (Fin.last m) : ℝ) ^ (r' (Fin.last m))) ^ σ2 :=
              Real.rpow_lt_rpow_of_exponent_lt hqm_gt1 h6η_lt_σ2
          _ = (q (Fin.last m) : ℝ) ^ (σ2 * (r' (Fin.last m) : ℝ)) := by
              rw [← Real.rpow_natCast _ (r' (Fin.last m)), ← Real.rpow_mul (by positivity)]
              congr 1; ring
      -- Transfer non-vanishing from U, V to W1, W2
      have hW1_not_idx : ¬ hasMvIndexGe W1 (fun h => ξ h.castSucc) (fun h => r' h.castSucc) σ1 := by
        intro hw1; apply hU_not_idx; rw [hU_eq]; exact hasMvIndexGe_smul c2 hw1
      have hW2_not_idx : ¬ hasMvIndexGe W2 (fun _ => ξ (Fin.last m)) (fun _ => r' (Fin.last m)) σ2 := by
        intro hw2; apply hV_not_idx; rw [hV_eq]; exact hasMvIndexGe_smul c1 hw2
      -- Conclude ¬ hasMvIndexGe W ξ r' (σ1 + σ2)
      have hW_not_idx : ¬ hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) W) ξ r' (σ1 + σ2) := by
        rw [hW_eq]
        exact not_hasMvIndexGe_split_mul W1 W2 ξ r' hW1_not_idx hW2_not_idx
      -- Show hasMvIndexGe W ξ r' (σ1 + σ2) from hidx and index_sum_lower_bound
      apply hW_not_idx
      intro I hI
      rw [show MvPolynomial.map (Int.castRingHom ℚ) W =
          ((MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix M).det by
        simp [W, RingHom.map_det]]
      rw [Matrix.det_apply, map_sum, map_sum]
      apply Finset.sum_eq_zero; intro σp _
      rw [Units.smul_def, map_zsmul, map_zsmul, zsmul_eq_mul]
      have hmap_prod : (∏ i : Fin k, (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix M (σp i) i) =
          ∏ i : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i) :=
        Finset.prod_congr rfl (fun _ _ => rfl)
      rw [hmap_prod]
      suffices hprod0 : MvPolynomial.eval ξ
          (mvHasseDeriv I (∏ i : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i))) = 0 by
        rw [hprod0, mul_zero]
      have hfac_idx : ∀ i : Fin k,
          hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i)) ξ r
            (max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ))) := by
        intro i J hJ
        have hJ_pos : 0 < max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ)) :=
          lt_of_le_of_lt (mvWeight_nonneg r J) hJ
        have hJ_lt : mvWeight r J < σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ) := by
          have : max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ)) =
              σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ) := by
            rcases max_choice 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ)) with h0 | h1
            · rw [h0] at hJ_pos; exact absurd hJ_pos (lt_irrefl 0)
            · exact h1
          rwa [this] at hJ
        have hγ_wt : mvWeight r (γ (σp i) i) ≤ ω + (i.val : ℝ) / (r (Fin.last m) : ℝ) := by
          unfold mvWeight
          rw [Fin.sum_univ_castSucc]
          have h1 : ∑ h : Fin m, (γ (σp i) i h.castSucc : ℝ) / (r h.castSucc : ℝ) ≤ ω := by
            have hmin_r : ∀ h : Fin m, r ⟨m - 1, by omega⟩ ≤ r h.castSucc := by
              intro h
              have hdiff : ∀ d n (hn : n ≤ m - 1), n + d = m - 1 → r ⟨m - 1, by omega⟩ ≤ r ⟨n, by omega⟩ := by
                intro d
                induction d with
                | zero =>
                  intro n _ hd
                  have : n = m - 1 := by omega
                  subst this; exact le_rfl
                | succ d ihd =>
                  intro n hn hd
                  have hs := hratio ⟨n, by omega⟩ (by change n + 1 < m + 1; omega)
                  have hle : r ⟨n + 1, by omega⟩ ≤ r ⟨n, by omega⟩ := by
                    have : (r ⟨n + 1, by omega⟩ : ℝ) ≤ (r ⟨n, by omega⟩ : ℝ) :=
                      hs.trans (by
                        have := mul_le_mul_of_nonneg_right hω_le_half
                          (Nat.cast_nonneg (r ⟨n, by omega⟩))
                        linarith)
                    exact Nat.cast_le.mp this
                  exact (ihd (n + 1) (by omega) (by omega)).trans hle
              exact hdiff (m - 1 - h.val) h.val (by omega) (by omega)
            have hord_sum : ∑ h : Fin m, (γ (σp i) i h.castSucc : ℝ) ≤ (r (Fin.last m) : ℝ) := by
              have hnat : ∑ h : Fin m, γ (σp i) i h.castSucc = mvOrder (α (σp i)) := by
                unfold mvOrder; apply Finset.sum_congr rfl; intro h _
                simp [γ, mapDomain_castSucc_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]
              rw [← Nat.cast_sum, hnat]
              exact_mod_cast (hα_ord (σp i)).trans (by omega : (σp i).val ≤ r (Fin.last m))
            calc ∑ h : Fin m, (γ (σp i) i h.castSucc : ℝ) / (r h.castSucc : ℝ)
                ≤ ∑ h : Fin m, (γ (σp i) i h.castSucc : ℝ) / (r ⟨m - 1, by omega⟩ : ℝ) := by
                  apply Finset.sum_le_sum; intro h _
                  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                    (Nat.cast_pos.mpr (hr ⟨m - 1, by omega⟩)) (Nat.cast_le.mpr (hmin_r h))
              _ = (∑ h : Fin m, (γ (σp i) i h.castSucc : ℝ)) / (r ⟨m - 1, by omega⟩ : ℝ) := by
                  rw [← Finset.sum_div]
              _ ≤ (r (Fin.last m) : ℝ) / (r ⟨m - 1, by omega⟩ : ℝ) :=
                  div_le_div_of_nonneg_right hord_sum (Nat.cast_nonneg _)
              _ ≤ ω := by
                  have hrat := hratio ⟨m - 1, by omega⟩ (by change m - 1 + 1 < m + 1; omega)
                  have heq_last : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
                    ext; change m - 1 + 1 = m; omega
                  rw [heq_last] at hrat
                  exact (div_le_iff₀ (Nat.cast_pos.mpr (hr ⟨m - 1, by omega⟩))).mpr hrat
          have h2 : (γ (σp i) i (Fin.last m) : ℝ) / (r (Fin.last m) : ℝ) ≤
              (i.val : ℝ) / (r (Fin.last m) : ℝ) := by
            have hlast : γ (σp i) i (Fin.last m) = β i 0 := by
              simp [γ, mapDomain_castSucc_last]
            rw [hlast]
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            have : β i 0 = mvOrder (β i) := by unfold mvOrder; simp
            rw [this]; exact_mod_cast hβ_ord i
          linarith
        have hcomp : mvHasseDeriv J (mvHasseDeriv (γ (σp i) i) Pq) =
            (mvChoose (J + γ (σp i) i) J : ℚ) • mvHasseDeriv (J + γ (σp i) i) Pq := by
          ext δ
          rw [mvHasseDeriv_coeff, mvHasseDeriv_coeff, MvPolynomial.coeff_smul, smul_eq_mul,
              mvHasseDeriv_coeff]
          have hidx_eq : δ + J + γ (σp i) i = δ + (J + γ (σp i) i) := by abel
          rw [hidx_eq]
          have hch : mvChoose (δ + J) J * mvChoose (δ + (J + γ (σp i) i)) (γ (σp i) i) =
              mvChoose (J + γ (σp i) i) J * mvChoose (δ + (J + γ (σp i) i)) (J + γ (σp i) i) := by
            unfold mvChoose
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro h _
            simp only [Finsupp.add_apply]
            have h1 := Nat.choose_mul (n := δ h + (J h + γ (σp i) i h))
              (k := J h + γ (σp i) i h) (s := γ (σp i) i h) (by omega)
            have hsub1 : δ h + (J h + γ (σp i) i h) - γ (σp i) i h = δ h + J h := by omega
            have hsub2 : J h + γ (σp i) i h - γ (σp i) i h = J h := by omega
            have hsub3 : J h + γ (σp i) i h - J h = γ (σp i) i h := by omega
            rw [hsub1, hsub2] at h1
            have hsym : (J h + γ (σp i) i h).choose (γ (σp i) i h) =
                (J h + γ (σp i) i h).choose (J h) := by
              rw [← Nat.choose_symm (by omega : J h ≤ J h + γ (σp i) i h), hsub3]
            rw [hsym] at h1
            linarith
          have hch_q : (mvChoose (δ + J) J : ℚ) * (mvChoose (δ + (J + γ (σp i) i)) (γ (σp i) i) : ℚ) =
              (mvChoose (J + γ (σp i) i) J : ℚ) * (mvChoose (δ + (J + γ (σp i) i)) (J + γ (σp i) i) : ℚ) := by
            exact_mod_cast hch
          calc (mvChoose (δ + J) J : ℚ) * ((mvChoose (δ + (J + γ (σp i) i)) (γ (σp i) i) : ℚ) *
                Pq.coeff (δ + (J + γ (σp i) i)))
              = ((mvChoose (δ + J) J : ℚ) * (mvChoose (δ + (J + γ (σp i) i)) (γ (σp i) i) : ℚ)) *
                Pq.coeff (δ + (J + γ (σp i) i)) := by ring
            _ = ((mvChoose (J + γ (σp i) i) J : ℚ) * (mvChoose (δ + (J + γ (σp i) i)) (J + γ (σp i) i) : ℚ)) *
                Pq.coeff (δ + (J + γ (σp i) i)) := by rw [hch_q]
            _ = (mvChoose (J + γ (σp i) i) J : ℚ) * ((mvChoose (δ + (J + γ (σp i) i)) (J + γ (σp i) i) : ℚ) *
                Pq.coeff (δ + (J + γ (σp i) i))) := by ring
        change MvPolynomial.eval ξ (mvHasseDeriv J (MvPolynomial.map (Int.castRingHom ℚ) (mvHasseDeriv (γ (σp i) i) P))) = 0
        rw [← mvHasseDeriv_map, hcomp, MvPolynomial.smul_eq_C_mul, map_mul]
        have htot_lt : mvWeight r (J + γ (σp i) i) < σ' := by
          rw [mvWeight_add]; linarith
        rw [hidx (J + γ (σp i) i) htot_lt, mul_zero]
      have hprod_idx : hasMvIndexGe
          (∏ i : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i)) ξ r
          (∑ i : Fin k, max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ))) := by
        have haux : ∀ (s : Finset (Fin k)),
            hasMvIndexGe (∏ i ∈ s, MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i)) ξ r
              (∑ i ∈ s, max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ))) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Finset.sum_empty]
            intro J hJ; exact absurd hJ (not_lt_of_ge (mvWeight_nonneg r J))
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            exact hasMvIndexGe_mul (hfac_idx a) ih
        exact haux Finset.univ
      have hsum_ge : (k : ℝ) * (σ1 + σ2) ≤
          ∑ i : Fin k, max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ)) := by
        have hα_pos : 0 < σ' - ω := by linarith
        have hα_le1 : σ' - ω ≤ 1 := by linarith
        have hlb := index_sum_lower_bound hk_pos (hr (Fin.last m)) hk_le hα_pos hα_le1
        have hsum_eq : ∑ i : Fin k, max (0 : ℝ) (σ' - ω - (i.val : ℝ) / (r (Fin.last m) : ℝ)) =
            ∑ l ∈ Finset.range k, max (0 : ℝ) (σ' - ω - (l : ℝ) / (r (Fin.last m) : ℝ)) :=
          Fin.sum_univ_eq_sum_range (fun l => max (0 : ℝ) (σ' - ω - (l : ℝ) / (r (Fin.last m) : ℝ))) k
        rw [hsum_eq]
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (k : ℝ) * ((σ' - ω) ^ 2 / 4) ≤
            ∑ l ∈ Finset.range k, max (0 : ℝ) (σ' - ω - (l : ℝ) / (r (Fin.last m) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlb hk_pos_r.le
          field_simp at this
          linarith
        have h2 : σ1 + σ2 ≤ (σ' - ω) ^ 2 / 4 := by
          change σ' ^ 2 / 32 + σ' ^ 2 / 32 ≤ (σ' - ω) ^ 2 / 4
          have : σ' / 2 ≤ σ' - ω := by linarith
          nlinarith
        exact (mul_le_mul_of_nonneg_left h2 hk_pos_r.le).trans h1
      have hI_wt_r : mvWeight r I < (k : ℝ) * (σ1 + σ2) := by
        have : mvWeight r' I = mvWeight r I / (k : ℝ) := by
          unfold mvWeight
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro h _
          simp [r']; ring
        rw [this] at hI
        have := (div_lt_iff₀ (Nat.cast_pos.mpr hk_pos)).mp hI
        linarith
      exact hprod_idx I (lt_of_lt_of_le hI_wt_r hsum_ge)

end Schmidt

end ExactOrderAlgebraic
