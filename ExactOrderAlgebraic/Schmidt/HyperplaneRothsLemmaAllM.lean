import ExactOrderAlgebraic.Schmidt.HyperplaneRothsLemma
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Product-of-Hyperplanes Roth's Lemma for ALL `m` and ALL `p ≥ 1`
(Schmidt 1980, *Diophantine Approximation*, Ch. VI, §§7–10; Bombieri–Gubler §7.5)

Proves `hyperplane_roths_lemma` for ALL `m : ℕ` (in particular all `m ≥ 2`), ALL `p ≥ 1`,
and ALL `σ > 0`, with **zero height loss** and Wronskian rank `k ≤ r_last + 1` (instead of
`(r_last + 1)^m`).

## Proof Outline
1. **Generalized Wronskian over an arbitrary characteristic-0 field `F`**
   (`generalized_wronskian_ne_zero_field`): generalizes `RothsLemmaFull.generalized_wronskian_ne_zero`
   from `ℚ` to any `[Field F] [CharZero F]`.
2. **Pivot/tangential separation**: fixing pivot coordinates `j0 : Fin p → Fin m`, separate
   the `p` pivot variables `Z_h = X (h, j0 h)` from the tangential variables
   `T = { (h, j) | j ≠ j0 h }`. Reinterpret `P : MvPolynomial (Fin p × Fin m) ℚ` as a `p`-variable
   polynomial over `K = FractionRing (MvPolynomial (TangVar p m j0) ℚ)`.
   Prove the exact equivalence:
   `hasHyperplaneIndexGe P w r σ ↔ hasMvIndexGeK (pivotFracHom j0 P) (pivotPoint w j0) r σ`.
3. **Zero-height-loss induction on `p`**:
   - Base case `p = 1`: `HyperplaneRothsLemma.hyperplane_roths_lemma_one`.
   - Inductive step `p = p₁ + 1`: split `P_K` as `∑ j : Fin k, u j (Z') * v j (Z_last)` over `K`
     with minimal `k ≤ r (last) + 1`. Form the integer Wronskian determinant
     `W = det (blockHasseDeriv (pivotIdx j0 (γ i l)) P) ∈ ℤ[Fin (p₁ + 1) × Fin m]`, which maps to
     `rename castSucc W1 * rename last W2` in `K[Z]`.
     Extract `U` (coefficient of `Z_last^(β0 0)` in `W`) and `V` (coefficient of `Z'^(α0)` in `W`)
     with `H(U), H(V) ≤ H(W)` directly! Then extract nonzero coefficients `U_γ ∈ ℤ[Fin p₁ × Fin m]`
     (in `T_last`) and `V_β ∈ ℤ[Fin 1 × Fin m]` (in `T'`), preserving both height and hyperplane index!
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### Part 1: Generalized Wronskian over an Arbitrary Characteristic-0 Field -/

section FieldWronskian

/-- In a polynomial ring over a field of characteristic 0, `p' * q = p * q'` with `q ≠ 0`
implies `∃ c, p = C c * q`. -/
private lemma poly_const_ratio_field {F : Type*} [Field F] [CharZero F]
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

/-- `finSuccEquiv` intertwines `pderiv 0` with `Polynomial.derivative` over any field `F`. -/
private lemma finSuccEquiv_pderiv_zero_eq_field {F : Type*} [Field F] {r : ℕ}
    (p : MvPolynomial (Fin (r + 1)) F) :
    MvPolynomial.finSuccEquiv F r (MvPolynomial.pderiv 0 p) =
      (MvPolynomial.finSuccEquiv F r p).derivative := by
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

/-- Constant criterion for multivariate polynomials over any characteristic-0 field `F`. -/
private lemma mv_const_ratio_field {F : Type*} [Field F] [CharZero F] :
    ∀ {r : ℕ} {p q : MvPolynomial (Fin r) F},
    q ≠ 0 → (∀ h : Fin r, MvPolynomial.pderiv h p * q = p * MvPolynomial.pderiv h q) →
    ∃ c : F, p = MvPolynomial.C c * q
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
    let e := MvPolynomial.finSuccEquiv F r
    let R := MvPolynomial (Fin r) F
    let Fr := FractionRing R
    have : CharZero R :=
      charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin r) F)
    have : CharZero Fr :=
      charZero_of_injective_algebraMap (IsFractionRing.injective R Fr)
    let pe : Polynomial R := e p
    let qe : Polynomial R := e q
    let pf : Polynomial Fr := pe.map (algebraMap R Fr)
    let qf : Polynomial Fr := qe.map (algebraMap R Fr)
    have hqe_ne : qe ≠ 0 := fun h0 => hq (e.injective (by simp [qe, h0]))
    have hqf_ne : qf ≠ 0 := fun h0 =>
      hqe_ne (Polynomial.map_injective (algebraMap R Fr) (IsFractionRing.injective R Fr)
        (by simpa [qf] using h0))
    have hder0 : pe.derivative * qe = pe * qe.derivative := by
      have h0 := congrArg (MvPolynomial.finSuccEquiv F r) (hderiv 0)
      rw [map_mul, map_mul, finSuccEquiv_pderiv_zero_eq_field, finSuccEquiv_pderiv_zero_eq_field] at h0
      exact h0
    have hder0_f : pf.derivative * qf = pf * qf.derivative := by
      have := congrArg (Polynomial.map (algebraMap R Fr)) hder0
      simpa only [Polynomial.map_mul, Polynomial.derivative_map, pf, qf] using this
    obtain ⟨cF, hcF⟩ := poly_const_ratio_field hqf_ne hder0_f
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors R) cF
    have hv_ne : (v : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp v.2
    have hvp : Polynomial.C (v : R) * pe = Polynomial.C u * qe := by
      apply Polynomial.map_injective (algebraMap R Fr) (IsFractionRing.injective R Fr)
      simp only [Polynomial.map_mul, Polynomial.map_C]
      change Polynomial.C (algebraMap R Fr (v : R)) * pf = Polynomial.C (algebraMap R Fr u) * qf
      rw [hcF]
      have : algebraMap R Fr u = cF * algebraMap R Fr (v : R) := by
        simpa [mul_comm] using huv.symm
      rw [this, map_mul]
      ring
    have hder_uv : ∀ h : Fin r,
        MvPolynomial.pderiv h u * (v : R) = u * MvPolynomial.pderiv h (v : R) := by
      intro h
      let v' : MvPolynomial (Fin (r + 1)) F := MvPolynomial.rename Fin.succ (v : R)
      let u' : MvPolynomial (Fin (r + 1)) F := MvPolynomial.rename Fin.succ u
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
    obtain ⟨c, hc⟩ := mv_const_ratio_field hv_ne hder_uv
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

/-- Partial derivative extended to `FractionRing (MvPolynomial (Fin r) F)`. -/
private noncomputable def fracPDerivF {F : Type*} [Field F] {r : ℕ} (h : Fin r) :
    FractionRing (MvPolynomial (Fin r) F) → FractionRing (MvPolynomial (Fin r) F) :=
  fun x =>
    let R := MvPolynomial (Fin r) F
    let num := (IsLocalization.sec (nonZeroDivisors R) x).1
    let den := (IsLocalization.sec (nonZeroDivisors R) x).2
    algebraMap R (FractionRing R) (MvPolynomial.pderiv h num * (den : R) - num * MvPolynomial.pderiv h (den : R)) /
    (algebraMap R (FractionRing R) (den : R)) ^ 2

private lemma fracPDerivF_eq {F : Type*} [Field F] {r : ℕ} (h : Fin r)
    (a b : MvPolynomial (Fin r) F) (hb : b ≠ 0) :
    fracPDerivF h (algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) a /
        algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) b) =
      algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F))
        (MvPolynomial.pderiv h a * b - a * MvPolynomial.pderiv h b) /
      (algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) b) ^ 2 := by
  let R := MvPolynomial (Fin r) F
  let Fr := FractionRing R
  set s := IsLocalization.sec (nonZeroDivisors R) (algebraMap R Fr a / algebraMap R Fr b)
  let sn : R := s.1
  let sd : R := s.2.1
  have hs_den : sd ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2.2
  have hrel : sn * b = a * sd := by
    apply IsFractionRing.injective R Fr
    have h1 := IsLocalization.sec_spec (nonZeroDivisors R) (algebraMap R Fr a / algebraMap R Fr b)
    have hbF : algebraMap R Fr b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Fr)).mpr hb
    change algebraMap R Fr (sn * b) = algebraMap R Fr (a * sd)
    rw [map_mul, map_mul]
    have h1' : algebraMap R Fr sn = (algebraMap R Fr a / algebraMap R Fr b) * algebraMap R Fr sd := by
      simpa [mul_comm, sn, sd] using h1.symm
    rw [h1', mul_right_comm, div_mul_cancel₀ _ hbF]
  have hpd := congrArg (MvPolynomial.pderiv h) hrel
  simp only [Derivation.leibniz, smul_eq_mul] at hpd
  have hsdF : algebraMap R Fr sd ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Fr)).mpr hs_den
  have hbF : algebraMap R Fr b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Fr)).mpr hb
  have hsd_eq : MvPolynomial.pderiv h sn * b =
      MvPolynomial.pderiv h a * sd + a * MvPolynomial.pderiv h sd - sn * MvPolynomial.pderiv h b := by
    linear_combination hpd
  show algebraMap R Fr (MvPolynomial.pderiv h sn * sd - sn * MvPolynomial.pderiv h sd) /
      (algebraMap R Fr sd) ^ 2 =
    algebraMap R Fr (MvPolynomial.pderiv h a * b - a * MvPolynomial.pderiv h b) /
      (algebraMap R Fr b) ^ 2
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

private lemma fracPDerivF_algebraMap {F : Type*} [Field F] {r : ℕ} (h : Fin r)
    (a : MvPolynomial (Fin r) F) :
    fracPDerivF h (algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) a) =
      algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) (MvPolynomial.pderiv h a) := by
  simpa using fracPDerivF_eq h a 1 one_ne_zero

private lemma fracPDerivF_one {F : Type*} [Field F] {r : ℕ} (h : Fin r) :
    fracPDerivF (F := F) h 1 = 0 := by
  simpa using fracPDerivF_algebraMap h (1 : MvPolynomial (Fin r) F)

private lemma fracPDerivF_zero {F : Type*} [Field F] {r : ℕ} (h : Fin r) :
    fracPDerivF (F := F) h 0 = 0 := by
  simpa using fracPDerivF_algebraMap h (0 : MvPolynomial (Fin r) F)

private lemma fracPDerivF_add {F : Type*} [Field F] {r : ℕ} (h : Fin r)
    (x y : FractionRing (MvPolynomial (Fin r) F)) :
    fracPDerivF h (x + y) = fracPDerivF h x + fracPDerivF h y := by
  let R := MvPolynomial (Fin r) F
  let Fr := FractionRing R
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨⟨c, d⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors R) y
  have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hd : (d : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  have hbd : (b : R) * (d : R) ≠ 0 := mul_ne_zero hb hd
  have hbF : algebraMap R Fr b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Fr)).mpr hb
  have hdF : algebraMap R Fr d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Fr)).mpr hd
  have hx' : x = algebraMap R Fr a / algebraMap R Fr b := (eq_div_iff hbF).mpr hx
  have hy' : y = algebraMap R Fr c / algebraMap R Fr d := (eq_div_iff hdF).mpr hy
  rw [hx', hy', div_add_div _ _ hbF hdF, ← map_mul, ← map_mul, ← map_add, ← map_mul]
  rw [fracPDerivF_eq h _ _ hbd, fracPDerivF_eq h _ _ hb, fracPDerivF_eq h _ _ hd]
  simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

private lemma fracPDerivF_mul {F : Type*} [Field F] {r : ℕ} (h : Fin r)
    (x y : FractionRing (MvPolynomial (Fin r) F)) :
    fracPDerivF h (x * y) = fracPDerivF h x * y + x * fracPDerivF h y := by
  let R := MvPolynomial (Fin r) F
  let Fr := FractionRing R
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨⟨c, d⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors R) y
  have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hd : (d : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  have hbd : (b : R) * (d : R) ≠ 0 := mul_ne_zero hb hd
  have hbF : algebraMap R Fr b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Fr)).mpr hb
  have hdF : algebraMap R Fr d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Fr)).mpr hd
  have hx' : x = algebraMap R Fr a / algebraMap R Fr b := (eq_div_iff hbF).mpr hx
  have hy' : y = algebraMap R Fr c / algebraMap R Fr d := (eq_div_iff hdF).mpr hy
  rw [hx', hy', div_mul_div_comm, ← map_mul, ← map_mul]
  rw [fracPDerivF_eq h _ _ hbd, fracPDerivF_eq h _ _ hb, fracPDerivF_eq h _ _ hd]
  simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

private lemma fracPDerivF_sum {F : Type*} [Field F] {r : ℕ} {ι : Type*} (h : Fin r) (s : Finset ι)
    (f : ι → FractionRing (MvPolynomial (Fin r) F)) :
    fracPDerivF h (∑ i ∈ s, f i) = ∑ i ∈ s, fracPDerivF h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fracPDerivF_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fracPDerivF_add, ih, Finset.sum_insert ha]

private lemma eq_base_of_fracPDerivF_eq_zero {F : Type*} [Field F] [CharZero F] {r : ℕ}
    (x : FractionRing (MvPolynomial (Fin r) F))
    (hx : ∀ h : Fin r, fracPDerivF h x = 0) :
    ∃ c : F, x = algebraMap (MvPolynomial (Fin r) F) _ (MvPolynomial.C c) := by
  let R := MvPolynomial (Fin r) F
  let Fr := FractionRing R
  obtain ⟨⟨a, b⟩, hxb⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hbF : algebraMap R Fr b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Fr)).mpr hb
  have hx' : x = algebraMap R Fr a / algebraMap R Fr b := (eq_div_iff hbF).mpr hxb
  have hder : ∀ h : Fin r, MvPolynomial.pderiv h a * (b : R) = a * MvPolynomial.pderiv h (b : R) := by
    intro h
    have h0 := hx h
    rw [hx', fracPDerivF_eq h a (b : R) hb] at h0
    have hnum0 : algebraMap R Fr (MvPolynomial.pderiv h a * (b : R) - a * MvPolynomial.pderiv h (b : R)) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hbF)
    have : MvPolynomial.pderiv h a * (b : R) - a * MvPolynomial.pderiv h (b : R) = 0 :=
      IsFractionRing.injective R Fr (by simpa using hnum0)
    exact sub_eq_zero.mp this
  obtain ⟨c, hc⟩ := mv_const_ratio_field hb hder
  refine ⟨c, ?_⟩
  rw [hx', hc, map_mul, mul_div_cancel_right₀ _ hbF]

/-- **Generalized Wronskian Vanishing Criterion over any field `F` of characteristic `0`**. -/
theorem generalized_wronskian_ne_zero_field {F : Type*} [Field F] [CharZero F] {r k : ℕ}
    (f : Fin k → MvPolynomial (Fin r) F)
    (hli : LinearIndependent F f) :
    ∃ α : Fin k → (Fin r →₀ ℕ),
      (∀ i : Fin k, mvOrder (α i) ≤ i.val) ∧
      Matrix.det (fun i j : Fin k => mvHasseDeriv (α i) (f j)) ≠ 0 := by
  classical
  let R := MvPolynomial (Fin r) F
  let Fr := FractionRing R
  have : CharZero R :=
    charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin r) F)
  have : CharZero Fr :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R Fr)
  let vec : (Fin r →₀ ℕ) → (Fin k → Fr) :=
    fun β j => algebraMap R Fr (mvHasseDeriv β (f j))
  let W : ℕ → Submodule Fr (Fin k → Fr) :=
    fun d => Submodule.span Fr { v | ∃ β : Fin r →₀ ℕ, mvOrder β ≤ d ∧ v = vec β }
  have hW_mono : ∀ {d1 d2 : ℕ}, d1 ≤ d2 → W d1 ≤ W d2 := by
    intro d1 d2 hd
    apply Submodule.span_mono
    rintro v ⟨β, hβ, rfl⟩
    exact ⟨β, hβ.trans hd, rfl⟩
  have hstep_vec : ∀ (h : Fin r) (β : Fin r →₀ ℕ),
      (fun j => fracPDerivF h (vec β j)) =
        ((β h + 1 : ℕ) : Fr) • vec (β + Finsupp.single h 1) := by
    intro h β; ext j
    change fracPDerivF h (algebraMap R Fr (mvHasseDeriv β (f j))) =
      ((β h + 1 : ℕ) : Fr) * algebraMap R Fr (mvHasseDeriv (β + Finsupp.single h 1) (f j))
    rw [fracPDerivF_algebraMap, pderiv_mvHasseDeriv, MvPolynomial.smul_eq_C_mul, map_mul]
    congr 1
    change algebraMap R Fr (MvPolynomial.C ((β h + 1 : ℕ) : F)) = ((β h + 1 : ℕ) : Fr)
    rw [map_natCast, map_natCast]
  have hW_stable : ∀ d : ℕ, W d = W (d + 1) → ∀ β : Fin r →₀ ℕ, vec β ∈ W d := by
    intro d heq
    have hpd_mem : ∀ (h : Fin r) (v : Fin k → Fr), v ∈ W d → (fun j => fracPDerivF h (v j)) ∈ W d := by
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
      · have : (fun l : Fin k => fracPDerivF h ((0 : Fin k → Fr) l)) = 0 := by
          ext _; exact fracPDerivF_zero h
        rw [this]; exact (W d).zero_mem
      · intro x y _ _ hx hy
        have : (fun j => fracPDerivF h ((x + y) j)) =
            (fun j => fracPDerivF h (x j)) + (fun j => fracPDerivF h (y j)) := by
          ext j; exact fracPDerivF_add h (x j) (y j)
        rw [this]; exact (W d).add_mem hx hy
      · intro c x hx_mem hx
        have : (fun j => fracPDerivF h ((c • x) j)) =
            c • (fun j => fracPDerivF h (x j)) + (fracPDerivF h c) • x := by
          ext j
          change fracPDerivF h (c * x j) = c * fracPDerivF h (x j) + fracPDerivF h c * x j
          rw [fracPDerivF_mul]; ring
        rw [this]
        exact (W d).add_mem ((W d).smul_mem c hx) ((W d).smul_mem (fracPDerivF h c) hx_mem)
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
      have hc_ne : ((β' h + 1 : ℕ) : Fr) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have : vec β = ((β' h + 1 : ℕ) : Fr)⁻¹ • (((β' h + 1 : ℕ) : Fr) • vec β) := by
        rw [inv_smul_smul₀ hc_ne]
      rw [this]
      exact (W d).smul_mem _ hpd
  have hW_top : ∀ d : ℕ, W d = W (d + 1) → W d = ⊤ := by
    intro d heq
    by_contra hne
    have hex : ∃ lam : Fin k → Fr, lam ≠ 0 ∧ ∀ v ∈ W d, ∑ j : Fin k, lam j * v j = 0 := by
      have hlt : Module.finrank Fr (W d) < Module.finrank Fr (Fin k → Fr) := by
        rw [← finrank_top Fr (Fin k → Fr)]
        exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      have hker_pos : 0 < Module.finrank Fr (LinearMap.ker (W d).subtype.dualMap) := by
        have hrr := LinearMap.finrank_range_add_finrank_ker (W d).subtype.dualMap
        have hdom : Module.finrank Fr (Module.Dual Fr (Fin k → Fr)) = Module.finrank Fr (Fin k → Fr) :=
          Subspace.dual_finrank_eq
        have hcod : Module.finrank Fr (Module.Dual Fr (W d)) = Module.finrank Fr (W d) :=
          Subspace.dual_finrank_eq
        have hrange_le : Module.finrank Fr (LinearMap.range (W d).subtype.dualMap) ≤
            Module.finrank Fr (Module.Dual Fr (W d)) := Submodule.finrank_le _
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
    let suppSize (lam : Fin k → Fr) : ℕ := (Finset.univ.filter fun j => lam j ≠ 0).card
    let valid (n : ℕ) : Prop := ∃ lam : Fin k → Fr, lam ≠ 0 ∧ suppSize lam = n ∧
      ∀ v ∈ W d, ∑ j : Fin k, lam j * v j = 0
    have hex_n : ∃ n, valid n := by
      obtain ⟨lam, hne, horth⟩ := hex
      exact ⟨suppSize lam, lam, hne, rfl, horth⟩
    set nmin := Nat.find hex_n with hnmin_def
    obtain ⟨lam, hlam_ne, hlam_card, hlam_orth⟩ := Nat.find_spec hex_n
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin k, lam j0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hlam_ne (funext hall)
    let μ : Fin k → Fr := (lam j0)⁻¹ • lam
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
    have hμ_const : ∀ j : Fin k, ∃ c : F, μ j = algebraMap R Fr (MvPolynomial.C c) := by
      intro j
      apply eq_base_of_fracPDerivF_eq_zero
      intro h
      let dμ : Fin k → Fr := fun l => fracPDerivF h (μ l)
      have hdμ_orth : ∀ v ∈ W d, ∑ l : Fin k, dμ l * v l = 0 := by
        intro v hv
        have hpd_v : (fun l => fracPDerivF h (v l)) ∈ W d := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨β, _, rfl⟩
            rw [hstep_vec h β]
            exact (W d).smul_mem _ (hW_stable d heq (β + Finsupp.single h 1))
          · have : (fun l : Fin k => fracPDerivF h ((0 : Fin k → Fr) l)) = 0 := by
              ext _; exact fracPDerivF_zero h
            rw [this]; exact (W d).zero_mem
          · intro x y _ _ hx hy
            have : (fun l => fracPDerivF h ((x + y) l)) =
                (fun l => fracPDerivF h (x l)) + (fun l => fracPDerivF h (y l)) := by
              ext l; exact fracPDerivF_add h (x l) (y l)
            rw [this]; exact (W d).add_mem hx hy
          · intro c x hx_mem hx
            have : (fun l => fracPDerivF h ((c • x) l)) =
                c • (fun l => fracPDerivF h (x l)) + (fracPDerivF h c) • x := by
              ext l
              change fracPDerivF h (c * x l) = c * fracPDerivF h (x l) + fracPDerivF h c * x l
              rw [fracPDerivF_mul]; ring
            rw [this]
            exact (W d).add_mem ((W d).smul_mem c hx) ((W d).smul_mem (fracPDerivF h c) hx_mem)
        have h0 := congrArg (fracPDerivF h) (hμ_orth v hv)
        rw [fracPDerivF_sum, fracPDerivF_zero] at h0
        have h0' : ∑ l : Fin k, (dμ l * v l + μ l * fracPDerivF h (v l)) = 0 := by
          rw [← h0]
          apply Finset.sum_congr rfl; intro l _
          exact (fracPDerivF_mul h (μ l) (v l)).symm
        rw [Finset.sum_add_distrib] at h0'
        have hrest : ∑ l : Fin k, μ l * fracPDerivF h (v l) = 0 := hμ_orth _ hpd_v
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
            show fracPDerivF h (μ l) = 0
            rw [hμl, fracPDerivF_zero]
          · intro heq_s
            have hj0_mem : j0 ∈ Finset.univ.filter fun l => μ l ≠ 0 := by simp [hμ_j0]
            rw [← heq_s] at hj0_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dμ, hμ_j0] at hj0_mem
            exact hj0_mem (fracPDerivF_one h)
        exact Nat.find_min hex_n hlt ⟨dμ, hdμ_ne, rfl, hdμ_orth⟩
      exact congrFun hdμ_zero j
    choose c hc using hμ_const
    have hsum0 : ∑ j : Fin k, c j • f j = 0 := by
      have hv0 : vec 0 ∈ W d := Submodule.subset_span ⟨0, by simp [mvOrder], rfl⟩
      have h0 := hμ_orth (vec 0) hv0
      apply IsFractionRing.injective R Fr
      rw [map_zero, map_sum]
      calc ∑ j : Fin k, algebraMap R Fr (c j • f j)
          = ∑ j : Fin k, μ j * vec 0 j := by
            apply Finset.sum_congr rfl; intro j _
            rw [MvPolynomial.smul_eq_C_mul, map_mul, ← hc j]
            simp [vec, mvHasseDeriv_zero]
        _ = 0 := h0
    have hc0 : ∀ j : Fin k, c j = 0 := (Fintype.linearIndependent_iff.mp hli) c hsum0
    have : μ j0 = 0 := by rw [hc j0, hc0 j0, map_zero, map_zero]
    rw [hμ_j0] at this
    exact one_ne_zero this
  have hbuild : ∀ (n : ℕ), n ≤ k →
      ∃ α : Fin n → (Fin r →₀ ℕ),
        (∀ i : Fin n, mvOrder (α i) ≤ i.val) ∧
        LinearIndependent Fr (fun i : Fin n => vec (α i)) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
    | succ n ih =>
      obtain ⟨α, hord, hliα⟩ := ih (Nat.le_of_succ_le hn)
      let S := Submodule.span Fr (Set.range (fun i : Fin n => vec (α i)))
      have hS_finrank : Module.finrank Fr S = n := by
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
        have hW_dim : ∀ d : ℕ, Module.finrank Fr (W d) < k → d + 1 ≤ Module.finrank Fr (W d) := by
          intro d hd
          induction d with
          | zero =>
            have hv0_ne : vec 0 ≠ 0 := by
              intro h0
              have hf0_ne : f ⟨0, by omega⟩ ≠ 0 := hli.ne_zero ⟨0, by omega⟩
              have := congrFun h0 ⟨0, by omega⟩
              simp only [vec, mvHasseDeriv_zero, Pi.zero_apply] at this
              exact hf0_ne (IsFractionRing.injective R Fr (by simpa using this))
            have hne_bot : W 0 ≠ ⊥ := by
              intro hbot
              have hmem : vec 0 ∈ W 0 := Submodule.subset_span ⟨0, by simp [mvOrder], rfl⟩
              rw [hbot, Submodule.mem_bot] at hmem
              exact hv0_ne hmem
            have h1 : 1 ≤ Module.finrank Fr (W 0) :=
              Nat.pos_of_ne_zero fun h0 => hne_bot (Submodule.finrank_eq_zero.mp h0)
            omega
          | succ d ihd =>
            have hlt_prev : Module.finrank Fr (W d) < k :=
              lt_of_le_of_lt (Submodule.finrank_mono (hW_mono (Nat.le_succ d))) hd
            have hne_eq : W d ≠ W (d + 1) := by
              intro heq
              have htop := hW_top d heq
              rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hlt_prev
              omega
            have hlt_dim : Module.finrank Fr (W d) < Module.finrank Fr (W (d + 1)) :=
              Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hW_mono (Nat.le_succ d)) hne_eq)
            have := ihd hlt_prev
            omega
        have hlt_k : Module.finrank Fr (W n) < k := by rw [hW_eq_S, hS_finrank]; omega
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
  let M_F : Matrix (Fin k) (Fin k) Fr := (algebraMap R Fr).mapMatrix M_R
  have hdetF : M_F.det = 0 := by
    change ((algebraMap R Fr).mapMatrix M_R).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  have hdetF_T : M_Fᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetF_T
  have hsum : ∑ i : Fin k, c i • vec (α i) = 0 := by
    ext j
    have h0 := congrFun hc_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_F, RingHom.mapMatrix_apply,
      M_R] at h0
    change ∑ x : Fin k, (algebraMap R Fr) (mvHasseDeriv (α x) (f j)) * c x = 0 at h0
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vec, mul_comm] using h0
  exact hc_ne (funext ((Fintype.linearIndependent_iff.mp hliα) c hsum))

end FieldWronskian

/-! ### Part 2: Generalized Multivariate Index over an Arbitrary Commutative Ring / Field -/

section MvIndexK

/-- `P : MvPolynomial (Fin p) K` has weighted Hasse-derivative index `≥ σ` at `ξ : Fin p → K`
with respect to degrees `r : Fin p → ℕ`. -/
def hasMvIndexGeK {p : ℕ} {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin p) K) (ξ : Fin p → K) (r : Fin p → ℕ) (σ : ℝ) : Prop :=
  ∀ I : Fin p →₀ ℕ, mvWeight r I < σ → MvPolynomial.eval ξ (mvHasseDeriv I P) = 0

lemma hasMvIndexGeK_mono {p : ℕ} {K : Type*} [CommRing K]
    {P : MvPolynomial (Fin p) K} {ξ : Fin p → K} {r : Fin p → ℕ} {σ₁ σ₂ : ℝ}
    (hle : σ₁ ≤ σ₂) (h : hasMvIndexGeK P ξ r σ₂) : hasMvIndexGeK P ξ r σ₁ :=
  fun I hI => h I (lt_of_lt_of_le hI hle)

lemma hasMvIndexGeK_smul {p : ℕ} {K : Type*} [CommRing K]
    (c : K) {P : MvPolynomial (Fin p) K} {ξ : Fin p → K} {r : Fin p → ℕ} {σ : ℝ}
    (h : hasMvIndexGeK P ξ r σ) : hasMvIndexGeK (c • P) ξ r σ := by
  intro I hI
  rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, h I hI, mul_zero]

lemma mvHasseDeriv_mul_gen {p : ℕ} {K : Type*} [CommRing K]
    (I : Fin p →₀ ℕ) (P Q : MvPolynomial (Fin p) K) :
    mvHasseDeriv I (P * Q) =
      ∑ J ∈ Fintype.piFinset (fun h : Fin p => Finset.range (I h + 1)),
        mvHasseDeriv (Finsupp.equivFunOnFinite.symm J) P *
        mvHasseDeriv (I - Finsupp.equivFunOnFinite.symm J) Q := by
  let S := Fintype.piFinset (fun h : Fin p => Finset.range (I h + 1))
  have hmem_le : ∀ J ∈ S, Finsupp.equivFunOnFinite.symm J ≤ I := fun J hJ h => by
    have := (Fintype.mem_piFinset.mp hJ) h
    rw [Finset.mem_range] at this
    simpa using Nat.le_of_lt_succ this
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂, ← Finset.sum_add_distrib]
  | monomial α a =>
    induction Q using MvPolynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂, ← Finset.sum_add_distrib]
    | monomial β b =>
      simp only [MvPolynomial.monomial_mul_monomial, mvHasseDeriv_monomial]
      ext δ
      rw [MvPolynomial.coeff_sum]
      by_cases hI : I ≤ α + β
      · rw [ite_eq_left hI, MvPolynomial.coeff_monomial]
        have hterm : ∀ J ∈ S,
            ((if Finsupp.equivFunOnFinite.symm J ≤ α then
                MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm J)
                  ((mvChoose α (Finsupp.equivFunOnFinite.symm J) : K) * a) else 0) *
             (if I - Finsupp.equivFunOnFinite.symm J ≤ β then
                MvPolynomial.monomial (β - (I - Finsupp.equivFunOnFinite.symm J))
                  ((mvChoose β (I - Finsupp.equivFunOnFinite.symm J) : K) * b) else 0)).coeff δ =
            if Finsupp.equivFunOnFinite.symm J ≤ α ∧ I - Finsupp.equivFunOnFinite.symm J ≤ β ∧ α + β - I = δ then
              ((mvChoose α (Finsupp.equivFunOnFinite.symm J) *
                mvChoose β (I - Finsupp.equivFunOnFinite.symm J) : ℕ) : K) * (a * b)
            else 0 := by
          intro J hJ
          let Jf : Fin p →₀ ℕ := Finsupp.equivFunOnFinite.symm J
          by_cases h1 : Jf ≤ α
          · by_cases h2 : I - Jf ≤ β
            · rw [ite_eq_left h1, ite_eq_left h2, MvPolynomial.monomial_mul_monomial,
                  MvPolynomial.coeff_monomial]
              have hsub_eq : (α - Jf) + (β - (I - Jf)) = α + β - I := by
                ext h
                have hJI : Jf h ≤ I h := hmem_le J hJ h
                have h1h : Jf h ≤ α h := h1 h
                have h2h : I h - Jf h ≤ β h := h2 h
                simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
              rw [hsub_eq]
              by_cases hδ : α + β - I = δ
              · rw [ite_eq_left hδ, ite_eq_left ⟨h1, h2, hδ⟩]; push_cast; ring
              · rw [ite_eq_right hδ, ite_eq_right (fun ⟨_, _, hδ'⟩ => hδ hδ')]
            · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, AddMonoidAlgebra.coeff_zero,
                  ite_eq_right (by intro ⟨_, h2', _⟩; exact h2 h2')]
              rfl
          · rw [ite_eq_right h1, zero_mul, AddMonoidAlgebra.coeff_zero,
                ite_eq_right (by intro ⟨h1', _, _⟩; exact h1 h1')]
            rfl
        have hsum_eq : ∑ J ∈ S,
            ((if Finsupp.equivFunOnFinite.symm J ≤ α then
                MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm J)
                  ((mvChoose α (Finsupp.equivFunOnFinite.symm J) : K) * a) else 0) *
             (if I - Finsupp.equivFunOnFinite.symm J ≤ β then
                MvPolynomial.monomial (β - (I - Finsupp.equivFunOnFinite.symm J))
                  ((mvChoose β (I - Finsupp.equivFunOnFinite.symm J) : K) * b) else 0)).coeff δ =
            if α + β - I = δ then
              ((∑ J ∈ S, mvChoose α (Finsupp.equivFunOnFinite.symm J) *
                mvChoose β (I - Finsupp.equivFunOnFinite.symm J) : ℕ) : K) * (a * b)
            else 0 := by
          calc _ = ∑ J ∈ S,
              if Finsupp.equivFunOnFinite.symm J ≤ α ∧ I - Finsupp.equivFunOnFinite.symm J ≤ β ∧ α + β - I = δ then
                ((mvChoose α (Finsupp.equivFunOnFinite.symm J) *
                  mvChoose β (I - Finsupp.equivFunOnFinite.symm J) : ℕ) : K) * (a * b) else 0 :=
                Finset.sum_congr rfl hterm
            _ = if α + β - I = δ then
                  ∑ J ∈ S,
                    if Finsupp.equivFunOnFinite.symm J ≤ α ∧ I - Finsupp.equivFunOnFinite.symm J ≤ β then
                      ((mvChoose α (Finsupp.equivFunOnFinite.symm J) *
                        mvChoose β (I - Finsupp.equivFunOnFinite.symm J) : ℕ) : K) * (a * b) else 0
                else 0 := by
                split_ifs with hδ
                · apply Finset.sum_congr rfl; intro J _; simp [hδ]
                · apply Finset.sum_eq_zero; intro J _; simp [hδ]
            _ = if α + β - I = δ then
                  ((∑ J ∈ S, mvChoose α (Finsupp.equivFunOnFinite.symm J) *
                    mvChoose β (I - Finsupp.equivFunOnFinite.symm J) : ℕ) : K) * (a * b)
                else 0 := by
                split_ifs with hδ
                · rw [Nat.cast_sum, Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro J _
                  split_ifs with h12
                  · rfl
                  · have h0 : mvChoose α (Finsupp.equivFunOnFinite.symm J) *
                        mvChoose β (I - Finsupp.equivFunOnFinite.symm J) = 0 := by
                      unfold mvChoose
                      by_cases h1 : Finsupp.equivFunOnFinite.symm J ≤ α
                      · have h2 : ¬ I - Finsupp.equivFunOnFinite.symm J ≤ β := fun h2 => h12 ⟨h1, h2⟩
                        have ⟨h, hh⟩ : ∃ h, β h < (I - Finsupp.equivFunOnFinite.symm J) h := by
                          by_contra hall; push Not at hall; exact h2 hall
                        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ h)
                          (Nat.choose_eq_zero_of_lt hh))
                      · have ⟨h, hh⟩ : ∃ h, α h < (Finsupp.equivFunOnFinite.symm J) h := by
                          by_contra hall; push Not at hall; exact h1 hall
                        exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ h)
                          (Nat.choose_eq_zero_of_lt hh)) _
                    simp [h0]
                · rfl
        rw [hsum_eq]
        have hvand : ∑ J ∈ S, mvChoose α (Finsupp.equivFunOnFinite.symm J) *
            mvChoose β (I - Finsupp.equivFunOnFinite.symm J) = mvChoose (α + β) I := by
          unfold mvChoose
          have h1 : ∀ h : Fin p,
              ∑ j ∈ Finset.range (I h + 1), (α h).choose j * (β h).choose (I h - j) =
                (α h + β h).choose (I h) := fun h => by
            have := (Nat.add_choose_eq (α h) (β h) (I h)).symm
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (α h).choose i * (β h).choose j)] at this
            exact this
          have hprod : ∏ h : Fin p, ∑ j ∈ Finset.range (I h + 1), (α h).choose j * (β h).choose (I h - j) =
              ∑ f ∈ S, ∏ h : Fin p, ((α h).choose (f h) * (β h).choose (I h - f h)) := by
            rw [Finset.prod_sum]
            apply Finset.sum_bij (fun g _ h => g h (Finset.mem_univ h))
            · intro g hg
              rw [Fintype.mem_piFinset]; intro h
              exact (Finset.mem_pi.mp hg) h (Finset.mem_univ h)
            · intro g₁ _ g₂ _ heq
              funext h hh; exact congrFun heq h
            · intro f hf
              refine ⟨fun h _ => f h, ?_, by funext h; rfl⟩
              rw [Finset.mem_pi]; intro h _
              exact (Fintype.mem_piFinset.mp hf) h
            · intro g _
              exact Finset.prod_attach Finset.univ (fun h => (α h).choose (g h (Finset.mem_univ h)) * (β h).choose (I h - g h (Finset.mem_univ h)))
          rw [show (∏ h : Fin p, ((α + β) h).choose (I h)) =
              ∏ h : Fin p, ∑ j ∈ Finset.range (I h + 1), (α h).choose j * (β h).choose (I h - j) from
            Finset.prod_congr rfl fun h _ => (h1 h).symm, hprod]
          apply Finset.sum_congr rfl; intro J _
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro h _
          simp
        rw [hvand]
      · rw [ite_eq_right hI, AddMonoidAlgebra.coeff_zero]
        symm
        apply Finset.sum_eq_zero; intro J _
        by_cases h1 : Finsupp.equivFunOnFinite.symm J ≤ α
        · by_cases h2 : I - Finsupp.equivFunOnFinite.symm J ≤ β
          · exfalso; apply hI; intro h
            have h1h := h1 h; have h2h := h2 h
            simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h2h ⊢; omega
          · simp [h1, h2]
        · simp [h1]

lemma hasMvIndexGeK_mul {p : ℕ} {K : Type*} [CommRing K]
    {P Q : MvPolynomial (Fin p) K} {ξ : Fin p → K} {r : Fin p → ℕ} {σ₁ σ₂ : ℝ}
    (hP : hasMvIndexGeK P ξ r σ₁) (hQ : hasMvIndexGeK Q ξ r σ₂) :
    hasMvIndexGeK (P * Q) ξ r (σ₁ + σ₂) := by
  intro I hI
  rw [mvHasseDeriv_mul_gen, map_sum]
  apply Finset.sum_eq_zero; intro J hJ
  let Jf : Fin p →₀ ℕ := Finsupp.equivFunOnFinite.symm J
  rw [map_mul]
  have hwt : mvWeight r Jf + mvWeight r (I - Jf) = mvWeight r I := by
    rw [← mvWeight_add]
    congr 1; ext h
    have hmem := (Fintype.mem_piFinset.mp hJ) h
    rw [Finset.mem_range] at hmem
    have hJI : Jf h ≤ I h := by simpa [Jf] using Nat.le_of_lt_succ hmem
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  by_cases h1 : mvWeight r Jf < σ₁
  · rw [hP Jf h1, zero_mul]
  · have h2 : mvWeight r (I - Jf) < σ₂ := by linarith
    rw [hQ (I - Jf) h2, mul_zero]

private lemma mapDomain_castSucc_apply' {p : ℕ} (α : Fin p →₀ ℕ) (h : Fin p) :
    (Finsupp.mapDomain Fin.castSucc α) h.castSucc = α h := by
  rw [Finsupp.mapDomain_apply]
  unfold Finsupp.sum
  by_cases hh : h ∈ α.support
  · rw [Finset.sum_eq_single h]
    · simp
    · intro a _ ha
      exact Finsupp.single_eq_of_ne (fun heq => ha (Fin.castSucc_injective p heq.symm))
    · intro hnot; exact absurd hh hnot
  · rw [Finsupp.notMem_support_iff.mp hh]
    apply Finset.sum_eq_zero; intro a ha
    have : a ≠ h := fun heq => hh (heq ▸ ha)
    exact Finsupp.single_eq_of_ne (fun heq => this (Fin.castSucc_injective p heq.symm))

private lemma mapDomain_castSucc_last' {p : ℕ} (α : Fin p →₀ ℕ) :
    (Finsupp.mapDomain Fin.castSucc α) (Fin.last p) = 0 :=
  Finsupp.mapDomain_of_notMem_range α (Fin.last p) (by
    rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)

private lemma mapDomain_last_apply' {p : ℕ} (β : Fin 1 →₀ ℕ) :
    (Finsupp.mapDomain (fun _ : Fin 1 => Fin.last p) β) (Fin.last p) = β 0 := by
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

private lemma mapDomain_last_castSucc' {p : ℕ} (β : Fin 1 →₀ ℕ) (h : Fin p) :
    (Finsupp.mapDomain (fun _ : Fin 1 => Fin.last p) β) h.castSucc = 0 :=
  Finsupp.mapDomain_of_notMem_range β h.castSucc (by
    rintro ⟨_, hj⟩; exact Fin.castSucc_ne_last h hj.symm)

private lemma comap_mapDomain_castSucc' {p : ℕ} (α : Fin p →₀ ℕ) (n : ℕ) :
    (Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last p) n).comapDomain
      Fin.castSucc (Fin.castSucc_injective p).injOn = α := by
  ext h
  simp [Finsupp.comapDomain_apply, mapDomain_castSucc_apply',
    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]

private lemma mvHasseDeriv_split_mul_gen {p : ℕ} {K : Type*} [CommRing K]
    (I : Fin (p + 1) →₀ ℕ)
    (u : MvPolynomial (Fin p) K) (v : MvPolynomial (Fin 1) K) :
    mvHasseDeriv I (MvPolynomial.rename Fin.castSucc u *
        MvPolynomial.rename (fun _ => Fin.last p) v) =
      MvPolynomial.rename Fin.castSucc
        (mvHasseDeriv (I.comapDomain Fin.castSucc (Fin.castSucc_injective p).injOn) u) *
      MvPolynomial.rename (fun _ => Fin.last p)
        (mvHasseDeriv (Finsupp.single 0 (I (Fin.last p))) v) := by
  let I1 : Fin p →₀ ℕ := I.comapDomain Fin.castSucc (Fin.castSucc_injective p).injOn
  let I2 : Fin 1 →₀ ℕ := Finsupp.single 0 (I (Fin.last p))
  change mvHasseDeriv I (MvPolynomial.rename Fin.castSucc u *
      MvPolynomial.rename (fun _ => Fin.last p) v) =
    MvPolynomial.rename Fin.castSucc (mvHasseDeriv I1 u) *
    MvPolynomial.rename (fun _ => Fin.last p) (mvHasseDeriv I2 v)
  induction u using MvPolynomial.induction_on' with
  | add u1 u2 h1 h2 => simp only [map_add, add_mul, h1, h2]
  | monomial α a =>
    induction v using MvPolynomial.induction_on' with
    | add v1 v2 h1 h2 => simp only [map_add, mul_add, h1, h2]
    | monomial β b =>
      simp only [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        mvHasseDeriv_monomial]
      set α' := Finsupp.mapDomain Fin.castSucc α
      set β' := Finsupp.mapDomain (fun _ : Fin 1 => Fin.last p) β
      have hle_iff : I ≤ α' + β' ↔ I1 ≤ α ∧ I2 ≤ β := by
        constructor
        · intro h
          refine ⟨fun i => ?_, fun i => ?_⟩
          · have hi := h i.castSucc
            simp only [Finsupp.add_apply, mapDomain_castSucc_apply',
              mapDomain_last_castSucc', add_zero, α', β'] at hi
            simpa [I1] using hi
          · rw [Subsingleton.elim i 0]
            have hi := h (Fin.last p)
            simp only [Finsupp.add_apply, mapDomain_castSucc_last',
              mapDomain_last_apply', zero_add, α', β'] at hi
            simpa [I2] using hi
        · rintro ⟨h1, h2⟩ i
          cases i using Fin.lastCases with
          | last =>
            simp only [Finsupp.add_apply, mapDomain_castSucc_last',
              mapDomain_last_apply', zero_add, α', β']
            simpa [I2] using h2 0
          | cast j =>
            simp only [Finsupp.add_apply, mapDomain_castSucc_apply',
              mapDomain_last_castSucc', add_zero, α', β']
            simpa [I1] using h1 j
      have hchoose : mvChoose (α' + β') I = mvChoose α I1 * mvChoose β I2 := by
        unfold mvChoose
        rw [Fin.prod_univ_castSucc]
        simp only [Finsupp.add_apply, mapDomain_castSucc_apply', mapDomain_last_castSucc',
          add_zero, mapDomain_castSucc_last', mapDomain_last_apply', zero_add, α', β']
        rw [show (∏ h : Fin 1, (β h).choose (I2 h)) = (β 0).choose (I (Fin.last p)) by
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
                Finsupp.mapDomain (fun _ : Fin 1 => Fin.last p) (β - I2) := by
            apply Finsupp.ext; intro i
            cases i using Fin.lastCases with
            | last =>
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, mapDomain_castSucc_last',
                mapDomain_last_apply', zero_add, α', β']
              simp [I2]
            | cast j =>
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, mapDomain_castSucc_apply',
                mapDomain_last_castSucc', add_zero, α', β']
              simp [I1]
          rw [hsupp_eq, hchoose]; push_cast; ring_nf
        · have hnot : ¬ I ≤ α' + β' := fun h => h2 (hle_iff.mp h).2
          rw [ite_eq_right hnot, ite_eq_left h1, ite_eq_right h2, map_zero, mul_zero]
      · have hnot : ¬ I ≤ α' + β' := fun h => h1 (hle_iff.mp h).1
        rw [ite_eq_right hnot, ite_eq_right h1, map_zero, zero_mul]

private lemma coeff_split_mul_gen {p : ℕ} {K : Type*} [CommRing K]
    (W1 : MvPolynomial (Fin p) K) (W2 : MvPolynomial (Fin 1) K)
    (α : Fin p →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    (MvPolynomial.rename Fin.castSucc W1 * MvPolynomial.rename (fun _ => Fin.last p) W2).coeff
        (Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last p) (β 0)) =
      W1.coeff α * W2.coeff β := by
  induction W1 using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, add_mul, hP, hQ]
  | monomial α' a =>
    induction W2 using MvPolynomial.induction_on' with
    | add P Q hP hQ => simp [map_add, mul_add, hP, hQ]
    | monomial β' b =>
      simp only [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.coeff_monomial]
      have hlast_eq : Finsupp.mapDomain (fun _ : Fin 1 => Fin.last p) β =
          Finsupp.single (Fin.last p) (β 0) := by
        apply Finsupp.ext; intro i
        cases i using Fin.lastCases with
        | last => simp [mapDomain_last_apply']
        | cast h => simp [mapDomain_last_castSucc', Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]
      have hiff : Finsupp.mapDomain Fin.castSucc α' +
            Finsupp.mapDomain (fun _ : Fin 1 => Fin.last p) β' =
            Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last p) (β 0) ↔
          α' = α ∧ β' = β := by
        constructor
        · intro heq
          refine ⟨?_, ?_⟩
          · apply Finsupp.ext; intro h
            have := congrFun (congrArg DFunLike.coe heq) h.castSucc
            simpa [mapDomain_castSucc_apply', mapDomain_last_castSucc',
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)] using this
          · apply Finsupp.ext; intro h
            rw [Subsingleton.elim h 0]
            have := congrFun (congrArg DFunLike.coe heq) (Fin.last p)
            simpa [mapDomain_castSucc_last', mapDomain_last_apply'] using this
        · rintro ⟨rfl, rfl⟩; rw [hlast_eq]
      by_cases h1 : α' = α
      · by_cases h2 : β' = β
        · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
        · have hnot : ¬ (α' = α ∧ β' = β) := fun h => h2 h.2
          rw [ite_eq_right (mt hiff.mp hnot), ite_eq_right h2, mul_zero]
      · have hnot : ¬ (α' = α ∧ β' = β) := fun h => h1 h.1
        rw [ite_eq_right (mt hiff.mp hnot), ite_eq_right h1, zero_mul]

private lemma not_hasMvIndexGeK_split_mul {p : ℕ} {K : Type*} [Field K]
    (W1 : MvPolynomial (Fin p) K) (W2 : MvPolynomial (Fin 1) K)
    (ξ : Fin (p + 1) → K) (r : Fin (p + 1) → ℕ) {σ1 σ2 : ℝ}
    (h1 : ¬ hasMvIndexGeK W1 (fun h => ξ h.castSucc) (fun h => r h.castSucc) σ1)
    (h2 : ¬ hasMvIndexGeK W2 (fun _ => ξ (Fin.last p)) (fun _ => r (Fin.last p)) σ2) :
    ¬ hasMvIndexGeK
        (MvPolynomial.rename Fin.castSucc W1 * MvPolynomial.rename (fun _ => Fin.last p) W2)
        ξ r (σ1 + σ2) := by
  unfold hasMvIndexGeK at h1 h2
  push Not at h1 h2
  obtain ⟨I1, hI1_wt, hI1_ne⟩ := h1
  obtain ⟨I2, hI2_wt, hI2_ne⟩ := h2
  let I : Fin (p + 1) →₀ ℕ :=
    Finsupp.mapDomain Fin.castSucc I1 + Finsupp.single (Fin.last p) (I2 0)
  intro hW
  have hI_wt : mvWeight r I < σ1 + σ2 := by
    unfold mvWeight at hI1_wt hI2_wt ⊢
    rw [Fin.sum_univ_castSucc]
    have hsum1 : ∑ h : Fin p, (I h.castSucc : ℝ) / (r h.castSucc : ℝ) =
        ∑ h : Fin p, (I1 h : ℝ) / (r h.castSucc : ℝ) := by
      apply Finset.sum_congr rfl; intro h _
      have : I h.castSucc = I1 h := by
        simp [I, mapDomain_castSucc_apply', Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]
      rw [this]
    have hlast : I (Fin.last p) = I2 0 := by simp [I, mapDomain_castSucc_last']
    have hsum2 : ∑ h : Fin 1, (I2 h : ℝ) / (r (Fin.last p) : ℝ) =
        (I2 0 : ℝ) / (r (Fin.last p) : ℝ) := by
      rw [Finset.sum_eq_single (0 : Fin 1)]
      · intro h _ hh; exact absurd (Subsingleton.elim h 0) hh
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin 1)) h0
    rw [hsum1, hlast]; rw [hsum2] at hI2_wt; linarith
  have hev := hW I hI_wt
  rw [mvHasseDeriv_split_mul_gen, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hev
  have hI1_eq : I.comapDomain Fin.castSucc (Fin.castSucc_injective p).injOn = I1 :=
    comap_mapDomain_castSucc' I1 (I2 0)
  have hI2_eq : Finsupp.single (0 : Fin 1) (I (Fin.last p)) = I2 := by
    apply Finsupp.ext; intro j; rw [Subsingleton.elim j 0]
    simp [I, mapDomain_castSucc_last']
  rw [hI1_eq, hI2_eq] at hev
  exact (mul_ne_zero hI1_ne hI2_ne) hev

end MvIndexK

/-! ### Part 3: Pivot / Tangential Variable Separation & Exact Hyperplane Index Equivalence -/

section PivotSeparation

/-- Tangential variables: coordinates `(h, j) ∈ Fin p × Fin m` with `j ≠ j0 h`. -/
abbrev TangVar (p m : ℕ) (j0 : Fin p → Fin m) : Type :=
  { ij : Fin p × Fin m // ij.2 ≠ j0 ij.1 }

/-- Bijection separating pivot variables `Fin p` from tangential variables `TangVar p m j0`. -/
def splitPivotEquiv (p m : ℕ) (j0 : Fin p → Fin m) :
    Fin p × Fin m ≃ Fin p ⊕ TangVar p m j0 where
  toFun ij :=
    if h : ij.2 = j0 ij.1 then Sum.inl ij.1 else Sum.inr ⟨ij, h⟩
  invFun
    | Sum.inl h => (h, j0 h)
    | Sum.inr t => t.1
  left_inv ij := by
    by_cases h : ij.2 = j0 ij.1
    · simp only [h, ↓reduceDIte]; exact Prod.ext rfl h.symm
    · simp only [h, ↓reduceDIte]
  right_inv
    | Sum.inl h => by simp
    | Sum.inr ⟨ij, h⟩ => by simp [h]

/-- Reinterpret `MvPolynomial (Fin p × Fin m) R` as `MvPolynomial (Fin p) (MvPolynomial (TangVar p m j0) R)`. -/
noncomputable def pivotEquiv {p m : ℕ} {R : Type*} [CommRing R] (j0 : Fin p → Fin m) :
    MvPolynomial (Fin p × Fin m) R ≃ₐ[R]
      MvPolynomial (Fin p) (MvPolynomial (TangVar p m j0) R) :=
  (MvPolynomial.renameEquiv R (splitPivotEquiv p m j0)).trans
    (MvPolynomial.sumAlgEquiv R (Fin p) (TangVar p m j0))

lemma pivotEquiv_X_pivot {p m : ℕ} {R : Type*} [CommRing R] (j0 : Fin p → Fin m) (h : Fin p) :
    pivotEquiv j0 (MvPolynomial.X (h, j0 h) : MvPolynomial (Fin p × Fin m) R) =
      MvPolynomial.X h := by
  simp only [pivotEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, splitPivotEquiv, Equiv.coe_fn_mk, ↓reduceDIte]
  exact MvPolynomial.sumAlgEquiv_X_inl R (Fin p) (TangVar p m j0) h

lemma pivotEquiv_X_tang {p m : ℕ} {R : Type*} [CommRing R] (j0 : Fin p → Fin m)
    (t : TangVar p m j0) :
    pivotEquiv j0 (MvPolynomial.X t.1 : MvPolynomial (Fin p × Fin m) R) =
      MvPolynomial.C (MvPolynomial.X t) := by
  simp only [pivotEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, splitPivotEquiv, Equiv.coe_fn_mk, t.2, ↓reduceDIte]
  exact MvPolynomial.sumAlgEquiv_X_inr R (Fin p) (TangVar p m j0) t

lemma pivotEquiv_map {p m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (j0 : Fin p → Fin m) (f : R →+* S) (P : MvPolynomial (Fin p × Fin m) R) :
    pivotEquiv j0 (MvPolynomial.map f P) =
      MvPolynomial.map (MvPolynomial.map f) (pivotEquiv j0 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [pivotEquiv]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a ij ha =>
    rw [map_mul, map_mul, map_mul, ha, MvPolynomial.map_X]
    by_cases h : ij.2 = j0 ij.1
    · have hij : ij = (ij.1, j0 ij.1) := Prod.ext rfl h
      rw [hij, pivotEquiv_X_pivot, pivotEquiv_X_pivot]
      simp [MvPolynomial.map_X]
    · let t : TangVar p m j0 := ⟨ij, h⟩
      have h1 : pivotEquiv j0 (MvPolynomial.X ij : MvPolynomial (Fin p × Fin m) S) =
          MvPolynomial.C (MvPolynomial.X t) := pivotEquiv_X_tang j0 t
      have h2 : pivotEquiv j0 (MvPolynomial.X ij : MvPolynomial (Fin p × Fin m) R) =
          MvPolynomial.C (MvPolynomial.X t) := pivotEquiv_X_tang j0 t
      rw [h1, h2, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

/-- Embed a `p`-variable pivot multi-index `I : Fin p →₀ ℕ` into `(Fin p × Fin m) →₀ ℕ`. -/
noncomputable def pivotIdx {p m : ℕ} (j0 : Fin p → Fin m) (I : Fin p →₀ ℕ) : (Fin p × Fin m) →₀ ℕ :=
  Finsupp.mapDomain (fun h : Fin p => (h, j0 h)) I

lemma pivotIdx_apply_pivot {p m : ℕ} (j0 : Fin p → Fin m) (I : Fin p →₀ ℕ) (h : Fin p) :
    pivotIdx j0 I (h, j0 h) = I h := by
  have hinj : Function.Injective (fun h : Fin p => (h, j0 h)) :=
    fun a b hab => (Prod.mk.inj hab).1
  exact Finsupp.mapDomain_apply_of_injective hinj I h

lemma pivotIdx_apply_tang {p m : ℕ} (j0 : Fin p → Fin m) (I : Fin p →₀ ℕ) (t : TangVar p m j0) :
    pivotIdx j0 I t.1 = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨h, heq⟩
  have h1 := (Prod.mk.inj heq).1
  have h2 := (Prod.mk.inj heq).2
  exact t.2 (by rw [← h1, ← h2])

lemma blockDeg_pivotIdx {p m : ℕ} (j0 : Fin p → Fin m) (I : Fin p →₀ ℕ) (h : Fin p) :
    blockDeg (pivotIdx j0 I) h = I h := by
  unfold blockDeg
  rw [Finset.sum_eq_single (j0 h)]
  · exact pivotIdx_apply_pivot j0 I h
  · intro j _ hj; exact pivotIdx_apply_tang j0 I ⟨(h, j), hj⟩
  · simp

lemma blockWeight_pivotIdx {p m : ℕ} (j0 : Fin p → Fin m) (r : Fin p → ℕ) (I : Fin p →₀ ℕ) :
    blockWeight r (pivotIdx j0 I) = mvWeight r I := by
  unfold blockWeight mvWeight
  apply Finset.sum_congr rfl; intro h _
  rw [blockDeg_pivotIdx]

/-- Restrict a `(Fin p × Fin m) →₀ ℕ` multi-index to its pivot exponents `Fin p →₀ ℕ`. -/
noncomputable def projPivot {p m : ℕ} (j0 : Fin p → Fin m) (α : (Fin p × Fin m) →₀ ℕ) : Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun h => α (h, j0 h)

/-- Restrict a `(Fin p × Fin m) →₀ ℕ` multi-index to its tangential exponents `TangVar p m j0 →₀ ℕ`. -/
noncomputable def projTang {p m : ℕ} (j0 : Fin p → Fin m) (α : (Fin p × Fin m) →₀ ℕ) : TangVar p m j0 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun t => α t.1

/-- Combine pivot and tangential multi-indices back into `(Fin p × Fin m) →₀ ℕ`. -/
noncomputable def joinPivotTang {p m : ℕ} (j0 : Fin p → Fin m)
    (α : Fin p →₀ ℕ) (β : TangVar p m j0 →₀ ℕ) : (Fin p × Fin m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ij =>
    if h : ij.2 = j0 ij.1 then α ij.1 else β ⟨ij, h⟩

lemma joinPivotTang_proj {p m : ℕ} (j0 : Fin p → Fin m) (γ : (Fin p × Fin m) →₀ ℕ) :
    joinPivotTang j0 (projPivot j0 γ) (projTang j0 γ) = γ := by
  ext ⟨h, j⟩
  dsimp [joinPivotTang, projPivot, projTang]
  split_ifs with hj
  · subst hj; rfl
  · rfl

lemma coeff_pivotEquiv {p m : ℕ} {R : Type*} [CommRing R] (j0 : Fin p → Fin m)
    (P : MvPolynomial (Fin p × Fin m) R) (α : Fin p →₀ ℕ) (β : TangVar p m j0 →₀ ℕ) :
    ((pivotEquiv j0 P).coeff α).coeff β = P.coeff (joinPivotTang j0 α β) := by
  induction P using MvPolynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial γ c =>
    have hmon : pivotEquiv j0 (MvPolynomial.monomial γ c) =
        MvPolynomial.monomial (projPivot j0 γ) (MvPolynomial.monomial (projTang j0 γ) c) := by
      rw [MvPolynomial.monomial_eq, map_mul,
          show pivotEquiv j0 (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) by
            simp [pivotEquiv],
          MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
          show MvPolynomial.C (MvPolynomial.C c * (projTang j0 γ).prod fun t n => MvPolynomial.X t ^ n) =
            MvPolynomial.C (MvPolynomial.C c) * MvPolynomial.C ((projTang j0 γ).prod fun t n => MvPolynomial.X t ^ n) by
            simp [map_mul],
          mul_assoc]
      congr 1
      rw [Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ => by simp),
          Finsupp.prod_of_support_subset (projPivot j0 γ) (Finset.subset_univ _) _ (fun _ _ => by simp),
          Finsupp.prod_of_support_subset (projTang j0 γ) (Finset.subset_univ _) _ (fun _ _ => by simp),
          map_prod, map_prod, mul_comm]
      rw [← Equiv.prod_comp (splitPivotEquiv p m j0).symm]
      rw [Fintype.prod_sum_type, mul_comm]
      have hpiv_p : (∏ h : Fin p, pivotEquiv j0 ((MvPolynomial.X ((splitPivotEquiv p m j0).symm (Sum.inl h)) :
            MvPolynomial (Fin p × Fin m) R) ^ γ ((splitPivotEquiv p m j0).symm (Sum.inl h)))) =
          ∏ h : Fin p, (MvPolynomial.X h : MvPolynomial (Fin p) (MvPolynomial (TangVar p m j0) R)) ^ (projPivot j0 γ) h :=
        Finset.prod_congr rfl fun h _ => by
          rw [map_pow]; congr 1; exact pivotEquiv_X_pivot j0 h
      have htang_p : (∏ t : TangVar p m j0, pivotEquiv j0 ((MvPolynomial.X ((splitPivotEquiv p m j0).symm (Sum.inr t)) :
            MvPolynomial (Fin p × Fin m) R) ^ γ ((splitPivotEquiv p m j0).symm (Sum.inr t)))) =
          ∏ t : TangVar p m j0, (MvPolynomial.C (MvPolynomial.X t : MvPolynomial (TangVar p m j0) R)) ^ (projTang j0 γ) t :=
        Finset.prod_congr rfl fun t _ => by
          rw [map_pow]; congr 1; exact pivotEquiv_X_tang j0 t
      rw [htang_p, hpiv_p, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun t _ => (map_pow (MvPolynomial.C (σ := Fin p)) (MvPolynomial.X t : MvPolynomial (TangVar p m j0) R) _).symm
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : (projPivot j0 γ = α ∧ projTang j0 γ = β) ↔ γ = joinPivotTang j0 α β := by
      constructor
      · rintro ⟨rfl, rfl⟩; exact (joinPivotTang_proj j0 γ).symm
      · rintro rfl
        constructor
        · ext h; simp [projPivot, joinPivotTang]
        · ext ⟨ij, hij⟩; simp [projTang, joinPivotTang, hij]
    by_cases h1 : projPivot j0 γ = α
    · by_cases h2 : projTang j0 γ = β
      · rw [ite_eq_left h1, MvPolynomial.coeff_monomial, ite_eq_left h2,
            ite_eq_left (hiff.mp ⟨h1, h2⟩)]
      · rw [ite_eq_left h1, MvPolynomial.coeff_monomial, ite_eq_right h2,
            ite_eq_right (fun heq => h2 (hiff.mpr heq).2)]
    · rw [ite_eq_right h1, AddMonoidAlgebra.coeff_zero,
          ite_eq_right (fun heq => h1 (hiff.mpr heq).1)]
      rfl

/-- `pivotEquiv` intertwines `blockHasseDeriv (pivotIdx j0 I)` with `mvHasseDeriv I`. -/
lemma pivotEquiv_blockHasseDeriv {p m : ℕ} {R : Type*} [CommRing R] (j0 : Fin p → Fin m)
    (I : Fin p →₀ ℕ) (P : MvPolynomial (Fin p × Fin m) R) :
    pivotEquiv j0 (blockHasseDeriv (pivotIdx j0 I) P) = mvHasseDeriv I (pivotEquiv j0 P) := by
  ext α β
  rw [coeff_pivotEquiv, blockHasseDeriv_coeff, mvHasseDeriv_coeff]
  have hadd : joinPivotTang j0 α β + pivotIdx j0 I = joinPivotTang j0 (α + I) β := by
    ext ⟨h, j⟩
    by_cases hj : j = j0 h
    · subst hj
      simp [joinPivotTang, pivotIdx_apply_pivot]
    · simp [joinPivotTang, hj, pivotIdx_apply_tang j0 I ⟨(h, j), hj⟩]
  rw [hadd]
  have hch : (∏ hj : Fin p × Fin m, Nat.choose (joinPivotTang j0 α β hj + pivotIdx j0 I hj)
      (pivotIdx j0 I hj)) = mvChoose (α + I) I := by
    unfold mvChoose
    rw [← Equiv.prod_comp (splitPivotEquiv p m j0).symm, Fintype.prod_sum_type]
    have htang : ∏ t : TangVar p m j0,
        Nat.choose (joinPivotTang j0 α β ((splitPivotEquiv p m j0).symm (Sum.inr t)) +
          pivotIdx j0 I ((splitPivotEquiv p m j0).symm (Sum.inr t)))
          (pivotIdx j0 I ((splitPivotEquiv p m j0).symm (Sum.inr t))) = 1 :=
      Finset.prod_eq_one fun t _ => by
        change Nat.choose (joinPivotTang j0 α β t.1 + pivotIdx j0 I t.1) (pivotIdx j0 I t.1) = 1
        simp [pivotIdx_apply_tang j0 I t]
    rw [htang, mul_one]
    apply Finset.prod_congr rfl; intro h _
    simp [splitPivotEquiv, joinPivotTang, pivotIdx_apply_pivot]
  have hch_r : ((∏ hj : Fin p × Fin m, Nat.choose (joinPivotTang j0 α β hj + pivotIdx j0 I hj)
      (pivotIdx j0 I hj) : ℕ) : R) = (mvChoose (α + I) I : R) :=
    congrArg Nat.cast hch
  rw [hch_r]
  rw [show ((mvChoose (α + I) I : MvPolynomial (TangVar p m j0) R) * (pivotEquiv j0 P).coeff (α + I)).coeff β =
    (mvChoose (α + I) I : R) * ((pivotEquiv j0 P).coeff (α + I)).coeff β by
      rw [show (mvChoose (α + I) I : MvPolynomial (TangVar p m j0) R) =
        MvPolynomial.C (mvChoose (α + I) I : R) by simp, MvPolynomial.coeff_C_mul],
      coeff_pivotEquiv]

/-- Tangential-polynomial rational point `ξ_T h = -(w h (j0 h))⁻¹ * ∑ j ≠ j0 h, w h j * T_{(h, j)}`. -/
noncomputable def pivotPointT {p m : ℕ} (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m)
    (h : Fin p) : MvPolynomial (TangVar p m j0) ℚ :=
  -(MvPolynomial.C (w h (j0 h))⁻¹ *
    ∑ t : TangVar p m j0, if t.1.1 = h then MvPolynomial.C (w h t.1.2) * MvPolynomial.X t else 0)

/-- The rational-function point `ξ : Fin p → FractionRing (MvPolynomial (TangVar p m j0) ℚ)`. -/
noncomputable def pivotPoint {p m : ℕ} (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m)
    (h : Fin p) : FractionRing (MvPolynomial (TangVar p m j0) ℚ) :=
  algebraMap _ (FractionRing _) (pivotPointT w j0 h)

/-- Canonical ring homomorphism from `ℤ[Fin p × Fin m]` to `K[Fin p]` where
`K = FractionRing (MvPolynomial (TangVar p m j0) ℚ)`. -/
noncomputable def pivotFracHom {p m : ℕ} (j0 : Fin p → Fin m) :
    MvPolynomial (Fin p × Fin m) ℚ →+*
      MvPolynomial (Fin p) (FractionRing (MvPolynomial (TangVar p m j0) ℚ)) :=
  (MvPolynomial.map (algebraMap (MvPolynomial (TangVar p m j0) ℚ) _)).comp
    (pivotEquiv j0).toRingHom

lemma pivotFracHom_blockHasseDeriv {p m : ℕ} (j0 : Fin p → Fin m)
    (I : Fin p →₀ ℕ) (P : MvPolynomial (Fin p × Fin m) ℚ) :
    pivotFracHom j0 (blockHasseDeriv (pivotIdx j0 I) P) = mvHasseDeriv I (pivotFracHom j0 P) := by
  simp only [pivotFracHom, RingHom.comp_apply, mvHasseDeriv_map]
  change MvPolynomial.map _ (pivotEquiv j0 (blockHasseDeriv (pivotIdx j0 I) P)) =
    MvPolynomial.map _ (mvHasseDeriv I (pivotEquiv j0 P))
  rw [pivotEquiv_blockHasseDeriv]

/-- Taylor shift formula over any commutative ring:
`(aeval (fun h => C (c h) * X h + C (ξ h)) P).coeff J = eval ξ (mvHasseDeriv J P) * ∏ h, c h ^ J h`. -/
lemma coeff_affine_shift {p : ℕ} {R : Type*} [CommRing R]
    (c ξ : Fin p → R) (P : MvPolynomial (Fin p) R) (J : Fin p →₀ ℕ) :
    (MvPolynomial.aeval (fun h => MvPolynomial.C (c h) * MvPolynomial.X h + MvPolynomial.C (ξ h)) P).coeff J =
      MvPolynomial.eval ξ (mvHasseDeriv J P) * ∏ h : Fin p, c h ^ J h := by
  induction P using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, map_add, map_add, add_mul]
  | monomial α a =>
    rw [MvPolynomial.aeval_monomial, mvHasseDeriv_monomial]
    have hprod_expand : (α.prod fun h n => (MvPolynomial.C (c h) * MvPolynomial.X h + MvPolynomial.C (ξ h)) ^ n) =
        ∑ β ∈ Fintype.piFinset (fun h : Fin p => Finset.range (α h + 1)),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
            (∏ h : Fin p, (α h).choose (β h) * c h ^ β h * ξ h ^ (α h - β h)) := by
      rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => by simp)]
      have hbin : ∀ h : Fin p,
          (MvPolynomial.C (c h) * MvPolynomial.X h + MvPolynomial.C (ξ h)) ^ α h =
            ∑ k ∈ Finset.range (α h + 1),
              MvPolynomial.C ((α h).choose k * c h ^ k * ξ h ^ (α h - k)) * MvPolynomial.X h ^ k := by
        intro h
        rw [add_pow]
        apply Finset.sum_congr rfl; intro k _
        rw [mul_pow, ← map_pow, ← map_pow]
        simp only [map_mul, map_natCast, map_pow]; ring
      calc ∏ h : Fin p, (MvPolynomial.C (c h) * MvPolynomial.X h + MvPolynomial.C (ξ h)) ^ α h
          = ∏ h : Fin p, ∑ k ∈ Finset.range (α h + 1),
              MvPolynomial.C ((α h).choose k * c h ^ k * ξ h ^ (α h - k)) * MvPolynomial.X h ^ k :=
            Finset.prod_congr rfl fun h _ => hbin h
        _ = ∑ β ∈ Fintype.piFinset (fun h : Fin p => Finset.range (α h + 1)),
              ∏ h : Fin p, (MvPolynomial.C ((α h).choose (β h) * c h ^ β h * ξ h ^ (α h - β h)) *
                MvPolynomial.X h ^ β h) := by
            rw [Finset.prod_sum]
            apply Finset.sum_bij (fun g _ h => g h (Finset.mem_univ h))
            · intro g hg
              rw [Fintype.mem_piFinset]; intro h
              exact (Finset.mem_pi.mp hg) h (Finset.mem_univ h)
            · intro g₁ _ g₂ _ heq
              funext h hh; exact congrFun heq h
            · intro f hf
              refine ⟨fun h _ => f h, ?_, by funext h; rfl⟩
              rw [Finset.mem_pi]; intro h _
              exact (Fintype.mem_piFinset.mp hf) h
            · intro g _
              exact Finset.prod_attach Finset.univ (fun h =>
                MvPolynomial.C ((α h).choose (g h (Finset.mem_univ h)) * c h ^ (g h (Finset.mem_univ h)) *
                  ξ h ^ (α h - g h (Finset.mem_univ h))) * MvPolynomial.X h ^ (g h (Finset.mem_univ h)))
        _ = ∑ β ∈ Fintype.piFinset (fun h : Fin p => Finset.range (α h + 1)),
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
                (∏ h : Fin p, (α h).choose (β h) * c h ^ β h * ξ h ^ (α h - β h)) := by
            apply Finset.sum_congr rfl; intro β _
            rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq]
            congr 1
            rw [Finsupp.prod_of_support_subset (Finsupp.equivFunOnFinite.symm β)
              (Finset.subset_univ _) _ (fun _ _ => by simp)]
            simp
    change (MvPolynomial.C a * _).coeff J = _
    rw [hprod_expand, Finset.mul_sum, MvPolynomial.coeff_sum]
    by_cases hJ : J ≤ α
    · rw [Finset.sum_eq_single (fun h => J h)]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
            ite_eq_left (by ext h; simp), ite_eq_left hJ, MvPolynomial.eval_monomial]
        rw [Finsupp.prod_of_support_subset (α - J) (Finset.subset_univ _) _ (fun _ _ => by simp)]
        unfold mvChoose
        rw [show ∏ h : Fin p, ((α h).choose (J h) : R) * c h ^ J h * ξ h ^ (α h - J h) =
          (∏ h : Fin p, ((α h).choose (J h) : R)) * (∏ h : Fin p, c h ^ J h) *
            (∏ h : Fin p, ξ h ^ (α h - J h)) by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]]
        simp only [Nat.cast_prod, Finsupp.tsub_apply]; ring
      · intro β _ hne
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right]
        · ring
        · intro heq; apply hne; funext h; exact congrArg (fun f : Fin p →₀ ℕ => f h) heq
      · intro hnot
        exfalso; apply hnot
        rw [Fintype.mem_piFinset]; intro h; rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (hJ h)
    · rw [ite_eq_right hJ, map_zero, zero_mul]
      apply Finset.sum_eq_zero; intro β hβ
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right]
      · ring
      · intro heq; apply hJ; intro h
        have hβh := (Fintype.mem_piFinset.mp hβ) h
        rw [Finset.mem_range] at hβh
        have hJh : β h = J h := congrArg (fun f : Fin p →₀ ℕ => f h) heq
        omega

/-- Action of `pivotEquiv` on `blockHyperplaneMapInv w j0 P`. -/
lemma pivotEquiv_blockHyperplaneMapInv {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m)
    (P : MvPolynomial (Fin p × Fin m) ℚ) :
    pivotEquiv j0 (blockHyperplaneMapInv w j0 P) =
      MvPolynomial.aeval
        (fun h => MvPolynomial.C (MvPolynomial.C (w h (j0 h))⁻¹) * MvPolynomial.X h +
                  MvPolynomial.C (pivotPointT w j0 h))
        (pivotEquiv j0 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [blockHyperplaneMapInv, pivotEquiv]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a ij ha =>
    rw [map_mul, map_mul, map_mul, ha]
    by_cases hj : ij.2 = j0 ij.1
    · have hij : ij = (ij.1, j0 ij.1) := Prod.ext rfl hj
      rw [hij, pivotEquiv_X_pivot, map_mul, MvPolynomial.aeval_X]
      simp only [blockHyperplaneMapInv, MvPolynomial.aeval_X, ↓reduceIte,
        map_mul, map_sub, map_sum, pivotEquiv_X_pivot]
      have hsum_eq :
          (∑ x ∈ Finset.univ.erase (j0 ij.1),
            pivotEquiv j0 (MvPolynomial.C (w ij.1 x)) * pivotEquiv j0 (MvPolynomial.X (ij.1, x))) =
          ∑ t : TangVar p m j0,
            if t.1.1 = ij.1 then
              MvPolynomial.C (MvPolynomial.C (w ij.1 t.1.2) * MvPolynomial.X t) else 0 := by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun t _ => t.1.2) ?_ ?_ ?_ ?_
        · intro t ht
          have h1 : t.1.1 = ij.1 := (Finset.mem_filter.mp ht).2
          exact Finset.mem_erase.mpr ⟨by rw [← h1]; exact t.2, Finset.mem_univ _⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          apply Subtype.ext; apply Prod.ext
          · exact (Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm
          · exact heq
        · intro x hx
          have hxne : x ≠ j0 ij.1 := (Finset.mem_erase.mp hx).1
          exact ⟨⟨(ij.1, x), hxne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro t ht
          have h1 : t.1.1 = ij.1 := (Finset.mem_filter.mp ht).2
          have hC : pivotEquiv j0 (MvPolynomial.C (w ij.1 t.1.2) : MvPolynomial (Fin p × Fin m) ℚ) =
              MvPolynomial.C (MvPolynomial.C (w ij.1 t.1.2)) := by
            exact AlgEquiv.commutes (pivotEquiv j0) (w ij.1 t.1.2)
          have hX : pivotEquiv j0 (MvPolynomial.X (ij.1, t.1.2) : MvPolynomial (Fin p × Fin m) ℚ) =
              MvPolynomial.C (MvPolynomial.X t : MvPolynomial (TangVar p m j0) ℚ) := by
            have hteq : (ij.1, t.1.2) = t.1 := Prod.ext h1.symm rfl
            rw [hteq]; exact pivotEquiv_X_tang j0 t
          rw [hC, hX, ← map_mul]
      have hC_inv : pivotEquiv j0 (MvPolynomial.C (w ij.1 (j0 ij.1))⁻¹) =
          MvPolynomial.C (MvPolynomial.C (w ij.1 (j0 ij.1))⁻¹) := by simp [pivotEquiv]
      rw [hC_inv, hsum_eq]
      simp only [pivotPointT, map_neg, map_mul, map_sum, apply_ite MvPolynomial.C, map_zero]
      ring
    · let t : TangVar p m j0 := ⟨ij, hj⟩
      simp only [blockHyperplaneMapInv, MvPolynomial.aeval_X, hj, ↓reduceIte]
      rw [show (MvPolynomial.X ij : MvPolynomial (Fin p × Fin m) ℚ) = MvPolynomial.X t.1 from rfl]
      rw [pivotEquiv_X_tang j0 t]
      simp

/-- **Exact equivalence between `hasHyperplaneIndexGe` and `hasMvIndexGeK`** over the fraction
field `K = FractionRing (MvPolynomial (TangVar p m j0) ℚ)`. -/
theorem hasHyperplaneIndexGe_iff_hasMvIndexGeK {p m : ℕ}
    (P : MvPolynomial (Fin p × Fin m) ℚ)
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m)
    (hw : ∀ h : Fin p, w h (j0 h) ≠ 0)
    (r : Fin p → ℕ) (σ : ℝ) :
    hasHyperplaneIndexGe P w r σ ↔
      hasMvIndexGeK (pivotFracHom j0 P) (pivotPoint w j0) r σ := by
  rw [hasHyperplaneIndexGe_iff_transformed P w j0 hw r σ]
  let R_T := MvPolynomial (TangVar p m j0) ℚ
  let K := FractionRing R_T
  let Q := blockHyperplaneMapInv w j0 P
  have hQ_eq : pivotEquiv j0 Q =
      MvPolynomial.aeval
        (fun h => MvPolynomial.C (MvPolynomial.C (w h (j0 h))⁻¹) * MvPolynomial.X h +
                  MvPolynomial.C (pivotPointT w j0 h))
        (pivotEquiv j0 P) := pivotEquiv_blockHyperplaneMapInv w j0 P
  have hcoeff_iff : ∀ J : Fin p →₀ ℕ,
      ((pivotEquiv j0 Q).coeff J = 0) ↔
        MvPolynomial.eval (pivotPoint w j0) (mvHasseDeriv J (pivotFracHom j0 P)) = 0 := by
    intro J
    rw [hQ_eq, coeff_affine_shift]
    have hunit : (∏ h : Fin p, (MvPolynomial.C (w h (j0 h))⁻¹ : R_T) ^ J h) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro h _
      exact pow_ne_zero _ (by simp [hw h])
    have hinj : Function.Injective (algebraMap R_T K) := IsFractionRing.injective R_T K
    have hmul_iff : MvPolynomial.eval (pivotPointT w j0) (mvHasseDeriv J (pivotEquiv j0 P)) *
          (∏ h : Fin p, (MvPolynomial.C (w h (j0 h))⁻¹ : R_T) ^ J h) = 0 ↔
        MvPolynomial.eval (pivotPointT w j0) (mvHasseDeriv J (pivotEquiv j0 P)) = 0 :=
      mul_eq_zero_iff_right hunit
    rw [hmul_iff]
    have hmap : MvPolynomial.eval (pivotPoint w j0) (mvHasseDeriv J (pivotFracHom j0 P)) =
        algebraMap R_T K (MvPolynomial.eval (pivotPointT w j0) (mvHasseDeriv J (pivotEquiv j0 P))) := by
      have h1 : mvHasseDeriv J (pivotFracHom j0 P) =
          MvPolynomial.map (algebraMap R_T K) (mvHasseDeriv J (pivotEquiv j0 P)) := by
        simp only [pivotFracHom, RingHom.comp_apply, mvHasseDeriv_map]; rfl
      rw [h1, MvPolynomial.eval_map]
      symm
      rw [MvPolynomial.eval_eq', map_sum]
      rw [MvPolynomial.eval₂_eq']
      apply Finset.sum_congr rfl; intro d _
      rw [map_mul, map_prod]
      congr 1; apply Finset.prod_congr rfl; intro x _
      rw [map_pow]; rfl
    constructor
    · intro h0; rw [hmap, h0, map_zero]
    · intro h0; apply hinj; rw [map_zero, ← hmap, h0]
  constructor
  · intro hQ J hJ
    rw [← hcoeff_iff J]
    ext β
    rw [AddMonoidAlgebra.coeff_zero, coeff_pivotEquiv]
    by_contra hne
    have hmem : joinPivotTang j0 J β ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
    have hwt := hQ _ hmem
    have hpiv : pivotWeight j0 r (joinPivotTang j0 J β) = mvWeight r J := by
      unfold pivotWeight mvWeight
      apply Finset.sum_congr rfl; intro h _
      simp [joinPivotTang]
    rw [hpiv] at hwt
    linarith
  · intro hK α hα
    by_contra hlt; push Not at hlt
    have hJ_lt : mvWeight r (projPivot j0 α) < σ := by
      have : mvWeight r (projPivot j0 α) = pivotWeight j0 r α := by
        unfold mvWeight pivotWeight
        apply Finset.sum_congr rfl; intro h _
        simp [projPivot]
      linarith
    have h0 := (hcoeff_iff (projPivot j0 α)).mpr (hK (projPivot j0 α) hJ_lt)
    have hc := congrArg (fun f : R_T => f.coeff (projTang j0 α)) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_pivotEquiv, joinPivotTang_proj] at hc
    exact (MvPolynomial.mem_support_iff.mp hα) hc

end PivotSeparation

/-! ### Part 4: Height, `L¹`-Norm, and Block-Degree Bounds for Integer Block Polynomials -/

section BlockNorms

/-- Maximum absolute value of coefficients of `P : MvPolynomial (Fin p × Fin m) ℤ`. -/
def blockPolyHeight {p m : ℕ} (P : MvPolynomial (Fin p × Fin m) ℤ) : ℕ :=
  P.support.sup fun a => (P.coeff a).natAbs

/-- `ℓ¹`-norm of coefficients of `P : MvPolynomial (Fin p × Fin m) ℤ`. -/
def blockL1Norm {p m : ℕ} (P : MvPolynomial (Fin p × Fin m) ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

lemma blockPolyHeight_le_blockL1Norm {p m : ℕ} (P : MvPolynomial (Fin p × Fin m) ℤ) :
    blockPolyHeight P ≤ blockL1Norm P := by
  unfold blockPolyHeight blockL1Norm
  apply Finset.sup_le; intro a ha
  exact Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) ha

lemma natAbs_coeff_le_blockPolyHeight {p m : ℕ} (P : MvPolynomial (Fin p × Fin m) ℤ)
    (a : (Fin p × Fin m) →₀ ℕ) :
    (P.coeff a).natAbs ≤ blockPolyHeight P := by
  by_cases ha : a ∈ P.support
  · exact Finset.le_sup (f := fun b => (P.coeff b).natAbs) ha
  · rw [MvPolynomial.notMem_support_iff.mp ha]; simp

lemma blockL1Norm_add_le {p m : ℕ} (P Q : MvPolynomial (Fin p × Fin m) ℤ) :
    blockL1Norm (P + Q) ≤ blockL1Norm P + blockL1Norm Q := by
  classical
  have hsub : ∀ U : MvPolynomial (Fin p × Fin m) ℤ, U.support ⊆ P.support ∪ Q.support →
      blockL1Norm U = ∑ a ∈ P.support ∪ Q.support, (U.coeff a).natAbs :=
    fun U hU => Finset.sum_subset hU fun a _ hnot => by
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [hsub (P + Q) MvPolynomial.support_add, hsub P Finset.subset_union_left,
      hsub Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

lemma blockL1Norm_sum_le {p m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin p × Fin m) ℤ) :
    blockL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, blockL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockL1Norm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (blockL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma blockL1Norm_smul_eq {p m : ℕ} (c : ℤ) (P : MvPolynomial (Fin p × Fin m) ℤ) :
    blockL1Norm (c • P) = c.natAbs * blockL1Norm P := by
  unfold blockL1Norm
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (c • P).support = P.support := by
      ext a
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul,
        ne_eq, mul_eq_zero, hc, false_or]
    rw [hsupp, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]

lemma blockL1Norm_mul_le {p m : ℕ} (P Q : MvPolynomial (Fin p × Fin m) ℤ) :
    blockL1Norm (P * Q) ≤ blockL1Norm P * blockL1Norm Q := by
  classical
  calc blockL1Norm (P * Q)
      = ∑ c ∈ (P * Q).support, (∑ x ∈ Finset.antidiagonal c, P.coeff x.1 * Q.coeff x.2).natAbs := by
        unfold blockL1Norm; apply Finset.sum_congr rfl; intro c _; rw [MvPolynomial.coeff_mul]
    _ ≤ ∑ c ∈ (P * Q).support, ∑ x ∈ Finset.antidiagonal c, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs := by
        apply Finset.sum_le_sum; intro c _
        calc (∑ x ∈ Finset.antidiagonal c, P.coeff x.1 * Q.coeff x.2).natAbs
            ≤ ∑ x ∈ Finset.antidiagonal c, (P.coeff x.1 * Q.coeff x.2).natAbs := by
              have h := Finset.abs_sum_le_sum_abs
                (fun x : ((Fin p × Fin m) →₀ ℕ) × ((Fin p × Fin m) →₀ ℕ) => P.coeff x.1 * Q.coeff x.2)
                (Finset.antidiagonal c)
              exact Nat.cast_le (α := ℤ).mp (by simpa [Int.natCast_natAbs] using h)
          _ = _ := Finset.sum_congr rfl fun x _ => Int.natAbs_mul _ _
    _ ≤ ∑ x ∈ P.support ×ˢ Q.support, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs := by
        have hsub : ∀ c ∈ (P * Q).support,
            ∑ x ∈ Finset.antidiagonal c, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs =
            ∑ x ∈ (P.support ×ˢ Q.support).filter (fun x => x.1 + x.2 = c),
              (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs := by
          intro c _; symm
          apply Finset.sum_subset
          · intro x hx; exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
          · intro x hx hnot
            have hsum := Finset.mem_antidiagonal.mp hx
            have hnp : ¬ (x.1 ∈ P.support ∧ x.2 ∈ Q.support) :=
              fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, hsum⟩)
            by_cases h1 : x.1 ∈ P.support
            · simp [MvPolynomial.notMem_support_iff.mp fun h2 => hnp ⟨h1, h2⟩]
            · simp [MvPolynomial.notMem_support_iff.mp h1]
        calc _ = ∑ c ∈ (P * Q).support,
                ∑ x ∈ (P.support ×ˢ Q.support).filter (fun x => x.1 + x.2 = c),
                  (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs :=
                Finset.sum_congr rfl hsub
          _ = ∑ x ∈ (P.support ×ˢ Q.support).filter (fun x => x.1 + x.2 ∈ (P * Q).support),
                (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext x; simp [and_comm]
              · intro c₁ _ c₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro x hx1 hx2
                exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = blockL1Norm P * blockL1Norm Q := by
        rw [Finset.sum_product]; unfold blockL1Norm; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; dsimp only; rw [← Finset.mul_sum]

lemma blockL1Norm_prod_le {p m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin p × Fin m) ℤ) :
    blockL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, blockL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    unfold blockL1Norm
    have hsub : (1 : MvPolynomial (Fin p × Fin m) ℤ).support ⊆ {0} := by
      intro a ha
      have hc := MvPolynomial.mem_support_iff.mp ha
      rw [show (1 : MvPolynomial (Fin p × Fin m) ℤ) = MvPolynomial.C 1 from rfl,
          MvPolynomial.coeff_C] at hc
      split_ifs at hc with h0
      · exact Finset.mem_singleton.mpr h0.symm
      · exact absurd rfl hc
    exact (Finset.sum_le_sum_of_subset hsub).trans (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (blockL1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma blockL1Norm_det_le {p m k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin p × Fin m) ℤ)) {B : ℕ}
    (hB : ∀ i j, blockL1Norm (M i j) ≤ B) :
    blockL1Norm M.det ≤ k.factorial * B ^ k := by
  rw [Matrix.det_apply]
  refine (blockL1Norm_sum_le Finset.univ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin k), blockL1Norm (Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := by
        apply Finset.sum_le_sum; intro σ _
        rw [Units.smul_def, blockL1Norm_smul_eq,
            show ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
            one_mul]
        refine (blockL1Norm_prod_le Finset.univ _).trans ?_
        calc ∏ i : Fin k, blockL1Norm (M (σ i) i)
            ≤ ∏ _i : Fin k, B := Finset.prod_le_prod fun i _ => hB (σ i) i
          _ = B ^ k := by simp
    _ = k.factorial * B ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

lemma blockSupport_card_le {p m : ℕ} (P : MvPolynomial (Fin p × Fin m) ℤ) (r : Fin p → ℕ)
    (hdeg : ∀ α ∈ P.support, ∀ h, blockDeg α h ≤ r h) :
    P.support.card ≤ ∏ h : Fin p, (r h + 1) ^ m := by
  let S : Finset (Fin p → Fin m → ℕ) :=
    Fintype.piFinset fun h : Fin p => Fintype.piFinset fun _ : Fin m => Finset.range (r h + 1)
  have hcard : S.card = ∏ h : Fin p, (r h + 1) ^ m := by
    simp [S, Fintype.card_piFinset]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun α h j => α (h, j)) ?_ ?_
  · intro α hα
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro h
    rw [Fintype.mem_piFinset]; intro j
    rw [Finset.mem_range]
    have h1 : α (h, j) ≤ blockDeg α h :=
      Finset.single_le_sum (f := fun j' : Fin m => α (h, j')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact Nat.lt_succ_of_le (h1.trans (hdeg α hα h))
  · intro α₁ _ α₂ _ heq
    ext ⟨h, j⟩
    exact congrFun (congrFun heq h) j

lemma blockL1Norm_blockHasseDeriv_le_height {p m : ℕ}
    (P : MvPolynomial (Fin p × Fin m) ℤ) (r : Fin p → ℕ)
    (hdeg : ∀ α ∈ P.support, ∀ h, blockDeg α h ≤ r h)
    (I : (Fin p × Fin m) →₀ ℕ) :
    blockL1Norm (blockHasseDeriv I P) ≤
      2 ^ ((m + 1) * ∑ h : Fin p, r h) * blockPolyHeight P := by
  have hch_le : ∀ β ∈ (blockHasseDeriv I P).support,
      (∏ hj : Fin p × Fin m, Nat.choose (β hj + I hj) (I hj)) ≤ 2 ^ (∑ h : Fin p, r h) := by
    intro β hβ
    have hc := MvPolynomial.mem_support_iff.mp hβ
    rw [blockHasseDeriv_coeff] at hc
    have hmem : β + I ∈ P.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
    calc ∏ hj : Fin p × Fin m, Nat.choose (β hj + I hj) (I hj)
        ≤ ∏ hj : Fin p × Fin m, 2 ^ (β hj + I hj) :=
          Finset.prod_le_prod fun hj _ => Nat.choose_le_two_pow _ _
      _ = 2 ^ (∑ hj : Fin p × Fin m, (β hj + I hj)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ (∑ h : Fin p, r h) := by
          apply Nat.pow_le_pow_right (by norm_num)
          rw [Fintype.sum_prod_type]
          exact Finset.sum_le_sum fun h _ => by simpa [blockDeg, Finsupp.add_apply] using hdeg (β + I) hmem h
  have hcard_le : (blockHasseDeriv I P).support.card ≤ ∏ h : Fin p, (r h + 1) ^ m := by
    apply blockSupport_card_le _ r
    intro β hβ h
    have hc := MvPolynomial.mem_support_iff.mp hβ
    rw [blockHasseDeriv_coeff] at hc
    have hmem : β + I ∈ P.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
    calc blockDeg β h ≤ blockDeg (β + I) h := by
          unfold blockDeg; apply Finset.sum_le_sum; intro j _; simp
      _ ≤ r h := hdeg (β + I) hmem h
  have hprod_2 : ∏ h : Fin p, (r h + 1) ^ m ≤ 2 ^ (m * ∑ h : Fin p, r h) := by
    calc ∏ h : Fin p, (r h + 1) ^ m
        ≤ ∏ h : Fin p, (2 ^ r h) ^ m :=
          Finset.prod_le_prod fun h _ =>
            Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) m
      _ = ∏ h : Fin p, 2 ^ (m * r h) := Finset.prod_congr rfl fun h _ => by rw [← pow_mul, mul_comm]
      _ = 2 ^ (∑ h : Fin p, m * r h) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ (m * ∑ h : Fin p, r h) := by rw [← Finset.mul_sum]
  calc blockL1Norm (blockHasseDeriv I P)
      ≤ ∑ _β ∈ (blockHasseDeriv I P).support, 2 ^ (∑ h : Fin p, r h) * blockPolyHeight P := by
        apply Finset.sum_le_sum; intro β hβ
        rw [blockHasseDeriv_coeff, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul (hch_le β hβ) (natAbs_coeff_le_blockPolyHeight P (β + I))
    _ = (blockHasseDeriv I P).support.card * (2 ^ (∑ h : Fin p, r h) * blockPolyHeight P) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ (m * ∑ h : Fin p, r h) * (2 ^ (∑ h : Fin p, r h) * blockPolyHeight P) :=
        Nat.mul_le_mul_right _ (hcard_le.trans hprod_2)
    _ = 2 ^ ((m + 1) * ∑ h : Fin p, r h) * blockPolyHeight P := by
        rw [← mul_assoc, ← pow_add]; congr 2; ring

lemma blockDeg_det_le {p m k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin p × Fin m) ℤ)) (r : Fin p → ℕ)
    (hd : ∀ i j, ∀ α ∈ (M i j).support, ∀ h, blockDeg α h ≤ r h) :
    ∀ α ∈ M.det.support, ∀ h, blockDeg α h ≤ k * r h := by
  intro α hα h
  rw [Matrix.det_apply] at hα
  obtain ⟨σ, _, hσ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
  rw [Units.smul_def] at hσ
  have hprod_mem : α ∈ (∏ i : Fin k, M (σ i) i).support := by
    have hc := MvPolynomial.mem_support_iff.mp hσ
    rw [MvPolynomial.coeff_smul, zsmul_eq_mul] at hc
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
  have hprod_deg : ∀ (s : Finset (Fin k)) (f : Fin k → MvPolynomial (Fin p × Fin m) ℤ),
      (∀ i ∈ s, ∀ β ∈ (f i).support, blockDeg β h ≤ r h) →
      ∀ β ∈ (∏ i ∈ s, f i).support, blockDeg β h ≤ s.card * r h := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      intro β hβ
      have hc := MvPolynomial.mem_support_iff.mp hβ
      rw [Finset.prod_empty, show (1 : MvPolynomial (Fin p × Fin m) ℤ) = MvPolynomial.C 1 from rfl,
          MvPolynomial.coeff_C] at hc
      split_ifs at hc with h0
      · subst h0; simp [blockDeg]
      · exact absurd rfl hc
    | insert a s ha ih =>
      intro β hβ
      rw [Finset.prod_insert ha] at hβ
      have hc := MvPolynomial.mem_support_iff.mp hβ
      rw [MvPolynomial.coeff_mul] at hc
      obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have hx := hf a (Finset.mem_insert_self a s) x (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have hy := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) y (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
      have hadd : blockDeg β h = blockDeg x h + blockDeg y h := by
        rw [← Finset.mem_antidiagonal.mp hxy]
        unfold blockDeg; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => rfl
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul, hadd]
      omega
  simpa using hprod_deg Finset.univ (fun i => M (σ i) i) (fun i _ β hβ => hd (σ i) i β hβ h) α hprod_mem

lemma blockDeg_blockHasseDeriv_le {p m : ℕ}
    (P : MvPolynomial (Fin p × Fin m) ℤ) (r : Fin p → ℕ)
    (hdeg : ∀ α ∈ P.support, ∀ h, blockDeg α h ≤ r h)
    (I : (Fin p × Fin m) →₀ ℕ) :
    ∀ α ∈ (blockHasseDeriv I P).support, ∀ h, blockDeg α h ≤ r h := by
  intro α hα h
  have hc := MvPolynomial.mem_support_iff.mp hα
  rw [blockHasseDeriv_coeff] at hc
  have hmem : α + I ∈ P.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
  calc blockDeg α h ≤ blockDeg (α + I) h := by
        unfold blockDeg; apply Finset.sum_le_sum; intro j _; simp
    _ ≤ r h := hdeg (α + I) hmem h

end BlockNorms

/-! ### Part 5: Elementary Index Sum Bound & Main Theorem `hyperplane_roths_lemma` -/

private lemma index_sum_lower_bound_allm {k r_m : ℕ} (hk : 1 ≤ k) (hrm : 1 ≤ r_m)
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
    rw [hnat]; ring
  have hLm1_le : (L : ℝ) - 1 ≤ α * (r_m : ℝ) := by
    have : L ≤ ⌊α * (r_m : ℝ)⌋₊ + 1 := min_le_right _ _
    have h1 : (L : ℝ) ≤ (⌊α * (r_m : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast this
    have h2 : (⌊α * (r_m : ℝ)⌋₊ : ℝ) ≤ α * (r_m : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hsum_half : (L : ℝ) * α / 2 ≤ ∑ l ∈ Finset.range L, (α - (l : ℝ) / (r_m : ℝ)) := by
    rw [hsum_eval]
    have : ((L : ℝ) * ((L : ℝ) - 1)) / (2 * (r_m : ℝ)) ≤ ((L : ℝ) * (α * (r_m : ℝ))) / (2 * (r_m : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLm1_le (Nat.cast_nonneg L)) (by positivity)
    have hsimp : ((L : ℝ) * (α * (r_m : ℝ))) / (2 * (r_m : ℝ)) = (L : ℝ) * α / 2 := by field_simp
    linarith
  have hLk_ge : α / 2 ≤ (L : ℝ) / (k : ℝ) := by
    by_cases hcase : k ≤ ⌊α * (r_m : ℝ)⌋₊ + 1
    · rw [show L = k from min_eq_left hcase, div_self hk_pos.ne']; linarith
    · push Not at hcase
      have hL_eq : L = ⌊α * (r_m : ℝ)⌋₊ + 1 := min_eq_right hcase.le
      have hL_gt : α * (r_m : ℝ) < (L : ℝ) := by
        rw [hL_eq]; push_cast; exact Nat.lt_floor_add_one _
      have hk_le_2rm : (k : ℝ) ≤ 2 * (r_m : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * r_m)
      calc α / 2 = (α * (r_m : ℝ)) / (2 * (r_m : ℝ)) := by field_simp
        _ ≤ (L : ℝ) / (2 * (r_m : ℝ)) := div_le_div_of_nonneg_right hL_gt.le (by positivity)
        _ ≤ (L : ℝ) / (k : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg L) hk_pos hk_le_2rm
  calc α ^ 2 / 4 = (α / 2) * (α / 2) := by ring
    _ ≤ ((L : ℝ) / (k : ℝ)) * (α / 2) := mul_le_mul_of_nonneg_right hLk_ge (by positivity)
    _ = (1 / (k : ℝ)) * ((L : ℝ) * α / 2) := by ring
    _ ≤ (1 / (k : ℝ)) * ∑ l ∈ Finset.range k, max (0 : ℝ) (α - (l : ℝ) / (r_m : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum_half.trans hsum_ge) (by positivity)

/-- Extract the coefficient of `X (Fin.last p₁, j0 (Fin.last p₁)) ^ d` from
`P : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ` as a polynomial in `ℤ[Fin (p₁ + 1) × Fin m]`. -/
private noncomputable def extractLastPivot {p₁ m : ℕ} (j0 : Fin (p₁ + 1) → Fin m) (d : ℕ)
    (P : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ) : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ :=
  ∑ γ ∈ P.support,
    if γ (Fin.last p₁, j0 (Fin.last p₁)) = d then
      MvPolynomial.monomial (γ - Finsupp.single (Fin.last p₁, j0 (Fin.last p₁)) d) (P.coeff γ)
    else 0

private lemma extractLastPivot_coeff {p₁ m : ℕ} (j0 : Fin (p₁ + 1) → Fin m) (d : ℕ)
    (P : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ) (δ : (Fin (p₁ + 1) × Fin m) →₀ ℕ) :
    (extractLastPivot j0 d P).coeff δ =
      if δ (Fin.last p₁, j0 (Fin.last p₁)) = 0 then
        P.coeff (δ + Finsupp.single (Fin.last p₁, j0 (Fin.last p₁)) d)
      else 0 := by
  let ijL : Fin (p₁ + 1) × Fin m := (Fin.last p₁, j0 (Fin.last p₁))
  simp only [extractLastPivot, MvPolynomial.coeff_sum]
  by_cases h0 : δ ijL = 0
  · rw [ite_eq_left h0]
    let target := δ + Finsupp.single ijL d
    by_cases hmem : target ∈ P.support
    · rw [Finset.sum_eq_single target]
      · have hd : target ijL = d := by simp [target, h0]
        have hsub : target - Finsupp.single ijL d = δ := by
          ext x; simp [target]
        rw [ite_eq_left hd, hsub, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro γ _ hne
        split_ifs with hd
        · rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq; apply hne; ext x
          have hx := congrFun (congrArg DFunLike.coe heq) x
          by_cases hxeq : x = ijL
          · subst hxeq; simp only [target, Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same]; exact hd
          · change γ x - (Finsupp.single ijL d) x = δ x at hx
            rw [Finsupp.single_eq_of_ne hxeq, tsub_zero] at hx
            change γ x = δ x + (Finsupp.single ijL d) x
            rw [Finsupp.single_eq_of_ne hxeq, add_zero]; exact hx
        · rfl
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero; intro γ hγ
      split_ifs with hd
      · rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq; apply hmem
        have : target = γ := by
          ext x
          have hx := congrFun (congrArg DFunLike.coe heq) x
          by_cases hxeq : x = ijL
          · subst hxeq; simp only [target, Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same]; exact hd.symm
          · change γ x - (Finsupp.single ijL d) x = δ x at hx
            rw [Finsupp.single_eq_of_ne hxeq, tsub_zero] at hx
            change δ x + (Finsupp.single ijL d) x = γ x
            rw [Finsupp.single_eq_of_ne hxeq, add_zero]; exact hx.symm
        rwa [this]
      · rfl
  · rw [ite_eq_right h0]
    apply Finset.sum_eq_zero; intro γ _
    split_ifs with hd
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hx := congrFun (congrArg DFunLike.coe heq) ijL
      change γ ijL - (Finsupp.single ijL d) ijL = δ ijL at hx
      rw [Finsupp.single_eq_same, hd, tsub_self] at hx
      exact h0 hx.symm
    · rfl

/-- Extract the coefficient of the left-pivot monomial `Z' ^ α0` from
`P : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ`. -/
private noncomputable def extractLeftPivot {p₁ m : ℕ} (j0 : Fin (p₁ + 1) → Fin m)
    (α0 : Fin p₁ →₀ ℕ) (P : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ) :
    MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ :=
  let piv0 : (Fin (p₁ + 1) × Fin m) →₀ ℕ :=
    Finsupp.mapDomain (fun h : Fin p₁ => (h.castSucc, j0 h.castSucc)) α0
  ∑ γ ∈ P.support,
    if ∀ h : Fin p₁, γ (h.castSucc, j0 h.castSucc) = α0 h then
      MvPolynomial.monomial (γ - piv0) (P.coeff γ)
    else 0

private lemma extractLeftPivot_coeff {p₁ m : ℕ} (j0 : Fin (p₁ + 1) → Fin m)
    (α0 : Fin p₁ →₀ ℕ) (P : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ)
    (δ : (Fin (p₁ + 1) × Fin m) →₀ ℕ) :
    let piv0 : (Fin (p₁ + 1) × Fin m) →₀ ℕ :=
      Finsupp.mapDomain (fun h : Fin p₁ => (h.castSucc, j0 h.castSucc)) α0
    (extractLeftPivot j0 α0 P).coeff δ =
      if ∀ h : Fin p₁, δ (h.castSucc, j0 h.castSucc) = 0 then
        P.coeff (δ + piv0)
      else 0 := by
  intro piv0
  have hinj : Function.Injective (fun h : Fin p₁ => (h.castSucc, j0 h.castSucc)) :=
    fun a b hab => Fin.castSucc_injective p₁ (Prod.mk.inj hab).1
  have hpiv_at : ∀ h : Fin p₁, piv0 (h.castSucc, j0 h.castSucc) = α0 h := fun h =>
    Finsupp.mapDomain_apply_of_injective hinj α0 h
  have hpiv_other : ∀ ij : Fin (p₁ + 1) × Fin m,
      (∀ h : Fin p₁, ij ≠ (h.castSucc, j0 h.castSucc)) → piv0 ij = 0 := fun ij hne =>
    Finsupp.mapDomain_of_notMem_range α0 ij (by rintro ⟨h, heq⟩; exact hne h heq.symm)
  simp only [extractLeftPivot, MvPolynomial.coeff_sum]
  by_cases h0 : ∀ h : Fin p₁, δ (h.castSucc, j0 h.castSucc) = 0
  · rw [ite_eq_left h0]
    let target := δ + piv0
    by_cases hmem : target ∈ P.support
    · rw [Finset.sum_eq_single target]
      · have hd : ∀ h : Fin p₁, target (h.castSucc, j0 h.castSucc) = α0 h := fun h => by
          simp [target, h0 h, hpiv_at h]
        have hsub : target - piv0 = δ := by
          ext x; simp [target]
        rw [ite_eq_left hd, hsub, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro γ _ hne
        split_ifs with hd
        · rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq; apply hne; ext x
          have hx := congrFun (congrArg DFunLike.coe heq) x
          by_cases hxp : ∃ h : Fin p₁, x = (h.castSucc, j0 h.castSucc)
          · obtain ⟨h, rfl⟩ := hxp; simp [target, h0 h, hpiv_at h, hd h]
          · push Not at hxp
            change γ x - piv0 x = δ x at hx
            rw [hpiv_other x hxp, tsub_zero] at hx
            change γ x = δ x + piv0 x
            rw [hpiv_other x hxp, add_zero]; exact hx
        · rfl
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero; intro γ _
      split_ifs with hd
      · rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq; apply hmem
        have : target = γ := by
          ext x
          have hx := congrFun (congrArg DFunLike.coe heq) x
          by_cases hxp : ∃ h : Fin p₁, x = (h.castSucc, j0 h.castSucc)
          · obtain ⟨h, rfl⟩ := hxp; simp [target, h0 h, hpiv_at h, hd h]
          · push Not at hxp
            change γ x - piv0 x = δ x at hx
            rw [hpiv_other x hxp, tsub_zero] at hx
            change δ x + piv0 x = γ x
            rw [hpiv_other x hxp, add_zero]; exact hx.symm
        rwa [this]
      · rfl
  · rw [ite_eq_right h0]
    push Not at h0
    obtain ⟨hbad, hbad_ne⟩ := h0
    apply Finset.sum_eq_zero; intro γ _
    split_ifs with hd
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hx := congrFun (congrArg DFunLike.coe heq) (hbad.castSucc, j0 hbad.castSucc)
      change γ (hbad.castSucc, j0 hbad.castSucc) - piv0 (hbad.castSucc, j0 hbad.castSucc) =
        δ (hbad.castSucc, j0 hbad.castSucc) at hx
      simp only [hd hbad, hpiv_at hbad, tsub_self] at hx
      exact hbad_ne hx.symm
    · rfl

set_option maxHeartbeats 800000 in
/-- **Product-of-Hyperplanes Roth's Lemma for ALL `m : ℕ` (in particular all `m ≥ 2`),
ALL `p ≥ 1`, and ALL `σ > 0`**, with zero height loss and Wronskian rank `k ≤ r_last + 1`. -/
theorem hyperplane_roths_lemma (m p : ℕ) (hp : 1 ≤ p) (σ : ℝ) (hσ : 0 < σ) :
    ∃ ω η : ℝ, 0 < ω ∧ 0 < η ∧
      ∀ (P : MvPolynomial (Fin p × Fin m) ℤ), P ≠ 0 →
      ∀ (r : Fin p → ℕ), (∀ h, 1 ≤ r h) →
        (∀ α ∈ P.support, ∀ h : Fin p, blockDeg α h ≤ r h) →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
      ∀ (w : Fin p → Fin m → ℤ) (j0 : Fin p → Fin m),
        (∀ h, ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w h j)) →
        (∀ h, 2 ≤ (w h (j0 h)).natAbs) →
        (∀ h, ((w ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) ^ (r ⟨0, hp⟩) ≤
          ((w h (j0 h)).natAbs : ℝ) ^ (r h)) →
        ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ) ≤
          ((w ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) →
        (2 : ℝ) ^ (1 / η) ≤ ((w ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) →
        ¬ hasHyperplaneIndexGe (MvPolynomial.map (Int.castRingHom ℚ) P)
            (fun h j => (w h j : ℚ)) r σ := by
  classical
  induction p generalizing σ with
  | zero => omega
  | succ p₁ ih =>
    by_cases hp0 : p₁ = 0
    · -- Base case: p₁ + 1 = 1
      subst hp0
      refine ⟨1 / 2, min (σ / 2) 1, by norm_num, by positivity, ?_⟩
      intro P hP r hr _ _ w j0 hprim hq _ hH _
      apply hyperplane_roths_lemma_one (hprim 0) j0 (hq 0) hP r (hr 0) σ
      have hq_gt1 : (1 : ℝ) < ((w 0 (j0 0)).natAbs : ℝ) := by
        exact_mod_cast (show 1 < (w 0 (j0 0)).natAbs by have := hq 0; omega)
      have hlt_exp : min (σ / 2) 1 * (r 0 : ℝ) < σ * (r 0 : ℝ) := by
        apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr (by have := hr 0; omega))
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact lt_of_le_of_lt hH (Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hlt_exp)
    · -- Inductive step: p₁ ≥ 1, prove for p₁ + 1
      have hp1 : 1 ≤ p₁ := Nat.one_le_iff_ne_zero.mpr hp0
      let σ' : ℝ := min σ 1
      have hσ'_pos : 0 < σ' := lt_min hσ one_pos
      have hσ'_le1 : σ' ≤ 1 := min_le_right σ 1
      have hσ'_le : σ' ≤ σ := min_le_left σ 1
      let σ1 : ℝ := σ' ^ 2 / 32
      let σ2 : ℝ := σ' ^ 2 / 32
      have hσ1_pos : 0 < σ1 := by positivity
      obtain ⟨ω1, η1, hω1_pos, hη1_pos, hIH⟩ := ih hp1 σ1 hσ1_pos
      let Cexp : ℕ := 2 * m + 4
      let ω : ℝ := min (min ω1 (1 / 2)) (σ' / 2)
      let η : ℝ := (1 / ((Cexp + 1 : ℕ) : ℝ)) * min (min η1 σ2) 1
      have hω_pos : 0 < ω := lt_min (lt_min hω1_pos (by norm_num)) (by positivity)
      have hη_pos : 0 < η := by positivity
      have hω_le_ω1 : ω ≤ ω1 := (min_le_left _ _).trans (min_le_left _ _)
      have hω_le_half : ω ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hω_le_σ' : ω ≤ σ' / 2 := min_le_right _ _
      have hCη_le_η1 : (Cexp : ℝ) * η ≤ η1 := by
        have h1 : min (min η1 σ2) 1 ≤ η1 := (min_le_left _ _).trans (min_le_left _ _)
        have hC_lt : (Cexp : ℝ) / ((Cexp + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_succ Cexp
        calc (Cexp : ℝ) * η
            = ((Cexp : ℝ) / ((Cexp + 1 : ℕ) : ℝ)) * min (min η1 σ2) 1 := by dsimp [η]; ring
          _ ≤ 1 * η1 := mul_le_mul hC_lt h1 (by positivity) (by positivity)
          _ = η1 := one_mul _
      have hCη_lt_σ2 : (Cexp : ℝ) * η < σ2 := by
        have h1 : min (min η1 σ2) 1 ≤ σ2 := (min_le_left _ _).trans (min_le_right _ _)
        have hC_lt : (Cexp : ℝ) / ((Cexp + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self Cexp
        calc (Cexp : ℝ) * η
            = ((Cexp : ℝ) / ((Cexp + 1 : ℕ) : ℝ)) * min (min η1 σ2) 1 := by dsimp [η]; ring
          _ ≤ ((Cexp : ℝ) / ((Cexp + 1 : ℕ) : ℝ)) * σ2 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ < 1 * σ2 := mul_lt_mul_of_pos_right hC_lt (by positivity)
          _ = σ2 := one_mul _
      refine ⟨ω, η, hω_pos, hη_pos, ?_⟩
      intro P hP r hr hdeg hratio w j0 hprim hq hq_mono hH hq0_big hidx_σ
      let q : Fin (p₁ + 1) → ℕ := fun h => (w h (j0 h)).natAbs
      have hw_ne : ∀ h : Fin (p₁ + 1), (w h (j0 h) : ℚ) ≠ 0 := fun h => by
        have := hq h; exact_mod_cast (show w h (j0 h) ≠ 0 by intro h0; simp [h0] at this)
      let Pq : MvPolynomial (Fin (p₁ + 1) × Fin m) ℚ := MvPolynomial.map (Int.castRingHom ℚ) P
      let R_T := MvPolynomial (TangVar (p₁ + 1) m j0) ℚ
      let K := FractionRing R_T
      have : CharZero R_T :=
        charZero_of_injective_algebraMap (MvPolynomial.C_injective _ ℚ)
      have : CharZero K :=
        charZero_of_injective_algebraMap (IsFractionRing.injective R_T K)
      let PK : MvPolynomial (Fin (p₁ + 1)) K := pivotFracHom j0 Pq
      let ξ : Fin (p₁ + 1) → K := pivotPoint (fun h j => (w h j : ℚ)) j0
      have hidx : hasMvIndexGeK PK ξ r σ' :=
        hasMvIndexGeK_mono hσ'_le <|
          (hasHyperplaneIndexGe_iff_hasMvIndexGeK Pq (fun h j => (w h j : ℚ)) j0 hw_ne r σ).mp hidx_σ
      have hPK_ne : PK ≠ 0 := by
        intro h0; apply hP
        have h1 : pivotEquiv j0 Pq = 0 :=
          MvPolynomial.map_injective (algebraMap R_T K) (IsFractionRing.injective R_T K)
            (by simpa [PK, pivotFracHom] using h0)
        have h2 : Pq = 0 := (pivotEquiv j0).injective (by simpa using h1)
        exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
          (by simpa [Pq] using h2)
      -- Decompose PK = ∑ j : Fin k, u j (Z') * v j (Z_last) over K with minimal k ≤ r_last + 1
      let canDecomp (k : ℕ) : Prop :=
        ∃ (u : Fin k → MvPolynomial (Fin p₁) K) (v : Fin k → MvPolynomial (Fin 1) K),
          PK = ∑ j : Fin k,
            MvPolynomial.rename Fin.castSucc (u j) *
            MvPolynomial.rename (fun _ => Fin.last p₁) (v j)
      have hex_decomp : canDecomp (r (Fin.last p₁) + 1) := by
        let coeff_d (d : Fin (r (Fin.last p₁) + 1)) : MvPolynomial (Fin p₁) K :=
          ∑ γ ∈ PK.support, if γ (Fin.last p₁) = d.val then
            MvPolynomial.monomial (γ.comapDomain Fin.castSucc (Fin.castSucc_injective p₁).injOn) (PK.coeff γ)
          else 0
        refine ⟨coeff_d, fun d => MvPolynomial.X 0 ^ d.val, ?_⟩
        calc PK = ∑ γ ∈ PK.support, MvPolynomial.monomial γ (PK.coeff γ) := PK.as_sum
          _ = ∑ γ ∈ PK.support, ∑ d : Fin (r (Fin.last p₁) + 1),
                if γ (Fin.last p₁) = d.val then
                  MvPolynomial.rename Fin.castSucc
                    (MvPolynomial.monomial (γ.comapDomain Fin.castSucc (Fin.castSucc_injective p₁).injOn) (PK.coeff γ)) *
                  MvPolynomial.rename (fun _ : Fin 1 => Fin.last p₁) (MvPolynomial.X 0 ^ d.val)
                else 0 := by
              apply Finset.sum_congr rfl; intro γ hγ
              have hγ_le : γ (Fin.last p₁) ≤ r (Fin.last p₁) := by
                have hc := MvPolynomial.mem_support_iff.mp hγ
                change (MvPolynomial.map (algebraMap R_T K) (pivotEquiv j0 Pq)).coeff γ ≠ 0 at hc
                rw [MvPolynomial.coeff_map] at hc
                have hne_rt : (pivotEquiv j0 Pq).coeff γ ≠ 0 := fun h0 => hc (by simp [h0])
                obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hne_rt
                have hmemP : joinPivotTang j0 γ β ∈ P.support := by
                  have hcb := MvPolynomial.mem_support_iff.mp hβ
                  rw [coeff_pivotEquiv] at hcb
                  have hcb2 : (P.coeff (joinPivotTang j0 γ β) : ℚ) ≠ 0 := by
                    simpa [Pq, MvPolynomial.coeff_map] using hcb
                  exact MvPolynomial.mem_support_iff.mpr (fun h0 => hcb2 (by simp [h0]))
                have h1 : γ (Fin.last p₁) = joinPivotTang j0 γ β (Fin.last p₁, j0 (Fin.last p₁)) := by
                  simp [joinPivotTang]
                rw [h1]
                exact (Finset.single_le_sum (f := fun j : Fin m => joinPivotTang j0 γ β (Fin.last p₁, j))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j0 (Fin.last p₁)))).trans
                  (hdeg _ hmemP (Fin.last p₁))
              rw [Finset.sum_eq_single ⟨γ (Fin.last p₁), Nat.lt_succ_of_le hγ_le⟩]
              · simp only [↓reduceIte, MvPolynomial.rename_monomial,
                  MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
                have hγ_eq : γ =
                    Finsupp.mapDomain Fin.castSucc (γ.comapDomain Fin.castSucc (Fin.castSucc_injective p₁).injOn) +
                      Finsupp.single (Fin.last p₁) (γ (Fin.last p₁)) := by
                  apply Finsupp.ext; intro i
                  cases i using Fin.lastCases with
                  | last => simp [mapDomain_castSucc_last']
                  | cast h => simp [mapDomain_castSucc_apply', Finsupp.comapDomain_apply]
                simp only [Finsupp.mapDomain_single]
                exact congrArg (fun x => MvPolynomial.monomial x (PK.coeff γ)) hγ_eq
              · intro d _ hd; simp [show γ (Fin.last p₁) ≠ d.val from fun heq => hd (Fin.ext heq.symm)]
              · intro h0; exact absurd (Finset.mem_univ _) h0
          _ = ∑ d : Fin (r (Fin.last p₁) + 1),
                MvPolynomial.rename Fin.castSucc (coeff_d d) *
                MvPolynomial.rename (fun _ : Fin 1 => Fin.last p₁) (MvPolynomial.X 0 ^ d.val) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro d _
              simp only [coeff_d, map_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro γ _
              split_ifs <;> simp
      let k : ℕ := Nat.find ⟨r (Fin.last p₁) + 1, hex_decomp⟩
      have hk_le : k ≤ r (Fin.last p₁) + 1 := Nat.find_min' _ hex_decomp
      obtain ⟨u, v, hPK_eq⟩ := Nat.find_spec ⟨r (Fin.last p₁) + 1, hex_decomp⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        exact hPK_ne (by rw [hPK_eq]; apply Finset.sum_eq_zero; intro j _; exact absurd j.isLt (by omega))
      -- Minimality implies u and v are K-linearly independent
      have hu_li : LinearIndependent K u := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        by_contra hne; push Not at hne; obtain ⟨j1, hj1⟩ := hne
        have huj1 : u j1 = - ∑ j ∈ Finset.univ.erase j1, (c j / c j1) • u j := by
          have h1 : c j1 • u j1 + ∑ j ∈ Finset.univ.erase j1, c j • u j = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun j => c j • u j) (Finset.mem_univ j1)]; exact hc
          have h3 := congrArg ((c j1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left h1)
          rw [inv_smul_smul₀ hj1, smul_neg, Finset.smul_sum] at h3
          rw [h3]; congr 1; apply Finset.sum_congr rfl; intro j _
          rw [smul_smul, div_eq_inv_mul]
        let e : Fin (k - 1) → Fin k :=
          fun i => if i.val < j1.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have he_inj : Function.Injective e := fun a b hab => by
          ext; dsimp only [e] at hab; split_ifs at hab <;> simp only [Fin.mk.injEq] at hab <;> omega
        have hrange : Finset.univ.image e = Finset.univ.erase j1 := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨i, rfl⟩ heq; dsimp only [e] at heq
            split_ifs at heq <;> simp only [Fin.ext_iff] at heq <;> omega
          · intro hx
            by_cases hlt : x.val < j1.val
            · exact ⟨⟨x.val, by omega⟩, by simp [e, hlt]⟩
            · have hgt : j1.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hx (Fin.ext h.symm))
              refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
              apply Fin.ext; dsimp only [e]
              rw [ite_eq_right (by omega : ¬ x.val - 1 < j1.val)]; dsimp only; omega
        have hsmall : canDecomp (k - 1) := by
          refine ⟨fun i => u (e i), fun i => v (e i) - (c (e i) / c j1) • v j1, ?_⟩
          rw [hPK_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1), huj1,
              map_neg, map_sum]
          rw [← hrange, Finset.sum_image (fun a _ b _ hab => he_inj hab),
              Finset.sum_image (fun a _ b _ hab => he_inj hab)]
          have hring : ∀ (a b : Fin (k - 1) → MvPolynomial (Fin (p₁ + 1)) K) (vv : MvPolynomial (Fin (p₁ + 1)) K),
              (-∑ x, a x) * vv + ∑ x, b x = ∑ x, (b x - a x * vv) := fun a b vv => by
            calc (-∑ x, a x) * vv + ∑ x, b x
                = (∑ x, -(a x * vv)) + ∑ x, b x := by
                  congr 1; rw [show (-∑ x, a x) * vv = -((∑ x, a x) * vv) by ring, Finset.sum_mul, ← Finset.sum_neg_distrib]
              _ = ∑ x, (b x - a x * vv) := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
          refine (hring (fun x => MvPolynomial.rename Fin.castSucc ((c (e x) / c j1) • u (e x)))
            (fun x => MvPolynomial.rename Fin.castSucc (u (e x)) * MvPolynomial.rename (fun _ => Fin.last p₁) (v (e x)))
            (MvPolynomial.rename (fun _ => Fin.last p₁) (v j1))).trans (Finset.sum_congr rfl fun i _ => ?_)
          simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_sub, MvPolynomial.rename_C]; ring
        exact Nat.find_min ⟨r (Fin.last p₁) + 1, hex_decomp⟩ (by omega : k - 1 < k) hsmall
      have hv_li : LinearIndependent K v := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        by_contra hne; push Not at hne; obtain ⟨j1, hj1⟩ := hne
        have hvj1 : v j1 = - ∑ j ∈ Finset.univ.erase j1, (c j / c j1) • v j := by
          have h1 : c j1 • v j1 + ∑ j ∈ Finset.univ.erase j1, c j • v j = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ j1)]; exact hc
          have h3 := congrArg ((c j1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left h1)
          rw [inv_smul_smul₀ hj1, smul_neg, Finset.smul_sum] at h3
          rw [h3]; congr 1; apply Finset.sum_congr rfl; intro j _
          rw [smul_smul, div_eq_inv_mul]
        let e : Fin (k - 1) → Fin k :=
          fun i => if i.val < j1.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have he_inj : Function.Injective e := fun a b hab => by
          ext; dsimp only [e] at hab; split_ifs at hab <;> simp only [Fin.mk.injEq] at hab <;> omega
        have hrange : Finset.univ.image e = Finset.univ.erase j1 := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨i, rfl⟩ heq; dsimp only [e] at heq
            split_ifs at heq <;> simp only [Fin.ext_iff] at heq <;> omega
          · intro hx
            by_cases hlt : x.val < j1.val
            · exact ⟨⟨x.val, by omega⟩, by simp [e, hlt]⟩
            · have hgt : j1.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hx (Fin.ext h.symm))
              refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
              apply Fin.ext; dsimp only [e]
              rw [ite_eq_right (by omega : ¬ x.val - 1 < j1.val)]; dsimp only; omega
        have hsmall : canDecomp (k - 1) := by
          refine ⟨fun i => u (e i) - (c (e i) / c j1) • u j1, fun i => v (e i), ?_⟩
          rw [hPK_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1), hvj1,
              map_neg, map_sum]
          rw [← hrange, Finset.sum_image (fun a _ b _ hab => he_inj hab),
              Finset.sum_image (fun a _ b _ hab => he_inj hab)]
          have hring : ∀ (a b : Fin (k - 1) → MvPolynomial (Fin (p₁ + 1)) K) (uu : MvPolynomial (Fin (p₁ + 1)) K),
              uu * (-∑ x, a x) + ∑ x, b x = ∑ x, (b x - uu * a x) := fun a b uu => by
            calc uu * (-∑ x, a x) + ∑ x, b x
                = (∑ x, -(uu * a x)) + ∑ x, b x := by
                  congr 1; rw [show uu * (-∑ x, a x) = -(uu * ∑ x, a x) by ring, Finset.mul_sum, ← Finset.sum_neg_distrib]
              _ = ∑ x, (b x - uu * a x) := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
          refine (hring (fun x => MvPolynomial.rename (fun _ => Fin.last p₁) ((c (e x) / c j1) • v (e x)))
            (fun x => MvPolynomial.rename Fin.castSucc (u (e x)) * MvPolynomial.rename (fun _ => Fin.last p₁) (v (e x)))
            (MvPolynomial.rename Fin.castSucc (u j1))).trans (Finset.sum_congr rfl fun i _ => ?_)
          simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_sub, MvPolynomial.rename_C]; ring
        exact Nat.find_min ⟨r (Fin.last p₁) + 1, hex_decomp⟩ (by omega : k - 1 < k) hsmall
      -- Generalized Wronskian over K in ONLY the (p₁ + 1) pivot variables
      obtain ⟨α, hα_ord, hW1_ne⟩ := generalized_wronskian_ne_zero_field u hu_li
      obtain ⟨β, hβ_ord, hW2_ne⟩ := generalized_wronskian_ne_zero_field v hv_li
      let W1 : MvPolynomial (Fin p₁) K := Matrix.det (fun i j : Fin k => mvHasseDeriv (α i) (u j))
      let W2 : MvPolynomial (Fin 1) K := Matrix.det (fun i j : Fin k => mvHasseDeriv (β i) (v j))
      let γ (i l : Fin k) : Fin (p₁ + 1) →₀ ℕ :=
        Finsupp.mapDomain Fin.castSucc (α i) + Finsupp.single (Fin.last p₁) (β l 0)
      let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ) :=
        fun i l => blockHasseDeriv (pivotIdx j0 (γ i l)) P
      let W : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ := M.det
      -- Map W to K[Z]: equals rename W1 * rename W2
      have hW_eq : pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) W) =
          MvPolynomial.rename Fin.castSucc W1 * MvPolynomial.rename (fun _ => Fin.last p₁) W2 := by
        let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (p₁ + 1)) K) :=
          fun i j => MvPolynomial.rename Fin.castSucc (mvHasseDeriv (α i) (u j))
        let B : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (p₁ + 1)) K) :=
          fun l j => MvPolynomial.rename (fun _ => Fin.last p₁) (mvHasseDeriv (β l) (v j))
        have hM_map : ((pivotFracHom j0).comp (MvPolynomial.map (Int.castRingHom ℚ))).mapMatrix M = A * Bᵀ := by
          apply Matrix.ext; intro i l
          change pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv (pivotIdx j0 (γ i l)) P)) =
            ∑ j : Fin k, A i j * B l j
          rw [← blockHasseDeriv_map, pivotFracHom_blockHasseDeriv]
          change mvHasseDeriv (γ i l) PK = ∑ j : Fin k, A i j * B l j
          rw [hPK_eq, map_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [mvHasseDeriv_split_mul_gen]
          have h1 : (γ i l).comapDomain Fin.castSucc (Fin.castSucc_injective p₁).injOn = α i :=
            comap_mapDomain_castSucc' (α i) (β l 0)
          have h2 : Finsupp.single (0 : Fin 1) (γ i l (Fin.last p₁)) = β l := by
            apply Finsupp.ext; intro x; rw [Subsingleton.elim x 0]
            simp [γ, mapDomain_castSucc_last']
          rw [h1, h2]
        have hdet_eq : pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) W) = A.det * B.det := by
          have := congrArg Matrix.det hM_map
          rw [Matrix.det_mul, Matrix.det_transpose] at this
          simpa [W, RingHom.map_det] using this
        rw [hdet_eq]
        have hA : A.det = MvPolynomial.rename Fin.castSucc W1 := by
          have := RingHom.map_det (MvPolynomial.rename Fin.castSucc).toRingHom
            (fun i j : Fin k => mvHasseDeriv (α i) (u j))
          exact this.symm
        have hB : B.det = MvPolynomial.rename (fun _ => Fin.last p₁) W2 := by
          have := RingHom.map_det (MvPolynomial.rename (fun _ : Fin 1 => Fin.last p₁)).toRingHom
            (fun l j : Fin k => mvHasseDeriv (β l) (v j))
          exact this.symm
        rw [hA, hB]
      -- Bound W's block degrees and height
      let r' : Fin (p₁ + 1) → ℕ := fun h => k * r h
      have hW_deg : ∀ a ∈ W.support, ∀ h : Fin (p₁ + 1), blockDeg a h ≤ r' h :=
        blockDeg_det_le M r (fun i l => blockDeg_blockHasseDeriv_le P r hdeg (pivotIdx j0 (γ i l)))
      have hW_height : (blockPolyHeight W : ℝ) ≤
          ((q 0 : ℝ) ^ (r 0)) ^ ((Cexp : ℝ) * η * (k : ℝ)) := by
        have hsum_r : ∑ h : Fin (p₁ + 1), r h ≤ 2 * r 0 := by
          have hgeom : ∀ (n : ℕ) (hn : n < p₁ + 1),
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
          have hsum_real : (∑ h : Fin (p₁ + 1), (r h : ℝ)) ≤ 2 * (r 0 : ℝ) := by
            calc ∑ h : Fin (p₁ + 1), (r h : ℝ)
                ≤ ∑ h : Fin (p₁ + 1), (1 / 2 : ℝ) ^ h.val * (r 0 : ℝ) :=
                  Finset.sum_le_sum fun h _ => hgeom h.val h.isLt
              _ = (∑ n ∈ Finset.range (p₁ + 1), (1 / 2 : ℝ) ^ n) * (r 0 : ℝ) := by
                  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n => (1 / 2 : ℝ) ^ n)]
              _ ≤ 2 * (r 0 : ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p₁ + 1) := by positivity
                  norm_num; linarith
          exact_mod_cast hsum_real
        have hB : ∀ i l, blockL1Norm (M i l) ≤ 2 ^ (2 * (m + 1) * r 0) * blockPolyHeight P := by
          intro i l
          refine (blockL1Norm_blockHasseDeriv_le_height P r hdeg _).trans ?_
          apply Nat.mul_le_mul_right
          apply Nat.pow_le_pow_right (by norm_num)
          calc (m + 1) * ∑ h : Fin (p₁ + 1), r h ≤ (m + 1) * (2 * r 0) :=
                Nat.mul_le_mul_left _ hsum_r
            _ = 2 * (m + 1) * r 0 := by ring
        have hfact : k.factorial ≤ (2 ^ r 0) ^ k := by
          have hnoninc : ∀ n (hn : n < p₁ + 1), r ⟨n, hn⟩ ≤ r 0 := by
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
          have hk_le_2 : k ≤ 2 ^ r 0 :=
            hk_le.trans ((Nat.add_le_add_right (hnoninc p₁ (by omega)) 1).trans
              (Nat.succ_le_of_lt Nat.lt_two_pow_self))
          exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk_le_2 k)
        have hW_nat : blockPolyHeight W ≤ (2 ^ ((2 * m + 3) * r 0) * blockPolyHeight P) ^ k := by
          calc blockPolyHeight W
              ≤ blockL1Norm W := blockPolyHeight_le_blockL1Norm W
            _ ≤ k.factorial * (2 ^ (2 * (m + 1) * r 0) * blockPolyHeight P) ^ k :=
                blockL1Norm_det_le M hB
            _ ≤ (2 ^ r 0) ^ k * (2 ^ (2 * (m + 1) * r 0) * blockPolyHeight P) ^ k :=
                Nat.mul_le_mul_right _ hfact
            _ = (2 ^ r 0 * (2 ^ (2 * (m + 1) * r 0) * blockPolyHeight P)) ^ k := by rw [← mul_pow]
            _ = (2 ^ ((2 * m + 3) * r 0) * blockPolyHeight P) ^ k := by
                congr 1; rw [← mul_assoc, ← pow_add]; congr 2; ring
        have h2C : (2 : ℝ) ^ (2 * m + 3) ≤ (q 0 : ℝ) ^ (((2 * m + 3 : ℕ) : ℝ) * η) := by
          calc (2 : ℝ) ^ (2 * m + 3)
              = ((2 : ℝ) ^ (1 / η)) ^ (((2 * m + 3 : ℕ) : ℝ) * η) := by
                rw [← Real.rpow_mul (by norm_num)]
                have : (1 / η) * (((2 * m + 3 : ℕ) : ℝ) * η) = ((2 * m + 3 : ℕ) : ℝ) := by field_simp
                rw [this, Real.rpow_natCast]
            _ ≤ (q 0 : ℝ) ^ (((2 * m + 3 : ℕ) : ℝ) * η) :=
                Real.rpow_le_rpow (by positivity) hq0_big (by positivity)
        have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) (hq 0))
        calc (blockPolyHeight W : ℝ)
            ≤ (((2 : ℝ) ^ (2 * m + 3)) ^ r 0 * (blockPolyHeight P : ℝ)) ^ k := by
              rw [← pow_mul]; exact_mod_cast hW_nat
          _ ≤ ((((q 0 : ℝ) ^ (((2 * m + 3 : ℕ) : ℝ) * η)) ^ r 0) *
                ((q 0 : ℝ) ^ (η * (r 0 : ℝ)))) ^ k := by
              apply pow_le_pow_left₀ (by positivity)
              apply mul_le_mul (pow_le_pow_left₀ (by positivity) h2C _) hH (Nat.cast_nonneg _) (by positivity)
          _ = ((q 0 : ℝ) ^ ((Cexp : ℝ) * η * (r 0 : ℝ))) ^ (k : ℝ) := by
              rw [← Real.rpow_natCast ((q 0 : ℝ) ^ _), ← Real.rpow_mul hq0_pos.le,
                  ← Real.rpow_add hq0_pos, ← Real.rpow_natCast]
              congr 2; dsimp [Cexp]; push_cast; ring
          _ = ((q 0 : ℝ) ^ (r 0)) ^ ((Cexp : ℝ) * η * (k : ℝ)) := by
              rw [← Real.rpow_mul hq0_pos.le, ← Real.rpow_natCast (q 0 : ℝ),
                  ← Real.rpow_mul hq0_pos.le]
              congr 1; ring
      -- Extract integer polynomials U (from Z_last^(β0 0)) and V (from Z'^(α0))
      obtain ⟨β0, hβ0_mem⟩ := MvPolynomial.support_nonempty.mpr hW2_ne
      obtain ⟨α0, hα0_mem⟩ := MvPolynomial.support_nonempty.mpr hW1_ne
      let c2 : K := W2.coeff β0
      let c1 : K := W1.coeff α0
      have hc2_ne : c2 ≠ 0 := MvPolynomial.mem_support_iff.mp hβ0_mem
      have hc1_ne : c1 ≠ 0 := MvPolynomial.mem_support_iff.mp hα0_mem
      let U : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ := extractLastPivot j0 (β0 0) W
      let V : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ := extractLeftPivot j0 α0 W
      have hU_ht : blockPolyHeight U ≤ blockPolyHeight W := by
        unfold blockPolyHeight; apply Finset.sup_le; intro δ _
        rw [extractLastPivot_coeff]
        split_ifs
        · exact natAbs_coeff_le_blockPolyHeight W _
        · simp
      have hV_ht : blockPolyHeight V ≤ blockPolyHeight W := by
        unfold blockPolyHeight; apply Finset.sup_le; intro δ _
        rw [extractLeftPivot_coeff]
        split_ifs
        · exact natAbs_coeff_le_blockPolyHeight W _
        · simp
      have hU_deg : ∀ δ ∈ U.support, ∀ h : Fin (p₁ + 1), blockDeg δ h ≤ r' h := by
        intro δ hδ h
        have hc := MvPolynomial.mem_support_iff.mp hδ
        rw [extractLastPivot_coeff] at hc
        split_ifs at hc with h0
        · have hmem : δ + Finsupp.single (Fin.last p₁, j0 (Fin.last p₁)) (β0 0) ∈ W.support :=
            MvPolynomial.mem_support_iff.mpr hc
          calc blockDeg δ h ≤ blockDeg (δ + Finsupp.single (Fin.last p₁, j0 (Fin.last p₁)) (β0 0)) h := by
                unfold blockDeg; apply Finset.sum_le_sum; intro j _; simp
            _ ≤ r' h := hW_deg _ hmem h
        · exact absurd rfl hc
      have hU_eq : pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) U) =
          c2 • MvPolynomial.rename Fin.castSucc W1 := by
        ext α'
        have hcoeff_lhs : (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) U)).coeff α' =
            if α' (Fin.last p₁) = 0 then
              (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) W)).coeff
                (α' + Finsupp.single (Fin.last p₁) (β0 0))
            else 0 := by
          have hmap_eq : ∀ (F : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ) (δ : Fin (p₁ + 1) →₀ ℕ),
              (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) F)).coeff δ =
                algebraMap R_T K ((pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) F)).coeff δ) :=
            fun F δ => by simp [pivotFracHom, MvPolynomial.coeff_map]; rfl
          rw [hmap_eq U α']
          by_cases h0 : α' (Fin.last p₁) = 0
          · rw [ite_eq_left h0, hmap_eq W _]
            congr 1; ext β'
            rw [coeff_pivotEquiv, coeff_pivotEquiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
                extractLastPivot_coeff]
            have hL0 : joinPivotTang j0 α' β' (Fin.last p₁, j0 (Fin.last p₁)) = 0 := by
              simp [joinPivotTang, h0]
            rw [ite_eq_left hL0]
            congr 2
            ext ⟨h, j⟩
            by_cases hj : j = j0 h
            · subst hj; by_cases hl : h = Fin.last p₁
              · subst hl; simp [joinPivotTang]
              · simp [joinPivotTang, Finsupp.single_eq_of_ne hl,
                  Finsupp.single_eq_of_ne (show (h, j0 h) ≠ (Fin.last p₁, j0 (Fin.last p₁)) from
                    fun heq => hl (Prod.mk.inj heq).1)]
            · simp [joinPivotTang, hj,
                Finsupp.single_eq_of_ne (show (h, j) ≠ (Fin.last p₁, j0 (Fin.last p₁)) from
                  fun heq => hj (by rw [(Prod.mk.inj heq).2, (Prod.mk.inj heq).1]))]
          · rw [ite_eq_right h0]
            have : (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) U)).coeff α' = 0 := by
              ext β'
              rw [coeff_pivotEquiv, MvPolynomial.coeff_map, extractLastPivot_coeff]
              have hLne : joinPivotTang j0 α' β' (Fin.last p₁, j0 (Fin.last p₁)) ≠ 0 := by
                simp [joinPivotTang, h0]
              rw [ite_eq_right hLne, map_zero]; rfl
            rw [this, map_zero]
        rw [hcoeff_lhs, hW_eq, MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases h0 : α' (Fin.last p₁) = 0
        · rw [ite_eq_left h0]
          have hα_eq : α' = Finsupp.mapDomain Fin.castSucc
              (α'.comapDomain Fin.castSucc (Fin.castSucc_injective p₁).injOn) := by
            ext i; cases i using Fin.lastCases with
            | last => simp [h0, mapDomain_castSucc_last']
            | cast h => simp [mapDomain_castSucc_apply', Finsupp.comapDomain_apply]
          conv_lhs => rw [hα_eq]
          rw [coeff_split_mul_gen, mul_comm]
          congr 1
          conv_rhs => rw [hα_eq]
          rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective p₁)]
        · rw [ite_eq_right h0]
          have hnot_mem : α' ∉ (MvPolynomial.rename Fin.castSucc W1).support := by
            intro hmem
            have hc := MvPolynomial.mem_support_iff.mp hmem
            have hEq : MvPolynomial.rename Fin.castSucc W1 =
                ∑ a ∈ W1.support, MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc a) (W1.coeff a) := by
              conv_lhs => rw [W1.as_sum, map_sum]
              exact Finset.sum_congr rfl fun a _ => MvPolynomial.rename_monomial _ _ _
            rw [hEq, MvPolynomial.coeff_sum] at hc
            obtain ⟨a, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with heq
            · subst heq; exact h0 (mapDomain_castSucc_last' a)
            · exact absurd rfl hne
          rw [MvPolynomial.notMem_support_iff.mp hnot_mem, mul_zero]
      have hV_eq : pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) V) =
          c1 • MvPolynomial.rename (fun _ => Fin.last p₁) W2 := by
        ext β'
        have hmap_eq : ∀ (F : MvPolynomial (Fin (p₁ + 1) × Fin m) ℤ) (δ : Fin (p₁ + 1) →₀ ℕ),
            (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) F)).coeff δ =
              algebraMap R_T K ((pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) F)).coeff δ) :=
          fun F δ => by simp [pivotFracHom, MvPolynomial.coeff_map]; rfl
        have hcoeff_lhs : (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) V)).coeff β' =
            if ∀ h : Fin p₁, β' h.castSucc = 0 then
              (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) W)).coeff
                (Finsupp.mapDomain Fin.castSucc α0 + Finsupp.single (Fin.last p₁) (β' (Fin.last p₁)))
            else 0 := by
          rw [hmap_eq V β']
          by_cases h0 : ∀ h : Fin p₁, β' h.castSucc = 0
          · rw [ite_eq_left h0, hmap_eq W _]
            congr 1; ext tβ
            rw [coeff_pivotEquiv, coeff_pivotEquiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
                extractLeftPivot_coeff]
            have hL0 : ∀ h : Fin p₁, joinPivotTang j0 β' tβ (h.castSucc, j0 h.castSucc) = 0 :=
              fun h => by simp [joinPivotTang, h0 h]
            rw [ite_eq_left hL0]
            congr 2; ext ⟨h, j⟩
            have hinj : Function.Injective (fun h : Fin p₁ => (h.castSucc, j0 h.castSucc)) :=
              fun a b hab => Fin.castSucc_injective p₁ (Prod.mk.inj hab).1
            by_cases hj : j = j0 h
            · subst hj
              cases h using Fin.lastCases with
              | last =>
                have hnot : (Fin.last p₁, j0 (Fin.last p₁)) ∉ Set.range (fun h : Fin p₁ => (h.castSucc, j0 h.castSucc)) := by
                  rintro ⟨h', heq⟩; exact Fin.castSucc_ne_last h' (Prod.mk.inj heq).1
                simp [joinPivotTang, Finsupp.mapDomain_of_notMem_range α0 _ hnot, mapDomain_castSucc_last']
              | cast h' =>
                simp [joinPivotTang, h0 h', Finsupp.mapDomain_apply_of_injective hinj α0 h',
                  mapDomain_castSucc_apply', Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h')]
            · have hnot : (h, j) ∉ Set.range (fun h' : Fin p₁ => (h'.castSucc, j0 h'.castSucc)) := by
                rintro ⟨h', heq⟩; exact hj (by rw [← (Prod.mk.inj heq).2, ← (Prod.mk.inj heq).1])
              simp [joinPivotTang, hj, Finsupp.mapDomain_of_notMem_range α0 _ hnot]
          · rw [ite_eq_right h0]
            push Not at h0; obtain ⟨hb, hbn⟩ := h0
            have : (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) V)).coeff β' = 0 := by
              ext tβ
              rw [coeff_pivotEquiv, MvPolynomial.coeff_map, extractLeftPivot_coeff]
              rw [ite_eq_right (fun hall => hbn (by simpa [joinPivotTang] using hall hb)), map_zero]; rfl
            rw [this, map_zero]
        rw [hcoeff_lhs, hW_eq, MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases h0 : ∀ h : Fin p₁, β' h.castSucc = 0
        · rw [ite_eq_left h0]
          have hβ_eq : β' = Finsupp.mapDomain (fun _ : Fin 1 => Fin.last p₁) (Finsupp.single 0 (β' (Fin.last p₁))) := by
            ext i; cases i using Fin.lastCases with
            | last => simp
            | cast h => simp [h0 h]
          have hcs := coeff_split_mul_gen W1 W2 α0 (Finsupp.single 0 (β' (Fin.last p₁)))
          simp only [Finsupp.single_eq_same] at hcs
          rw [hcs]
          congr 1
          have hren := MvPolynomial.coeff_rename_mapDomain (fun _ : Fin 1 => Fin.last p₁)
            (fun a b _ => Subsingleton.elim a b) W2 (Finsupp.single 0 (β' (Fin.last p₁)))
          rw [← hβ_eq] at hren
          rw [hren]
        · rw [ite_eq_right h0]
          push Not at h0; obtain ⟨hb, hbn⟩ := h0
          have hnot_mem : β' ∉ (MvPolynomial.rename (fun _ : Fin 1 => Fin.last p₁) W2).support := by
            intro hmem
            have hc := MvPolynomial.mem_support_iff.mp hmem
            have hEq : MvPolynomial.rename (fun _ : Fin 1 => Fin.last p₁) W2 =
                ∑ b ∈ W2.support, MvPolynomial.monomial
                  (Finsupp.mapDomain (fun _ : Fin 1 => Fin.last p₁) b) (W2.coeff b) := by
              conv_lhs => rw [W2.as_sum, map_sum]
              exact Finset.sum_congr rfl fun b _ => MvPolynomial.rename_monomial _ _ _
            rw [hEq, MvPolynomial.coeff_sum] at hc
            obtain ⟨b, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with heq
            · subst heq; exact hbn (mapDomain_last_castSucc' b hb)
            · exact absurd rfl hne
          rw [MvPolynomial.notMem_support_iff.mp hnot_mem, mul_zero]
      have hU_ne : U ≠ 0 := by
        intro h0
        have : MvPolynomial.rename Fin.castSucc W1 = 0 := by
          have := hU_eq; rw [h0, map_zero, map_zero] at this
          exact (smul_eq_zero.mp this.symm).resolve_left hc2_ne
        exact hW1_ne (MvPolynomial.rename_injective _ (Fin.castSucc_injective p₁) (by simpa using this))
      have hV_ne : V ≠ 0 := by
        intro h0
        have : MvPolynomial.rename (fun _ : Fin 1 => Fin.last p₁) W2 = 0 := by
          have := hV_eq; rw [h0, map_zero, map_zero] at this
          exact (smul_eq_zero.mp this.symm).resolve_left hc1_ne
        exact hW2_ne (MvPolynomial.rename_injective _ (fun a b _ => Subsingleton.elim a b) (by simpa using this))
      -- Helper to prove ¬ hasMvIndexGeK W1 by extracting a nonzero T_last-coefficient U_γ ∈ ℤ[Fin p₁ × Fin m]
      have hW1_not_idx : ¬ hasMvIndexGeK W1 (fun h => ξ h.castSucc) (fun h => r' h.castSucc) σ1 := by
        intro hW1
        -- Pick any nonzero monomial γ_t in the T_last-variables of U
        obtain ⟨α_U, hα_U⟩ := MvPolynomial.support_nonempty.mpr hU_ne
        let projTlast : ((Fin (p₁ + 1) × Fin m) →₀ ℕ) → (Fin m →₀ ℕ) :=
          fun a => Finsupp.equivFunOnFinite.symm fun j => a (Fin.last p₁, j)
        let γ_t : Fin m →₀ ℕ := projTlast α_U
        let Uγ : MvPolynomial (Fin p₁ × Fin m) ℤ :=
          ∑ a ∈ U.support,
            if projTlast a = γ_t then
              MvPolynomial.monomial (a.comapDomain (castLeftBlock p₁ m) (castLeftBlock_injective p₁ m).injOn) (U.coeff a)
            else 0
        have hUγ_coeff : ∀ δ : (Fin p₁ × Fin m) →₀ ℕ,
            Uγ.coeff δ = U.coeff (Finsupp.mapDomain (castLeftBlock p₁ m) δ +
              Finsupp.mapDomain (castRightBlock p₁ m) (Finsupp.equivFunOnFinite.symm fun ij => γ_t ij.2)) := by
          intro δ
          let target := Finsupp.mapDomain (castLeftBlock p₁ m) δ +
            Finsupp.mapDomain (castRightBlock p₁ m) (Finsupp.equivFunOnFinite.symm fun ij => γ_t ij.2)
          simp only [Uγ, MvPolynomial.coeff_sum]
          have htarget_proj : projTlast target = γ_t := by
            ext j; simp only [projTlast, target, Finsupp.add_apply, mapDomain_castLeft_last, zero_add]
            exact Finsupp.mapDomain_apply_of_injective (castRightBlock_injective p₁ m) _ (0, j)
          have htarget_com : target.comapDomain (castLeftBlock p₁ m) (castLeftBlock_injective p₁ m).injOn = δ := by
            ext ⟨h, j⟩; simp only [Finsupp.comapDomain_apply, target, castLeftBlock,
              Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero]
            exact Finsupp.mapDomain_apply_of_injective (castLeftBlock_injective p₁ m) δ (h, j)
          by_cases hmem : target ∈ U.support
          · rw [Finset.sum_eq_single target]
            · rw [ite_eq_left htarget_proj, htarget_com, MvPolynomial.coeff_monomial, ite_eq_left rfl]
            · intro a _ hne
              split_ifs with hp_eq
              · rw [MvPolynomial.coeff_monomial, ite_eq_right]
                intro heq; apply hne; ext ⟨h, j⟩
                cases h using Fin.lastCases with
                | last =>
                  have := congrFun (congrArg DFunLike.coe hp_eq) j
                  have := congrFun (congrArg DFunLike.coe htarget_proj) j
                  simp [projTlast] at this hp_eq
                  have h1 := congrFun (congrArg DFunLike.coe hp_eq) j
                  simp [projTlast] at h1
                  rw [h1, ← this]
                | cast h' =>
                  have hh := congrFun (congrArg DFunLike.coe heq) (h', j)
                  have ht := congrFun (congrArg DFunLike.coe htarget_com) (h', j)
                  simp [Finsupp.comapDomain_apply, castLeftBlock] at hh ht
                  rw [hh, ← ht]
              · rfl
            · intro hnot; exact absurd hmem hnot
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            apply Finset.sum_eq_zero; intro a _
            split_ifs with hp_eq
            · rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro heq; apply hmem
              have : target = a := by
                ext ⟨h, j⟩
                cases h using Fin.lastCases with
                | last =>
                  have h1 := congrFun (congrArg DFunLike.coe hp_eq) j
                  have h2 := congrFun (congrArg DFunLike.coe htarget_proj) j
                  simp [projTlast] at h1 h2
                  rw [h2, ← h1]
                | cast h' =>
                  have hh := congrFun (congrArg DFunLike.coe heq) (h', j)
                  have ht := congrFun (congrArg DFunLike.coe htarget_com) (h', j)
                  simp [Finsupp.comapDomain_apply, castLeftBlock] at hh ht
                  rw [ht, ← hh]
              rwa [this]
            · rfl
        have hUγ_ne : Uγ ≠ 0 := by
          intro h0
          let δ0 := α_U.comapDomain (castLeftBlock p₁ m) (castLeftBlock_injective p₁ m).injOn
          have hc := congrArg (fun f => f.coeff δ0) h0
          rw [AddMonoidAlgebra.coeff_zero, hUγ_coeff] at hc
          have hα_eq : Finsupp.mapDomain (castLeftBlock p₁ m) δ0 +
              Finsupp.mapDomain (castRightBlock p₁ m) (Finsupp.equivFunOnFinite.symm fun ij => γ_t ij.2) = α_U := by
            ext ⟨h, j⟩
            cases h using Fin.lastCases with
            | last =>
              simp only [Finsupp.add_apply, mapDomain_castLeft_last, zero_add]
              rw [show (Fin.last p₁, j) = castRightBlock p₁ m (0, j) from rfl,
                  Finsupp.mapDomain_apply_of_injective (castRightBlock_injective p₁ m)]
              rfl
            | cast h' =>
              simp only [Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero]
              rw [show (h'.castSucc, j) = castLeftBlock p₁ m (h', j) from rfl,
                  Finsupp.mapDomain_apply_of_injective (castLeftBlock_injective p₁ m)]
              rfl
          rw [hα_eq] at hc
          exact (MvPolynomial.mem_support_iff.mp hα_U) hc
        have hUγ_ht : blockPolyHeight Uγ ≤ blockPolyHeight W := by
          refine le_trans ?_ hU_ht
          unfold blockPolyHeight; apply Finset.sup_le; intro δ _
          rw [hUγ_coeff]; exact natAbs_coeff_le_blockPolyHeight U _
        have hUγ_deg : ∀ δ ∈ Uγ.support, ∀ h : Fin p₁, blockDeg δ h ≤ r' h.castSucc := by
          intro δ hδ h
          have hmem : Finsupp.mapDomain (castLeftBlock p₁ m) δ +
              Finsupp.mapDomain (castRightBlock p₁ m) (Finsupp.equivFunOnFinite.symm fun ij => γ_t ij.2) ∈ U.support := by
            rw [MvPolynomial.mem_support_iff, ← hUγ_coeff]; exact MvPolynomial.mem_support_iff.mp hδ
          have := hU_deg _ hmem h.castSucc
          have heq : blockDeg (Finsupp.mapDomain (castLeftBlock p₁ m) δ +
              Finsupp.mapDomain (castRightBlock p₁ m) (Finsupp.equivFunOnFinite.symm fun ij => γ_t ij.2)) h.castSucc =
              blockDeg δ h := by
            unfold blockDeg; apply Finset.sum_congr rfl; intro j _
            simp only [Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero]
            exact Finsupp.mapDomain_apply_of_injective (castLeftBlock_injective p₁ m) δ (h, j)
          rwa [heq] at this
        -- Apply IH to Uγ
        have hUγ_not := hIH Uγ hUγ_ne (fun h => r' h.castSucc)
          (fun h => Nat.mul_pos hk_pos (hr h.castSucc)) hUγ_deg
          (fun h hh => by
            have := hratio h.castSucc (by dsimp only [Fin.val_castSucc]; omega)
            calc (r' ⟨h.val + 1, by omega⟩ : ℝ)
                = (k : ℝ) * (r ⟨h.val + 1, by omega⟩ : ℝ) := by simp [r']
              _ ≤ (k : ℝ) * (ω * (r h.castSucc : ℝ)) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k)
              _ = ω * (r' h.castSucc : ℝ) := by simp [r']; ring
              _ ≤ ω1 * (r' h.castSucc : ℝ) := mul_le_mul_of_nonneg_right hω_le_ω1 (Nat.cast_nonneg _))
          (fun h => w h.castSucc) (fun h => j0 h.castSucc)
          (fun h => hprim h.castSucc) (fun h => hq h.castSucc)
          (fun h => by
            have := hq_mono h.castSucc
            calc (q ⟨0, hp⟩ : ℝ) ^ (r' ⟨0, hp⟩)
                = ((q ⟨0, hp⟩ : ℝ) ^ (r ⟨0, hp⟩)) ^ k := by simp [r', pow_mul']
              _ ≤ ((q h.castSucc : ℝ) ^ (r h.castSucc)) ^ k := pow_le_pow_left₀ (by positivity) this k
              _ = (q h.castSucc : ℝ) ^ (r' h.castSucc) := by simp [r', pow_mul'])
          (by
            calc ((Uγ.support.sup (fun a => (Uγ.coeff a).natAbs) : ℕ) : ℝ)
                ≤ (blockPolyHeight W : ℝ) := Nat.cast_le.mpr hUγ_ht
              _ ≤ ((q 0 : ℝ) ^ (r 0)) ^ ((Cexp : ℝ) * η * (k : ℝ)) := hW_height
              _ ≤ ((q 0 : ℝ) ^ (r 0)) ^ (η1 * (k : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le
                    (one_le_pow₀ (by exact_mod_cast (Nat.le_trans (by norm_num) (hq 0))))
                    (mul_le_mul_of_nonneg_right hCη_le_η1 (Nat.cast_nonneg k))
              _ = (q 0 : ℝ) ^ (η1 * (r' 0 : ℝ)) := by
                  rw [← Real.rpow_natCast (q 0 : ℝ), ← Real.rpow_mul (by positivity)]
                  simp [r']; ring_nf)
          (by
            have hη_le : η ≤ η1 := by
              have h1 : (1 : ℝ) ≤ (Cexp : ℝ) := by exact_mod_cast (show 1 ≤ Cexp by dsimp [Cexp]; omega)
              nlinarith
            calc (2 : ℝ) ^ (1 / η1)
                ≤ (2 : ℝ) ^ (1 / η) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le hη_pos hη_le)
              _ ≤ (q 0 : ℝ) := hq0_big)
        apply hUγ_not
        rw [hasHyperplaneIndexGe_iff_hasMvIndexGeK _ _ (fun h => j0 h.castSucc) (fun h => hw_ne h.castSucc)]
        intro J₁ hJ₁
        -- From hW1, eval ξ (mvHasseDeriv (mapDomain castSucc J₁) (pivotFracHom j0 U)) = 0
        have hU_zero : MvPolynomial.eval ξ
            (mvHasseDeriv (Finsupp.mapDomain Fin.castSucc J₁)
              (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) U))) = 0 := by
          rw [hU_eq, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
          have hren_d : mvHasseDeriv (Finsupp.mapDomain Fin.castSucc J₁)
              (MvPolynomial.rename Fin.castSucc W1) =
              MvPolynomial.rename Fin.castSucc (mvHasseDeriv J₁ W1) := by
            have := mvHasseDeriv_split_mul_gen (Finsupp.mapDomain Fin.castSucc J₁) W1 1
            simp only [map_one, mul_one, mapDomain_castSucc_last', Finsupp.single_zero,
              mvHasseDeriv_zero] at this
            rw [this]
            have hcom : (Finsupp.mapDomain Fin.castSucc J₁).comapDomain Fin.castSucc
                (Fin.castSucc_injective p₁).injOn = J₁ := by
              ext h; simp [Finsupp.comapDomain_apply, mapDomain_castSucc_apply']
            rw [hcom]
          rw [hren_d, MvPolynomial.eval_rename, show (ξ ∘ Fin.castSucc) = (fun h => ξ h.castSucc) from rfl, hW1 J₁ hJ₁, mul_zero]
        -- Pull back to R_T and extract coefficient of T_last^(γ_t)
        let j0L : Fin p₁ → Fin m := fun h => j0 h.castSucc
        let wL : Fin p₁ → Fin m → ℚ := fun h j => (w h.castSucc j : ℚ)
        let R_TL := MvPolynomial (TangVar p₁ m j0L) ℚ
        let K_L := FractionRing R_TL
        let embedTL : TangVar p₁ m j0L → TangVar (p₁ + 1) m j0 :=
          fun t => ⟨(t.1.1.castSucc, t.1.2), t.2⟩
        have hembedTL_inj : Function.Injective embedTL := fun a b hab => by
          apply Subtype.ext; apply Prod.ext
          · exact Fin.castSucc_injective p₁ (Prod.mk.inj (congrArg Subtype.val hab)).1
          · exact (Prod.mk.inj (congrArg Subtype.val hab)).2
        have hU_RT : MvPolynomial.eval (pivotPointT (fun h j => (w h j : ℚ)) j0)
            (mvHasseDeriv (Finsupp.mapDomain Fin.castSucc J₁)
              (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) U))) = 0 := by
          apply IsFractionRing.injective R_T K
          rw [map_zero]
          have h1 : mvHasseDeriv (Finsupp.mapDomain Fin.castSucc J₁)
              (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) U)) =
            MvPolynomial.map (algebraMap R_T K)
              (mvHasseDeriv (Finsupp.mapDomain Fin.castSucc J₁)
                (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) U))) := by
            simp only [pivotFracHom, RingHom.comp_apply, mvHasseDeriv_map]; rfl
          rw [h1, MvPolynomial.eval_map] at hU_zero
          rw [← hU_zero, MvPolynomial.eval_eq', map_sum, MvPolynomial.eval₂_eq']
          apply Finset.sum_congr rfl; intro d _
          rw [map_mul, map_prod]
          congr 1; apply Finset.prod_congr rfl; intro x _
          rw [map_pow]; rfl
        -- Evaluate the T_last^(γ_t) coefficient of hU_RT:
        -- define a ring hom R_T → R_TL? No, take coeff in T_last directly using the splitting R_T ≃ R_TL[T_last]
        let isRightT : TangVar (p₁ + 1) m j0 → Prop := fun t => t.1.1 = Fin.last p₁
        let γ_TR : TangVar (p₁ + 1) m j0 →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun t => if t.1.1 = Fin.last p₁ then γ_t t.1.2 else 0
        let extractRT : R_T →ₗ[ℚ] R_TL :=
          { toFun := fun f =>
              ∑ β ∈ f.support,
                if (∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → β t = γ_t t.1.2) then
                  MvPolynomial.monomial (β.comapDomain embedTL hembedTL_inj.injOn) (f.coeff β)
                else 0
            map_add' := fun f g => by
              ext δ
              have hval : ∀ (u : R_T),
                  (∑ β ∈ u.support,
                    if (∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → β t = γ_t t.1.2) then
                      (MvPolynomial.monomial (β.comapDomain embedTL hembedTL_inj.injOn) (u.coeff β)).coeff δ
                    else 0) =
                  u.coeff (Finsupp.mapDomain embedTL δ + γ_TR) := by
                intro u
                let tgt := Finsupp.mapDomain embedTL δ + γ_TR
                have htgt_R : ∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → tgt t = γ_t t.1.2 := by
                  intro t ht
                  have hnot : t ∉ Set.range embedTL := by
                    rintro ⟨t', heq⟩
                    have := (Prod.mk.inj (congrArg Subtype.val heq)).1
                    exact Fin.castSucc_ne_last t'.1.1 (this.trans ht)
                  simp [tgt, Finsupp.mapDomain_of_notMem_range δ t hnot, γ_TR, ht]
                have htgt_L : tgt.comapDomain embedTL hembedTL_inj.injOn = δ := by
                  ext t
                  simp only [Finsupp.comapDomain_apply, tgt, Finsupp.add_apply,
                    Finsupp.mapDomain_apply_of_injective hembedTL_inj, γ_TR,
                    Finsupp.equivFunOnFinite_symm_apply_apply, embedTL,
                    ite_eq_right (Fin.castSucc_ne_last t.1.1), add_zero]
                by_cases hmem : tgt ∈ u.support
                · rw [Finset.sum_eq_single tgt]
                  · rw [ite_eq_left htgt_R, htgt_L, MvPolynomial.coeff_monomial, ite_eq_left rfl]
                  · intro β _ hne
                    split_ifs with hR
                    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
                      intro heq; apply hne; ext t
                      by_cases ht : t.1.1 = Fin.last p₁
                      · rw [hR t ht, htgt_R t ht]
                      · have hlt : t.1.1.val < p₁ := by
                          have := t.1.1.isLt; have : t.1.1.val ≠ p₁ := fun h => ht (Fin.ext h); omega
                        let tL : TangVar p₁ m j0L := ⟨(⟨t.1.1.val, hlt⟩, t.1.2), t.2⟩
                        have hteq : embedTL tL = t := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
                        rw [← hteq]
                        have h1 := congrFun (congrArg DFunLike.coe heq) tL
                        have h2 := congrFun (congrArg DFunLike.coe htgt_L) tL
                        simp [Finsupp.comapDomain_apply] at h1 h2; rw [h1, ← h2]
                    · rfl
                  · intro hnot; exact absurd hmem hnot
                · rw [MvPolynomial.notMem_support_iff.mp hmem]
                  apply Finset.sum_eq_zero; intro β _
                  split_ifs with hR
                  · rw [MvPolynomial.coeff_monomial, ite_eq_right]
                    intro heq; apply hmem
                    have : tgt = β := by
                      ext t
                      by_cases ht : t.1.1 = Fin.last p₁
                      · rw [htgt_R t ht, hR t ht]
                      · have hlt : t.1.1.val < p₁ := by
                          have := t.1.1.isLt; have : t.1.1.val ≠ p₁ := fun h => ht (Fin.ext h); omega
                        let tL : TangVar p₁ m j0L := ⟨(⟨t.1.1.val, hlt⟩, t.1.2), t.2⟩
                        have hteq : embedTL tL = t := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
                        rw [← hteq]
                        have h1 := congrFun (congrArg DFunLike.coe heq) tL
                        have h2 := congrFun (congrArg DFunLike.coe htgt_L) tL
                        simp [Finsupp.comapDomain_apply] at h1 h2; rw [h2, ← h1]
                    rwa [this]
                  · rfl
              have hadd_c : ∀ (u : R_T),
                  (∑ β ∈ u.support,
                    if (∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → β t = γ_t t.1.2) then
                      MvPolynomial.monomial (β.comapDomain embedTL hembedTL_inj.injOn) (u.coeff β)
                    else 0).coeff δ = u.coeff (Finsupp.mapDomain embedTL δ + γ_TR) := fun u => by
                rw [MvPolynomial.coeff_sum]
                have := hval u
                convert this using 1; apply Finset.sum_congr rfl; intro β _; split_ifs <;> rfl
              have hf : (f + g).coeff (Finsupp.mapDomain embedTL δ + γ_TR) =
                  f.coeff (Finsupp.mapDomain embedTL δ + γ_TR) +
                  g.coeff (Finsupp.mapDomain embedTL δ + γ_TR) :=
                congrArg (fun p => p (Finsupp.mapDomain embedTL δ + γ_TR)) (AddMonoidAlgebra.coeff_add f g)
              exact (hadd_c (f + g)).trans (hf.trans
                (congrArg₂ (· + ·) (hadd_c f).symm (hadd_c g).symm))
            map_smul' := fun c f => by
              simp only [RingHom.id_apply]
              ext δ
              have hval : ∀ (u : R_T),
                  (∑ β ∈ u.support,
                    if (∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → β t = γ_t t.1.2) then
                      (MvPolynomial.monomial (β.comapDomain embedTL hembedTL_inj.injOn) (u.coeff β)).coeff δ
                    else 0) =
                  u.coeff (Finsupp.mapDomain embedTL δ + γ_TR) := by
                intro u
                let tgt := Finsupp.mapDomain embedTL δ + γ_TR
                have htgt_R : ∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → tgt t = γ_t t.1.2 := by
                  intro t ht
                  have hnot : t ∉ Set.range embedTL := by
                    rintro ⟨t', heq⟩
                    have := (Prod.mk.inj (congrArg Subtype.val heq)).1
                    exact Fin.castSucc_ne_last t'.1.1 (this.trans ht)
                  simp [tgt, Finsupp.mapDomain_of_notMem_range δ t hnot, γ_TR, ht]
                have htgt_L : tgt.comapDomain embedTL hembedTL_inj.injOn = δ := by
                  ext t
                  simp only [Finsupp.comapDomain_apply, tgt, Finsupp.add_apply,
                    Finsupp.mapDomain_apply_of_injective hembedTL_inj, γ_TR,
                    Finsupp.equivFunOnFinite_symm_apply_apply, embedTL,
                    ite_eq_right (Fin.castSucc_ne_last t.1.1), add_zero]
                by_cases hmem : tgt ∈ u.support
                · rw [Finset.sum_eq_single tgt]
                  · rw [ite_eq_left htgt_R, htgt_L, MvPolynomial.coeff_monomial, ite_eq_left rfl]
                  · intro β _ hne
                    split_ifs with hR
                    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
                      intro heq; apply hne; ext t
                      by_cases ht : t.1.1 = Fin.last p₁
                      · rw [hR t ht, htgt_R t ht]
                      · have hlt : t.1.1.val < p₁ := by
                          have := t.1.1.isLt; have : t.1.1.val ≠ p₁ := fun h => ht (Fin.ext h); omega
                        let tL : TangVar p₁ m j0L := ⟨(⟨t.1.1.val, hlt⟩, t.1.2), t.2⟩
                        have hteq : embedTL tL = t := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
                        rw [← hteq]
                        have h1 := congrFun (congrArg DFunLike.coe heq) tL
                        have h2 := congrFun (congrArg DFunLike.coe htgt_L) tL
                        simp [Finsupp.comapDomain_apply] at h1 h2; rw [h1, ← h2]
                    · rfl
                  · intro hnot; exact absurd hmem hnot
                · rw [MvPolynomial.notMem_support_iff.mp hmem]
                  apply Finset.sum_eq_zero; intro β _
                  split_ifs with hR
                  · rw [MvPolynomial.coeff_monomial, ite_eq_right]
                    intro heq; apply hmem
                    have : tgt = β := by
                      ext t
                      by_cases ht : t.1.1 = Fin.last p₁
                      · rw [htgt_R t ht, hR t ht]
                      · have hlt : t.1.1.val < p₁ := by
                          have := t.1.1.isLt; have : t.1.1.val ≠ p₁ := fun h => ht (Fin.ext h); omega
                        let tL : TangVar p₁ m j0L := ⟨(⟨t.1.1.val, hlt⟩, t.1.2), t.2⟩
                        have hteq : embedTL tL = t := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
                        rw [← hteq]
                        have h1 := congrFun (congrArg DFunLike.coe heq) tL
                        have h2 := congrFun (congrArg DFunLike.coe htgt_L) tL
                        simp [Finsupp.comapDomain_apply] at h1 h2; rw [h2, ← h1]
                    rwa [this]
                  · rfl
              have hsm_c : ∀ (u : R_T),
                  (∑ β ∈ u.support,
                    if (∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → β t = γ_t t.1.2) then
                      MvPolynomial.monomial (β.comapDomain embedTL hembedTL_inj.injOn) (u.coeff β)
                    else 0).coeff δ = u.coeff (Finsupp.mapDomain embedTL δ + γ_TR) := fun u => by
                rw [MvPolynomial.coeff_sum]
                have := hval u
                convert this using 1; apply Finset.sum_congr rfl; intro β _; split_ifs <;> rfl
              rw [hsm_c (c • f), MvPolynomial.coeff_smul, smul_eq_mul, ← hsm_c f]
              rw [MvPolynomial.coeff_smul, smul_eq_mul] }
        -- Key property of extractRT: it commutes with multiplication by rename embedTL g
        have hextract_coeff : ∀ (f : R_T) (δ : TangVar p₁ m j0L →₀ ℕ),
            (extractRT f).coeff δ = f.coeff (Finsupp.mapDomain embedTL δ + γ_TR) := by
          intro f δ
          let tgt := Finsupp.mapDomain embedTL δ + γ_TR
          have htgt_R : ∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → tgt t = γ_t t.1.2 := by
            intro t ht
            have hnot : t ∉ Set.range embedTL := by
              rintro ⟨t', heq⟩
              have := (Prod.mk.inj (congrArg Subtype.val heq)).1
              exact Fin.castSucc_ne_last t'.1.1 (this.trans ht)
            simp [tgt, Finsupp.mapDomain_of_notMem_range δ t hnot, γ_TR, ht]
          have htgt_L : tgt.comapDomain embedTL hembedTL_inj.injOn = δ := by
            ext t
            simp only [Finsupp.comapDomain_apply, tgt, Finsupp.add_apply,
              Finsupp.mapDomain_apply_of_injective hembedTL_inj, γ_TR,
              Finsupp.equivFunOnFinite_symm_apply_apply, embedTL,
              ite_eq_right (Fin.castSucc_ne_last t.1.1), add_zero]
          change (∑ β ∈ f.support,
            if (∀ t : TangVar (p₁ + 1) m j0, t.1.1 = Fin.last p₁ → β t = γ_t t.1.2) then
              MvPolynomial.monomial (β.comapDomain embedTL hembedTL_inj.injOn) (f.coeff β)
            else 0).coeff δ = f.coeff tgt
          rw [MvPolynomial.coeff_sum]
          by_cases hmem : tgt ∈ f.support
          · rw [Finset.sum_eq_single tgt]
            · rw [ite_eq_left htgt_R, htgt_L, MvPolynomial.coeff_monomial, ite_eq_left rfl]
            · intro β _ hne
              split_ifs with hR
              · rw [MvPolynomial.coeff_monomial, ite_eq_right]
                intro heq; apply hne; ext t
                by_cases ht : t.1.1 = Fin.last p₁
                · rw [hR t ht, htgt_R t ht]
                · have hlt : t.1.1.val < p₁ := by
                    have := t.1.1.isLt; have : t.1.1.val ≠ p₁ := fun h => ht (Fin.ext h); omega
                  let tL : TangVar p₁ m j0L := ⟨(⟨t.1.1.val, hlt⟩, t.1.2), t.2⟩
                  have hteq : embedTL tL = t := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
                  rw [← hteq]
                  have h1 := congrFun (congrArg DFunLike.coe heq) tL
                  have h2 := congrFun (congrArg DFunLike.coe htgt_L) tL
                  simp [Finsupp.comapDomain_apply] at h1 h2; rw [h1, ← h2]
              · rfl
            · intro hnot; exact absurd hmem hnot
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            apply Finset.sum_eq_zero; intro β _
            split_ifs with hR
            · rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro heq; apply hmem
              have : tgt = β := by
                ext t
                by_cases ht : t.1.1 = Fin.last p₁
                · rw [htgt_R t ht, hR t ht]
                · have hlt : t.1.1.val < p₁ := by
                    have := t.1.1.isLt; have : t.1.1.val ≠ p₁ := fun h => ht (Fin.ext h); omega
                  let tL : TangVar p₁ m j0L := ⟨(⟨t.1.1.val, hlt⟩, t.1.2), t.2⟩
                  have hteq : embedTL tL = t := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
                  rw [← hteq]
                  have h1 := congrFun (congrArg DFunLike.coe heq) tL
                  have h2 := congrFun (congrArg DFunLike.coe htgt_L) tL
                  simp [Finsupp.comapDomain_apply] at h1 h2; rw [h2, ← h1]
              rwa [this]
            · rfl
        have hextract_mul_ren : ∀ (g : R_TL) (f : R_T),
            extractRT (MvPolynomial.rename embedTL g * f) = g * extractRT f := by
          intro g f
          induction g using MvPolynomial.induction_on' with
          | add g1 g2 h1 h2 => rw [map_add, add_mul, map_add, h1, h2, add_mul]
          | monomial α c =>
            ext δ
            rw [MvPolynomial.rename_monomial, hextract_coeff, MvPolynomial.coeff_monomial_mul',
                MvPolynomial.coeff_monomial_mul']
            have hle_iff : Finsupp.mapDomain embedTL α ≤ Finsupp.mapDomain embedTL δ + γ_TR ↔ α ≤ δ := by
              constructor
              · intro h t
                have ht := h (embedTL t)
                simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hembedTL_inj,
                  γ_TR, Finsupp.equivFunOnFinite_symm_apply_apply, embedTL,
                  ite_eq_right (Fin.castSucc_ne_last t.1.1), add_zero] at ht
                exact ht
              · intro h t
                by_cases ht : t.1.1 = Fin.last p₁
                · have hnot : t ∉ Set.range embedTL := by
                    rintro ⟨t', heq⟩
                    exact Fin.castSucc_ne_last t'.1.1 ((Prod.mk.inj (congrArg Subtype.val heq)).1.trans ht)
                  simp [Finsupp.mapDomain_of_notMem_range α t hnot]
                · have hlt : t.1.1.val < p₁ := by
                    have := t.1.1.isLt; have : t.1.1.val ≠ p₁ := fun h => ht (Fin.ext h); omega
                  let tL : TangVar p₁ m j0L := ⟨(⟨t.1.1.val, hlt⟩, t.1.2), t.2⟩
                  have hteq : embedTL tL = t := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
                  rw [← hteq]
                  simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hembedTL_inj,
                    γ_TR, Finsupp.equivFunOnFinite_symm_apply_apply, embedTL,
                    ite_eq_right (Fin.castSucc_ne_last tL.1.1), add_zero]
                  exact h tL
            by_cases hle : α ≤ δ
            · rw [ite_eq_left (hle_iff.mpr hle), ite_eq_left hle, hextract_coeff]
              congr 2; ext t
              by_cases ht : t.1.1 = Fin.last p₁
              · have hnot : t ∉ Set.range embedTL := by
                  rintro ⟨t', heq⟩
                  exact Fin.castSucc_ne_last t'.1.1 ((Prod.mk.inj (congrArg Subtype.val heq)).1.trans ht)
                simp [Finsupp.mapDomain_of_notMem_range _ t hnot]
              · have hlt : t.1.1.val < p₁ := by
                  have := t.1.1.isLt; have : t.1.1.val ≠ p₁ := fun h => ht (Fin.ext h); omega
                let tL : TangVar p₁ m j0L := ⟨(⟨t.1.1.val, hlt⟩, t.1.2), t.2⟩
                have hteq : embedTL tL = t := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
                rw [← hteq]
                simp only [Finsupp.tsub_apply, Finsupp.add_apply,
                  Finsupp.mapDomain_apply_of_injective hembedTL_inj, γ_TR,
                  Finsupp.equivFunOnFinite_symm_apply_apply, embedTL,
                  ite_eq_right (Fin.castSucc_ne_last tL.1.1), add_zero]
            · rw [ite_eq_right (mt hle_iff.mp hle), ite_eq_right hle]
        -- Now prove extractRT (eval ξ_T (mvHasseDeriv (mapDomain castSucc J₁) (pivotEquiv U)))
        --   = eval ξ_TL (mvHasseDeriv J₁ (pivotEquiv Uγ))
        have hξL_eq : ∀ h : Fin p₁,
            pivotPointT (fun h' j => (w h' j : ℚ)) j0 h.castSucc =
              MvPolynomial.rename embedTL (pivotPointT wL j0L h) := by
          intro h
          simp only [pivotPointT, map_neg, map_mul, map_sum, apply_ite (MvPolynomial.rename embedTL),
            map_zero, MvPolynomial.rename_C, MvPolynomial.rename_X]
          apply congrArg (fun s => -(MvPolynomial.C ((w h.castSucc (j0 h.castSucc) : ℚ)⁻¹) * s))
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun tL _ => embedTL tL) ?_ ?_ ?_ ?_
          · intro tL htL
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.castSucc (Finset.mem_filter.mp htL).2⟩
          · intro t₁ _ t₂ _ heq; exact hembedTL_inj heq
          · intro t ht
            have h1 : t.1.1 = h.castSucc := (Finset.mem_filter.mp ht).2
            refine ⟨⟨(h, t.1.2), by dsimp [j0L]; rw [← h1]; exact t.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              Subtype.ext (Prod.ext h1.symm rfl)⟩
          · intro tL _; rfl
        have hUγ_eval0 : MvPolynomial.eval (pivotPointT wL j0L)
            (mvHasseDeriv J₁ (pivotEquiv j0L (MvPolynomial.map (Int.castRingHom ℚ) Uγ))) = 0 := by
          have h0 := congrArg extractRT hU_RT
          rw [map_zero] at h0
          rw [← h0]
          let D := mvHasseDeriv (Finsupp.mapDomain Fin.castSucc J₁)
            (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) U))
          have hD_supp : ∀ α ∈ D.support, α (Fin.last p₁) = 0 := by
            intro α hα
            have hc := MvPolynomial.mem_support_iff.mp hα
            rw [mvHasseDeriv_coeff] at hc
            have hne := right_ne_zero_of_mul hc
            obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hne
            have hcb := MvPolynomial.mem_support_iff.mp hβ
            rw [coeff_pivotEquiv, MvPolynomial.coeff_map, extractLastPivot_coeff] at hcb
            split_ifs at hcb with hL0
            · simpa [joinPivotTang, mapDomain_castSucc_last'] using hL0
            · simp at hcb
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', map_sum extractRT]
          have hcoeff_match : ∀ α₁ : Fin p₁ →₀ ℕ,
              extractRT (D.coeff (Finsupp.mapDomain Fin.castSucc α₁)) =
                (mvHasseDeriv J₁ (pivotEquiv j0L (MvPolynomial.map (Int.castRingHom ℚ) Uγ))).coeff α₁ := by
            intro α₁; ext δ
            rw [hextract_coeff, mvHasseDeriv_coeff, mvHasseDeriv_coeff]
            rw [show (mvChoose (Finsupp.mapDomain Fin.castSucc α₁ + Finsupp.mapDomain Fin.castSucc J₁)
                  (Finsupp.mapDomain Fin.castSucc J₁) : R_T) =
                MvPolynomial.C (mvChoose (Finsupp.mapDomain Fin.castSucc α₁ + Finsupp.mapDomain Fin.castSucc J₁)
                  (Finsupp.mapDomain Fin.castSucc J₁) : ℚ) by simp,
                MvPolynomial.coeff_C_mul,
                show (mvChoose (α₁ + J₁) J₁ : R_TL) = MvPolynomial.C (mvChoose (α₁ + J₁) J₁ : ℚ) by simp,
                MvPolynomial.coeff_C_mul, coeff_pivotEquiv, coeff_pivotEquiv,
                MvPolynomial.coeff_map, MvPolynomial.coeff_map, hUγ_coeff]
            have hch : mvChoose (Finsupp.mapDomain Fin.castSucc α₁ + Finsupp.mapDomain Fin.castSucc J₁)
                (Finsupp.mapDomain Fin.castSucc J₁) = mvChoose (α₁ + J₁) J₁ := by
              unfold mvChoose; rw [Fin.prod_univ_castSucc]
              simp [mapDomain_castSucc_last', mapDomain_castSucc_apply']
            have hch_q : (mvChoose (Finsupp.mapDomain Fin.castSucc α₁ + Finsupp.mapDomain Fin.castSucc J₁)
                (Finsupp.mapDomain Fin.castSucc J₁) : ℚ) = (mvChoose (α₁ + J₁) J₁ : ℚ) :=
              congrArg Nat.cast hch
            rw [show (mvChoose (Finsupp.mapDomain Fin.castSucc α₁ + Finsupp.mapDomain Fin.castSucc J₁)
                (Finsupp.mapDomain Fin.castSucc J₁) : ℚ) = (mvChoose (α₁ + J₁) J₁ : ℚ) from hch_q]
            congr 1
            have hjoin : joinPivotTang j0 (Finsupp.mapDomain Fin.castSucc α₁ + Finsupp.mapDomain Fin.castSucc J₁)
                (Finsupp.mapDomain embedTL δ + γ_TR) =
                Finsupp.mapDomain (castLeftBlock p₁ m) (joinPivotTang j0L (α₁ + J₁) δ) +
                  Finsupp.mapDomain (castRightBlock p₁ m) (Finsupp.equivFunOnFinite.symm fun ij => γ_t ij.2) := by
              ext ⟨h, j⟩
              cases h using Fin.lastCases with
              | last =>
                simp only [Finsupp.add_apply, mapDomain_castLeft_last, zero_add]
                rw [show (Fin.last p₁, j) = castRightBlock p₁ m (0, j) from rfl,
                    Finsupp.mapDomain_apply_of_injective (castRightBlock_injective p₁ m)]
                by_cases hj : j = j0 (Fin.last p₁)
                · subst hj
                  have hγ0 : γ_t (j0 (Fin.last p₁)) = 0 := by
                    have hα0 : α_U (Fin.last p₁, j0 (Fin.last p₁)) = 0 := by
                      have hc := MvPolynomial.mem_support_iff.mp hα_U
                      rw [extractLastPivot_coeff] at hc
                      split_ifs at hc with hL0
                      · exact hL0
                      · exact absurd rfl hc
                    simpa [γ_t, projTlast] using hα0
                  simp [joinPivotTang, castRightBlock, mapDomain_castSucc_last', hγ0]
                · have hnot : (⟨(Fin.last p₁, j), hj⟩ : TangVar (p₁ + 1) m j0) ∉ Set.range embedTL := by
                    rintro ⟨t', heq⟩; exact Fin.castSucc_ne_last t'.1.1 (Prod.mk.inj (congrArg Subtype.val heq)).1
                  simp [joinPivotTang, castRightBlock, hj, Finsupp.mapDomain_of_notMem_range δ _ hnot, γ_TR]
              | cast h' =>
                simp only [Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero]
                rw [show (h'.castSucc, j) = castLeftBlock p₁ m (h', j) from rfl,
                    Finsupp.mapDomain_apply_of_injective (castLeftBlock_injective p₁ m)]
                by_cases hj : j = j0 h'.castSucc
                · subst hj; simp [joinPivotTang, castLeftBlock, mapDomain_castSucc_apply', j0L]
                · let tL : TangVar p₁ m j0L := ⟨(h', j), hj⟩
                  have hteq : (⟨(h'.castSucc, j), hj⟩ : TangVar (p₁ + 1) m j0) = embedTL tL := rfl
                  simp [joinPivotTang, castLeftBlock, hj, j0L, hteq,
                    Finsupp.mapDomain_apply_of_injective hembedTL_inj, γ_TR,
                    Fin.castSucc_ne_last h', tL]
            rw [hjoin]
          have hterm_eq : ∀ α₁ : Fin p₁ →₀ ℕ,
              extractRT (D.coeff (Finsupp.mapDomain Fin.castSucc α₁) *
                ∏ h : Fin (p₁ + 1), pivotPointT (fun h' j => (w h' j : ℚ)) j0 h ^ (Finsupp.mapDomain Fin.castSucc α₁) h) =
              (mvHasseDeriv J₁ (pivotEquiv j0L (MvPolynomial.map (Int.castRingHom ℚ) Uγ))).coeff α₁ *
                ∏ h : Fin p₁, pivotPointT wL j0L h ^ α₁ h := by
            intro α₁
            have hprod : ∏ h : Fin (p₁ + 1), pivotPointT (fun h' j => (w h' j : ℚ)) j0 h ^ (Finsupp.mapDomain Fin.castSucc α₁) h =
                MvPolynomial.rename embedTL (∏ h : Fin p₁, pivotPointT wL j0L h ^ α₁ h) := by
              rw [Fin.prod_univ_castSucc, mapDomain_castSucc_last', pow_zero, mul_one, map_prod]
              exact Finset.prod_congr rfl fun h _ => by rw [mapDomain_castSucc_apply', hξL_eq h, map_pow]
            rw [hprod, mul_comm, hextract_mul_ren, hcoeff_match α₁, mul_comm]
          let DL := mvHasseDeriv J₁ (pivotEquiv j0L (MvPolynomial.map (Int.castRingHom ℚ) Uγ))
          have hfin : ∑ α₁ ∈ DL.support, DL.coeff α₁ * ∏ h : Fin p₁, pivotPointT wL j0L h ^ α₁ h =
              ∑ α ∈ D.support, extractRT (D.coeff α * ∏ h : Fin (p₁ + 1), pivotPointT (fun h' j => (w h' j : ℚ)) j0 h ^ α h) := by
                have hsum_img : (∑ α ∈ D.support, extractRT (D.coeff α * ∏ h : Fin (p₁ + 1), pivotPointT (fun h' j => (w h' j : ℚ)) j0 h ^ α h)) =
                  ∑ α₁ ∈ D.support.image (fun α => α.comapDomain Fin.castSucc (Fin.castSucc_injective p₁).injOn),
                    DL.coeff α₁ * ∏ h : Fin p₁, pivotPointT wL j0L h ^ α₁ h := by
                  rw [Finset.sum_image]
                  · apply Finset.sum_congr rfl; intro α hα
                    have hα_eq : α = Finsupp.mapDomain Fin.castSucc (α.comapDomain Fin.castSucc (Fin.castSucc_injective p₁).injOn) := by
                      ext i; cases i using Fin.lastCases with
                      | last => simp [hD_supp α hα, mapDomain_castSucc_last']
                      | cast h => simp [mapDomain_castSucc_apply', Finsupp.comapDomain_apply]
                    conv_lhs => rw [hα_eq]
                    exact hterm_eq _
                  · intro a ha b hb heq
                    ext i; cases i using Fin.lastCases with
                    | last => rw [hD_supp a ha, hD_supp b hb]
                    | cast h => exact congrFun (congrArg DFunLike.coe heq) h
                rw [hsum_img]
                apply Finset.sum_subset
                · intro α₁ hα₁
                  have hne := MvPolynomial.mem_support_iff.mp hα₁
                  have hne_ex : extractRT (D.coeff (Finsupp.mapDomain Fin.castSucc α₁)) ≠ 0 := by
                    rwa [hcoeff_match α₁]
                  have hne_D : D.coeff (Finsupp.mapDomain Fin.castSucc α₁) ≠ 0 :=
                    fun h0 => hne_ex (by rw [h0, map_zero])
                  refine Finset.mem_image.mpr ⟨Finsupp.mapDomain Fin.castSucc α₁,
                    MvPolynomial.mem_support_iff.mpr hne_D, ?_⟩
                  ext h; simp [Finsupp.comapDomain_apply, mapDomain_castSucc_apply']
                · intro α₁ _ hnot
                  rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
          exact hfin
        -- Lift from R_TL to K_L
        trans algebraMap R_TL K_L (MvPolynomial.eval (pivotPointT wL j0L)
          (mvHasseDeriv J₁ (pivotEquiv j0L (MvPolynomial.map (Int.castRingHom ℚ) Uγ))))
        · have h1 : mvHasseDeriv J₁ (pivotFracHom j0L (MvPolynomial.map (Int.castRingHom ℚ) Uγ)) =
              MvPolynomial.map (algebraMap R_TL K_L)
                (mvHasseDeriv J₁ (pivotEquiv j0L (MvPolynomial.map (Int.castRingHom ℚ) Uγ))) := by
            simp only [pivotFracHom, RingHom.comp_apply, mvHasseDeriv_map]; rfl
          rw [h1, MvPolynomial.eval_map]
          exact (MvPolynomial.hom_eval₂
            (mvHasseDeriv J₁ (pivotEquiv j0L (MvPolynomial.map (Int.castRingHom ℚ) Uγ)))
            (RingHom.id R_TL) (algebraMap R_TL K_L) (pivotPointT wL j0L)).symm
        · rw [hUγ_eval0, map_zero]
      -- Prove ¬ hasMvIndexGeK W2 by extracting a nonzero T'-coefficient V_β ∈ ℤ[Fin 1 × Fin m]
      have hW2_not_idx : ¬ hasMvIndexGeK W2 (fun _ => ξ (Fin.last p₁)) (fun _ => r' (Fin.last p₁)) σ2 := by
        intro hW2
        obtain ⟨α_V, hα_V⟩ := MvPolynomial.support_nonempty.mpr hV_ne
        let projTleft : ((Fin (p₁ + 1) × Fin m) →₀ ℕ) → ((Fin p₁ × Fin m) →₀ ℕ) :=
          fun a => a.comapDomain (castLeftBlock p₁ m) (castLeftBlock_injective p₁ m).injOn
        let β_t : (Fin p₁ × Fin m) →₀ ℕ := projTleft α_V
        let Vβ : MvPolynomial (Fin 1 × Fin m) ℤ :=
          ∑ a ∈ V.support,
            if projTleft a = β_t then
              MvPolynomial.monomial (a.comapDomain (castRightBlock p₁ m) (castRightBlock_injective p₁ m).injOn) (V.coeff a)
            else 0
        have hVβ_coeff : ∀ δ : (Fin 1 × Fin m) →₀ ℕ,
            Vβ.coeff δ = V.coeff (Finsupp.mapDomain (castLeftBlock p₁ m) β_t +
              Finsupp.mapDomain (castRightBlock p₁ m) δ) := by
          intro δ
          let target := Finsupp.mapDomain (castLeftBlock p₁ m) β_t +
            Finsupp.mapDomain (castRightBlock p₁ m) δ
          simp only [Vβ, MvPolynomial.coeff_sum]
          have htarget_L : projTleft target = β_t := by
            ext ⟨h, j⟩; simp only [projTleft, Finsupp.comapDomain_apply, target, castLeftBlock,
              Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero]
            exact Finsupp.mapDomain_apply_of_injective (castLeftBlock_injective p₁ m) β_t (h, j)
          have htarget_R : target.comapDomain (castRightBlock p₁ m) (castRightBlock_injective p₁ m).injOn = δ := by
            ext ⟨h, j⟩; rw [Subsingleton.elim h 0]
            simp only [Finsupp.comapDomain_apply, target, castRightBlock,
              Finsupp.add_apply, mapDomain_castLeft_last, zero_add]
            exact Finsupp.mapDomain_apply_of_injective (castRightBlock_injective p₁ m) δ (0, j)
          by_cases hmem : target ∈ V.support
          · rw [Finset.sum_eq_single target]
            · rw [ite_eq_left htarget_L, htarget_R, MvPolynomial.coeff_monomial, ite_eq_left rfl]
            · intro a _ hne
              split_ifs with hp_eq
              · rw [MvPolynomial.coeff_monomial, ite_eq_right]
                intro heq; apply hne; ext ⟨h, j⟩
                cases h using Fin.lastCases with
                | last =>
                  have h1 := congrFun (congrArg DFunLike.coe heq) (0, j)
                  have h2 := congrFun (congrArg DFunLike.coe htarget_R) (0, j)
                  simp [Finsupp.comapDomain_apply, castRightBlock] at h1 h2; rw [h1, ← h2]
                | cast h' =>
                  have h1 := congrFun (congrArg DFunLike.coe hp_eq) (h', j)
                  have h2 := congrFun (congrArg DFunLike.coe htarget_L) (h', j)
                  simp [projTleft, Finsupp.comapDomain_apply, castLeftBlock] at h1 h2; rw [h1, ← h2]
              · rfl
            · intro hnot; exact absurd hmem hnot
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            apply Finset.sum_eq_zero; intro a _
            split_ifs with hp_eq
            · rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro heq; apply hmem
              have : target = a := by
                ext ⟨h, j⟩
                cases h using Fin.lastCases with
                | last =>
                  have h1 := congrFun (congrArg DFunLike.coe heq) (0, j)
                  have h2 := congrFun (congrArg DFunLike.coe htarget_R) (0, j)
                  simp [Finsupp.comapDomain_apply, castRightBlock] at h1 h2; rw [h2, ← h1]
                | cast h' =>
                  have h1 := congrFun (congrArg DFunLike.coe hp_eq) (h', j)
                  have h2 := congrFun (congrArg DFunLike.coe htarget_L) (h', j)
                  simp [projTleft, Finsupp.comapDomain_apply, castLeftBlock] at h1 h2; rw [h2, ← h1]
              rwa [this]
            · rfl
        have hVβ_ne : Vβ ≠ 0 := by
          intro h0
          let δ0 := α_V.comapDomain (castRightBlock p₁ m) (castRightBlock_injective p₁ m).injOn
          have hc := congrArg (fun f => f.coeff δ0) h0
          rw [AddMonoidAlgebra.coeff_zero, hVβ_coeff] at hc
          have hα_eq : Finsupp.mapDomain (castLeftBlock p₁ m) β_t +
              Finsupp.mapDomain (castRightBlock p₁ m) δ0 = α_V := by
            ext ⟨h, j⟩
            cases h using Fin.lastCases with
            | last =>
              simp only [Finsupp.add_apply, mapDomain_castLeft_last, zero_add]
              rw [show (Fin.last p₁, j) = castRightBlock p₁ m (0, j) from rfl,
                  Finsupp.mapDomain_apply_of_injective (castRightBlock_injective p₁ m)]
              rfl
            | cast h' =>
              simp only [Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero]
              rw [show (h'.castSucc, j) = castLeftBlock p₁ m (h', j) from rfl,
                  Finsupp.mapDomain_apply_of_injective (castLeftBlock_injective p₁ m)]
              rfl
          rw [hα_eq] at hc
          exact (MvPolynomial.mem_support_iff.mp hα_V) hc
        have hVβ_ht : blockPolyHeight Vβ ≤ blockPolyHeight W := by
          refine le_trans ?_ hV_ht
          unfold blockPolyHeight; apply Finset.sup_le; intro δ _
          rw [hVβ_coeff]; exact natAbs_coeff_le_blockPolyHeight V _
        -- Apply hyperplane_roths_lemma_one to Vβ
        have hVβ_not := hyperplane_roths_lemma_one (w := fun _ => w (Fin.last p₁))
          (hprim (Fin.last p₁))
          (fun _ => j0 (Fin.last p₁)) (hq (Fin.last p₁)) hVβ_ne
          (fun _ => r' (Fin.last p₁)) (Nat.mul_pos hk_pos (hr (Fin.last p₁))) σ2
          (by
            have hq_base : (q 0 : ℝ) ^ (r 0) ≤ (q (Fin.last p₁) : ℝ) ^ (r (Fin.last p₁)) :=
              hq_mono (Fin.last p₁)
            have hqm_gt1 : (1 : ℝ) < (q (Fin.last p₁) : ℝ) ^ (r' (Fin.last p₁)) :=
              one_lt_pow₀ (by exact_mod_cast (show 1 < q (Fin.last p₁) by dsimp [q]; have := hq (Fin.last p₁); omega))
                (Nat.ne_of_gt (Nat.mul_pos hk_pos (hr (Fin.last p₁))))
            calc ((Vβ.support.sup (fun a => (Vβ.coeff a).natAbs) : ℕ) : ℝ)
                ≤ (blockPolyHeight W : ℝ) := Nat.cast_le.mpr hVβ_ht
              _ ≤ ((q 0 : ℝ) ^ (r 0)) ^ ((Cexp : ℝ) * η * (k : ℝ)) := hW_height
              _ ≤ ((q (Fin.last p₁) : ℝ) ^ (r (Fin.last p₁))) ^ ((Cexp : ℝ) * η * (k : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) hq_base (by positivity)
              _ = ((q (Fin.last p₁) : ℝ) ^ (r' (Fin.last p₁))) ^ ((Cexp : ℝ) * η) := by
                  rw [← Real.rpow_natCast _ (r (Fin.last p₁)), ← Real.rpow_mul (by positivity),
                      ← Real.rpow_natCast _ (r' (Fin.last p₁)), ← Real.rpow_mul (by positivity)]
                  congr 1; simp [r']; ring
              _ < ((q (Fin.last p₁) : ℝ) ^ (r' (Fin.last p₁))) ^ σ2 :=
                  Real.rpow_lt_rpow_of_exponent_lt hqm_gt1 hCη_lt_σ2
              _ = (q (Fin.last p₁) : ℝ) ^ (σ2 * (r' (Fin.last p₁) : ℝ)) := by
                  rw [← Real.rpow_natCast _ (r' (Fin.last p₁)), ← Real.rpow_mul (by positivity)]
                  congr 1; ring)
        apply hVβ_not
        rw [hasHyperplaneIndexGe_iff_hasMvIndexGeK _ _ (fun _ => j0 (Fin.last p₁)) (fun _ => hw_ne (Fin.last p₁))]
        intro J₂ hJ₂
        have hV_zero : MvPolynomial.eval ξ
            (mvHasseDeriv (Finsupp.single (Fin.last p₁) (J₂ 0))
              (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) V))) = 0 := by
          rw [hV_eq, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
          have hren_d : mvHasseDeriv (Finsupp.single (Fin.last p₁) (J₂ 0))
              (MvPolynomial.rename (fun _ : Fin 1 => Fin.last p₁) W2) =
              MvPolynomial.rename (fun _ : Fin 1 => Fin.last p₁) (mvHasseDeriv J₂ W2) := by
            have := mvHasseDeriv_split_mul_gen (Finsupp.single (Fin.last p₁) (J₂ 0)) 1 W2
            simp only [map_one, one_mul] at this
            rw [this]
            have h1 : (Finsupp.single (Fin.last p₁) (J₂ 0)).comapDomain Fin.castSucc
                (Fin.castSucc_injective p₁).injOn = 0 := by
              ext h; simp
            have h2 : Finsupp.single (0 : Fin 1) ((Finsupp.single (Fin.last p₁) (J₂ 0)) (Fin.last p₁)) = J₂ := by
              apply Finsupp.ext; intro j; rw [Subsingleton.elim j 0]; simp
            rw [h1, h2, mvHasseDeriv_zero, map_one, one_mul]
          rw [hren_d, MvPolynomial.eval_rename,
              show (ξ ∘ fun _ : Fin 1 => Fin.last p₁) = (fun _ => ξ (Fin.last p₁)) from rfl,
              hW2 J₂ hJ₂, mul_zero]
        let j0R : Fin 1 → Fin m := fun _ => j0 (Fin.last p₁)
        let wR : Fin 1 → Fin m → ℚ := fun _ j => (w (Fin.last p₁) j : ℚ)
        let R_TR := MvPolynomial (TangVar 1 m j0R) ℚ
        let K_R := FractionRing R_TR
        let embedTR : TangVar 1 m j0R → TangVar (p₁ + 1) m j0 :=
          fun t => ⟨(Fin.last p₁, t.1.2), t.2⟩
        have hembedTR_inj : Function.Injective embedTR := fun a b hab => by
          apply Subtype.ext; apply Prod.ext (Subsingleton.elim _ _)
          exact (Prod.mk.inj (congrArg Subtype.val hab)).2
        have hV_RT : MvPolynomial.eval (pivotPointT (fun h j => (w h j : ℚ)) j0)
            (mvHasseDeriv (Finsupp.single (Fin.last p₁) (J₂ 0))
              (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) V))) = 0 := by
          apply IsFractionRing.injective R_T K
          rw [map_zero (algebraMap R_T K)]
          have h := MvPolynomial.hom_eval₂
            (mvHasseDeriv (Finsupp.single (Fin.last p₁) (J₂ 0))
              (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) V)))
            (RingHom.id R_T) (algebraMap R_T K) (pivotPointT (fun h j => (w h j : ℚ)) j0)
          exact h.trans (by
            have h' := hV_zero
            change MvPolynomial.eval (fun i => algebraMap R_T K (pivotPointT (fun h j => (w h j : ℚ)) j0 i))
              (mvHasseDeriv (Finsupp.single (Fin.last p₁) (J₂ 0))
                (MvPolynomial.map (algebraMap R_T K)
                  (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) V)))) = 0 at h'
            rw [mvHasseDeriv_map, MvPolynomial.eval_map] at h'
            exact h')
        let β_t_at : (Fin (p₁ + 1) × Fin m) → ℕ :=
          fun ij => if hlt : ij.1.val < p₁ then β_t (⟨ij.1.val, hlt⟩, ij.2) else 0
        let β_TL : TangVar (p₁ + 1) m j0 →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun t => if t.1.1 = Fin.last p₁ then 0 else β_t_at t.1
        have hval_extract : ∀ (u : R_T) (δ : TangVar 1 m j0R →₀ ℕ),
            (∑ b ∈ u.support,
              if (∀ t : TangVar (p₁ + 1) m j0, t.1.1 ≠ Fin.last p₁ → b t = β_t_at t.1) then
                MvPolynomial.monomial (b.comapDomain embedTR hembedTR_inj.injOn) (u.coeff b)
              else 0).coeff δ =
            u.coeff (β_TL + Finsupp.mapDomain embedTR δ) := by
          intro u δ
          let tgt := β_TL + Finsupp.mapDomain embedTR δ
          have htgt_L : ∀ t : TangVar (p₁ + 1) m j0, t.1.1 ≠ Fin.last p₁ → tgt t = β_t_at t.1 := by
            intro t ht
            have hnot : t ∉ Set.range embedTR := by
              rintro ⟨t', heq⟩; exact ht (Prod.mk.inj (congrArg Subtype.val heq)).1.symm
            simp [tgt, Finsupp.mapDomain_of_notMem_range δ t hnot, β_TL, ht]
          have htgt_R : tgt.comapDomain embedTR hembedTR_inj.injOn = δ := by
            ext t
            simp only [Finsupp.comapDomain_apply, tgt, Finsupp.add_apply, β_TL,
              Finsupp.equivFunOnFinite_symm_apply_apply, embedTR, ↓reduceIte, zero_add,
              Finsupp.mapDomain_apply_of_injective hembedTR_inj]
          rw [MvPolynomial.coeff_sum]
          by_cases hmem : tgt ∈ u.support
          · rw [Finset.sum_eq_single tgt]
            · rw [ite_eq_left htgt_L, htgt_R, MvPolynomial.coeff_monomial, ite_eq_left rfl]
            · intro b _ hne
              split_ifs with hL
              · rw [MvPolynomial.coeff_monomial, ite_eq_right]
                intro heq; apply hne; ext t
                by_cases ht : t.1.1 = Fin.last p₁
                · let tR : TangVar 1 m j0R := ⟨(0, t.1.2), by change t.1.2 ≠ j0 (Fin.last p₁); rw [← ht]; exact t.2⟩
                  have hteq : embedTR tR = t := Subtype.ext (Prod.ext ht.symm rfl)
                  rw [← hteq]
                  have h1 := congrFun (congrArg DFunLike.coe heq) tR
                  have h2 := congrFun (congrArg DFunLike.coe htgt_R) tR
                  simp [Finsupp.comapDomain_apply] at h1 h2; rw [h1, ← h2]
                · rw [hL t ht, htgt_L t ht]
              · rfl
            · intro hnot; exact absurd hmem hnot
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            apply Finset.sum_eq_zero; intro b _
            split_ifs with hL
            · rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro heq; apply hmem
              have : tgt = b := by
                ext t
                by_cases ht : t.1.1 = Fin.last p₁
                · let tR : TangVar 1 m j0R := ⟨(0, t.1.2), by change t.1.2 ≠ j0 (Fin.last p₁); rw [← ht]; exact t.2⟩
                  have hteq : embedTR tR = t := Subtype.ext (Prod.ext ht.symm rfl)
                  rw [← hteq]
                  have h1 := congrFun (congrArg DFunLike.coe heq) tR
                  have h2 := congrFun (congrArg DFunLike.coe htgt_R) tR
                  simp [Finsupp.comapDomain_apply] at h1 h2; rw [h2, ← h1]
                · rw [htgt_L t ht, hL t ht]
              rwa [this]
            · rfl
        let extractLT : R_T →ₗ[ℚ] R_TR :=
          { toFun := fun f =>
              ∑ b ∈ f.support,
                if (∀ t : TangVar (p₁ + 1) m j0, t.1.1 ≠ Fin.last p₁ → b t = β_t_at t.1) then
                  MvPolynomial.monomial (b.comapDomain embedTR hembedTR_inj.injOn) (f.coeff b)
                else 0
            map_add' := fun f g => by
              ext δ
              have h1 := hval_extract (f + g) δ
              have h2 := hval_extract f δ
              have h3 := hval_extract g δ
              have hfg : (f + g).coeff (β_TL + Finsupp.mapDomain embedTR δ) =
                  f.coeff (β_TL + Finsupp.mapDomain embedTR δ) + g.coeff (β_TL + Finsupp.mapDomain embedTR δ) := by
                rw [AddMonoidAlgebra.coeff_add]
                rfl
              exact h1.trans (hfg.trans (by
                rw [← h2, ← h3, AddMonoidAlgebra.coeff_add]
                rfl))
            map_smul' := fun c f => by
              ext δ
              rw [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul, hval_extract (c • f),
                  MvPolynomial.coeff_smul, smul_eq_mul, hval_extract f] }
        have hextractLT_coeff : ∀ (u : R_T) (δ : TangVar 1 m j0R →₀ ℕ),
            (extractLT u).coeff δ = u.coeff (β_TL + Finsupp.mapDomain embedTR δ) := hval_extract
        have hextractLT_mul_ren : ∀ (g : R_TR) (f : R_T),
            extractLT (MvPolynomial.rename embedTR g * f) = g * extractLT f := by
          intro g f
          induction g using MvPolynomial.induction_on' with
          | add g1 g2 h1 h2 => rw [map_add, add_mul, map_add, h1, h2, add_mul]
          | monomial α c =>
            ext δ
            rw [MvPolynomial.rename_monomial, hextractLT_coeff, MvPolynomial.coeff_monomial_mul',
                MvPolynomial.coeff_monomial_mul']
            have hle_iff : Finsupp.mapDomain embedTR α ≤ β_TL + Finsupp.mapDomain embedTR δ ↔ α ≤ δ := by
              constructor
              · intro h t
                have ht := h (embedTR t)
                simp only [Finsupp.add_apply, β_TL, Finsupp.equivFunOnFinite_symm_apply_apply,
                  embedTR, ↓reduceIte, zero_add, Finsupp.mapDomain_apply_of_injective hembedTR_inj] at ht
                exact ht
              · intro h t
                by_cases ht : t.1.1 = Fin.last p₁
                · let tR : TangVar 1 m j0R := ⟨(0, t.1.2), by change t.1.2 ≠ j0 (Fin.last p₁); rw [← ht]; exact t.2⟩
                  have hteq : embedTR tR = t := Subtype.ext (Prod.ext ht.symm rfl)
                  rw [← hteq]
                  simp only [Finsupp.add_apply, β_TL, Finsupp.equivFunOnFinite_symm_apply_apply,
                    embedTR, ↓reduceIte, zero_add, Finsupp.mapDomain_apply_of_injective hembedTR_inj]
                  exact h tR
                · have hnot : t ∉ Set.range embedTR := by
                    rintro ⟨t', heq⟩; exact ht (Prod.mk.inj (congrArg Subtype.val heq)).1.symm
                  simp [Finsupp.mapDomain_of_notMem_range α t hnot]
            by_cases hle : α ≤ δ
            · rw [ite_eq_left (hle_iff.mpr hle), ite_eq_left hle, hextractLT_coeff]
              congr 2; ext t
              by_cases ht : t.1.1 = Fin.last p₁
              · let tR : TangVar 1 m j0R := ⟨(0, t.1.2), by change t.1.2 ≠ j0 (Fin.last p₁); rw [← ht]; exact t.2⟩
                have hteq : embedTR tR = t := Subtype.ext (Prod.ext ht.symm rfl)
                rw [← hteq]
                simp only [Finsupp.tsub_apply, Finsupp.add_apply, β_TL,
                  Finsupp.equivFunOnFinite_symm_apply_apply, embedTR, ↓reduceIte, zero_add,
                  Finsupp.mapDomain_apply_of_injective hembedTR_inj]
              · have hnot : t ∉ Set.range embedTR := by
                  rintro ⟨t', heq⟩; exact ht (Prod.mk.inj (congrArg Subtype.val heq)).1.symm
                simp [Finsupp.mapDomain_of_notMem_range _ t hnot]
            · rw [ite_eq_right (mt hle_iff.mp hle), ite_eq_right hle]
        have hξR_eq : pivotPointT (fun h j => (w h j : ℚ)) j0 (Fin.last p₁) =
            MvPolynomial.rename embedTR (pivotPointT wR j0R 0) := by
          simp only [pivotPointT, map_neg, map_mul, map_sum, apply_ite (MvPolynomial.rename embedTR),
            map_zero, MvPolynomial.rename_C, MvPolynomial.rename_X]
          congr 1; congr 1
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          apply Finset.sum_bij (fun t ht => ⟨(0, t.1.2), by
              have h1 := (Finset.mem_filter.mp ht).2
              change t.1.2 ≠ j0 (Fin.last p₁); rw [← h1]; exact t.2⟩)
          · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            apply Subtype.ext; apply Prod.ext
            · exact (Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm
            · exact (Prod.mk.inj (congrArg Subtype.val heq)).2
          · intro tR _
            exact ⟨embedTR tR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)⟩
          · intro t ht
            have h1 := (Finset.mem_filter.mp ht).2
            have heq : embedTR ⟨(0, t.1.2), by change t.1.2 ≠ j0 (Fin.last p₁); rw [← h1]; exact t.2⟩ = t :=
              Subtype.ext (Prod.ext h1.symm rfl)
            simp [wR, heq]
        have hVβ_eval0 : MvPolynomial.eval (pivotPointT wR j0R)
            (mvHasseDeriv J₂ (pivotEquiv j0R (MvPolynomial.map (Int.castRingHom ℚ) Vβ))) = 0 := by
          have h0 := congrArg extractLT hV_RT
          rw [map_zero extractLT] at h0
          rw [← h0]
          let D := mvHasseDeriv (Finsupp.single (Fin.last p₁) (J₂ 0))
            (pivotEquiv j0 (MvPolynomial.map (Int.castRingHom ℚ) V))
          have hD_supp : ∀ α ∈ D.support, ∀ h : Fin p₁, α h.castSucc = 0 := by
            intro α hα h
            have hc := MvPolynomial.mem_support_iff.mp hα
            rw [mvHasseDeriv_coeff] at hc
            obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.mpr (right_ne_zero_of_mul hc)
            have hcb := MvPolynomial.mem_support_iff.mp hb
            rw [coeff_pivotEquiv, MvPolynomial.coeff_map, extractLeftPivot_coeff] at hcb
            split_ifs at hcb with hL0
            · simpa [joinPivotTang, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)] using hL0 h
            · simp at hcb
          have hcoeff_match : ∀ n : ℕ,
              extractLT (D.coeff (Finsupp.single (Fin.last p₁) n)) =
                (mvHasseDeriv J₂ (pivotEquiv j0R (MvPolynomial.map (Int.castRingHom ℚ) Vβ))).coeff
                  (Finsupp.single 0 n) := by
            intro n; ext δ
            rw [hextractLT_coeff, mvHasseDeriv_coeff, mvHasseDeriv_coeff]
            rw [show (mvChoose (Finsupp.single (Fin.last p₁) n + Finsupp.single (Fin.last p₁) (J₂ 0))
                  (Finsupp.single (Fin.last p₁) (J₂ 0)) : R_T) =
                MvPolynomial.C (mvChoose (Finsupp.single (Fin.last p₁) n + Finsupp.single (Fin.last p₁) (J₂ 0))
                  (Finsupp.single (Fin.last p₁) (J₂ 0)) : ℚ) by simp,
                MvPolynomial.coeff_C_mul,
                show (mvChoose (Finsupp.single 0 n + J₂) J₂ : R_TR) =
                MvPolynomial.C (mvChoose (Finsupp.single 0 n + J₂) J₂ : ℚ) by simp,
                MvPolynomial.coeff_C_mul, coeff_pivotEquiv, coeff_pivotEquiv,
                MvPolynomial.coeff_map, MvPolynomial.coeff_map, hVβ_coeff]
            have hch : mvChoose (Finsupp.single (Fin.last p₁) n + Finsupp.single (Fin.last p₁) (J₂ 0))
                (Finsupp.single (Fin.last p₁) (J₂ 0)) = mvChoose (Finsupp.single 0 n + J₂) J₂ := by
              unfold mvChoose
              rw [Fin.prod_univ_castSucc, Fin.prod_univ_one]
              rw [Finset.prod_eq_one (s := Finset.univ) fun (h : Fin p₁) _ => by
                simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]]
              simp [Finsupp.add_apply]
            rw [show (mvChoose (Finsupp.single (Fin.last p₁) n + Finsupp.single (Fin.last p₁) (J₂ 0))
                (Finsupp.single (Fin.last p₁) (J₂ 0)) : ℚ) = (mvChoose (Finsupp.single 0 n + J₂) J₂ : ℚ)
                from congrArg Nat.cast hch]; congr 1
            have hjoin : joinPivotTang j0 (Finsupp.single (Fin.last p₁) n + Finsupp.single (Fin.last p₁) (J₂ 0))
                (β_TL + Finsupp.mapDomain embedTR δ) =
                Finsupp.mapDomain (castLeftBlock p₁ m) β_t +
                  Finsupp.mapDomain (castRightBlock p₁ m) (joinPivotTang j0R (Finsupp.single 0 n + J₂) δ) := by
              ext ⟨h, j⟩
              cases h using Fin.lastCases with
              | last =>
                simp only [Finsupp.add_apply, mapDomain_castLeft_last, zero_add]
                rw [show (Fin.last p₁, j) = castRightBlock p₁ m (0, j) from rfl,
                    Finsupp.mapDomain_apply_of_injective (castRightBlock_injective p₁ m)]
                by_cases hj : j = j0 (Fin.last p₁)
                · subst hj; simp [joinPivotTang, castRightBlock, j0R]
                · simp only [joinPivotTang, castRightBlock, hj, j0R, β_TL, ↓reduceDIte,
                    Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, ↓reduceIte, zero_add]
                  exact Finsupp.mapDomain_apply_of_injective hembedTR_inj δ ⟨(0, j), hj⟩
              | cast h' =>
                simp only [Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero]
                rw [show (h'.castSucc, j) = castLeftBlock p₁ m (h', j) from rfl,
                    Finsupp.mapDomain_apply_of_injective (castLeftBlock_injective p₁ m)]
                by_cases hj : j = j0 h'.castSucc
                · subst hj
                  have hβ0 : β_t (h', j0 h'.castSucc) = 0 := by
                    have hα0 : α_V (h'.castSucc, j0 h'.castSucc) = 0 := by
                      have hc := MvPolynomial.mem_support_iff.mp hα_V
                      rw [extractLeftPivot_coeff] at hc
                      split_ifs at hc with hL0
                      · exact hL0 h'
                      · exact absurd rfl hc
                    simpa [β_t, projTleft, Finsupp.comapDomain_apply, castLeftBlock] using hα0
                  simp [joinPivotTang, castLeftBlock, hβ0]
                · have hnot : (⟨(h'.castSucc, j), hj⟩ : TangVar (p₁ + 1) m j0) ∉ Set.range embedTR := by
                    rintro ⟨t', heq⟩
                    have h1 : Fin.last p₁ = h'.castSucc := (Prod.mk.inj (congrArg Subtype.val heq)).1
                    exact Fin.castSucc_ne_last h' h1.symm
                  simp [joinPivotTang, castLeftBlock, hj, β_TL, β_t_at, Fin.castSucc_ne_last h',
                    Finsupp.mapDomain_of_notMem_range δ _ hnot]
            rw [hjoin]
          let DR := mvHasseDeriv J₂ (pivotEquiv j0R (MvPolynomial.map (Int.castRingHom ℚ) Vβ))
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', map_sum extractLT]
          symm
          have hfin : ∑ b ∈ DR.support, DR.coeff b * ∏ h : Fin 1, pivotPointT wR j0R h ^ b h =
              ∑ a ∈ D.support, extractLT (D.coeff a * ∏ h : Fin (p₁ + 1), pivotPointT (fun h' j => (w h' j : ℚ)) j0 h ^ a h) := by
                rw [show (∑ a ∈ D.support, extractLT (D.coeff a * ∏ h : Fin (p₁ + 1), pivotPointT (fun h' j => (w h' j : ℚ)) j0 h ^ a h)) =
                  ∑ b ∈ D.support.image (fun a => Finsupp.single (0 : Fin 1) (a (Fin.last p₁))),
                    DR.coeff b * ∏ h : Fin 1, pivotPointT wR j0R h ^ b h by
                  rw [Finset.sum_image]
                  · apply Finset.sum_congr rfl; intro a ha
                    have ha_eq : a = Finsupp.single (Fin.last p₁) (a (Fin.last p₁)) := by
                      ext i; cases i using Fin.lastCases with
                      | last => simp
                      | cast h => simp [hD_supp a ha h, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]
                    conv_lhs => rw [ha_eq]
                    have hprod : ∏ h : Fin (p₁ + 1), pivotPointT (fun h' j => (w h' j : ℚ)) j0 h ^
                        (Finsupp.single (Fin.last p₁) (a (Fin.last p₁))) h =
                        MvPolynomial.rename embedTR (∏ h : Fin 1, pivotPointT wR j0R h ^
                          (Finsupp.single (0 : Fin 1) (a (Fin.last p₁))) h) := by
                      rw [Fin.prod_univ_castSucc, Fin.prod_univ_one]
                      have h1 : ∏ h : Fin p₁, pivotPointT (fun h' j => (w h' j : ℚ)) j0 h.castSucc ^
                          (Finsupp.single (Fin.last p₁) (a (Fin.last p₁))) h.castSucc = 1 :=
                        Finset.prod_eq_one fun h _ => by simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]
                      rw [h1, one_mul, map_pow]; simp [hξR_eq]
                    rw [hprod, mul_comm, hextractLT_mul_ren, hcoeff_match, mul_comm]
                  · intro a ha b hb heq
                    ext i; cases i using Fin.lastCases with
                    | last => simpa using congrFun (congrArg DFunLike.coe heq) 0
                    | cast h => rw [hD_supp a ha h, hD_supp b hb h]]
                apply Finset.sum_subset
                · intro b hb
                  have hbeq : b = Finsupp.single 0 (b 0) := by
                    apply Finsupp.ext; intro j; rw [Subsingleton.elim j 0]; simp
                  have hne := MvPolynomial.mem_support_iff.mp hb
                  rw [hbeq] at hne
                  have hne_ex : extractLT (D.coeff (Finsupp.single (Fin.last p₁) (b 0))) ≠ 0 := by
                    rwa [hcoeff_match]
                  have hne_D : D.coeff (Finsupp.single (Fin.last p₁) (b 0)) ≠ 0 :=
                    fun h0 => hne_ex (by rw [h0, map_zero])
                  refine Finset.mem_image.mpr ⟨Finsupp.single (Fin.last p₁) (b 0),
                    MvPolynomial.mem_support_iff.mpr hne_D, by simpa using hbeq.symm⟩
                · intro b _ hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
          exact hfin.symm
        change MvPolynomial.eval (pivotPoint wR j0R) (mvHasseDeriv J₂ (pivotFracHom j0R _)) = 0
        have hmap : MvPolynomial.eval (pivotPoint wR j0R) (mvHasseDeriv J₂ (pivotFracHom j0R (MvPolynomial.map (Int.castRingHom ℚ) Vβ))) =
            algebraMap R_TR K_R (MvPolynomial.eval (pivotPointT wR j0R) (mvHasseDeriv J₂ (pivotEquiv j0R (MvPolynomial.map (Int.castRingHom ℚ) Vβ)))) := by
          have h1 : mvHasseDeriv J₂ (pivotFracHom j0R (MvPolynomial.map (Int.castRingHom ℚ) Vβ)) =
              MvPolynomial.map (algebraMap R_TR K_R) (mvHasseDeriv J₂ (pivotEquiv j0R (MvPolynomial.map (Int.castRingHom ℚ) Vβ))) := by
            simp only [pivotFracHom, RingHom.comp_apply, mvHasseDeriv_map]; rfl
          rw [h1, MvPolynomial.eval_map]
          exact (MvPolynomial.hom_eval₂
            (mvHasseDeriv J₂ (pivotEquiv j0R (MvPolynomial.map (Int.castRingHom ℚ) Vβ)))
            (RingHom.id R_TR) (algebraMap R_TR K_R) (pivotPointT wR j0R)).symm
        rw [hmap, hVβ_eval0, map_zero]
      -- Combine via not_hasMvIndexGeK_split_mul
      have hW_not_idx : ¬ hasMvIndexGeK (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) W))
          ξ r' (σ1 + σ2) := by
        rw [hW_eq]
        exact not_hasMvIndexGeK_split_mul W1 W2 ξ r' hW1_not_idx hW2_not_idx
      -- Show hasMvIndexGeK W ξ r' (σ1 + σ2) from hidx and index_sum_lower_bound_allm
      apply hW_not_idx
      intro I hI
      have hW_det : pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) W) =
          (((pivotFracHom j0).comp (MvPolynomial.map (Int.castRingHom ℚ))).mapMatrix M).det := by
        simp [W, RingHom.map_det]
      rw [hW_det, Matrix.det_apply, map_sum, map_sum]
      apply Finset.sum_eq_zero; intro σp _
      rw [Units.smul_def, map_zsmul, map_zsmul, zsmul_eq_mul]
      have hmap_prod : (∏ i : Fin k, (((pivotFracHom j0).comp (MvPolynomial.map (Int.castRingHom ℚ))).mapMatrix M) (σp i) i) =
          ∏ i : Fin k, pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i)) :=
        Finset.prod_congr rfl fun _ _ => rfl
      rw [hmap_prod]
      suffices hprod0 : MvPolynomial.eval ξ
          (mvHasseDeriv I (∏ i : Fin k, pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i)))) = 0 by
        rw [hprod0, mul_zero]
      have hfac_idx : ∀ i : Fin k,
          hasMvIndexGeK (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i))) ξ r
            (max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ))) := by
        intro i J hJ
        have hJ_pos : 0 < max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ)) :=
          lt_of_le_of_lt (mvWeight_nonneg r J) hJ
        have hJ_lt : mvWeight r J < σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ) := by
          have : max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ)) =
              σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ) := by
            rcases max_choice 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ)) with h0 | h1
            · rw [h0] at hJ_pos; exact absurd hJ_pos (lt_irrefl 0)
            · exact h1
          rwa [this] at hJ
        have hγ_wt : mvWeight r (γ (σp i) i) ≤ ω + (i.val : ℝ) / (r (Fin.last p₁) : ℝ) := by
          unfold mvWeight; rw [Fin.sum_univ_castSucc]
          have h1 : ∑ h : Fin p₁, (γ (σp i) i h.castSucc : ℝ) / (r h.castSucc : ℝ) ≤ ω := by
            have hmin_r : ∀ h : Fin p₁, r ⟨p₁ - 1, by omega⟩ ≤ r h.castSucc := by
              intro h
              have hdiff : ∀ d n (hn : n ≤ p₁ - 1), n + d = p₁ - 1 → r ⟨p₁ - 1, by omega⟩ ≤ r ⟨n, by omega⟩ := by
                intro d; induction d with
                | zero => intro n _ hd; have : (⟨n, by omega⟩ : Fin (p₁ + 1)) = ⟨p₁ - 1, by omega⟩ := Fin.ext (by omega); rw [this]
                | succ d ihd =>
                  intro n hn hd
                  have hs := hratio ⟨n, by omega⟩ (by change n + 1 < p₁ + 1; omega)
                  have hle : r ⟨n + 1, by omega⟩ ≤ r ⟨n, by omega⟩ := by
                    exact Nat.cast_le.mp (hs.trans (by
                      have := mul_le_mul_of_nonneg_right hω_le_half (Nat.cast_nonneg (r ⟨n, by omega⟩))
                      linarith))
                  exact (ihd (n + 1) (by omega) (by omega)).trans hle
              exact hdiff (p₁ - 1 - h.val) h.val (by omega) (by omega)
            have hord_sum : ∑ h : Fin p₁, (γ (σp i) i h.castSucc : ℝ) ≤ (r (Fin.last p₁) : ℝ) := by
              have hnat : ∑ h : Fin p₁, γ (σp i) i h.castSucc = mvOrder (α (σp i)) := by
                unfold mvOrder; apply Finset.sum_congr rfl; intro h _
                simp [γ, mapDomain_castSucc_apply', Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)]
              rw [← Nat.cast_sum, hnat]
              exact_mod_cast (hα_ord (σp i)).trans (by omega : (σp i).val ≤ r (Fin.last p₁))
            calc ∑ h : Fin p₁, (γ (σp i) i h.castSucc : ℝ) / (r h.castSucc : ℝ)
                ≤ ∑ h : Fin p₁, (γ (σp i) i h.castSucc : ℝ) / (r ⟨p₁ - 1, by omega⟩ : ℝ) :=
                  Finset.sum_le_sum fun h _ => div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                    (Nat.cast_pos.mpr (hr ⟨p₁ - 1, by omega⟩)) (Nat.cast_le.mpr (hmin_r h))
              _ = (∑ h : Fin p₁, (γ (σp i) i h.castSucc : ℝ)) / (r ⟨p₁ - 1, by omega⟩ : ℝ) := by
                  rw [← Finset.sum_div]
              _ ≤ (r (Fin.last p₁) : ℝ) / (r ⟨p₁ - 1, by omega⟩ : ℝ) :=
                  div_le_div_of_nonneg_right hord_sum (Nat.cast_nonneg _)
              _ ≤ ω := by
                  have hrat := hratio ⟨p₁ - 1, by omega⟩ (by change p₁ - 1 + 1 < p₁ + 1; omega)
                  have heq_last : (⟨p₁ - 1 + 1, by omega⟩ : Fin (p₁ + 1)) = Fin.last p₁ := by
                    ext; change p₁ - 1 + 1 = p₁; omega
                  rw [heq_last] at hrat
                  exact (div_le_iff₀ (Nat.cast_pos.mpr (hr ⟨p₁ - 1, by omega⟩))).mpr hrat
          have h2 : (γ (σp i) i (Fin.last p₁) : ℝ) / (r (Fin.last p₁) : ℝ) ≤
              (i.val : ℝ) / (r (Fin.last p₁) : ℝ) := by
            have hlast : γ (σp i) i (Fin.last p₁) = β i 0 := by simp [γ, mapDomain_castSucc_last']
            rw [hlast]
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            have : β i 0 = mvOrder (β i) := by unfold mvOrder; simp
            rw [this]; exact_mod_cast hβ_ord i
          linarith
        change MvPolynomial.eval ξ (mvHasseDeriv J
          (pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv (pivotIdx j0 (γ (σp i) i)) P)))) = 0
        rw [← blockHasseDeriv_map, pivotFracHom_blockHasseDeriv, mvHasseDeriv_comp,
            MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
        have htot_lt : mvWeight r (J + γ (σp i) i) < σ' := by rw [mvWeight_add]; linarith
        rw [hidx (J + γ (σp i) i) htot_lt, mul_zero]
      have hprod_idx : hasMvIndexGeK
          (∏ i : Fin k, pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i))) ξ r
          (∑ i : Fin k, max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ))) := by
        have haux : ∀ (s : Finset (Fin k)),
            hasMvIndexGeK (∏ i ∈ s, pivotFracHom j0 (MvPolynomial.map (Int.castRingHom ℚ) (M (σp i) i))) ξ r
              (∑ i ∈ s, max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ))) := by
          intro s; induction s using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Finset.sum_empty]
            intro J hJ; exact absurd hJ (not_lt_of_ge (mvWeight_nonneg r J))
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            exact hasMvIndexGeK_mul (hfac_idx a) ih
        exact haux Finset.univ
      have hsum_ge : (k : ℝ) * (σ1 + σ2) ≤
          ∑ i : Fin k, max 0 (σ' - ω - (i.val : ℝ) / (r (Fin.last p₁) : ℝ)) := by
        have hlb := index_sum_lower_bound_allm hk_pos (hr (Fin.last p₁)) hk_le
          (α := σ' - ω) (by linarith) (by linarith)
        rw [Fin.sum_univ_eq_sum_range (fun l => max (0 : ℝ) (σ' - ω - (l : ℝ) / (r (Fin.last p₁) : ℝ))) k]
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (k : ℝ) * ((σ' - ω) ^ 2 / 4) ≤
            ∑ l ∈ Finset.range k, max (0 : ℝ) (σ' - ω - (l : ℝ) / (r (Fin.last p₁) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlb hk_pos_r.le; field_simp at this; linarith
        have h2 : σ1 + σ2 ≤ (σ' - ω) ^ 2 / 4 := by
          change σ' ^ 2 / 32 + σ' ^ 2 / 32 ≤ (σ' - ω) ^ 2 / 4
          have : σ' / 2 ≤ σ' - ω := by linarith
          nlinarith
        exact (mul_le_mul_of_nonneg_left h2 hk_pos_r.le).trans h1
      have hI_wt_r : mvWeight r I < (k : ℝ) * (σ1 + σ2) := by
        have : mvWeight r' I = mvWeight r I / (k : ℝ) := by
          unfold mvWeight; rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro h _; simp [r']; ring
        rw [this] at hI
        have := (div_lt_iff₀ (Nat.cast_pos.mpr hk_pos)).mp hI
        linarith
      exact hprod_idx I (lt_of_lt_of_le hI_wt_r hsum_ge)

end Schmidt

end ExactOrderAlgebraic
