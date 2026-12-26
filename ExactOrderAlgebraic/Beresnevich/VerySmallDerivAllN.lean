import ExactOrderAlgebraic.Beresnevich.VerySmallDerivGeneral
import ExactOrderAlgebraic.Beresnevich.Gelfond
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Very Small Derivative Measure Bound (General `n ≥ 2` Infrastructure & Unconditional `n = 2`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.VerySmallDerivGeneral` (whose
`.olean` is built) and proves:

1. **`measure_very_small_deriv_all_n_two`**: the exact target theorem signature specialized to
   `n = 2`, unconditional (no irreducibility or exact-degree restriction).
2. **`measure_very_small_deriv_deg_le_one`**: for **all** `n ≥ 2`, the contribution of all
   nonzero polynomials of degree `≤ 1` to the very-small-derivative set is at most `η` for all
   sufficiently large `Q`.
3. **General `n ≥ 2` algebraic & analytic lemmas** for the Bernik (1989) / Beresnevich (1999)
   Proposition 2 proof:
   - `exists_prim_factor_of_bounded`: content reduction `P = C c * P₀` with `0 < c ≤ Q`,
     `P₀.IsPrimitive`, `polyHeight P₀ ≤ Q`, `|evalR P₀ x| ≤ ε / c`, `|derivR P₀ x| < m₀ / c`.
   - `one_le_abs_resultant_of_prim_irred_not_assoc`: for any two primitive irreducible
     polynomials `P, R ∈ ℤ[X]` of positive degree that are not associates,
     `1 ≤ |Polynomial.resultant P R|`.
   - `exists_close_complex_root`: for any nonzero `P ∈ ℤ[X]` of degree `d ≥ 1` and `x : ℝ`,
     there exists a complex root `α` of `P` with
     `‖(x : ℂ) - α‖ ^ d ≤ |evalR P x| / |(P.leadingCoeff : ℝ)|`.
   - `norm_deriv_at_close_root_le`: Taylor bound on `‖aeval α P'‖` in terms of `|derivR P x|`,
     `polyHeight P`, and `‖(x : ℂ) - α‖`.

## Status for `n ≥ 3`
The general `n ≥ 3` measure bound (`measure_very_small_deriv_all_n` for arbitrary `n ≥ 3`)
requires the full Sprindžuk essential/inessential domain decomposition (Bernik 1989 /
Beresnevich 1999 Proposition 2), which is not yet closed in this module.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Exact target theorem for `n = 2` (unconditional) -/

/-- Unconditional `n = 2` instance of the `measure_very_small_deriv_all_n` target signature. -/
theorem measure_very_small_deriv_all_n_two
    (a b : ℝ) (_ha : 0 ≤ a) (hab : a < b) (_hb : b ≤ 1)
    (Cε m₀ : ℝ) (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal ((b - a) / 8) :=
  measure_very_small_deriv_two_full hab hCε hm₀

/-! ### 2. Degree `≤ 1` bound for all `n ≥ 2` -/

/-- For all `n ≥ 2`, the measure of `{x ∈ [a, b] | ∃ P ∈ (boundedPolys n Q).erase 0,
deg P ≤ 1 ∧ |evalR P x| ≤ Cε * Q⁻¹ ^ n ∧ |derivR P x| < m₀}` is at most `η` for all sufficiently
large `Q`. -/
theorem measure_very_small_deriv_deg_le_one (n : ℕ) (hn : 2 ≤ n)
    {a b Cε m₀ η : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.natDegree ≤ 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal η := by
  obtain ⟨Q₀, h0⟩ := measure_very_small_deriv_deg_zero n (by omega) (a := a) (b := b) (m₀ := m₀) hCε
  obtain ⟨Q₁, h1⟩ := measure_very_small_deriv_deg_one n hn hab hCε hm₀ hη
  refine ⟨max Q₀ Q₁, fun Q hQ => ?_⟩
  have hQ₀ : Q₀ ≤ Q := (le_max_left _ _).trans hQ
  have hQ₁ : Q₁ ≤ Q := (le_max_right _ _).trans hQ
  let E0 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.natDegree = 0 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  let E1 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.natDegree = 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.natDegree ≤ 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ⊆ E0 ∪ E1 := by
    intro x ⟨hx, P, hP, hdeg, hPx, hPdx⟩
    have hd : P.natDegree = 0 ∨ P.natDegree = 1 := by omega
    rcases hd with h | h
    · exact Or.inl ⟨hx, P, hP, h, hPx, hPdx⟩
    · exact Or.inr ⟨hx, P, hP, h, hPx, hPdx⟩
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.natDegree ≤ 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
      ≤ volume (E0 ∪ E1) := measure_mono hsub
    _ ≤ volume E0 + volume E1 := measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal η := add_le_add (h0 Q hQ₀).le (h1 Q hQ₁)
    _ = ENNReal.ofReal η := zero_add _

/-! ### 3. Content reduction for all `n ≥ 1` -/

/-- Every nonzero polynomial `P ∈ boundedPolys n Q` factors as `P = C c * P₀` with `0 < c ≤ Q`,
`P₀` primitive of the same degree and height `≤ Q`, and scaled value/derivative bounds at `x`. -/
lemma exists_prim_factor_of_bounded {n Q : ℕ} {P : ℤ[X]} {x ε m₀ : ℝ}
    (hP : P ∈ (boundedPolys n Q).erase 0)
    (hPx : |evalR P x| ≤ ε) (hPdx : |derivR P x| < m₀) :
    ∃ (c : ℤ) (P₀ : ℤ[X]),
      P = Polynomial.C c * P₀ ∧
      0 < c ∧
      c.natAbs ≤ Q ∧
      P₀.IsPrimitive ∧
      P₀ ≠ 0 ∧
      P₀.natDegree = P.natDegree ∧
      polyHeight P₀ ≤ Q ∧
      |evalR P₀ x| ≤ ε / (c : ℝ) ∧
      |derivR P₀ x| < m₀ / (c : ℝ) := by
  have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
  have hPh : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  let c₀ : ℤ := P.content
  let P₁ : ℤ[X] := P.primPart
  have hP_eq₀ : P = Polynomial.C c₀ * P₁ := Polynomial.eq_C_content_mul_primPart P
  have hc₀_ne : c₀ ≠ 0 := fun h0 => hP0 (by rw [hP_eq₀, h0, map_zero, zero_mul])
  obtain ⟨c, P₀, hP_eq, hc_pos, hP₀_prim⟩ :
      ∃ (c : ℤ) (P₀ : ℤ[X]), P = Polynomial.C c * P₀ ∧ 0 < c ∧ P₀.IsPrimitive := by
    by_cases hpos : 0 < c₀
    · exact ⟨c₀, P₁, hP_eq₀, hpos, Polynomial.isPrimitive_primPart P⟩
    · refine ⟨-c₀, -P₁, by simp [hP_eq₀], by omega, ?_⟩
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      exact (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp (Polynomial.isPrimitive_primPart P)) r
        (by simpa using dvd_neg.mpr hr)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hP₀_ne : P₀ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hP_eq; exact hP0 hP_eq
  have hP₀_deg : P₀.natDegree = P.natDegree := by
    have hd := congr_arg Polynomial.natDegree hP_eq
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc_ne) hP₀_ne,
      Polynomial.natDegree_C, zero_add] at hd
    exact hd.symm
  have hP₀_h : polyHeight P₀ ≤ Q := by
    rw [polyHeight_le_iff]; intro j
    have hcoeff : P.coeff j = c * P₀.coeff j := by rw [hP_eq, Polynomial.coeff_C_mul]
    have hle := coeff_natAbs_le_polyHeight P j
    rw [hcoeff, Int.natAbs_mul] at hle
    have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc_ne
    calc (P₀.coeff j).natAbs = 1 * (P₀.coeff j).natAbs := by ring
      _ ≤ c.natAbs * (P₀.coeff j).natAbs := Nat.mul_le_mul_right _ hc1
      _ ≤ polyHeight P := hle
      _ ≤ Q := hPh
  have hc_le_Q : c.natAbs ≤ Q := by
    have hlead_ne : P₀.coeff P₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
    have hcoeff : P.coeff P₀.natDegree = c * P₀.coeff P₀.natDegree := by
      rw [hP_eq, Polynomial.coeff_C_mul]
    have hle := coeff_natAbs_le_polyHeight P P₀.natDegree
    rw [hcoeff, Int.natAbs_mul] at hle
    have h1 : 1 ≤ (P₀.coeff P₀.natDegree).natAbs := Int.natAbs_pos.mpr hlead_ne
    calc c.natAbs = c.natAbs * 1 := by ring
      _ ≤ c.natAbs * (P₀.coeff P₀.natDegree).natAbs := Nat.mul_le_mul_left _ h1
      _ ≤ polyHeight P := hle
      _ ≤ Q := hPh
  have hP₀_ev : |evalR P₀ x| ≤ ε / (c : ℝ) := by
    have : evalR P x = (c : ℝ) * evalR P₀ x := by
      rw [hP_eq]; simp [evalR, Polynomial.eval_mul]
    rw [this, abs_mul, abs_of_pos hcR_pos] at hPx
    exact (le_div_iff₀' hcR_pos).mpr hPx
  have hP₀_dv : |derivR P₀ x| < m₀ / (c : ℝ) := by
    have : derivR P x = (c : ℝ) * derivR P₀ x := by
      rw [hP_eq]; simp [derivR, Polynomial.eval_mul]
    rw [this, abs_mul, abs_of_pos hcR_pos] at hPdx
    exact (lt_div_iff₀' hcR_pos).mpr hPdx
  exact ⟨c, P₀, hP_eq, hc_pos, hc_le_Q, hP₀_prim, hP₀_ne, hP₀_deg, hP₀_h, hP₀_ev, hP₀_dv⟩

/-! ### 4. Resultant lower bound for distinct primitive irreducible polynomials -/

/-- If `P, R ∈ ℤ[X]` are primitive and irreducible of positive degree and are not associates,
then their resultant is a nonzero integer, hence `1 ≤ |Polynomial.resultant P R|`. -/
lemma one_le_abs_resultant_of_prim_irred_not_assoc {P R : ℤ[X]}
    (hP_prim : P.IsPrimitive) (hR_prim : R.IsPrimitive)
    (hP_irr : Irreducible P) (hR_irr : Irreducible R)
    (_hP_deg : 0 < P.natDegree) (_hR_deg : 0 < R.natDegree)
    (hnot_assoc : ¬ Associated P R) :
    1 ≤ |Polynomial.resultant P R| := by
  have hne : Polynomial.resultant P R ≠ 0 := by
    let Pq : ℚ[X] := P.map (Int.castRingHom ℚ)
    let Rq : ℚ[X] := R.map (Int.castRingHom ℚ)
    have hP0 : P ≠ 0 := hP_irr.ne_zero
    have hR0 : R ≠ 0 := hR_irr.ne_zero
    have hPq_deg : Pq.natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
    have hRq_deg : Rq.natDegree = R.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective R
    have hPq_irr : Irreducible Pq :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_prim).mp hP_irr
    have hRq_irr : Irreducible Rq :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hR_prim).mp hR_irr
    have hres_cast : ((Polynomial.resultant P R : ℤ) : ℚ) = Polynomial.resultant Pq Rq := by
      have h := Polynomial.resultant_map_map (f := P) (g := R) (m := P.natDegree) (n := R.natDegree)
        (Int.castRingHom ℚ)
      simp [Pq, Rq, hPq_deg, hRq_deg]
    intro h0
    have hres_q0 : Polynomial.resultant Pq Rq = 0 := by rw [← hres_cast, h0]; simp
    have hncop : ¬ IsCoprime Pq Rq := (Polynomial.resultant_eq_zero_iff.mp hres_q0).2
    -- Two irreducible polynomials over `ℚ` that are not coprime must be associates over `ℚ`.
    have h_assoc_q : Associated Pq Rq := by
      let g : ℚ[X] := EuclideanDomain.gcd Pq Rq
      have hg_P : g ∣ Pq := EuclideanDomain.gcd_dvd_left Pq Rq
      have hg_R : g ∣ Rq := EuclideanDomain.gcd_dvd_right Pq Rq
      have hg_nu : ¬ IsUnit g := fun hgu => hncop <| by
        rcases hgu with ⟨gu, hgu_eq⟩
        have hbez : g = Pq * EuclideanDomain.gcdA Pq Rq + Rq * EuclideanDomain.gcdB Pq Rq :=
          EuclideanDomain.gcd_eq_gcd_ab Pq Rq
        refine ⟨EuclideanDomain.gcdA Pq Rq * (gu⁻¹ : ℚ[X]ˣ),
                EuclideanDomain.gcdB Pq Rq * (gu⁻¹ : ℚ[X]ˣ), ?_⟩
        calc EuclideanDomain.gcdA Pq Rq * (gu⁻¹ : ℚ[X]ˣ) * Pq +
              EuclideanDomain.gcdB Pq Rq * (gu⁻¹ : ℚ[X]ˣ) * Rq
            = (Pq * EuclideanDomain.gcdA Pq Rq + Rq * EuclideanDomain.gcdB Pq Rq) *
                (gu⁻¹ : ℚ[X]ˣ) := by ring
          _ = g * (gu⁻¹ : ℚ[X]ˣ) := by rw [← hbez]
          _ = (gu : ℚ[X]) * (gu⁻¹ : ℚ[X]ˣ) := by rw [← hgu_eq]
          _ = 1 := by simp
      rcases hg_P with ⟨u, hu⟩
      have hu_u : IsUnit u := (hPq_irr.isUnit_or_isUnit hu).resolve_left hg_nu
      rcases hg_R with ⟨v, hv⟩
      have hv_u : IsUnit v := (hRq_irr.isUnit_or_isUnit hv).resolve_left hg_nu
      have h1 : Associated g Pq := ⟨hu_u.unit, by simpa using hu.symm⟩
      have h2 : Associated g Rq := ⟨hv_u.unit, by simpa using hv.symm⟩
      exact h1.symm.trans h2
    -- Two associated primitive polynomials over `ℤ` (after mapping to `ℚ`) are associated over `ℤ`.
    rcases h_assoc_q with ⟨w, hw⟩
    have hw_deg : (w : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit w.isUnit
    have hP_dvd_R : P ∣ R := by
      have hw_c : (w : ℚ[X]) = Polynomial.C ((w : ℚ[X]).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hw_deg
      let q0 : ℚ := (w : ℚ[X]).coeff 0
      have hq0_ne : q0 ≠ 0 := fun h0 => by
        have hw0 : (w : ℚ[X]) = 0 := by
          rw [hw_c]; change Polynomial.C q0 = 0; rw [h0, map_zero]
        exact w.ne_zero hw0
      let a : ℤ := q0.num
      let b : ℤ := q0.den
      have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast q0.pos
      have hab_eq : (b : ℚ) * q0 = (a : ℚ) := by
        have hden_ne : (q0.den : ℚ) ≠ 0 := by exact_mod_cast q0.pos.ne'
        have hdef : q0 = (q0.num : ℚ) / (q0.den : ℚ) := (Rat.num_div_den q0).symm
        dsimp [a, b]
        conv_lhs => rhs; rw [hdef]
        rw [Int.cast_natCast]
        field_simp [hden_ne]
      have hmul_eq : Polynomial.C b * R = Polynomial.C a * P := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        have h1 : (Polynomial.C b * R).map (Int.castRingHom ℚ) = Polynomial.C (b : ℚ) * Rq := by
          simp [Rq]
        have h2 : (Polynomial.C a * P).map (Int.castRingHom ℚ) = Polynomial.C (a : ℚ) * Pq := by
          simp [Pq]
        rw [h1, h2, ← hw, hw_c]
        rw [show Polynomial.C (b : ℚ) * (Pq * Polynomial.C q0) =
          Polynomial.C ((b : ℚ) * q0) * Pq by rw [map_mul]; ring, hab_eq]
      have hcop_ab : IsCoprime a b := by
        have hg1 : Int.gcd a b = 1 := q0.reduced
        exact Int.isCoprime_iff_gcd_eq_one.mpr hg1
      have ha_dvd_R : Polynomial.C a ∣ R := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro j
        have hc : b * R.coeff j = a * P.coeff j := by
          have := congr_arg (fun f : ℤ[X] => f.coeff j) hmul_eq
          simpa [Polynomial.coeff_C_mul] using this
        have hd : a ∣ b * R.coeff j := ⟨P.coeff j, hc⟩
        exact hcop_ab.dvd_of_dvd_mul_left hd
      have hb_dvd_P : Polynomial.C b ∣ P := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro j
        have hc : b * R.coeff j = a * P.coeff j := by
          have := congr_arg (fun f : ℤ[X] => f.coeff j) hmul_eq
          simpa [Polynomial.coeff_C_mul] using this
        have hd : b ∣ a * P.coeff j := ⟨R.coeff j, hc.symm⟩
        exact hcop_ab.symm.dvd_of_dvd_mul_left hd
      have ha_u : IsUnit a :=
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hR_prim) a ha_dvd_R
      have hb_u : IsUnit b :=
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP_prim) b hb_dvd_P
      have h_ab : a = b ∨ a = -b := by
        have ha1 : a = 1 ∨ a = -1 := Int.isUnit_iff.mp ha_u
        have hb1 : b = 1 ∨ b = -1 := Int.isUnit_iff.mp hb_u
        omega
      rcases h_ab with h | h
      · refine ⟨1, ?_⟩
        rw [h] at hmul_eq
        have hRP : R = P := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hb_pos.ne') hmul_eq
        simp [hRP]
      · refine ⟨-1, ?_⟩
        rw [h] at hmul_eq
        have : Polynomial.C b * R = Polynomial.C b * (-P) := by simpa [map_neg] using hmul_eq
        have hRP : R = -P := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hb_pos.ne') this
        simp [hRP]
    rcases hP_dvd_R with ⟨U, hU⟩
    have hU_u : IsUnit U := (hR_irr.isUnit_or_isUnit hU).resolve_left hP_irr.not_isUnit
    exact hnot_assoc ⟨hU_u.unit, by simpa using hU.symm⟩
  exact Int.one_le_abs hne

/-! ### 5. Closest complex root & derivative at the closest root (all `n ≥ 1`) -/

/-- For any nonzero `P ∈ ℤ[X]` of degree `d ≥ 1` and any `x : ℝ`, there exists a complex root
`α` of `P` such that `‖(x : ℂ) - α‖ ^ d ≤ |evalR P x| / |(P.leadingCoeff : ℝ)|`. -/
lemma exists_close_complex_root {P : ℤ[X]} (hP : P ≠ 0) (hdeg : 1 ≤ P.natDegree) (x : ℝ) :
    ∃ α : ℂ, Polynomial.aeval α P = 0 ∧
      ‖(x : ℂ) - α‖ ^ P.natDegree ≤ |evalR P x| / |(P.leadingCoeff : ℝ)| := by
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
  obtain ⟨α, hα_mem, hα_min⟩ :=
    Finset.exists_min_image Pc.roots.toFinset (fun β : ℂ => ‖(x : ℂ) - β‖)
      (by
        rcases Multiset.exists_mem_of_ne_zero hne_roots with ⟨β, hβ⟩
        exact ⟨β, Multiset.mem_toFinset.mpr hβ⟩)
  have hα_root : Polynomial.aeval α P = 0 := by
    have h1 : Pc.eval α = 0 := (Polynomial.mem_roots hPc_ne).mp (Multiset.mem_toFinset.mp hα_mem)
    simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using h1
  have hlc_ne : (P.leadingCoeff : ℝ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP
  have hprod_eq : Pc.eval (x : ℂ) = Pc.leadingCoeff * (Pc.roots.map (fun β => (x : ℂ) - β)).prod := by
    have hfac := hsplits.eq_prod_roots
    conv_lhs => rw [hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
    intro s
    refine Multiset.induction_on s (by simp) fun a t ih => ?_
    simp [ih]
  have hnorm_prod : ‖Pc.eval (x : ℂ)‖ =
      |(P.leadingCoeff : ℝ)| * (Pc.roots.map (fun β => ‖(x : ℂ) - β‖)).prod := by
    rw [hprod_eq, norm_mul, hnorm_mprod, Multiset.map_map]
    congr 1
    have hlc : Pc.leadingCoeff = ((P.leadingCoeff : ℝ) : ℂ) := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; simp
    rw [hlc, Complex.norm_real, Real.norm_eq_abs]
  have heval_norm : ‖Pc.eval (x : ℂ)‖ = |evalR P x| := by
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
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have hpow_le : ‖(x : ℂ) - α‖ ^ P.natDegree ≤ (Pc.roots.map (fun β => ‖(x : ℂ) - β‖)).prod := by
    rw [← hcard]
    have hgen : ∀ s : Multiset ℂ, (∀ β ∈ s, ‖(x : ℂ) - α‖ ≤ ‖(x : ℂ) - β‖) →
        ‖(x : ℂ) - α‖ ^ s.card ≤ (s.map (fun β => ‖(x : ℂ) - β‖)).prod := by
      intro s
      refine Multiset.induction_on s (by simp) fun β t ih hle => ?_
      simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
      have h1 : ‖(x : ℂ) - α‖ ≤ ‖(x : ℂ) - β‖ := hle β (Multiset.mem_cons_self β t)
      have h2 : ‖(x : ℂ) - α‖ ^ t.card ≤ (t.map (fun β => ‖(x : ℂ) - β‖)).prod :=
        ih fun γ hγ => hle γ (Multiset.mem_cons_of_mem hγ)
      exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    exact hgen Pc.roots fun β hβ => hα_min β (Multiset.mem_toFinset.mpr hβ)
  refine ⟨α, hα_root, ?_⟩
  rw [le_div_iff₀' (abs_pos.mpr hlc_ne)]
  calc |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α‖ ^ P.natDegree
      ≤ |(P.leadingCoeff : ℝ)| * (Pc.roots.map (fun β => ‖(x : ℂ) - β‖)).prod :=
        mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    _ = ‖Pc.eval (x : ℂ)‖ := hnorm_prod.symm
    _ = |evalR P x| := heval_norm

/-- Upper bound on `‖Polynomial.aeval α (Polynomial.derivative P)‖` at a complex point `α`
close to `x`, in terms of `|derivR P x|`, the degree `n`, the height `H`, and `‖(x : ℂ) - α‖`. -/
lemma norm_deriv_at_close_root_le {P : ℤ[X]} {n H : ℕ} {x r : ℝ} {α : ℂ}
    (hdeg : P.natDegree ≤ n) (hH : polyHeight P ≤ H)
    (hx_abs : |x| ≤ 1) (hdist : ‖(x : ℂ) - α‖ ≤ r) (hr_le : r ≤ 1) :
    ‖Polynomial.aeval α (Polynomial.derivative P)‖ ≤
      |derivR P x| + (n : ℝ) ^ 4 * (2 : ℝ) ^ n * (H : ℝ) * r := by
  let Q : ℂ[X] := (Polynomial.derivative P).map (Int.castRingHom ℂ)
  have hQ_eval_x : Q.eval (x : ℂ) = ((derivR P x : ℝ) : ℂ) := by
    have h2 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (Polynomial.derivative P)
    have h3 : Polynomial.aeval x (Polynomial.derivative P) = derivR P x := by
      rw [Polynomial.aeval_def, derivR, Polynomial.eval_map]; rfl
    have h4 : Polynomial.aeval (x : ℂ) (Polynomial.derivative P) = Q.eval (x : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [← h4]
    change Polynomial.aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) x) (Polynomial.derivative P) = _
    rw [h2, h3]; rfl
  have hQ_eval_a : Q.eval α = Polynomial.aeval α (Polynomial.derivative P) := by
    rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
  have hdiff : Q.eval α - Q.eval (x : ℂ) =
      ∑ j ∈ Finset.range n, (Q.coeff j) * (α ^ j - (x : ℂ) ^ j) := by
    have hQdeg : Q.natDegree ≤ n - 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      exact (Polynomial.natDegree_derivative_le P).trans (by omega)
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    have hsum_eq : ∀ z : ℂ, ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * z ^ j =
        ∑ j ∈ Finset.range n, Q.coeff j * z ^ j := fun z => by
      by_cases hn0 : n = 0
      · subst hn0
        have hP0 : P.natDegree = 0 := Nat.le_zero.mp hdeg
        have hQ0 : Q = 0 := by
          dsimp [Q]
          rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, Polynomial.derivative_C, Polynomial.map_zero]
        simp [hQ0]
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj; simp only [Finset.mem_range, not_lt] at hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [hsum_eq α, hsum_eq (x : ℂ), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hα_norm : ‖α‖ ≤ 2 := by
    have htri : ‖α‖ ≤ ‖(x : ℂ)‖ + ‖α - (x : ℂ)‖ := by
      simpa using norm_add_le (x : ℂ) (α - (x : ℂ))
    have hx_n : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hx_abs
    have hdx_n : ‖α - (x : ℂ)‖ ≤ r := by rwa [norm_sub_rev]
    linarith
  have hpow_diff : ∀ j : ℕ, ‖α ^ j - (x : ℂ) ^ j‖ ≤ (j : ℝ) * (2 : ℝ) ^ j * r := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      have hsplit : α ^ (k + 1) - (x : ℂ) ^ (k + 1) =
          α * (α ^ k - (x : ℂ) ^ k) + (α - (x : ℂ)) * (x : ℂ) ^ k := by ring
      have hx_n : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hx_abs
      have hdx_n : ‖α - (x : ℂ)‖ ≤ r := by rwa [norm_sub_rev]
      calc ‖α ^ (k + 1) - (x : ℂ) ^ (k + 1)‖
          ≤ ‖α * (α ^ k - (x : ℂ) ^ k)‖ + ‖(α - (x : ℂ)) * (x : ℂ) ^ k‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ = ‖α‖ * ‖α ^ k - (x : ℂ) ^ k‖ + ‖α - (x : ℂ)‖ * ‖(x : ℂ)‖ ^ k := by
            simp [norm_pow]
        _ ≤ 2 * ((k : ℝ) * (2 : ℝ) ^ k * r) + r * 1 := by
            have h1 : ‖(x : ℂ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hx_n
            have hr_nn : 0 ≤ r := (norm_nonneg _).trans hdist
            gcongr
        _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * r := by
            have hr_nn : 0 ≤ r := (norm_nonneg _).trans hdist
            have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have hcoef : 2 * (k : ℝ) * (2 : ℝ) ^ k + 1 ≤ ((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k) := by
              nlinarith
            push_cast; rw [pow_succ']
            calc 2 * ((k : ℝ) * (2 : ℝ) ^ k * r) + r * 1
                = (2 * (k : ℝ) * (2 : ℝ) ^ k + 1) * r := by ring
              _ ≤ ((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k) * r :=
                  mul_le_mul_of_nonneg_right hcoef hr_nn
  have hsum_le : ‖Q.eval α - Q.eval (x : ℂ)‖ ≤ (n : ℝ) ^ 4 * (2 : ℝ) ^ n * (H : ℝ) * r := by
    rw [hdiff]
    calc ‖∑ j ∈ Finset.range n, Q.coeff j * (α ^ j - (x : ℂ) ^ j)‖
        ≤ ∑ j ∈ Finset.range n, ‖Q.coeff j‖ * ‖α ^ j - (x : ℂ) ^ j‖ :=
          (norm_sum_le _ _).trans (by simp)
      _ ≤ ∑ j ∈ Finset.range n, ((n : ℝ) * (H : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ n * r) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjn : j ≤ n := (Finset.mem_range.mp hj).le
          have hcoeff : ‖Q.coeff j‖ ≤ (n : ℝ) * (H : ℝ) := by
            have hc : Q.coeff j = (((P.coeff (j + 1) * ((j + 1 : ℕ) : ℤ)) : ℤ) : ℂ) := by
              simp [Q, Polynomial.coeff_derivative]
            rw [hc, Complex.norm_intCast]
            have h1 : (P.coeff (j + 1)).natAbs ≤ H := (polyHeight_le_iff P H).mp hH (j + 1)
            have h2 : j + 1 ≤ n := Finset.mem_range.mp hj
            calc (|(P.coeff (j + 1) * ((j + 1 : ℕ) : ℤ) : ℤ)| : ℝ)
                = ((P.coeff (j + 1)).natAbs : ℝ) * ((j + 1 : ℕ) : ℝ) := by
                  rw [Int.cast_mul, abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs]
                  simp [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)]
              _ ≤ (H : ℝ) * (n : ℝ) := by gcongr
              _ = (n : ℝ) * (H : ℝ) := mul_comm _ _
          have hpd : ‖α ^ j - (x : ℂ) ^ j‖ ≤ (n : ℝ) * (2 : ℝ) ^ n * r := by
            refine (hpow_diff j).trans ?_
            have hr_nn : 0 ≤ r := (norm_nonneg _).trans hdist
            have h2p : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hjn
            gcongr
          gcongr
      _ = (n : ℝ) * (((n : ℝ) * (H : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ n * r)) := by simp
      _ ≤ (n : ℝ) ^ 4 * (2 : ℝ) ^ n * (H : ℝ) * r := by
          have hr_nn : 0 ≤ r := (norm_nonneg _).trans hdist
          have h1n : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
            by_cases hn0 : n = 0
            · subst hn0; simp
            · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
              calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := by ring
                _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := by gcongr
                _ = (n : ℝ) ^ 4 := by ring
          calc (n : ℝ) * (((n : ℝ) * (H : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ n * r))
              = (n : ℝ) ^ 3 * ((2 : ℝ) ^ n * (H : ℝ) * r) := by ring
            _ ≤ (n : ℝ) ^ 4 * ((2 : ℝ) ^ n * (H : ℝ) * r) := by gcongr
            _ = (n : ℝ) ^ 4 * (2 : ℝ) ^ n * (H : ℝ) * r := by ring
  have htri : ‖Q.eval α‖ ≤ ‖Q.eval (x : ℂ)‖ + ‖Q.eval α - Q.eval (x : ℂ)‖ := by
    simpa using norm_add_le (Q.eval (x : ℂ)) (Q.eval α - Q.eval (x : ℂ))
  rw [hQ_eval_a, hQ_eval_x, Complex.norm_real, Real.norm_eq_abs] at htri
  have hsum_le' : ‖Polynomial.aeval α (Polynomial.derivative P) - ↑(derivR P x)‖ ≤
      (n : ℝ) ^ 4 * (2 : ℝ) ^ n * (H : ℝ) * r := by
    rwa [hQ_eval_a, hQ_eval_x] at hsum_le
  linarith

end ExactOrderAlgebraic.Beresnevich
