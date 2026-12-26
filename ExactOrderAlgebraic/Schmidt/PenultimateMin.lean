import ExactOrderAlgebraic.Schmidt.SubspaceTheorem
import ExactOrderAlgebraic.Schmidt.IndexTheorem
import ExactOrderAlgebraic.Schmidt.SubspaceReduction
import ExactOrderAlgebraic.Schmidt.DefsAndReduction
import ExactOrderAlgebraic.Schmidt.SiegelLemma
import ExactOrderAlgebraic.Schmidt.GeometryOfNumbers
import ExactOrderAlgebraic.Schmidt.MinkowskiSecond
import ExactOrderAlgebraic.Schmidt.RothsLemma
import ExactOrderAlgebraic.Schmidt.RothsLemmaFull

/-!
# Auxiliary Polynomial Over Number Fields, Roth Contradiction, and Penultimate Minimum Dichotomy
(Schmidt 1980, Ch. VI, §§7–11)

Builds directly on the prebuilt Schmidt `.olean`s:
1. **`exists_aux_poly_of_alg_equations`**: constructs a nonzero integer multivariate
   polynomial `P : MvPolynomial (Fin r) ℤ` supported on prescribed monomials `E`
   satisfying any finite family of linear equations over `K = ℚ(α)` (using
   `IndexTheorem.exists_finite_rat_basis_of_algebraic_entries`, clearing denominators,
   and invoking `siegel_lemma_int_of_bound`).
2. **`hasMvIndexGe_of_abs_eval_lt_one`**: bridges `IndexTheorem.eval_mvHasseDeriv_eq_zero_of_abs_lt_one`
   to `RothsLemma.hasMvIndexGe` over `ℚ`.
3. **`exists_small_weight_hasse_ne_zero_of_roths`**: packages `RothsLemmaFull.roths_lemma`
   into the exact contradiction form used by Schmidt's Index Theorem.
4. **`exists_orthogonal_normal_of_small_dual_min`** and **`penultimate_min_dichotomy`**:
   uses `MinkowskiSecond.succMin_attained`, `SubspaceTheorem.orth_of_small_dual_pairing`,
   and `SubspaceTheorem.mahler_dual_first_min_bounds` to prove the exact dichotomy:
   for any `x ∈ ℤ^m` inside `Q^{-δ} • Π(M, A)`, either `x` is orthogonal to a nonzero
   dual-minimum vector `w` with `|(M* *ᵥ w) i| < (Q^δ / m) * (A i)⁻¹`, or
   `succMin M A ⟨m - 1, _⟩ ≤ m * m! * Q^{-δ}`.
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Number-field auxiliary polynomial via `ℚ`-basis and denominator clearing -/

/-- **Auxiliary polynomial over a finite `ℚ`-algebraic extension**:
Given a finite family of `ℚ`-algebraic reals `α : ι → ℝ`, `K = ℚ(α)` of dimension `D`,
`s` monomials `E : Fin s → (Fin r →₀ ℕ)`, and `q` linear equations
`eqs : Fin q → Fin s → K` with `0 < D * q < s`, there exists a nonzero integer
polynomial `P : MvPolynomial (Fin r) ℤ` supported on `E` satisfying
`∑ j : Fin s, (eqs i j : ℝ) * (P.coeff (E j) : ℝ) = 0` for every `i : Fin q`. -/
theorem exists_aux_poly_of_alg_equations {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, IsAlgebraic ℚ (α i))
    {r s q : ℕ} (hq : 0 < q)
    (E : Fin s → (Fin r →₀ ℕ)) (hE_inj : Function.Injective E)
    (eqs : Fin q → Fin s → Algebra.adjoin ℚ (Set.range α))
    (hdim : Module.finrank ℚ (Algebra.adjoin ℚ (Set.range α)) * q < s) :
    ∃ P : MvPolynomial (Fin r) ℤ,
      P ≠ 0 ∧
      (∀ β ∈ P.support, β ∈ Set.range E) ∧
      ∀ i : Fin q, ∑ j : Fin s, (eqs i j : ℝ) * (P.coeff (E j) : ℝ) = 0 := by
  classical
  obtain ⟨D, hD_pos, b, _⟩ := exists_finite_rat_basis_of_algebraic_entries α hα
  have hD_eq : D = Module.finrank ℚ (Algebra.adjoin ℚ (Set.range α)) := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  have hDq_pos : 0 < D * q := Nat.mul_pos hD_pos hq
  have hDq_lt : D * q < s := hD_eq ▸ hdim
  -- Rational matrix of coordinates in basis `b`
  let e : Fin (D * q) ≃ Fin D × Fin q := finProdFinEquiv.symm
  let Aq : Matrix (Fin (D * q)) (Fin s) ℚ := fun t j =>
    let p := e t
    b.repr (eqs p.2 j) p.1
  -- Clear denominators with common `lcm`
  let den : ℕ := Finset.univ.lcm fun p : Fin (D * q) × Fin s => (Aq p.1 p.2).den
  have hden_pos : 0 < den := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, _, hp⟩ := h0
    exact (Aq p.1 p.2).den_nz hp
  let Az : Matrix (Fin (D * q)) (Fin s) ℤ := fun t j => ((den : ℚ) * Aq t j).num
  have hAz_cast : ∀ t j, (Az t j : ℚ) = (den : ℚ) * Aq t j := by
    intro t j
    have hdvd : (Aq t j).den ∣ den := Finset.dvd_lcm (Finset.mem_univ (t, j))
    have hmul : (den : ℚ) * Aq t j =
        (((den / (Aq t j).den : ℕ) * (Aq t j).num : ℤ) : ℚ) := by
      have hdiv : (den : ℚ) = ((den / (Aq t j).den : ℕ) : ℚ) * ((Aq t j).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      calc (den : ℚ) * Aq t j
          = ((den / (Aq t j).den : ℕ) : ℚ) * (((Aq t j).den : ℚ) * Aq t j) := by
            rw [hdiv]; ring
        _ = ((den / (Aq t j).den : ℕ) : ℚ) * ((Aq t j).num : ℚ) := by
            congr 1
            have := congrArg (fun x : ℚ => ((Aq t j).den : ℚ) * x) (Rat.num_div_den (Aq t j)).symm
            simp at this ⊢
        _ = (((den / (Aq t j).den : ℕ) * (Aq t j).num : ℤ) : ℚ) := by push_cast; rfl
    dsimp [Az]
    rw [hmul, Rat.num_intCast]
  -- Apply `exists_auxiliary_mvPoly`
  let B : ℝ := max 1 (matHeight Az : ℝ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : ∀ t j, |(Az t j : ℝ)| ≤ B := fun t j =>
    (abs_entry_le_matHeight Az t j).trans (le_max_right _ _)
  obtain ⟨P, hP_ne, hsupp, hlin, _⟩ :=
    exists_auxiliary_mvPoly hDq_pos hDq_lt E hE_inj Az B hB1 hB
  refine ⟨P, hP_ne, hsupp, fun i => ?_⟩
  -- For every basis index `d : Fin D`, the `d`-coordinate sum is `0`
  have hcoord : ∀ d : Fin D, ∑ j : Fin s, (b.repr (eqs i j) d) * (P.coeff (E j) : ℚ) = 0 := by
    intro d
    let t : Fin (D * q) := e.symm (d, i)
    have h0 := hlin t
    have hq0 : ∑ j : Fin s, (Az t j : ℚ) * (P.coeff (E j) : ℚ) = 0 := by
      exact_mod_cast h0
    have hrew : ∑ j : Fin s, (Az t j : ℚ) * (P.coeff (E j) : ℚ) =
        (den : ℚ) * ∑ j : Fin s, (Aq t j) * (P.coeff (E j) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [hAz_cast t j, mul_assoc]
    rw [hrew] at hq0
    have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hsum := (mul_eq_zero.mp hq0).resolve_left hden_ne
    simpa [Aq, t] using hsum
  -- Reconstruct the `K`-equation from its basis coordinates
  have hK : ∑ j : Fin s, (P.coeff (E j) : ℚ) • eqs i j = 0 := by
    have hrepr : ∀ x : Algebra.adjoin ℚ (Set.range α),
        x = ∑ d : Fin D, (b.repr x d) • b d := fun x => (b.sum_repr x).symm
    conv_lhs =>
      arg 2; ext j
      rw [hrepr (eqs i j), Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro d _
    have hfac : ∑ j : Fin s, (P.coeff (E j) : ℚ) • (b.repr (eqs i j) d • b d) =
        (∑ j : Fin s, b.repr (eqs i j) d * (P.coeff (E j) : ℚ)) • b d := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_smul, mul_comm]
    rw [hfac, hcoord d, zero_smul]
  have hR := congrArg (fun x : Algebra.adjoin ℚ (Set.range α) => (x : ℝ)) hK
  simp only [Subalgebra.coe_zero, AddSubmonoidClass.coe_finsetSum] at hR
  calc ∑ j : Fin s, (eqs i j : ℝ) * (P.coeff (E j) : ℝ)
      = ∑ j : Fin s, (((P.coeff (E j) : ℚ) • eqs i j : Algebra.adjoin ℚ (Set.range α)) : ℝ) := by
        apply Finset.sum_congr rfl; intro j _
        change (eqs i j : ℝ) * (P.coeff (E j) : ℝ) = ((P.coeff (E j) : ℚ) : ℝ) * (eqs i j : ℝ)
        push_cast; ring
    _ = 0 := hR

/-! ### 2. Index vanishing and Roth's Lemma contradiction interface -/

/-- If every multi-index Hasse derivative `D_I P` with `mvWeight d I < σ` has real
absolute value `< 1` at an integer point `x : Fin r → ℤ`, then `P` (mapped to `ℚ`)
has weighted index `≥ σ` at `(x j : ℚ)`. -/
theorem hasMvIndexGe_of_abs_eval_lt_one {r : ℕ}
    (P : MvPolynomial (Fin r) ℤ) (x : Fin r → ℤ) (d : Fin r → ℕ) (σ : ℝ)
    (hlt : ∀ I : Fin r →₀ ℕ, mvWeight d I < σ →
      |MvPolynomial.eval (fun j => (x j : ℝ))
        (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv I P))| < 1) :
    hasMvIndexGe (MvPolynomial.map (Int.castRingHom ℚ) P)
      (fun j => (x j : ℚ)) d σ := by
  intro I hI
  have hz : MvPolynomial.eval x (mvHasseDeriv I P) = 0 :=
    eval_mvHasseDeriv_eq_zero_of_abs_lt_one P I x (hlt I hI)
  rw [mvHasseDeriv_map, MvPolynomial.eval_map]
  have hcast : ((MvPolynomial.eval x (mvHasseDeriv I P) : ℤ) : ℚ) =
      MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun j => (x j : ℚ)) (mvHasseDeriv I P) :=
    (MvPolynomial.hom_eval₂ (mvHasseDeriv I P) (RingHom.id ℤ) (Int.castRingHom ℚ) x).trans
      (by simp)
  rw [← hcast, hz, Int.cast_zero]

/-- **Roth's Lemma contradiction form** (Schmidt 1980, Ch. VI, §10):
For every `p ≥ 1` and `σ > 0`, there exist `ω, η > 0` such that any nonzero integer
polynomial `P : MvPolynomial (Fin p) ℤ` satisfying the degree-ratio and height bounds
at rational points `a h / q h` in lowest terms with `q h ≥ 2` must have at least one
multi-index `I` with `mvWeight r I < σ` where `(D_I P)(a / q) ≠ 0`. -/
theorem exists_small_weight_hasse_ne_zero_of_roths (p : ℕ) (hp : 1 ≤ p) (σ : ℝ) (hσ : 0 < σ) :
    ∃ ω η : ℝ, 0 < ω ∧ 0 < η ∧
      ∀ (P : MvPolynomial (Fin p) ℤ), P ≠ 0 →
      ∀ (r : Fin p → ℕ), (∀ h, 1 ≤ r h) →
        (∀ α ∈ P.support, ∀ h, α h ≤ r h) →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
      ∀ (a : Fin p → ℤ) (q : Fin p → ℕ),
        (∀ h, Int.gcd (a h) (q h) = 1) →
        (∀ h, 2 ≤ q h) →
        (∀ h, (q ⟨0, hp⟩ : ℝ) ^ (r ⟨0, hp⟩) ≤ (q h : ℝ) ^ (r h)) →
        (mvPolyHeight P : ℝ) ≤ (q ⟨0, hp⟩ : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) →
        (2 : ℝ) ^ (1 / η) ≤ (q ⟨0, hp⟩ : ℝ) →
        ∃ I : Fin p →₀ ℕ, mvWeight r I < σ ∧
          MvPolynomial.eval (fun h => (a h : ℚ) / (q h : ℚ))
            (mvHasseDeriv I (MvPolynomial.map (Int.castRingHom ℚ) P)) ≠ 0 := by
  obtain ⟨ω, η, hω, hη, hroth⟩ := roths_lemma p hp σ hσ
  refine ⟨ω, η, hω, hη, fun P hP r hr hdeg hratio a q hcop hq hqr hH hq0 => ?_⟩
  have hnot := hroth P hP r hr hdeg hratio a q hcop hq hqr hH hq0
  by_contra hall
  push Not at hall
  exact hnot hall

/-! ### 3. Penultimate Minimum Dichotomy (Schmidt 1980, Ch. VI, §11) -/

/-- If the first dual successive minimum satisfies `m * λ_0^*(M*, A⁻¹) < Q^δ`, then any
integer vector `x ∈ ℤ^m` inside `Q^{-δ} • Π(M, A)` is orthogonal to a nonzero integer
normal vector `w` attaining `λ_0^*(M*, A⁻¹)`. -/
theorem exists_orthogonal_normal_of_small_dual_min {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    {Q δ : ℝ} (hQ : 0 < Q)
    (hdual_lt : (m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ < Q ^ δ)
    {x : Fin m → ℤ}
    (hx : ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ Q ^ (-δ) * A i) :
    ∃ w : Fin m → ℤ, w ≠ 0 ∧
      (∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
        succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ * (A i)⁻¹) ∧
      dotProduct x w = 0 := by
  have hdual_det : (dualMatrix M).det ≠ 0 := by
    rw [dualMatrix_det]; exact inv_ne_zero hdet
  have hAinv : ∀ i : Fin m, 0 < (A i)⁻¹ := fun i => inv_pos.mpr (hA i)
  obtain ⟨w_vec, hw_li, hw_bd⟩ := succMin_attained hdual_det hAinv ⟨0, hm⟩
  let w : Fin m → ℤ := w_vec 0
  have hw_ne : w ≠ 0 := by
    intro h0
    have hli0 := hw_li.ne_zero 0
    apply hli0
    ext j; simp [intVecToReal, w, h0]
  have hw_i : ∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ * (A i)⁻¹ :=
    fun i => hw_bd 0 i
  have hsmall : (m : ℝ) * (Q ^ (-δ)) *
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ < 1 := by
    have hcancel : Q ^ (-δ) * Q ^ δ = 1 := by
      rw [← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero]
    have hpos : 0 < Q ^ (-δ) := Real.rpow_pos_of_pos hQ _
    calc (m : ℝ) * (Q ^ (-δ)) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩
        = Q ^ (-δ) * ((m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩) := by ring
      _ < Q ^ (-δ) * Q ^ δ := mul_lt_mul_of_pos_left hdual_lt hpos
      _ = 1 := hcancel
  exact ⟨w, hw_ne, hw_i, orth_of_small_dual_pairing hdet hA hx hw_i hsmall⟩

/-- **Penultimate Minimum Dichotomy** (combining `mahler_dual_first_min_bounds` and
`exists_orthogonal_normal_of_small_dual_min`):
For any `x ∈ ℤ^m` inside `Q^{-δ} • Π(M, A)` (`det M ≠ 0`, `A_i > 0`, `Q > 0`), either:
- **(a)** `x` is orthogonal to a nonzero integer normal `w` attaining `λ_0^*` with
  `m * λ_0^* < Q^δ`, **or**
- **(b)** the last successive minimum is small: `λ_{m-1}(M, A) ≤ m * m! * Q^{-δ}`. -/
theorem penultimate_min_dichotomy {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    {Q δ : ℝ} (hQ : 0 < Q)
    {x : Fin m → ℤ}
    (hx : ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ Q ^ (-δ) * A i) :
    (∃ w : Fin m → ℤ, w ≠ 0 ∧
      (∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
        succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ * (A i)⁻¹) ∧
      dotProduct x w = 0) ∨
    succMin M A ⟨m - 1, by omega⟩ ≤ (m : ℝ) * (Nat.factorial m : ℝ) * Q ^ (-δ) := by
  by_cases hlt : (m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ < Q ^ δ
  · left
    exact exists_orthogonal_normal_of_small_dual_min hm M hdet A hA hQ hlt hx
  · right
    have hge : Q ^ δ ≤ (m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ :=
      le_of_not_gt hlt
    have hup := (mahler_dual_first_min_bounds hm M hdet A hA).2
    have hlast_pos : 0 < succMin M A ⟨m - 1, by omega⟩ := succMin_pos hdet hA _
    have hQpos : 0 < Q ^ δ := Real.rpow_pos_of_pos hQ _
    have hmul : succMin M A ⟨m - 1, by omega⟩ * Q ^ δ ≤ (m : ℝ) * (Nat.factorial m : ℝ) := by
      calc succMin M A ⟨m - 1, by omega⟩ * Q ^ δ
          ≤ succMin M A ⟨m - 1, by omega⟩ *
              ((m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩) :=
            mul_le_mul_of_nonneg_left hge hlast_pos.le
        _ = (m : ℝ) * (succMin M A ⟨m - 1, by omega⟩ *
              succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩) := by ring
        _ ≤ (m : ℝ) * (Nat.factorial m : ℝ) :=
            mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg _)
    have hcancel : Q ^ δ * Q ^ (-δ) = 1 := by
      rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero]
    calc succMin M A ⟨m - 1, by omega⟩
        = (succMin M A ⟨m - 1, by omega⟩ * Q ^ δ) * Q ^ (-δ) := by
          rw [mul_assoc, hcancel, mul_one]
      _ ≤ ((m : ℝ) * (Nat.factorial m : ℝ)) * Q ^ (-δ) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hQ _).le

end Schmidt

end ExactOrderAlgebraic
