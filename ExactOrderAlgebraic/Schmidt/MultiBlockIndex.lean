import ExactOrderAlgebraic.Schmidt.PenultimateMin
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
# Multi-Block Auxiliary Polynomial, Evaluation Bounds, and Block-to-Scalar Roth Bridge
(Schmidt 1980, Ch. VI, §§7–11)

Builds directly on `PenultimateMin` and the upstream Schmidt `.olean`s to provide:
1. **`mvEval_abs_le_mvL1Norm_mul_prod`** and **`mvEval_hasseDeriv_abs_le`**:
   explicit upper bounds on `|P(x)|` and `|(D_I P)(x)|` in terms of `mvL1Norm P`,
   degree bounds `d`, and coordinate bounds `B`.
2. **`exists_aux_poly_of_alg_equations_with_height`**:
   constructs a nonzero integer polynomial `P : MvPolynomial (Fin r) ℤ` satisfying
   `q` linear equations over `K = Algebra.adjoin ℚ (Set.range α)` together with an
   explicit height bound from `IndexTheorem.exists_auxiliary_mvPoly`.
3. **`exists_balanced_unbalanced_count_lt`**:
   instantiates `IndexTheorem.card_unbalanced_le` with an explicit `γ` so that the
   fraction of unbalanced tuples is strictly `< 1 / K`.
4. **`restrictMvPolyToBlocks`** and **`eval_restrictMvPolyToBlocks`**:
   substitutes `X_{h,j} ↦ v_{h,j} * X_h` to reduce a `p`-block polynomial in
   `Fin (p * m)` variables to a `p`-variable polynomial `MvPolynomial (Fin p) ℤ`,
   preserving partial degree bounds.
5. **`exists_small_weight_hasse_ne_zero_of_restrict`**:
   applies `PenultimateMin.exists_small_weight_hasse_ne_zero_of_roths` to the
   restricted `p`-variable polynomial.
6. **`exists_small_basis_of_last_succMin_le`**:
   turns `succMin M A ⟨m - 1, _⟩ ≤ B` into `m` linearly independent integer vectors
   lying inside `B • Π(M, A)` via `MinkowskiSecond.succMin_attained`.
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Evaluation bounds for multivariate polynomials and Hasse derivatives -/

/-- Upper bound on `|eval x P|` in terms of `mvL1Norm P`, partial degree bounds `d`,
and coordinate bounds `|x h| ≤ B h` (with `1 ≤ B h`). -/
theorem mvEval_abs_le_mvL1Norm_mul_prod {r : ℕ}
    (P : MvPolynomial (Fin r) ℤ) (d : Fin r → ℕ)
    (hdeg : ∀ α ∈ P.support, ∀ h : Fin r, α h ≤ d h)
    (x B : Fin r → ℝ) (hB1 : ∀ h, 1 ≤ B h) (hx : ∀ h, |x h| ≤ B h) :
    |MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P)| ≤
      (mvL1Norm P : ℝ) * ∏ h : Fin r, B h ^ d h := by
  have heq : MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P) =
      ∑ α ∈ P.support, (P.coeff α : ℝ) * ∏ h : Fin r, x h ^ α h := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    simp
  rw [heq]
  calc |∑ α ∈ P.support, (P.coeff α : ℝ) * ∏ h : Fin r, x h ^ α h|
      ≤ ∑ α ∈ P.support, |(P.coeff α : ℝ) * ∏ h : Fin r, x h ^ α h| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α ∈ P.support, |(P.coeff α : ℝ)| * ∏ h : Fin r, |x h| ^ α h := by
        apply Finset.sum_congr rfl; intro α _
        rw [abs_mul, Finset.abs_prod]
        congr 1; apply Finset.prod_congr rfl; intro h _; exact abs_pow _ _
    _ ≤ ∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ) * ∏ h : Fin r, B h ^ d h := by
        apply Finset.sum_le_sum; intro α hα
        apply mul_le_mul
        · exact le_of_eq (by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs])
        · have hstep : ∀ h : Fin r, |x h| ^ α h ≤ B h ^ d h := fun h =>
            (pow_le_pow_left₀ (abs_nonneg _) (hx h) _).trans
              (pow_le_pow_right₀ (hB1 h) (hdeg α hα h))
          exact Finset.induction_on (s := (Finset.univ : Finset (Fin r))) (by simp)
            (fun a s ha ih => by
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hstep a) ih
                (Finset.prod_nonneg fun h _ => pow_nonneg (abs_nonneg _) _)
                (pow_nonneg (by linarith [hB1 a]) _))
        · exact Finset.prod_nonneg fun h _ => pow_nonneg (abs_nonneg _) _
        · exact Nat.cast_nonneg _
    _ = (∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * ∏ h : Fin r, B h ^ d h :=
        (Finset.sum_mul _ _ _).symm
    _ = (mvL1Norm P : ℝ) * ∏ h : Fin r, B h ^ d h := by
        congr 1; unfold mvL1Norm; push_cast; rfl

/-- Upper bound on `|(D_I P)(x)|` using `RothsLemmaFull.mvL1Norm_mvHasseDeriv_le` and
`RothsLemmaFull.mvDegree_mvHasseDeriv_le`. -/
theorem mvEval_hasseDeriv_abs_le {r : ℕ}
    (P : MvPolynomial (Fin r) ℤ) (d : Fin r → ℕ)
    (hdeg : ∀ α ∈ P.support, ∀ h : Fin r, α h ≤ d h)
    (I : Fin r →₀ ℕ)
    (x B : Fin r → ℝ) (hB1 : ∀ h, 1 ≤ B h) (hx : ∀ h, |x h| ≤ B h) :
    |MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv I P))| ≤
      (∏ h : Fin r, (2 : ℝ) ^ d h) * (mvL1Norm P : ℝ) * ∏ h : Fin r, B h ^ d h := by
  have h1 := mvEval_abs_le_mvL1Norm_mul_prod (mvHasseDeriv I P) d
    (mvDegree_mvHasseDeriv_le P d hdeg I) x B hB1 hx
  have h2 : (mvL1Norm (mvHasseDeriv I P) : ℝ) ≤
      (∏ h : Fin r, (2 : ℝ) ^ d h) * (mvL1Norm P : ℝ) := by
    have := mvL1Norm_mvHasseDeriv_le P d hdeg I
    exact_mod_cast this
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right h2
  exact Finset.prod_nonneg fun h _ => pow_nonneg (by linarith [hB1 h]) _

/-! ### 2. Multi-block auxiliary polynomial with height bound -/

/-- **Auxiliary polynomial over a finite `ℚ`-algebraic extension with height bound**:
extends `PenultimateMin.exists_aux_poly_of_alg_equations` by also returning the
Siegel-lemma height bound `(mvPolyHeight P : ℝ) ≤ (s * B) ^ ((D * q) / (s - D * q))`
for the common-denominator integer matrix `Az`. -/
theorem exists_aux_poly_of_alg_equations_with_height {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, IsAlgebraic ℚ (α i))
    {r s q : ℕ} (hq : 0 < q)
    (E : Fin s → (Fin r →₀ ℕ)) (hE_inj : Function.Injective E)
    (eqs : Fin q → Fin s → Algebra.adjoin ℚ (Set.range α))
    (hdim : Module.finrank ℚ (Algebra.adjoin ℚ (Set.range α)) * q < s) :
    ∃ (P : MvPolynomial (Fin r) ℤ) (B : ℝ),
      1 ≤ B ∧
      P ≠ 0 ∧
      (∀ β ∈ P.support, β ∈ Set.range E) ∧
      (∀ i : Fin q, ∑ j : Fin s, (eqs i j : ℝ) * (P.coeff (E j) : ℝ) = 0) ∧
      (mvPolyHeight P : ℝ) ≤
        ((s : ℝ) * B) ^
          (((Module.finrank ℚ (Algebra.adjoin ℚ (Set.range α)) * q : ℕ) : ℝ) /
           ((s : ℝ) - ((Module.finrank ℚ (Algebra.adjoin ℚ (Set.range α)) * q : ℕ) : ℝ))) := by
  classical
  obtain ⟨D, hD_pos, b, _⟩ := exists_finite_rat_basis_of_algebraic_entries α hα
  have hD_eq : D = Module.finrank ℚ (Algebra.adjoin ℚ (Set.range α)) := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  have hDq_pos : 0 < D * q := Nat.mul_pos hD_pos hq
  have hDq_lt : D * q < s := hD_eq ▸ hdim
  let e : Fin (D * q) ≃ Fin D × Fin q := finProdFinEquiv.symm
  let Aq : Matrix (Fin (D * q)) (Fin s) ℚ := fun t j =>
    let p := e t
    b.repr (eqs p.2 j) p.1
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
  let B : ℝ := max 1 (matHeight Az : ℝ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : ∀ t j, |(Az t j : ℝ)| ≤ B := fun t j =>
    (abs_entry_le_matHeight Az t j).trans (le_max_right _ _)
  obtain ⟨P, hP_ne, hsupp, hlin, hht⟩ :=
    exists_auxiliary_mvPoly hDq_pos hDq_lt E hE_inj Az B hB1 hB
  refine ⟨P, B, hB1, hP_ne, hsupp, fun i => ?_, ?_⟩
  · have hcoord : ∀ d : Fin D, ∑ j : Fin s, (b.repr (eqs i j) d) * (P.coeff (E j) : ℚ) = 0 := by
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
  · simpa [hD_eq] using hht

/-- **Balanced-tuple counting bound for multi-block Siegel systems**:
for any `K ≥ 1`, `d ≥ 1`, and `p ≥ 1`, choosing `γ = √K` ensures that strictly fewer
than `(d + 1)^p / K` tuples `a : Fin p → Fin (d + 1)` deviate from `p / 2` by more
than `γ * √p`. -/
theorem card_unbalanced_lt_div {p d K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) :
    let bad := Finset.univ.filter fun a : Fin p → Fin (d + 1) =>
      (K : ℝ) * (p : ℝ) < (∑ h : Fin p, ((a h).val : ℝ) / (d : ℝ) - (p : ℝ) / 2) ^ 2
    (K : ℝ) * (bad.card : ℝ) < ((d + 1 : ℕ) : ℝ) ^ p := by
  intro bad
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let γ : ℝ := Real.sqrt (K : ℝ)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hK_pos
  have hγ_sq : γ ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos.le
  have hcb := card_unbalanced_le (p := p) (d := d) hd hγ_pos
  have hcb' : (bad.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ p / (4 * (K : ℝ)) := by
    simpa [bad, hγ_sq] using hcb
  have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ p := by positivity
  have h1 : (K : ℝ) * (bad.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ p / 4 := by
    have := mul_le_mul_of_nonneg_left hcb' hK_pos.le
    calc (K : ℝ) * (bad.card : ℝ)
        ≤ (K : ℝ) * (((d + 1 : ℕ) : ℝ) ^ p / (4 * (K : ℝ))) := this
      _ = ((d + 1 : ℕ) : ℝ) ^ p / 4 := by field_simp [hK_pos.ne']
  linarith

/-! ### 3. Block-to-scalar restriction and Roth's Lemma bridge -/

/-- Substitutes `X_{h, j} ↦ v h j * X_h` to restrict a `p`-block polynomial in
`Fin (p * m)` variables to a `p`-variable polynomial `MvPolynomial (Fin p) ℤ`. -/
noncomputable def restrictMvPolyToBlocks {p m : ℕ}
    (v : Fin p → Fin m → ℤ) (P : MvPolynomial (Fin (p * m)) ℤ) :
    MvPolynomial (Fin p) ℤ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun k =>
      let hj := finProdFinEquiv.symm k
      MvPolynomial.C (v hj.1 hj.2) * MvPolynomial.X hj.1)
    P

/-- Evaluation identity for `restrictMvPolyToBlocks`. -/
theorem eval_restrictMvPolyToBlocks {p m : ℕ} {R : Type*} [CommRing R]
    (v : Fin p → Fin m → ℤ) (P : MvPolynomial (Fin (p * m)) ℤ)
    (t : Fin p → R) :
    MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom R) (restrictMvPolyToBlocks v P)) =
      MvPolynomial.eval
        (fun k =>
          let hj := finProdFinEquiv.symm k
          (v hj.1 hj.2 : R) * t hj.1)
        (MvPolynomial.map (Int.castRingHom R) P) := by
  unfold restrictMvPolyToBlocks
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
  have h := MvPolynomial.hom_eval₂ P MvPolynomial.C
    (MvPolynomial.eval₂Hom (Int.castRingHom R) t)
    (fun k =>
      let hj := finProdFinEquiv.symm k
      MvPolynomial.C (v hj.1 hj.2) * MvPolynomial.X hj.1)
  have hcomp : (MvPolynomial.eval₂Hom (Int.castRingHom R) t).comp MvPolynomial.C =
      Int.castRingHom R := by
    ext z; simp
  have h' := h
  simp only [hcomp, MvPolynomial.coe_eval₂Hom, map_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X] at h'
  exact h'

/-- **Block-to-scalar Roth's Lemma contradiction**:
if the restricted `p`-variable polynomial `restrictMvPolyToBlocks v P` is nonzero and
satisfies the partial degree, degree-ratio, and height bounds at reduced rational points
`a h / q h` (`q h ≥ 2`), then there exists a multi-index `I : Fin p →₀ ℕ` with
`mvWeight r I < σ` where `(D_I (restrictMvPolyToBlocks v P))(a / q) ≠ 0`. -/
theorem exists_small_weight_hasse_ne_zero_of_restrict {p m : ℕ} (hp : 1 ≤ p)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ ω η : ℝ, 0 < ω ∧ 0 < η ∧
      ∀ (v : Fin p → Fin m → ℤ) (P : MvPolynomial (Fin (p * m)) ℤ),
      restrictMvPolyToBlocks v P ≠ 0 →
      ∀ (r : Fin p → ℕ), (∀ h, 1 ≤ r h) →
        (∀ α ∈ (restrictMvPolyToBlocks v P).support, ∀ h, α h ≤ r h) →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
      ∀ (a : Fin p → ℤ) (q : Fin p → ℕ),
        (∀ h, Int.gcd (a h) (q h) = 1) →
        (∀ h, 2 ≤ q h) →
        (∀ h, (q ⟨0, hp⟩ : ℝ) ^ (r ⟨0, hp⟩) ≤ (q h : ℝ) ^ (r h)) →
        (mvPolyHeight (restrictMvPolyToBlocks v P) : ℝ) ≤
          (q ⟨0, hp⟩ : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) →
        (2 : ℝ) ^ (1 / η) ≤ (q ⟨0, hp⟩ : ℝ) →
        ∃ I : Fin p →₀ ℕ, mvWeight r I < σ ∧
          MvPolynomial.eval (fun h => (a h : ℚ) / (q h : ℚ))
            (mvHasseDeriv I (MvPolynomial.map (Int.castRingHom ℚ)
              (restrictMvPolyToBlocks v P))) ≠ 0 := by
  obtain ⟨ω, η, hω, hη, hroth⟩ := exists_small_weight_hasse_ne_zero_of_roths p hp σ hσ
  refine ⟨ω, η, hω, hη, fun v P hne r hr hdeg hratio a q hcop hq hqr hH hq0 => ?_⟩
  exact hroth (restrictMvPolyToBlocks v P) hne r hr hdeg hratio a q hcop hq hqr hH hq0

/-! ### 4. Small basis extraction from the last successive minimum -/

/-- If `succMin M A ⟨m - 1, _⟩ ≤ B`, then there exist `m` linearly independent integer
vectors `v : Fin m → (Fin m → ℤ)` all lying inside `B • Π(M, A)`. -/
theorem exists_small_basis_of_last_succMin_le {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    {B : ℝ} (hB : succMin M A ⟨m - 1, by omega⟩ ≤ B) :
    ∃ v : Fin m → (Fin m → ℤ),
      LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
      ∀ j i : Fin m, |(M.mulVec (intVecToReal (v j))) i| ≤ B * A i := by
  obtain ⟨v0, hv0_li, hv0_bd⟩ := succMin_attained hdet hA ⟨m - 1, by omega⟩
  have heq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  let e : Fin m ≃ Fin ((m - 1) + 1) := finCongr heq.symm
  let v : Fin m → (Fin m → ℤ) := v0 ∘ e
  have hv_li : LinearIndependent ℝ (fun j => intVecToReal (v j)) :=
    hv0_li.comp e e.injective
  refine ⟨v, hv_li, fun j i => ?_⟩
  have h1 := hv0_bd (e j) i
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right hB (hA i).le

end Schmidt

end ExactOrderAlgebraic
