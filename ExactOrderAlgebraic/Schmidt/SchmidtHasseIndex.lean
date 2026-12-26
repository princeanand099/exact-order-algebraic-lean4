import ExactOrderAlgebraic.Schmidt.SchmidtAuxPoly
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit Siegel Height, Hasse Derivative Vanishing, and Hyperplane Divisibility
(Schmidt 1972/1980, Ch. VI, §§7–10)

Advances the unconditional proof of Schmidt's Subspace Theorem for `m ≥ 3`
(`h_norm_dual_ge3` in `ExactOrderAlgebraic.Schmidt.PenultimateLowerBound`) by proving
the three remaining algebraic-analytic building blocks:

1. **Explicit Siegel height bound for the balanced multi-block auxiliary polynomial**
   (`exists_balanced_multi_block_aux_poly_with_height`):
   Upgrades `SchmidtAuxPoly.exists_balanced_multi_block_aux_poly` using a denominator-cleared
   `ℚ`-basis of `K = ℚ(M⁻¹)` whose structure constants are exact integers. Yields constants
   `C_H ≥ 1` and `C_Q ≥ 1` depending only on `m, M⁻¹` (independent of `p, r, ε, K_mult`)
   such that whenever `m * K_mult * D < ε^2 * p` (with `K_mult ≥ 2`, `D = [ℚ(M⁻¹) : ℚ]`):
   - `P ≠ 0`, `isBlockHomog r P`, `isBlockHomog r Q`, and `Q` is supported only on balanced monomials;
   - `P.support.sup (fun α => (P.coeff α).natAbs) ≤ C_H ^ ((∑ h, r h) / (K_mult - 1))`;
   - `∑ β ∈ Q.support, |Q.coeff β| ≤ C_Q ^ (∑ h, r h)`.

2. **Small-weight Hasse derivative evaluation bound and vanishing**:
   Defines `blockHasseDeriv` and `blockWeight` on `MvPolynomial (Fin p × Fin m) R` and proves:
   - `eval_blockHasseDeriv_balanced_abs_le`: clean upper bound on `|(D_I P)(x)|` via the
     Leibniz rule and the weighted factor `W h = C_M * (Qh h) ^ (c_max + δ)`;
   - `eval_blockHasseDeriv_balanced_eq_zero`: integrality vanishing criterion when that
     bound is strictly `< 1`.

3. **Finite-grid vanishing and hyperplane → primitive linear-form divisibility bridge**:
   - `mvPoly_eq_zero_of_vanish_on_grid`: a polynomial `P : MvPolynomial (Fin n) K` over an
     integral domain `K` of partial degrees `≤ d i` vanishing on a product grid `∏ i, S i`
     with `d i < (S i).card` is zero.
   - `blockLinearForm_prod_pow_dvd_of_transformed_vanish`: via the simultaneous block-wise
     linear automorphism sending `L_h = ∑ j, w h j * X (h, j) ↦ X (h, j0 h)`, proves that if
     for every `h : Fin p` and `k < t h`, the transformed Hasse derivative
     `D_{(h, j0 h)^k} (blockHyperplaneMapInv w j0 P)` vanishes on `{x | x (h, j0 h) = 0}`,
     then `∏ h : Fin p, (blockLinearFormMvQ h (w h)) ^ (t h) ∣ P` in `MvPolynomial (Fin p × Fin m) ℚ`.
   - `not_vanish_on_hyperplanes_of_height_lt`: direct contradiction bridge combining
     `blockLinearForm_prod_pow_dvd_of_transformed_vanish` with
     `MultiBlockRothsLemma.multi_block_linearForm_not_dvd`.
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Explicit Siegel height bound for the balanced multi-block auxiliary polynomial -/

section BalancedHeight

/-- `ℚ`-coordinate `ℓ¹`-norm relative to a finite basis `b : Module.Basis (Fin D) ℚ K`. -/
noncomputable def basisL1 {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (x : K) : ℝ :=
  ∑ d : Fin D, |((b.repr x d : ℚ) : ℝ)|

lemma basisL1_nonneg {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (x : K) :
    0 ≤ basisL1 b x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma basisL1_zero {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) :
    basisL1 b 0 = 0 := by
  unfold basisL1; simp

lemma basisL1_add_le {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (x y : K) :
    basisL1 b (x + y) ≤ basisL1 b x + basisL1 b y := by
  unfold basisL1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro d _
  have : ((b.repr (x + y) d : ℚ) : ℝ) = ((b.repr x d : ℚ) : ℝ) + ((b.repr y d : ℚ) : ℝ) := by
    simp [map_add]
  rw [this]
  exact abs_add_le _ _

lemma basisL1_sum_le {ι : Type*} {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (s : Finset ι) (f : ι → K) :
    basisL1 b (∑ i ∈ s, f i) ≤ ∑ i ∈ s, basisL1 b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [basisL1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (basisL1_add_le b (f a) (∑ i ∈ s, f i)).trans (add_le_add_right ih _)

lemma basisL1_smul_rat {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (q : ℚ) (x : K) :
    basisL1 b (q • x) = |(q : ℝ)| * basisL1 b x := by
  unfold basisL1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  have : ((b.repr (q • x) d : ℚ) : ℝ) = (q : ℝ) * ((b.repr x d : ℚ) : ℝ) := by
    simp [map_smul, smul_eq_mul]
  rw [this, abs_mul]

lemma abs_coord_le_basisL1 {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (x : K) (d : Fin D) :
    |((b.repr x d : ℚ) : ℝ)| ≤ basisL1 b x := by
  unfold basisL1
  exact Finset.single_le_sum (f := fun i : Fin D => |((b.repr x i : ℚ) : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ d)

/-- Integer-coordinate predicate for an element `x : K` relative to a `ℚ`-basis `b`. -/
def isIntCoord {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (x : K) : Prop :=
  ∀ d : Fin D, ∃ z : ℤ, b.repr x d = (z : ℚ)

lemma isIntCoord_zero {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) :
    isIntCoord b 0 := fun _ => ⟨0, by simp⟩

lemma isIntCoord_add {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) {x y : K}
    (hx : isIntCoord b x) (hy : isIntCoord b y) :
    isIntCoord b (x + y) := by
  intro d
  obtain ⟨zx, hzx⟩ := hx d
  obtain ⟨zy, hzy⟩ := hy d
  refine ⟨zx + zy, ?_⟩
  simp [map_add, hzx, hzy]

lemma isIntCoord_sum {ι : Type*} {D : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, isIntCoord b (f i)) :
    isIntCoord b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isIntCoord_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntCoord_add b (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isIntCoord_mul {D : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (b : Module.Basis (Fin D) ℚ K)
    (hstruct : ∀ u v : Fin D, isIntCoord b (b u * b v))
    {x y : K} (hx : isIntCoord b x) (hy : isIntCoord b y) :
    isIntCoord b (x * y) := by
  have hxy : x * y = ∑ u : Fin D, ∑ v : Fin D, (b.repr x u * b.repr y v) • (b u * b v) := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    rw [smul_mul_smul_comm]
  rw [hxy]
  refine isIntCoord_sum b Finset.univ _ fun u _ =>
    isIntCoord_sum b Finset.univ _ fun v _ d => ?_
  obtain ⟨zx, hzx⟩ := hx u
  obtain ⟨zy, hzy⟩ := hy v
  obtain ⟨zc, hzc⟩ := hstruct u v d
  refine ⟨zx * zy * zc, ?_⟩
  simp [map_smul, smul_eq_mul, hzx, hzy, hzc]

lemma isIntCoord_basis_mul {D : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (b : Module.Basis (Fin D) ℚ K) :
    ∃ (den_mul : ℕ) (b' : Module.Basis (Fin D) ℚ K),
      1 ≤ den_mul ∧
      (∀ u v : Fin D, isIntCoord b' (b' u * b' v)) := by
  classical
  let den_mul : ℕ := Finset.univ.lcm fun p : Fin D × Fin D × Fin D =>
    (b.repr (b p.1 * b p.2.1) p.2.2).den
  have hden_pos : 0 < den_mul := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, _, hp⟩ := h0
    exact (b.repr (b p.1 * b p.2.1) p.2.2).den_nz hp
  have hden_ne : (den_mul : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  let b' : Module.Basis (Fin D) ℚ K := b.unitsSMul (fun _ => Units.mk0 (den_mul : ℚ) hden_ne)
  have hb'_apply : ∀ u : Fin D, b' u = (den_mul : ℚ) • b u := fun u => by
    simp [b', Module.Basis.unitsSMul_apply]
  have hb'_repr : ∀ (x : K) (d : Fin D), b'.repr x d = (den_mul : ℚ)⁻¹ * b.repr x d := by
    intro x d
    have hx : x = ∑ u : Fin D, ((den_mul : ℚ)⁻¹ * b.repr x u) • b' u := by
      conv_lhs => rw [← b.sum_repr x]
      apply Finset.sum_congr rfl; intro u _
      rw [hb'_apply u, smul_smul]
      congr 1; field_simp [hden_ne]
    have := congrArg (fun y : K => b'.repr y d) hx
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self] at this
    simpa [Finsupp.single_apply] using this
  refine ⟨den_mul, b', hden_pos, fun u v d => ?_⟩
  rw [hb'_apply u, hb'_apply v, smul_mul_smul_comm, hb'_repr, map_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hcancel : (den_mul : ℚ)⁻¹ * ((den_mul : ℚ) * (den_mul : ℚ) * b.repr (b u * b v) d) =
      (den_mul : ℚ) * b.repr (b u * b v) d := by
    field_simp [hden_ne]
  rw [hcancel]
  have hdvd : (b.repr (b u * b v) d).den ∣ den_mul :=
    Finset.dvd_lcm (Finset.mem_univ (u, v, d))
  let q := b.repr (b u * b v) d
  refine ⟨((den_mul / q.den : ℕ) : ℤ) * q.num, ?_⟩
  have hdiv : (den_mul : ℚ) = ((den_mul / q.den : ℕ) : ℚ) * (q.den : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  calc (den_mul : ℚ) * q
      = ((den_mul / q.den : ℕ) : ℚ) * ((q.den : ℚ) * q) := by rw [hdiv]; ring
    _ = ((den_mul / q.den : ℕ) : ℚ) * (q.num : ℚ) := by
        congr 1
        have := congrArg (fun z : ℚ => (q.den : ℚ) * z) (Rat.num_div_den q).symm
        simp at this ⊢
    _ = ((((den_mul / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) := by push_cast; rfl

/-- Total degree `∑ h, r h` bound on `|blockHomogFinset p m r|`:
`(blockHomogFinset p m r).card ≤ 2 ^ (m * ∑ h, r h)`. -/
lemma blockHomogFinset_card_le_pow (p m : ℕ) (r : Fin p → ℕ) :
    (blockHomogFinset p m r).card ≤ 2 ^ (m * ∑ h : Fin p, r h) := by
  have hsingle : ∀ d : ℕ, (singleBlockHomogFinset m d).card ≤ (d + 1) ^ m := by
    intro d
    unfold singleBlockHomogFinset
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset]
    simp
  have h2pow : ∀ d : ℕ, d + 1 ≤ 2 ^ d := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [pow_succ']
      omega
  rw [blockHomogFinset_card]
  calc ∏ h : Fin p, (singleBlockHomogFinset m (r h)).card
      ≤ ∏ h : Fin p, (r h + 1) ^ m := by gcongr with h _; exact hsingle (r h)
    _ ≤ ∏ h : Fin p, (2 ^ (r h)) ^ m := by gcongr with h _; exact h2pow (r h)
    _ = ∏ h : Fin p, 2 ^ (m * r h) := by
        apply Finset.prod_congr rfl; intro h _; rw [← pow_mul, mul_comm]
    _ = 2 ^ (∑ h : Fin p, m * r h) := by rw [Finset.prod_pow_eq_pow_sum]
    _ = 2 ^ (m * ∑ h : Fin p, r h) := by rw [← Finset.mul_sum]

/-- `ℓ¹` norm of a multivariate polynomial over `ℝ`. -/
noncomputable def mvRealL1 {σ : Type*} (f : MvPolynomial σ ℝ) : ℝ :=
  ∑ β ∈ f.support, |f.coeff β|

private lemma mvRealL1_nonneg {σ : Type*} (f : MvPolynomial σ ℝ) : 0 ≤ mvRealL1 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma mvRealL1_zero {σ : Type*} : mvRealL1 (0 : MvPolynomial σ ℝ) = 0 := by
  simp [mvRealL1]

private lemma mvRealL1_add_le {σ : Type*} (f g : MvPolynomial σ ℝ) :
    mvRealL1 (f + g) ≤ mvRealL1 f + mvRealL1 g := by
  classical
  let S := f.support ∪ g.support
  have hsub : ∀ u : MvPolynomial σ ℝ, u.support ⊆ S → mvRealL1 u = ∑ β ∈ S, |u.coeff β| :=
    fun u hu => Finset.sum_subset hu fun β _ hnot => by simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [hsub (f + g) MvPolynomial.support_add, hsub f Finset.subset_union_left,
    hsub g Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro β _
  have hc : (f + g).coeff β = f.coeff β + g.coeff β :=
    congrArg (fun u : (σ →₀ ℕ) →₀ ℝ => u β) (AddMonoidAlgebra.coeff_add f g)
  rw [hc]; exact abs_add_le _ _

private lemma mvRealL1_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    mvRealL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvRealL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvRealL1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvRealL1_add_le _ _).trans (add_le_add_right ih _)

private lemma mvRealL1_mul_le {σ : Type*} (f g : MvPolynomial σ ℝ) :
    mvRealL1 (f * g) ≤ mvRealL1 f * mvRealL1 g := by
  classical
  calc mvRealL1 (f * g)
      = ∑ β ∈ (f * g).support, |∑ x ∈ Finset.antidiagonal β, f.coeff x.1 * g.coeff x.2| := by
        unfold mvRealL1; apply Finset.sum_congr rfl; intro β _; rw [MvPolynomial.coeff_mul]
    _ ≤ ∑ β ∈ (f * g).support, ∑ x ∈ Finset.antidiagonal β, |f.coeff x.1| * |g.coeff x.2| := by
        apply Finset.sum_le_sum; intro β _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum; intro x _; rw [abs_mul]
    _ ≤ ∑ x ∈ f.support ×ˢ g.support, |f.coeff x.1| * |g.coeff x.2| := by
        have hsub_prod : ∀ β ∈ (f * g).support,
            ∑ x ∈ Finset.antidiagonal β, |f.coeff x.1| * |g.coeff x.2| =
            ∑ x ∈ (f.support ×ˢ g.support).filter (fun p => p.1 + p.2 = β),
              |f.coeff x.1| * |g.coeff x.2| := by
          intro β _; symm
          apply Finset.sum_subset
          · intro x hx; exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
          · intro x hx hnot
            have hsum := Finset.mem_antidiagonal.mp hx
            have hnot_p : ¬ (x.1 ∈ f.support ∧ x.2 ∈ g.support) := fun hp =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, hsum⟩)
            by_cases h1 : x.1 ∈ f.support
            · have h2 : g.coeff x.2 = 0 :=
                MvPolynomial.notMem_support_iff.mp fun h => hnot_p ⟨h1, h⟩
              simp [h2]
            · simp [MvPolynomial.notMem_support_iff.mp h1]
        calc ∑ β ∈ (f * g).support, ∑ x ∈ Finset.antidiagonal β, |f.coeff x.1| * |g.coeff x.2|
            = ∑ β ∈ (f * g).support,
                ∑ x ∈ (f.support ×ˢ g.support).filter (fun p => p.1 + p.2 = β),
                  |f.coeff x.1| * |g.coeff x.2| :=
              Finset.sum_congr rfl hsub_prod
          _ = ∑ x ∈ (f.support ×ˢ g.support).filter (fun p => p.1 + p.2 ∈ (f * g).support),
                |f.coeff x.1| * |g.coeff x.2| := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext x; simp [and_comm]
              · intro β₁ _ β₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro x hx1 hx2
                exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
          _ ≤ ∑ x ∈ f.support ×ˢ g.support, |f.coeff x.1| * |g.coeff x.2| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    _ = mvRealL1 f * mvRealL1 g := by
        rw [Finset.sum_product]; unfold mvRealL1; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; dsimp only; rw [← Finset.mul_sum]

private lemma mvRealL1_C_le {σ : Type*} (c : ℝ) :
    mvRealL1 (MvPolynomial.C c : MvPolynomial σ ℝ) ≤ |c| := by
  classical
  have hsub : (MvPolynomial.C c : MvPolynomial σ ℝ).support ⊆ {0} := by
    intro β hβ
    have hc := MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.coeff_C] at hc
    split_ifs at hc with h0
    · exact Finset.mem_singleton.mpr h0.symm
    · exact absurd rfl hc
  calc mvRealL1 (MvPolynomial.C c)
      ≤ ∑ β ∈ ({0} : Finset (σ →₀ ℕ)), |(MvPolynomial.C c : MvPolynomial σ ℝ).coeff β| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ = |c| := by simp

private lemma mvRealL1_X_le {σ : Type*} (i : σ) :
    mvRealL1 (MvPolynomial.X i : MvPolynomial σ ℝ) ≤ 1 := by
  classical
  have hsub : (MvPolynomial.X i : MvPolynomial σ ℝ).support ⊆ {Finsupp.single i 1} := by
    intro β hβ
    have hc := MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.coeff_X] at hc
    split_ifs at hc with heq
    · exact Finset.mem_singleton.mpr heq.symm
    · exact absurd rfl hc
  calc mvRealL1 (MvPolynomial.X i)
      ≤ ∑ β ∈ ({Finsupp.single i 1} : Finset (σ →₀ ℕ)),
          |(MvPolynomial.X i : MvPolynomial σ ℝ).coeff β| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ = 1 := by simp [MvPolynomial.coeff_X]

private lemma mvRealL1_pow_le {σ : Type*} (f : MvPolynomial σ ℝ) (n : ℕ) :
    mvRealL1 (f ^ n) ≤ mvRealL1 f ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact (mvRealL1_C_le 1).trans_eq abs_one
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (mvRealL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (mvRealL1_nonneg _))

private lemma mvRealL1_prod_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    mvRealL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvRealL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact (mvRealL1_C_le 1).trans_eq abs_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mvRealL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (mvRealL1_nonneg _))

/-- `ℓ¹` coefficient bound of `blockLinearChange B P` in terms of `P` and the max row `ℓ¹`-norm
of `B` (for a block-homogeneous polynomial `P` of degree `r`). -/
lemma sum_abs_coeff_blockLinearChange_le {p m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (r : Fin p → ℕ)
    (P : MvPolynomial (Fin p × Fin m) ℝ) (hP : isBlockHomog r P)
    {C_B : ℝ} (_hCB1 : 1 ≤ C_B) (hCB : ∀ j : Fin m, ∑ i : Fin m, |B j i| ≤ C_B) :
    mvRealL1 (blockLinearChange B P) ≤ mvRealL1 P * C_B ^ (∑ h : Fin p, r h) := by
  have hL1_L : ∀ hj : Fin p × Fin m, mvRealL1 (blockLinearChange B (MvPolynomial.X hj)) ≤ C_B := by
    intro hj
    unfold blockLinearChange
    rw [MvPolynomial.aeval_X]
    refine (mvRealL1_sum_le Finset.univ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hCB hj.2)
    refine (mvRealL1_mul_le _ _).trans ?_
    calc mvRealL1 (MvPolynomial.C (B hj.2 i)) * mvRealL1 (MvPolynomial.X (hj.1, i))
        ≤ |B hj.2 i| * 1 := mul_le_mul (mvRealL1_C_le _) (mvRealL1_X_le _)
          (mvRealL1_nonneg _) (abs_nonneg _)
      _ = |B hj.2 i| := mul_one _
  conv_lhs => rw [P.as_sum, map_sum]
  refine (mvRealL1_sum_le P.support _).trans ?_
  calc ∑ α ∈ P.support, mvRealL1 (blockLinearChange B (MvPolynomial.monomial α (P.coeff α)))
      ≤ ∑ α ∈ P.support, |P.coeff α| * C_B ^ (∑ h : Fin p, r h) := by
        apply Finset.sum_le_sum; intro α hα
        rw [MvPolynomial.monomial_eq, map_mul,
          show blockLinearChange B (MvPolynomial.C (P.coeff α)) = MvPolynomial.C (P.coeff α) by
            simp [blockLinearChange]]
        refine (mvRealL1_mul_le _ _).trans ?_
        apply mul_le_mul (mvRealL1_C_le _) ?_ (mvRealL1_nonneg _) (abs_nonneg _)
        have hsum_deg : ∑ hj ∈ α.support, α hj = ∑ h : Fin p, r h := by
          have h1 : ∑ hj ∈ α.support, α hj = ∑ hj : Fin p × Fin m, α hj :=
            Finset.sum_subset (Finset.subset_univ _) fun hj _ hnot =>
              Finsupp.notMem_support_iff.mp hnot
          rw [h1, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun h _ => hP α hα h
        rw [Finsupp.prod, map_prod]
        refine (mvRealL1_prod_le α.support _).trans ?_
        calc ∏ hj ∈ α.support, mvRealL1 (blockLinearChange B (MvPolynomial.X hj ^ α hj))
            ≤ ∏ hj ∈ α.support, C_B ^ (α hj) := by
              gcongr with hj _
              · intro _ _; exact mvRealL1_nonneg _
              · rw [map_pow]
                exact (mvRealL1_pow_le _ _).trans (pow_le_pow_left₀ (mvRealL1_nonneg _) (hL1_L hj) _)
          _ = C_B ^ (∑ hj ∈ α.support, α hj) := by rw [Finset.prod_pow_eq_pow_sum]
          _ = C_B ^ (∑ h : Fin p, r h) := by rw [hsum_deg]
    _ = mvRealL1 P * C_B ^ (∑ h : Fin p, r h) := (Finset.sum_mul _ _ _).symm

/-- `basisL1`-weighted `ℓ¹` norm of a multivariate polynomial over `K`. -/
private noncomputable def mvBasisL1 {σ : Type*} {D : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (f : MvPolynomial σ K) : ℝ :=
  ∑ β ∈ f.support, basisL1 b (f.coeff β)

private lemma mvBasisL1_nonneg {σ : Type*} {D : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (f : MvPolynomial σ K) :
    0 ≤ mvBasisL1 b f :=
  Finset.sum_nonneg fun _ _ => basisL1_nonneg b _

private lemma mvBasisL1_add_le {σ : Type*} {D : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (f g : MvPolynomial σ K) :
    mvBasisL1 b (f + g) ≤ mvBasisL1 b f + mvBasisL1 b g := by
  classical
  let S := f.support ∪ g.support
  have hsub : ∀ u : MvPolynomial σ K, u.support ⊆ S →
      mvBasisL1 b u = ∑ β ∈ S, basisL1 b (u.coeff β) :=
    fun u hu => Finset.sum_subset hu fun β _ hnot => by
      rw [MvPolynomial.notMem_support_iff.mp hnot, basisL1_zero]
  rw [hsub (f + g) MvPolynomial.support_add, hsub f Finset.subset_union_left,
    hsub g Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro β _
  have hc : (f + g).coeff β = f.coeff β + g.coeff β :=
    congrArg (fun u : (σ →₀ ℕ) →₀ K => u β) (AddMonoidAlgebra.coeff_add f g)
  rw [hc]; exact basisL1_add_le b _ _

private lemma mvBasisL1_sum_le {σ ι : Type*} {D : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (b : Module.Basis (Fin D) ℚ K) (s : Finset ι) (f : ι → MvPolynomial σ K) :
    mvBasisL1 b (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvBasisL1 b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvBasisL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvBasisL1_add_le b _ _).trans (add_le_add_right ih _)

private lemma mvBasisL1_mul_le {σ : Type*} {D : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (b : Module.Basis (Fin D) ℚ K) {c_mul : ℝ} (hc_nn : 0 ≤ c_mul)
    (hmul_b : ∀ x y : K, basisL1 b (x * y) ≤ c_mul * basisL1 b x * basisL1 b y)
    (f g : MvPolynomial σ K) :
    mvBasisL1 b (f * g) ≤ c_mul * mvBasisL1 b f * mvBasisL1 b g := by
  classical
  calc mvBasisL1 b (f * g)
      ≤ ∑ β ∈ (f * g).support,
          ∑ x ∈ Finset.antidiagonal β, basisL1 b (f.coeff x.1 * g.coeff x.2) := by
        apply Finset.sum_le_sum; intro β _
        rw [MvPolynomial.coeff_mul]
        exact basisL1_sum_le b _ _
    _ ≤ ∑ β ∈ (f * g).support,
          ∑ x ∈ Finset.antidiagonal β,
            c_mul * basisL1 b (f.coeff x.1) * basisL1 b (g.coeff x.2) := by
        apply Finset.sum_le_sum; intro β _
        apply Finset.sum_le_sum; intro x _
        exact hmul_b _ _
    _ ≤ ∑ x ∈ f.support ×ˢ g.support,
          c_mul * basisL1 b (f.coeff x.1) * basisL1 b (g.coeff x.2) := by
        have hsub_prod : ∀ β ∈ (f * g).support,
            ∑ x ∈ Finset.antidiagonal β,
              c_mul * basisL1 b (f.coeff x.1) * basisL1 b (g.coeff x.2) =
            ∑ x ∈ (f.support ×ˢ g.support).filter (fun p => p.1 + p.2 = β),
              c_mul * basisL1 b (f.coeff x.1) * basisL1 b (g.coeff x.2) := by
          intro β _; symm
          apply Finset.sum_subset
          · intro x hx; exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
          · intro x hx hnot
            have hsum := Finset.mem_antidiagonal.mp hx
            have hnot_p : ¬ (x.1 ∈ f.support ∧ x.2 ∈ g.support) := fun hp =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, hsum⟩)
            by_cases h1 : x.1 ∈ f.support
            · have h2 : g.coeff x.2 = 0 :=
                MvPolynomial.notMem_support_iff.mp fun h => hnot_p ⟨h1, h⟩
              simp [h2, basisL1_zero]
            · simp [MvPolynomial.notMem_support_iff.mp h1, basisL1_zero]
        calc ∑ β ∈ (f * g).support, _
            = ∑ β ∈ (f * g).support,
                ∑ x ∈ (f.support ×ˢ g.support).filter (fun p => p.1 + p.2 = β),
                  c_mul * basisL1 b (f.coeff x.1) * basisL1 b (g.coeff x.2) :=
              Finset.sum_congr rfl hsub_prod
          _ = ∑ x ∈ (f.support ×ˢ g.support).filter (fun p => p.1 + p.2 ∈ (f * g).support),
                c_mul * basisL1 b (f.coeff x.1) * basisL1 b (g.coeff x.2) := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext x; simp [and_comm]
              · intro β₁ _ β₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro x hx1 hx2
                exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => mul_nonneg (mul_nonneg hc_nn (basisL1_nonneg b _)) (basisL1_nonneg b _)
    _ = c_mul * mvBasisL1 b f * mvBasisL1 b g := by
        rw [Finset.sum_product]; unfold mvBasisL1
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _; ring

set_option maxHeartbeats 800000 in
/-- **Balanced multi-block auxiliary polynomial with explicit Siegel height bound**:
Upgrades `SchmidtAuxPoly.exists_balanced_multi_block_aux_poly` with explicit constants
`C_H ≥ 1` and `C_Q ≥ 1` depending ONLY on `m, M⁻¹` (independent of `p, r, ε, K_mult`)
such that whenever `m * K_mult * D < ε^2 * p` (with `K_mult ≥ 2`, `D = [ℚ(M⁻¹) : ℚ]`):
1. `P ≠ 0`, `isBlockHomog r P`, `isBlockHomog r Q`, and `Q` is supported only on balanced monomials;
2. `P.support.sup (fun α => (P.coeff α).natAbs) ≤ C_H ^ ((∑ h, r h) / (K_mult - 1))`;
3. `∑ β ∈ Q.support, |Q.coeff β| ≤ C_Q ^ (∑ h, r h)`. -/
theorem exists_balanced_multi_block_aux_poly_with_height {m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j)) :
    ∃ (C_H C_Q : ℝ), 1 ≤ C_H ∧ 1 ≤ C_Q ∧
      ∀ {p K_mult : ℕ}, 2 ≤ K_mult →
        ∀ (r : Fin p → ℕ), (∀ h, 1 ≤ r h) →
        ∀ {ε : ℝ}, 0 < ε →
        (m : ℝ) * ((K_mult : ℝ) *
          (Module.finrank ℚ
            (Algebra.adjoin ℚ (Set.range fun ij : Fin m × Fin m => M⁻¹ ij.1 ij.2)) : ℝ)) <
          ε ^ 2 * (p : ℝ) →
        ∃ (P : MvPolynomial (Fin p × Fin m) ℤ),
          P ≠ 0 ∧
          isBlockHomog r P ∧
          let Q := blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)
          isBlockHomog r Q ∧
          (∀ β ∈ Q.support, ∀ i : Fin m,
            |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤ ε * (p : ℝ)) ∧
          ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) ≤
            C_H ^ ((∑ h : Fin p, r h : ℝ) / ((K_mult - 1 : ℕ) : ℝ)) ∧
          (∑ β ∈ Q.support, |Q.coeff β|) ≤ C_Q ^ (∑ h : Fin p, r h) := by
  classical
  let α_inv : Fin m × Fin m → ℝ := fun ij => M⁻¹ ij.1 ij.2
  have hα_alg : ∀ ij : Fin m × Fin m, IsAlgebraic ℚ (α_inv ij) :=
    fun ij => isAlgebraic_inv_matrix hdet hM_alg ij.1 ij.2
  let K : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range α_inv)
  let D : ℕ := Module.finrank ℚ K
  obtain ⟨D', hD'_pos, b₀, _⟩ := exists_finite_rat_basis_of_algebraic_entries α_inv hα_alg
  have hD'_eq : D' = D := by simpa using (Module.finrank_eq_card_basis b₀).symm
  have hD_pos : 0 < D := by omega
  obtain ⟨_den_mul, b, _hden_mul_pos, hstruct⟩ := isIntCoord_basis_mul b₀
  let B_K : Matrix (Fin m) (Fin m) K := fun i j =>
    ⟨M⁻¹ i j, Algebra.subset_adjoin (Set.mem_range_self (i, j))⟩
  let den_B : ℕ := Finset.univ.lcm fun p : Fin m × Fin m × Fin D' =>
    (b.repr (B_K p.1 p.2.1) p.2.2).den
  have hden_B_pos : 0 < den_B := by
    apply Nat.pos_of_ne_zero; intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, _, hp⟩ := h0
    exact (b.repr (B_K p.1 p.2.1) p.2.2).den_nz hp
  let den_1 : ℕ := Finset.univ.lcm fun d : Fin D' => (b.repr 1 d).den
  have hden_1_pos : 0 < den_1 := by
    apply Nat.pos_of_ne_zero; intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨d, _, hd⟩ := h0
    exact (b.repr 1 d).den_nz hd
  let B_int : Matrix (Fin m) (Fin m) K := fun i j => (den_B : ℚ) • B_K i j
  have hclear_int : ∀ (den : ℕ) (x : K) (d : Fin D'),
      (b.repr x d).den ∣ den → ∃ z : ℤ, b.repr ((den : ℚ) • x) d = (z : ℚ) := by
    intro den x d hdvd
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    let q := b.repr x d
    refine ⟨((den / q.den : ℕ) : ℤ) * q.num, ?_⟩
    have hdiv : (den : ℚ) = ((den / q.den : ℕ) : ℚ) * (q.den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    calc (den : ℚ) * q
        = ((den / q.den : ℕ) : ℚ) * ((q.den : ℚ) * q) := by rw [hdiv]; ring
      _ = ((den / q.den : ℕ) : ℚ) * (q.num : ℚ) := by
          congr 1
          have := congrArg (fun z : ℚ => (q.den : ℚ) * z) (Rat.num_div_den q).symm
          simp at this ⊢
      _ = ((((den / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) := by push_cast; rfl
  have hB_int_coord : ∀ i j : Fin m, isIntCoord b (B_int i j) := fun i j d =>
    hclear_int den_B (B_K i j) d (Finset.dvd_lcm (Finset.mem_univ (i, j, d)))
  have h1_int_coord : isIntCoord b ((den_1 : ℚ) • (1 : K)) := fun d =>
    hclear_int den_1 1 d (Finset.dvd_lcm (Finset.mem_univ d))
  let c_mul : ℝ := max 1 (∑ u : Fin D', ∑ v : Fin D', basisL1 b (b u * b v))
  have hc_mul_ge1 : 1 ≤ c_mul := le_max_left _ _
  have hL1_mul_b : ∀ x y : K, basisL1 b (x * y) ≤ c_mul * basisL1 b x * basisL1 b y := by
    intro x y
    have hxy : x * y = ∑ u : Fin D', ∑ v : Fin D', (b.repr x u * b.repr y v) • (b u * b v) := by
      conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
      rw [smul_mul_smul_comm]
    rw [hxy]
    calc basisL1 b (∑ u : Fin D', ∑ v : Fin D', (b.repr x u * b.repr y v) • (b u * b v))
        ≤ ∑ u : Fin D', ∑ v : Fin D',
            |((b.repr x u : ℚ) : ℝ)| * |((b.repr y v : ℚ) : ℝ)| * basisL1 b (b u * b v) := by
          refine (basisL1_sum_le b _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          refine (basisL1_sum_le b _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          rw [basisL1_smul_rat, Rat.cast_mul, abs_mul]
      _ ≤ ∑ u : Fin D', ∑ v : Fin D',
            |((b.repr x u : ℚ) : ℝ)| * |((b.repr y v : ℚ) : ℝ)| * c_mul := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          refine le_max_of_le_right ?_
          have h1 : basisL1 b (b u * b v) ≤ ∑ v' : Fin D', basisL1 b (b u * b v') :=
            Finset.single_le_sum (fun v' _ => basisL1_nonneg b (b u * b v')) (Finset.mem_univ v)
          exact h1.trans (Finset.single_le_sum
            (fun u' _ => Finset.sum_nonneg fun v' _ => basisL1_nonneg b (b u' * b v')) (Finset.mem_univ u))
      _ = c_mul * basisL1 b x * basisL1 b y := by
          unfold basisL1
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
  let C_B_int : ℝ := max 1 (∑ j : Fin m, ∑ i : Fin m, basisL1 b (B_int j i))
  have hCB_int_ge1 : 1 ≤ C_B_int := le_max_left _ _
  have hCB_int_row : ∀ j : Fin m, ∑ i : Fin m, basisL1 b (B_int j i) ≤ C_B_int := fun j =>
    le_max_of_le_right (Finset.single_le_sum
      (fun j' _ => Finset.sum_nonneg fun i _ => basisL1_nonneg b (B_int j' i))
      (Finset.mem_univ j))
  let C_1 : ℝ := max 1 (basisL1 b ((den_1 : ℚ) • (1 : K)))
  have hC_1_ge1 : 1 ≤ C_1 := le_max_left _ _
  let C_A : ℝ := C_1 * c_mul * C_B_int
  have hC_A_ge1 : 1 ≤ C_A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC_1_ge1 hc_mul_ge1) hCB_int_ge1
  let C_H : ℝ := (2 : ℝ) ^ m * C_A
  have hC_H_ge1 : 1 ≤ C_H :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC_A_ge1
  let C_Minv : ℝ := max 1 (∑ j : Fin m, ∑ i : Fin m, |M⁻¹ j i|)
  have hC_Minv_ge1 : 1 ≤ C_Minv := le_max_left _ _
  have hC_Minv_row : ∀ j : Fin m, ∑ i : Fin m, |M⁻¹ j i| ≤ C_Minv := fun j =>
    le_max_of_le_right (Finset.single_le_sum
      (fun j' _ => Finset.sum_nonneg fun i _ => abs_nonneg (M⁻¹ j' i))
      (Finset.mem_univ j))
  let C_Q : ℝ := (2 : ℝ) ^ m * C_H * C_Minv
  have hC_Q_ge1 : 1 ≤ C_Q :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC_H_ge1) hC_Minv_ge1
  refine ⟨C_H, C_Q, hC_H_ge1, hC_Q_ge1, ?_⟩
  intro p K_mult hK r hr ε hε hp_large
  let H : Finset ((Fin p × Fin m) →₀ ℕ) := blockHomogFinset p m r
  let bad : Finset ((Fin p × Fin m) →₀ ℕ) := H.filter fun β =>
    ∃ i : Fin m, ε * (p : ℝ) < |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))|
  let s : ℕ := H.card
  let q : ℕ := bad.card
  let R : ℕ := ∑ h : Fin p, r h
  have hK_mul_D : (K_mult * D) * q < s := by
    have hp_l : (m : ℝ) * ((K_mult * D : ℕ) : ℝ) < ε ^ 2 * (p : ℝ) := by
      simpa [D, Nat.cast_mul] using hp_large
    have hcb := card_blockHomog_unbalanced_lt_div hm (Nat.mul_pos (by omega) hD_pos) r hr hε hp_l
    have hlt_r : ((K_mult * D : ℕ) : ℝ) * (q : ℝ) < (s : ℝ) := by
      simpa [q, s, bad, H] using hcb
    exact_mod_cast hlt_r
  have hdim_lt : D * q < s := by
    have h1 : D * q ≤ (K_mult * D) * q :=
      Nat.mul_le_mul_right q (Nat.le_mul_of_pos_left D (by omega))
    omega
  have hs_le_pow : (s : ℝ) ≤ ((2 : ℝ) ^ m) ^ R := by
    have := blockHomogFinset_card_le_pow p m r
    calc (s : ℝ) ≤ ((2 ^ (m * R) : ℕ) : ℝ) := Nat.cast_le.mpr this
      _ = ((2 : ℝ) ^ m) ^ R := by rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  have hQ_bound_of_H : ∀ (P : MvPolynomial (Fin p × Fin m) ℤ),
      isBlockHomog r P →
      (∀ α ∈ P.support, α ∈ H) →
      ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) ≤ C_H ^ R →
      ∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
        |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β| ≤
        C_Q ^ R := by
    intro P hP_hom hP_sub hP_ht
    have hPr_hom : isBlockHomog r (MvPolynomial.map (Int.castRingHom ℝ) P) := by
      intro α hα h
      have hc := MvPolynomial.mem_support_iff.mp hα
      rw [MvPolynomial.coeff_map] at hc
      exact hP_hom α (MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])) h
    have hL1_P : mvRealL1 (MvPolynomial.map (Int.castRingHom ℝ) P) ≤
        (s : ℝ) * ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) := by
      have hsub_supp : (MvPolynomial.map (Int.castRingHom ℝ) P).support ⊆ P.support := by
        intro α hα
        have hc := MvPolynomial.mem_support_iff.mp hα
        rw [MvPolynomial.coeff_map] at hc
        exact MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])
      calc mvRealL1 (MvPolynomial.map (Int.castRingHom ℝ) P)
          ≤ ∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ => abs_nonneg _).trans ?_
            apply Finset.sum_le_sum; intro α _
            rw [MvPolynomial.coeff_map, Int.coe_castRingHom, ← Int.cast_abs,
              ← Int.natCast_natAbs, Int.cast_natCast]
        _ ≤ ∑ _α ∈ P.support, ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun α hα => Nat.cast_le.mpr
              (Finset.le_sup (f := fun a => (P.coeff a).natAbs) hα)
        _ = (P.support.card : ℝ) * ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s : ℝ) * ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hP_sub)) (Nat.cast_nonneg _)
    calc mvRealL1 (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P))
        ≤ mvRealL1 (MvPolynomial.map (Int.castRingHom ℝ) P) * C_Minv ^ R :=
          sum_abs_coeff_blockLinearChange_le M⁻¹ r _ hPr_hom hC_Minv_ge1 hC_Minv_row
      _ ≤ ((s : ℝ) * ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ)) * C_Minv ^ R :=
          mul_le_mul_of_nonneg_right hL1_P (pow_nonneg (by linarith) _)
      _ ≤ (((2 : ℝ) ^ m) ^ R * C_H ^ R) * C_Minv ^ R := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
          exact mul_le_mul hs_le_pow hP_ht (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)
      _ = C_Q ^ R := by rw [← mul_pow, ← mul_pow]
  by_cases hq0 : q = 0
  · have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega : 0 < s)
    obtain ⟨α₀, hα₀⟩ := hH_ne
    let P : MvPolynomial (Fin p × Fin m) ℤ := MvPolynomial.monomial α₀ 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have := congrArg (fun f : MvPolynomial (Fin p × Fin m) ℤ => f.coeff α₀) h0
      simp [P] at this
    have hP_sub : ∀ α ∈ P.support, α ∈ H := by
      intro α hα
      have hc := MvPolynomial.mem_support_iff.mp hα
      rw [MvPolynomial.coeff_monomial] at hc
      split_ifs at hc with heq
      · subst heq; exact hα₀
      · exact absurd rfl hc
    have hP_hom : isBlockHomog r P := fun α hα h => mem_blockHomogFinset.mp (hP_sub α hα) h
    have hQ_hom : isBlockHomog r (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)) := by
      apply isBlockHomog_blockLinearChange
      intro β hβ h
      have hc := MvPolynomial.mem_support_iff.mp hβ
      rw [MvPolynomial.coeff_map] at hc
      exact hP_hom β (MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])) h
    have hP_ht1 : ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) ≤ 1 := by
      have hsup : P.support.sup (fun α => (P.coeff α).natAbs) ≤ 1 := by
        apply Finset.sup_le; intro α hα
        rw [show P.coeff α = if α₀ = α then 1 else 0 from MvPolynomial.coeff_monomial _ _ _]
        split_ifs <;> norm_num
      exact_mod_cast hsup
    have hP_ht_exp : ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) ≤
        C_H ^ ((R : ℝ) / ((K_mult - 1 : ℕ) : ℝ)) :=
      hP_ht1.trans (Real.one_le_rpow hC_H_ge1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hP_ht_R : ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) ≤ C_H ^ R :=
      hP_ht1.trans (one_le_pow₀ hC_H_ge1)
    refine ⟨P, hP_ne, hP_hom, hQ_hom, ?_, by simpa [R, Nat.cast_sum] using hP_ht_exp,
      hQ_bound_of_H P hP_hom hP_sub hP_ht_R⟩
    intro β hβ i
    have hβH : β ∈ H := mem_blockHomogFinset.mpr (hQ_hom β hβ)
    by_contra hgt; push Not at hgt
    have : 0 < bad.card := Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβH, i, hgt⟩⟩
    omega
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    have hDq_pos : 0 < D' * q := Nat.mul_pos hD'_pos hq_pos
    have hDq_lt : D' * q < s := hD'_eq ▸ hdim_lt
    let eH : Fin s ≃ H := H.equivFin.symm
    let eBad : Fin q ≃ bad := bad.equivFin.symm
    let eRow : Fin (D' * q) ≃ Fin D' × Fin q := finProdFinEquiv.symm
    have hInt_mul : ∀ f g : MvPolynomial (Fin p × Fin m) K,
        (∀ β, isIntCoord b (f.coeff β)) → (∀ β, isIntCoord b (g.coeff β)) →
        ∀ β, isIntCoord b ((f * g).coeff β) := by
      intro f g hf hg β
      rw [MvPolynomial.coeff_mul]
      exact isIntCoord_sum b _ _ fun x _ => isIntCoord_mul b hstruct (hf x.1) (hg x.2)
    have hL_props : ∀ hj : Fin p × Fin m,
        (∀ β, isIntCoord b ((blockLinearChange B_int (MvPolynomial.X hj)).coeff β)) ∧
        (mvBasisL1 b (blockLinearChange B_int (MvPolynomial.X hj)) ≤ C_B_int) := by
      intro hj
      unfold blockLinearChange; rw [MvPolynomial.aeval_X]
      constructor
      · intro β
        rw [MvPolynomial.coeff_sum]
        refine isIntCoord_sum b Finset.univ _ fun i _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs
        · simpa using hB_int_coord hj.2 i
        · simpa using isIntCoord_zero b
      · refine (mvBasisL1_sum_le b Finset.univ _).trans ?_
        refine (Finset.sum_le_sum fun i _ => ?_).trans (hCB_int_row hj.2)
        let term : MvPolynomial (Fin p × Fin m) K :=
          MvPolynomial.C (B_int hj.2 i) * MvPolynomial.X (hj.1, i)
        have hsub : term.support ⊆ ({Finsupp.single (hj.1, i) 1} : Finset ((Fin p × Fin m) →₀ ℕ)) := by
          intro β hβ
          have hc := MvPolynomial.mem_support_iff.mp hβ
          dsimp [term] at hc
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
          split_ifs at hc with heq
          · exact Finset.mem_singleton.mpr heq.symm
          · simp at hc
        calc mvBasisL1 b term
            ≤ ∑ β ∈ ({Finsupp.single (hj.1, i) 1} : Finset ((Fin p × Fin m) →₀ ℕ)),
                basisL1 b (term.coeff β) := by
              unfold mvBasisL1
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => basisL1_nonneg b _
          _ = basisL1 b (B_int hj.2 i) := by
              dsimp [term]
              rw [Finset.sum_singleton, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
    have hprod_ind : ∀ (n : ℕ) (seq : Fin n → Fin p × Fin m),
        let f := MvPolynomial.C ((den_1 : ℚ) • (1 : K)) *
          ∏ k : Fin n, blockLinearChange B_int (MvPolynomial.X (seq k))
        (∀ β, isIntCoord b (f.coeff β)) ∧
        (mvBasisL1 b f ≤ C_1 * (c_mul * C_B_int) ^ n) := by
      intro n
      induction n with
      | zero =>
        intro seq
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
        constructor
        · intro β; rw [MvPolynomial.coeff_C]
          split_ifs
          · exact h1_int_coord
          · exact isIntCoord_zero b
        · have hsub : (MvPolynomial.C ((den_1 : ℚ) • (1 : K)) :
              MvPolynomial (Fin p × Fin m) K).support ⊆ {0} := by
            intro β hβ
            have hc := MvPolynomial.mem_support_iff.mp hβ
            rw [MvPolynomial.coeff_C] at hc
            split_ifs at hc with h0
            · exact Finset.mem_singleton.mpr h0.symm
            · exact absurd rfl hc
          calc mvBasisL1 b (MvPolynomial.C ((den_1 : ℚ) • (1 : K)))
              ≤ ∑ β ∈ ({0} : Finset ((Fin p × Fin m) →₀ ℕ)),
                  basisL1 b ((MvPolynomial.C ((den_1 : ℚ) • (1 : K))).coeff β) := by
                unfold mvBasisL1
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => basisL1_nonneg b _
            _ = basisL1 b ((den_1 : ℚ) • (1 : K)) := by simp
            _ ≤ C_1 := le_max_right _ _
            _ = C_1 * (c_mul * C_B_int) ^ 0 := by simp
      | succ n ih =>
        intro seq
        have hrew : MvPolynomial.C ((den_1 : ℚ) • (1 : K)) *
            ∏ k : Fin (n + 1), blockLinearChange B_int (MvPolynomial.X (seq k)) =
            (MvPolynomial.C ((den_1 : ℚ) • (1 : K)) *
              ∏ k : Fin n, blockLinearChange B_int (MvPolynomial.X (seq k.succ))) *
            blockLinearChange B_int (MvPolynomial.X (seq 0)) := by
          rw [Fin.prod_univ_succ]; ring
        obtain ⟨ih_int, ih_bd⟩ := ih (fun k => seq k.succ)
        obtain ⟨hL_int, hL_bd⟩ := hL_props (seq 0)
        dsimp only
        rw [hrew]
        refine ⟨hInt_mul _ _ ih_int hL_int, ?_⟩
        refine (mvBasisL1_mul_le b (by linarith) hL1_mul_b _ _).trans ?_
        have h1 := mul_le_mul_of_nonneg_left ih_bd (show 0 ≤ c_mul by linarith)
        have h2 := mul_le_mul h1 hL_bd (mvBasisL1_nonneg b _)
          (mul_nonneg (by linarith) (mul_nonneg (by linarith) (pow_nonneg (by nlinarith) _)))
        calc c_mul * _ * _
            ≤ c_mul * (C_1 * (c_mul * C_B_int) ^ n) * C_B_int := h2
          _ = C_1 * (c_mul * C_B_int) ^ (n + 1) := by rw [pow_succ]; ring
    have hpoly_bound : ∀ α ∈ H,
        let f := (den_1 : ℚ) • blockLinearChange B_int (MvPolynomial.monomial α 1)
        (∀ β : (Fin p × Fin m) →₀ ℕ, isIntCoord b (f.coeff β)) ∧
        (mvBasisL1 b f ≤ C_A ^ R) := by
      intro α hα
      have hdeg_sum : ∑ hj ∈ α.support, α hj = R := by
        have h1 : ∑ hj ∈ α.support, α hj = ∑ hj : Fin p × Fin m, α hj :=
          Finset.sum_subset (Finset.subset_univ _) fun hj _ hnot =>
            Finsupp.notMem_support_iff.mp hnot
        rw [h1, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun h _ => mem_blockHomogFinset.mp hα h
      let Llist : List (Fin p × Fin m) :=
        α.support.toList.flatMap fun hj => List.replicate (α hj) hj
      have hlen : Llist.length = R := by
        rw [List.length_flatMap]
        simp only [List.length_replicate]
        have hsum_list : (α.support.toList.map fun hj => α hj).sum = ∑ hj ∈ α.support, α hj := by
          simp
        exact hsum_list.trans hdeg_sum
      let seq : Fin R → Fin p × Fin m := fun k => Llist.get (k.cast hlen.symm)
      have hprod_eq : ∏ k : Fin R, blockLinearChange B_int (MvPolynomial.X (seq k)) =
          blockLinearChange B_int (MvPolynomial.monomial α 1) := by
        rw [MvPolynomial.monomial_eq, map_mul,
          show blockLinearChange B_int (MvPolynomial.C (1 : K)) = 1 by simp [blockLinearChange],
          one_mul, Finsupp.prod, map_prod]
        simp_rw [map_pow]
        have hprod_flatMap : ∀ (f : (Fin p × Fin m) → List (MvPolynomial (Fin p × Fin m) K))
            (l : List (Fin p × Fin m)),
            (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := fun f l => by
          induction l with
          | nil => simp
          | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
        have hlist_prod : (Llist.map fun hj => blockLinearChange B_int (MvPolynomial.X hj)).prod =
            ∏ hj ∈ α.support, blockLinearChange B_int (MvPolynomial.X hj) ^ α hj := by
          dsimp [Llist]
          rw [List.map_flatMap, hprod_flatMap]
          have hrep : ∀ hj, (List.map (fun x => blockLinearChange B_int (MvPolynomial.X x))
              (List.replicate (α hj) hj)).prod =
              blockLinearChange B_int (MvPolynomial.X hj) ^ α hj := fun hj => by
            rw [List.map_replicate, List.prod_replicate]
          simp_rw [hrep]
          exact Finset.prod_map_toList α.support _
        rw [← hlist_prod]
        have hfin_prod : ∏ k : Fin R, blockLinearChange B_int (MvPolynomial.X (seq k)) =
            (List.ofFn fun k : Fin R => blockLinearChange B_int (MvPolynomial.X (seq k))).prod :=
          List.prod_ofFn.symm
        rw [hfin_prod]
        congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          simp [seq]
      have hsmul_eq : (den_1 : ℚ) • blockLinearChange B_int (MvPolynomial.monomial α 1) =
          MvPolynomial.C ((den_1 : ℚ) • (1 : K)) *
            ∏ k : Fin R, blockLinearChange B_int (MvPolynomial.X (seq k)) := by
        rw [hprod_eq]
        ext β
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul]
        simp [Algebra.smul_def]
      obtain ⟨h_int, h_bd⟩ := hprod_ind R seq
      dsimp only
      rw [hsmul_eq]
      refine ⟨h_int, h_bd.trans ?_⟩
      have hR_pos : 0 < R := by
        have hp_pos : 0 < p := by
          by_contra hp0
          have : p = 0 := by omega
          subst this
          have hpos_lhs : (0 : ℝ) < (m : ℝ) * ((K_mult : ℝ) * (D : ℝ)) := by
            have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have : (0 : ℝ) < (K_mult : ℝ) := Nat.cast_pos.mpr (by omega)
            have : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
            positivity
          linarith
        have h0_le : r ⟨0, hp_pos⟩ ≤ R :=
          Finset.single_le_sum (fun h _ => Nat.zero_le (r h)) (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p))
        have := hr ⟨0, hp_pos⟩
        omega
      calc C_1 * (c_mul * C_B_int) ^ R
          ≤ C_1 ^ R * (c_mul * C_B_int) ^ R :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ hC_1_ge1 hR_pos.ne') (pow_nonneg (by nlinarith) _)
        _ = C_A ^ R := by dsimp [C_A]; rw [← mul_pow, mul_assoc]
    let mat_K : Fin q → Fin s → K := fun t j =>
      ((den_1 : ℚ) • blockLinearChange B_int (MvPolynomial.monomial (eH j).1 1)).coeff (eBad t).1
    have hmat_int : ∀ t j, isIntCoord b (mat_K t j) := fun t j =>
      (hpoly_bound (eH j).1 (eH j).2).1 (eBad t).1
    let Az : Matrix (Fin (D' * q)) (Fin s) ℤ := fun row j =>
      let pq := eRow row
      (b.repr (mat_K pq.2 j) pq.1).num
    have hAz_cast : ∀ row j, (Az row j : ℚ) = b.repr (mat_K (eRow row).2 j) (eRow row).1 := by
      intro row j
      obtain ⟨z, hz⟩ := hmat_int (eRow row).2 j (eRow row).1
      dsimp [Az]; rw [hz, Rat.num_intCast]
    have hAz_bound : ∀ row j, |(Az row j : ℝ)| ≤ C_A ^ R := by
      intro row j
      have hcast : (Az row j : ℝ) = ((b.repr (mat_K (eRow row).2 j) (eRow row).1 : ℚ) : ℝ) := by
        exact_mod_cast hAz_cast row j
      rw [hcast]
      refine (abs_coord_le_basisL1 b _ _).trans ?_
      have hf := (hpoly_bound (eH j).1 (eH j).2).2
      by_cases hmem : (eBad (eRow row).2).1 ∈
          ((den_1 : ℚ) • blockLinearChange B_int (MvPolynomial.monomial (eH j).1 1)).support
      · dsimp [mat_K]; unfold mvBasisL1 at hf
        let poly := (den_1 : ℚ) • blockLinearChange B_int (MvPolynomial.monomial (eH j).1 1)
        exact (Finset.single_le_sum (f := fun β => basisL1 b (poly.coeff β))
          (fun β _ => basisL1_nonneg b _) hmem).trans hf
      · rw [show mat_K (eRow row).2 j = 0 from MvPolynomial.notMem_support_iff.mp hmem,
          basisL1_zero]
        exact pow_nonneg (by linarith) _
    obtain ⟨t_vec, ht_ne, ht_mul, ht_bd⟩ :=
      siegel_lemma_int_of_bound hDq_pos hDq_lt Az (C_A ^ R) (one_le_pow₀ hC_A_ge1) hAz_bound
    let P : MvPolynomial (Fin p × Fin m) ℤ :=
      ∑ j : Fin s, MvPolynomial.monomial (eH j).1 (t_vec j)
    have hP_coeff : ∀ j : Fin s, P.coeff (eH j).1 = t_vec j := by
      intro j; dsimp [P]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
      · simp
      · intro j' _ hne
        have hne_idx : (eH j').1 ≠ (eH j).1 := fun e => hne (eH.injective (Subtype.ext e))
        simp [MvPolynomial.coeff_monomial, hne_idx]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hP_ne : P ≠ 0 := by
      intro h0; apply ht_ne; funext j
      have := congrArg (fun f : MvPolynomial (Fin p × Fin m) ℤ => f.coeff (eH j).1) h0
      rw [hP_coeff j] at this; simpa using this
    have hP_sub : ∀ α ∈ P.support, α ∈ H := by
      intro α hα
      have hc := MvPolynomial.mem_support_iff.mp hα
      dsimp [P] at hc; rw [MvPolynomial.coeff_sum] at hc
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      rw [MvPolynomial.coeff_monomial] at hj
      split_ifs at hj with heq
      · subst heq; exact (eH j).2
      · exact absurd rfl hj
    have hP_hom : isBlockHomog r P := fun α hα h => mem_blockHomogFinset.mp (hP_sub α hα) h
    let Q := blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)
    have hQ_hom : isBlockHomog r Q := by
      apply isBlockHomog_blockLinearChange
      intro β hβ h
      have hc := MvPolynomial.mem_support_iff.mp hβ
      rw [MvPolynomial.coeff_map] at hc
      exact hP_hom β (MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])) h
    have hexp_le : ((D' * q : ℕ) : ℝ) / ((s : ℝ) - ((D' * q : ℕ) : ℝ)) ≤
        1 / ((K_mult - 1 : ℕ) : ℝ) := by
      have h1 : (K_mult : ℝ) * ((D' * q : ℕ) : ℝ) ≤ (s : ℝ) := by
        have : K_mult * (D' * q) ≤ s := by
          have : K_mult * (D * q) < s := by simpa [mul_assoc] using hK_mul_D
          rw [hD'_eq]; omega
        exact_mod_cast this
      have hsub_pos : (0 : ℝ) < (s : ℝ) - ((D' * q : ℕ) : ℝ) := by
        have : ((D' * q : ℕ) : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hDq_lt
        linarith
      have hKm1_pos : (0 : ℝ) < ((K_mult - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < K_mult - 1 by omega)
      rw [div_le_div_iff₀ hsub_pos hKm1_pos]
      have hKm1_eq : ((K_mult - 1 : ℕ) : ℝ) = (K_mult : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ K_mult by omega), Nat.cast_one]
      rw [hKm1_eq]; linarith
    have hP_ht_exp : ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) ≤
        C_H ^ ((R : ℝ) / ((K_mult - 1 : ℕ) : ℝ)) := by
      have hsup : ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) ≤
          ((s : ℝ) * C_A ^ R) ^ (((D' * q : ℕ) : ℝ) / ((s : ℝ) - ((D' * q : ℕ) : ℝ))) := by
        by_cases hP_empty : P.support = ∅
        · rw [hP_empty]; simp; positivity
        · obtain ⟨α, hα_mem, hα_max⟩ :=
            Finset.exists_mem_eq_sup P.support (Finset.nonempty_iff_ne_empty.mpr hP_empty)
              (fun a => (P.coeff a).natAbs)
          let j : Fin s := eH.symm ⟨α, hP_sub α hα_mem⟩
          have hj_eq : (eH j).1 = α := by simp [j]
          rw [hα_max, ← hj_eq, hP_coeff j, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          exact ht_bd j
      refine hsup.trans ?_
      have hbase_le : (s : ℝ) * C_A ^ R ≤ C_H ^ R := by
        calc (s : ℝ) * C_A ^ R
            ≤ ((2 : ℝ) ^ m) ^ R * C_A ^ R :=
              mul_le_mul_of_nonneg_right hs_le_pow (pow_nonneg (by linarith) _)
          _ = C_H ^ R := by rw [← mul_pow]
      have hbase_ge1 : (1 : ℝ) ≤ C_H ^ R := one_le_pow₀ hC_H_ge1
      calc ((s : ℝ) * C_A ^ R) ^ (((D' * q : ℕ) : ℝ) / ((s : ℝ) - ((D' * q : ℕ) : ℝ)))
          ≤ (C_H ^ R) ^ (((D' * q : ℕ) : ℝ) / ((s : ℝ) - ((D' * q : ℕ) : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hbase_le
              (div_nonneg (Nat.cast_nonneg _) (by
                have : ((D' * q : ℕ) : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hDq_lt
                linarith))
        _ ≤ (C_H ^ R) ^ (1 / ((K_mult - 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
        _ = C_H ^ ((R : ℝ) / ((K_mult - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
    have hP_ht_R : ((P.support.sup (fun α => (P.coeff α).natAbs) : ℕ) : ℝ) ≤ C_H ^ R := by
      refine hP_ht_exp.trans ?_
      have hexp : (R : ℝ) / ((K_mult - 1 : ℕ) : ℝ) ≤ (R : ℝ) :=
        div_le_self (Nat.cast_nonneg R) (by exact_mod_cast (show 1 ≤ K_mult - 1 by omega))
      exact (Real.rpow_le_rpow_of_exponent_le hC_H_ge1 hexp).trans_eq (Real.rpow_natCast _ _)
    refine ⟨P, hP_ne, hP_hom, hQ_hom, ?_, by simpa [R, Nat.cast_sum] using hP_ht_exp,
      hQ_bound_of_H P hP_hom hP_sub hP_ht_R⟩
    intro β hβ i
    have hβH : β ∈ H := mem_blockHomogFinset.mpr (hQ_hom β hβ)
    by_contra hgt; push Not at hgt
    have hβ_bad : β ∈ bad := Finset.mem_filter.mpr ⟨hβH, i, hgt⟩
    let t : Fin q := eBad.symm ⟨β, hβ_bad⟩
    have hK_zero : ∑ j : Fin s, (t_vec j : ℚ) • mat_K t j = 0 := by
      have hcoord : ∀ d : Fin D', ∑ j : Fin s, b.repr (mat_K t j) d * (t_vec j : ℚ) = 0 := by
        intro d
        let row : Fin (D' * q) := eRow.symm (d, t)
        have h0 : ∑ j : Fin s, Az row j * t_vec j = 0 := congrFun ht_mul row
        have hq0 : ∑ j : Fin s, (Az row j : ℚ) * (t_vec j : ℚ) = 0 := by exact_mod_cast h0
        simpa [hAz_cast, row] using hq0
      conv_lhs =>
        arg 2; ext j
        rw [← b.sum_repr (mat_K t j), Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro d _
      have hfac : ∑ j : Fin s, (t_vec j : ℚ) • (b.repr (mat_K t j) d • b d) =
          (∑ j : Fin s, b.repr (mat_K t j) d * (t_vec j : ℚ)) • b d := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl; intro j _; rw [smul_smul, mul_comm]
      rw [hfac, hcoord d, zero_smul]
    have hscale_hom : ∀ α ∈ H,
        blockLinearChange B_int (MvPolynomial.monomial α 1) =
          ((den_B : ℚ) ^ R) • blockLinearChange B_K (MvPolynomial.monomial α 1) := by
      intro α hα
      have hsum_deg : ∑ hj ∈ α.support, α hj = R := by
        have h1 : ∑ hj ∈ α.support, α hj = ∑ hj : Fin p × Fin m, α hj :=
          Finset.sum_subset (Finset.subset_univ _) fun hj _ hnot =>
            Finsupp.notMem_support_iff.mp hnot
        rw [h1, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun h _ => mem_blockHomogFinset.mp hα h
      rw [MvPolynomial.monomial_eq, map_mul, map_mul,
        show blockLinearChange B_int (MvPolynomial.C (1 : K)) = 1 by simp [blockLinearChange],
        show blockLinearChange B_K (MvPolynomial.C (1 : K)) = 1 by simp [blockLinearChange],
        one_mul, one_mul, Finsupp.prod, map_prod, map_prod]
      have hfactor : ∀ hj : Fin p × Fin m,
          blockLinearChange B_int (MvPolynomial.X hj) =
            MvPolynomial.C ((den_B : ℚ) • (1 : K)) *
              blockLinearChange B_K (MvPolynomial.X hj) := by
        intro hj
        simp only [blockLinearChange, MvPolynomial.aeval_X, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i' _
        rw [← mul_assoc, ← map_mul]
        congr 2; simp [B_int, Algebra.smul_def]
      calc ∏ hj ∈ α.support, blockLinearChange B_int (MvPolynomial.X hj ^ α hj)
          = ∏ hj ∈ α.support,
              MvPolynomial.C (((den_B : ℚ) • (1 : K)) ^ α hj) *
                blockLinearChange B_K (MvPolynomial.X hj ^ α hj) := by
            apply Finset.prod_congr rfl; intro hj _
            rw [map_pow, map_pow, hfactor hj, mul_pow, ← map_pow, ← map_pow]
        _ = (∏ hj ∈ α.support, MvPolynomial.C (((den_B : ℚ) • (1 : K)) ^ α hj)) *
              ∏ hj ∈ α.support, blockLinearChange B_K (MvPolynomial.X hj ^ α hj) :=
            Finset.prod_mul_distrib
        _ = MvPolynomial.C (((den_B : ℚ) • (1 : K)) ^ (∑ hj ∈ α.support, α hj)) *
              ∏ hj ∈ α.support, blockLinearChange B_K (MvPolynomial.X hj ^ α hj) := by
            rw [← map_prod, Finset.prod_pow_eq_pow_sum]
        _ = ((den_B : ℚ) ^ R) •
              ∏ hj ∈ α.support, blockLinearChange B_K (MvPolynomial.X hj ^ α hj) := by
            rw [hsum_deg]
            ext β
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Algebra.smul_def,
              Algebra.smul_def, mul_one, map_pow]
    have hcoeff_map_K : ∀ j : Fin s,
        ((blockLinearChange B_K (MvPolynomial.monomial (eH j).1 1)).coeff β : ℝ) =
          (blockLinearChange M⁻¹ (MvPolynomial.monomial (eH j).1 1)).coeff β := by
      intro j
      have hcomm : (MvPolynomial.map (σ := Fin p × Fin m) K.val.toRingHom).comp
          (blockLinearChange (p := p) B_K).toRingHom =
          (blockLinearChange (p := p) M⁻¹).toRingHom.comp
            (MvPolynomial.map (σ := Fin p × Fin m) K.val.toRingHom) := by
        apply MvPolynomial.ringHom_ext
        · intro k; simp [blockLinearChange]
        · rintro ⟨h', j'⟩; simp [blockLinearChange, B_K]
      have := congrArg (fun f => (f (MvPolynomial.monomial (eH j).1 1)).coeff β) hcomm
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.coeff_map, MvPolynomial.map_monomial, map_one] at this
      exact this
    have hQ_coeff_zero : Q.coeff β = 0 := by
      have hscale_ne : ((den_1 : ℝ) * (den_B : ℝ) ^ R) ≠ 0 := by
        have h1 : (den_1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_1_pos.ne'
        have h2 : (den_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_B_pos.ne'
        positivity
      have hR_zero : ((den_1 : ℝ) * (den_B : ℝ) ^ R) * Q.coeff β = 0 := by
        have hval := congrArg (fun x : K => (x : ℝ)) hK_zero
        simp only [Subalgebra.coe_zero, AddSubmonoidClass.coe_finsetSum] at hval
        have hQ_exp : Q.coeff β =
            ∑ j : Fin s, (t_vec j : ℝ) *
              (blockLinearChange M⁻¹ (MvPolynomial.monomial (eH j).1 1)).coeff β := by
          dsimp [Q, P]
          rw [map_sum, map_sum, MvPolynomial.coeff_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [MvPolynomial.map_monomial,
            show MvPolynomial.monomial (eH j).1 ((Int.castRingHom ℝ) (t_vec j)) =
              MvPolynomial.C (t_vec j : ℝ) * MvPolynomial.monomial (eH j).1 1 by
              rw [MvPolynomial.C_mul_monomial, mul_one]; rfl,
            map_mul, show blockLinearChange M⁻¹ (MvPolynomial.C (t_vec j : ℝ)) =
              MvPolynomial.C (t_vec j : ℝ) by simp [blockLinearChange],
            MvPolynomial.coeff_C_mul]
        rw [hQ_exp, Finset.mul_sum]
        calc ∑ j : Fin s, ((den_1 : ℝ) * (den_B : ℝ) ^ R) *
                ((t_vec j : ℝ) * (blockLinearChange M⁻¹ (MvPolynomial.monomial (eH j).1 1)).coeff β)
            = ∑ j : Fin s, (((t_vec j : ℚ) • mat_K t j : K) : ℝ) := by
              apply Finset.sum_congr rfl; intro j _
              dsimp [mat_K]
              have hsc := congrArg (fun f : MvPolynomial (Fin p × Fin m) K => f.coeff β)
                (hscale_hom (eH j).1 (eH j).2)
              have ht_eq : (eBad t).1 = β := by simp [t]
              rw [ht_eq]
              have hsc' : (((blockLinearChange B_int (MvPolynomial.monomial (eH j).1 1)).coeff β : K) : ℝ) =
                  ((den_B : ℝ) ^ R) * (blockLinearChange M⁻¹ (MvPolynomial.monomial (eH j).1 1)).coeff β := by
                rw [hsc, MvPolynomial.coeff_smul, ← hcoeff_map_K j]
                simp [Algebra.smul_def, map_pow, map_natCast]
              change ((den_1 : ℝ) * (den_B : ℝ) ^ R) *
                  ((t_vec j : ℝ) * (blockLinearChange M⁻¹ (MvPolynomial.monomial (eH j).1 1)).coeff β) =
                ((t_vec j : ℝ) * ((den_1 : ℝ) * (((blockLinearChange B_int (MvPolynomial.monomial (eH j).1 1)).coeff β : K) : ℝ)))
              rw [hsc']; ring
          _ = 0 := hval
      exact (mul_eq_zero.mp hR_zero).resolve_left hscale_ne
    exact MvPolynomial.mem_support_iff.mp hβ hQ_coeff_zero

end BalancedHeight

/-! ### 2. Small-weight Hasse derivative bound and vanishing -/

section BlockHasse

/-- Multi-index Hasse derivative `D_I P` directly on `MvPolynomial (Fin p × Fin m) R`. -/
noncomputable def blockHasseDeriv {p m : ℕ} {R : Type*} [CommRing R]
    (I : (Fin p × Fin m) →₀ ℕ) :
    MvPolynomial (Fin p × Fin m) R →ₗ[R] MvPolynomial (Fin p × Fin m) R :=
  (MvPolynomial.renameEquiv R finProdFinEquiv.symm).toLinearMap.comp
    ((mvHasseDeriv (Finsupp.mapDomain finProdFinEquiv I)).comp
      (MvPolynomial.renameEquiv R finProdFinEquiv).toLinearMap)

/-- Weighted index `∑ h, (blockDeg I h) / (r h)` of a multi-index `I : (Fin p × Fin m) →₀ ℕ`. -/
noncomputable def blockWeight {p m : ℕ} (r : Fin p → ℕ) (I : (Fin p × Fin m) →₀ ℕ) : ℝ :=
  ∑ h : Fin p, (blockDeg I h : ℝ) / (r h : ℝ)

lemma blockHasseDeriv_map {p m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : (Fin p × Fin m) →₀ ℕ) (P : MvPolynomial (Fin p × Fin m) R) :
    blockHasseDeriv I (MvPolynomial.map f P) = MvPolynomial.map f (blockHasseDeriv I P) := by
  unfold blockHasseDeriv
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, MvPolynomial.renameEquiv_apply]
  rw [show MvPolynomial.rename finProdFinEquiv (MvPolynomial.map f P) =
      MvPolynomial.map f (MvPolynomial.rename finProdFinEquiv P) by
        simp [MvPolynomial.map_rename],
    mvHasseDeriv_map]
  simp [MvPolynomial.map_rename]

lemma blockHasseDeriv_coeff {p m : ℕ} {R : Type*} [CommRing R]
    (I : (Fin p × Fin m) →₀ ℕ) (P : MvPolynomial (Fin p × Fin m) R)
    (β : (Fin p × Fin m) →₀ ℕ) :
    (blockHasseDeriv I P).coeff β =
      ((∏ hj : Fin p × Fin m, Nat.choose (β hj + I hj) (I hj) : ℕ) : R) * P.coeff (β + I) := by
  unfold blockHasseDeriv
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, MvPolynomial.renameEquiv_apply]
  have hcomp : (⇑finProdFinEquiv.symm ∘ ⇑finProdFinEquiv : Fin p × Fin m → Fin p × Fin m) = id := by
    funext x; exact finProdFinEquiv.symm_apply_apply x
  have hsymm : β = Finsupp.mapDomain finProdFinEquiv.symm (Finsupp.mapDomain finProdFinEquiv β) := by
    rw [← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id]
  conv_lhs => rw [hsymm]
  rw [MvPolynomial.coeff_rename_mapDomain _ finProdFinEquiv.symm.injective,
    mvHasseDeriv_coeff, ← Finsupp.mapDomain_add,
    MvPolynomial.coeff_rename_mapDomain _ finProdFinEquiv.injective]
  congr 1; congr 1
  unfold mvChoose
  rw [← Equiv.prod_comp finProdFinEquiv]
  apply Finset.prod_congr rfl; intro hj _
  have happly : ∀ u : (Fin p × Fin m) →₀ ℕ,
      (Finsupp.mapDomain finProdFinEquiv u) (finProdFinEquiv hj) = u hj := fun u =>
    Finsupp.mapDomain_apply_of_injective finProdFinEquiv.injective u hj
  rw [happly (β + I), happly I, Finsupp.add_apply]

/-- Block-degree of `blockHasseDeriv I P`. -/
lemma isBlockHomog_blockHasseDeriv {p m : ℕ} {R : Type*} [CommRing R]
    (I : (Fin p × Fin m) →₀ ℕ) (r : Fin p → ℕ)
    {P : MvPolynomial (Fin p × Fin m) R} (hP : isBlockHomog r P) :
    isBlockHomog (fun h => r h - blockDeg I h) (blockHasseDeriv I P) := by
  intro β hβ h
  have hc := MvPolynomial.mem_support_iff.mp hβ
  rw [blockHasseDeriv_coeff] at hc
  have hmem : β + I ∈ P.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
  have hdeg := hP (β + I) hmem h
  change blockDeg β h = r h - blockDeg I h
  have hadd : blockDeg (β + I) h = blockDeg β h + blockDeg I h := by
    unfold blockDeg; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; rfl
  omega

/-- Leibniz rule for `blockHasseDeriv`. -/
lemma blockHasseDeriv_mul {p m : ℕ} {R : Type*} [CommRing R]
    (I : (Fin p × Fin m) →₀ ℕ) (f g : MvPolynomial (Fin p × Fin m) R) :
    blockHasseDeriv I (f * g) =
      ∑ x ∈ Finset.antidiagonal I, blockHasseDeriv x.1 f * blockHasseDeriv x.2 g := by
  have hcomp1 : (⇑finProdFinEquiv ∘ ⇑finProdFinEquiv.symm : Fin (p * m) → Fin (p * m)) = id := by
    funext u; exact finProdFinEquiv.apply_symm_apply u
  have hcomp2 : (⇑finProdFinEquiv.symm ∘ ⇑finProdFinEquiv : Fin p × Fin m → Fin p × Fin m) = id := by
    funext u; exact finProdFinEquiv.symm_apply_apply u
  have hmap_sub : ∀ (a b : Fin (p * m) →₀ ℕ),
      Finsupp.mapDomain finProdFinEquiv.symm (a - b) =
        Finsupp.mapDomain finProdFinEquiv.symm a - Finsupp.mapDomain finProdFinEquiv.symm b := by
    intro a b; ext u
    have h1 : (Finsupp.mapDomain finProdFinEquiv.symm (a - b)) u =
        (a - b) (finProdFinEquiv u) := by
      have := Finsupp.mapDomain_apply_of_injective finProdFinEquiv.symm.injective (a - b) (finProdFinEquiv u)
      simpa using this
    have h2 : (Finsupp.mapDomain finProdFinEquiv.symm a) u = a (finProdFinEquiv u) := by
      have := Finsupp.mapDomain_apply_of_injective finProdFinEquiv.symm.injective a (finProdFinEquiv u)
      simpa using this
    have h3 : (Finsupp.mapDomain finProdFinEquiv.symm b) u = b (finProdFinEquiv u) := by
      have := Finsupp.mapDomain_apply_of_injective finProdFinEquiv.symm.injective b (finProdFinEquiv u)
      simpa using this
    rw [h1, Finsupp.tsub_apply, Finsupp.tsub_apply, h2, h3]
  have hmap_le : ∀ (a b : Fin (p * m) →₀ ℕ),
      a ≤ b ↔ Finsupp.mapDomain finProdFinEquiv.symm a ≤ Finsupp.mapDomain finProdFinEquiv.symm b := by
    intro a b; constructor
    · intro h u
      have h1 : (Finsupp.mapDomain finProdFinEquiv.symm a) u = a (finProdFinEquiv u) := by
        simpa using Finsupp.mapDomain_apply_of_injective finProdFinEquiv.symm.injective a (finProdFinEquiv u)
      have h2 : (Finsupp.mapDomain finProdFinEquiv.symm b) u = b (finProdFinEquiv u) := by
        simpa using Finsupp.mapDomain_apply_of_injective finProdFinEquiv.symm.injective b (finProdFinEquiv u)
      rw [h1, h2]; exact h _
    · intro h v
      have := h (finProdFinEquiv.symm v)
      rwa [Finsupp.mapDomain_apply_of_injective finProdFinEquiv.symm.injective,
           Finsupp.mapDomain_apply_of_injective finProdFinEquiv.symm.injective] at this
  unfold blockHasseDeriv
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, MvPolynomial.renameEquiv_apply,
    map_mul]
  rw [mvHasseDeriv_mul, map_sum]
  refine Finset.sum_bij
    (fun J _ => (Finsupp.mapDomain finProdFinEquiv.symm J,
                 I - Finsupp.mapDomain finProdFinEquiv.symm J)) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_antidiagonal]
    have hle : J ≤ Finsupp.mapDomain finProdFinEquiv I := (mem_mvIic.mp hJ)
    have hle' : Finsupp.mapDomain finProdFinEquiv.symm J ≤ I := by
      have := (hmap_le J (Finsupp.mapDomain finProdFinEquiv I)).mp hle
      rwa [← Finsupp.mapDomain_comp, hcomp2, Finsupp.mapDomain_id] at this
    ext u
    have := hle' u
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  · intro J₁ _ J₂ _ heq
    have h1 := congrArg (Finsupp.mapDomain finProdFinEquiv) (Prod.mk.inj heq).1
    simp only [← Finsupp.mapDomain_comp, hcomp1, Finsupp.mapDomain_id] at h1
    exact h1
  · intro y hy
    rw [Finset.mem_antidiagonal] at hy
    refine ⟨Finsupp.mapDomain finProdFinEquiv y.1, ?_, ?_⟩
    · rw [mem_mvIic, hmap_le]
      simp only [← Finsupp.mapDomain_comp, hcomp2, Finsupp.mapDomain_id]
      intro u; rw [← hy, Finsupp.add_apply]; omega
    · refine Prod.ext ?_ ?_
      · rw [← Finsupp.mapDomain_comp, hcomp2, Finsupp.mapDomain_id]
      · rw [← Finsupp.mapDomain_comp, hcomp2, Finsupp.mapDomain_id, ← hy]
        ext u; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
  · intro J _
    rw [map_mul]
    congr 2
    · rw [← Finsupp.mapDomain_comp, hcomp1, Finsupp.mapDomain_id]
    · congr 1
      have : Finsupp.mapDomain finProdFinEquiv I - J =
          Finsupp.mapDomain finProdFinEquiv (I - Finsupp.mapDomain finProdFinEquiv.symm J) := by
        apply Finsupp.mapDomain_injective finProdFinEquiv.symm.injective
        rw [hmap_sub, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, hcomp2,
          Finsupp.mapDomain_id, Finsupp.mapDomain_id]
      exact congrArg mvHasseDeriv this

/-- **Clean evaluation bound for `blockHasseDeriv I P` on balanced multi-block polynomials**:
Uses the Leibniz rule and the weighted factor `W h = C_M * (Qh h) ^ (c_max + δ)` to absorb
every derivative order cleanly into `exp((c_max + δ) * blockWeight r I * T₁)`. -/
theorem eval_blockHasseDeriv_balanced_abs_le {p m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (P : MvPolynomial (Fin p × Fin m) ℤ)
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h)
    {ε δ T₀ T₁ : ℝ} (_hε : 0 ≤ ε) (hδ : 0 < δ)
    (c : Fin m → ℝ) (hc : ∑ i : Fin m, c i = 0)
    (hQ_hom : isBlockHomog r (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)))
    (hQ_bal : ∀ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
      ∀ i : Fin m, |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤ ε * (p : ℝ))
    (I : (Fin p × Fin m) →₀ ℕ)
    (x : Fin p → Fin m → ℤ) (Qh : Fin p → ℝ) (hQh_pos : ∀ h, 1 ≤ Qh h)
    (hT_lo : ∀ h, T₀ ≤ (r h : ℝ) * Real.log (Qh h))
    (hT_hi : ∀ h, (r h : ℝ) * Real.log (Qh h) ≤ T₁)
    (hx_bd : ∀ h i, |(M.mulVec (intVecToReal (x h))) i| ≤ (Qh h) ^ (c i - δ))
    {C_M c_max : ℝ} (hCM1 : 1 ≤ C_M) (hCM : ∀ i j : Fin m, |M i j| ≤ C_M)
    (hc_max : ∀ i : Fin m, |c i| ≤ c_max) :
    let Q := blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)
    |MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
        (MvPolynomial.map (Int.castRingHom ℝ) (blockHasseDeriv I P))| ≤
      (∑ β ∈ Q.support, |Q.coeff β|) *
        (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) *
        Real.exp (-δ * (p : ℝ) * T₀ +
          (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
          (c_max + δ) * blockWeight r I * T₁) := by
  intro Q
  have hpos_Qh : ∀ h, 0 < Qh h := fun h => by linarith [hQh_pos h]
  let G : Fin p × Fin m → ℝ := fun hi => (Qh hi.1) ^ (c hi.2 - δ)
  let W : Fin p → ℝ := fun h => C_M * (Qh h) ^ (c_max + δ)
  have hG_pos : ∀ hi, 0 < G hi := fun hi => Real.rpow_pos_of_pos (hpos_Qh hi.1) _
  have hW_nn : ∀ h, 0 ≤ W h := fun h =>
    mul_nonneg (by linarith) (Real.rpow_pos_of_pos (hpos_Qh h) _).le
  have hW_ge1 : ∀ (hi : Fin p × Fin m), 1 ≤ W hi.1 := fun hi => by
    have hc_max_nn : 0 ≤ c_max := (abs_nonneg (c hi.2)).trans (hc_max hi.2)
    have hpow : 1 ≤ (Qh hi.1) ^ (c_max + δ) :=
      Real.one_le_rpow (hQh_pos hi.1) (by linarith)
    dsimp [W]; nlinarith
  have hC_le_GW : ∀ hi : Fin p × Fin m, C_M ≤ G hi * W hi.1 := fun hi => by
    have h1 : 1 ≤ (Qh hi.1) ^ (c hi.2 + c_max) :=
      Real.one_le_rpow (hQh_pos hi.1) (by linarith [(abs_le.mp (hc_max hi.2)).1])
    calc C_M = C_M * 1 := (mul_one _).symm
      _ ≤ C_M * (Qh hi.1) ^ (c hi.2 + c_max) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = G hi * W hi.1 := by
          dsimp [G, W]
          rw [mul_left_comm, ← Real.rpow_add (hpos_Qh hi.1)]
          congr 2; ring
  have hQ_eq : MvPolynomial.map (Int.castRingHom ℝ) P = blockLinearChange M Q :=
    (blockLinearChange_inv_cancel M (isUnit_iff_ne_zero.mpr hdet) _).symm
  rw [← blockHasseDeriv_map, hQ_eq]
  -- Single linear factor bound
  have hL_bd : ∀ (hi : Fin p × Fin m) (I' : (Fin p × Fin m) →₀ ℕ),
      |MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
        (blockHasseDeriv I' (blockLinearChange M (MvPolynomial.X hi)))| ≤
        if I' = 0 ∨ ∃ j : Fin m, I' = Finsupp.single (hi.1, j) 1 then
          G hi * ∏ h : Fin p, W h ^ (blockDeg I' h)
        else 0 := by
    intro hi I'
    rw [show blockLinearChange M (MvPolynomial.X hi) =
        ∑ j : Fin m, MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j) by
          simp [blockLinearChange]]
    by_cases hI0 : I' = 0
    · subst hI0
      rw [ite_eq_left (Or.inl rfl)]
      have h0 : blockHasseDeriv 0 (∑ j : Fin m, MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j)) =
          ∑ j : Fin m, MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j) := by
        ext β; rw [blockHasseDeriv_coeff]; simp
      rw [h0]
      simp only [blockDeg, Finsupp.zero_apply, Finset.sum_const_zero, pow_zero,
        Finset.prod_const_one, mul_one]
      have hev : MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
          (∑ j : Fin m, MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j)) =
          (M.mulVec (intVecToReal (x hi.1))) hi.2 := by
        simp [Matrix.mulVec, dotProduct, intVecToReal]
      rw [hev]; exact hx_bd hi.1 hi.2
    · by_cases hex : ∃ j : Fin m, I' = Finsupp.single (hi.1, j) 1
      · rw [ite_eq_left (Or.inr hex)]
        obtain ⟨j₀, rfl⟩ := hex
        have hder : blockHasseDeriv (Finsupp.single (hi.1, j₀) 1)
            (∑ j : Fin m, MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j)) =
            MvPolynomial.C (M hi.2 j₀) := by
          ext β; rw [blockHasseDeriv_coeff]
          by_cases hβ0 : β = 0
          · subst hβ0
            rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.coeff_sum,
              Finset.sum_eq_single j₀]
            · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            · intro j _ hj
              rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, zero_add]
              have hne : Finsupp.single (hi.1, j) 1 ≠ Finsupp.single (hi.1, j₀) 1 := by
                intro e
                have := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f (hi.1, j₀)) e
                have hpair : (hi.1, j₀) ≠ (hi.1, j) := fun h => hj (Prod.mk.inj h).2.symm
                rw [Finsupp.single_eq_of_ne hpair, Finsupp.single_eq_same] at this
                omega
              rw [ite_eq_right hne, mul_zero]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hβ0), MvPolynomial.coeff_sum]
            have hsum0 : (∑ j : Fin m, (MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j) :
                MvPolynomial (Fin p × Fin m) ℝ).coeff (β + Finsupp.single (hi.1, j₀) 1)) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
              have hne : Finsupp.single (hi.1, j) 1 ≠ β + Finsupp.single (hi.1, j₀) 1 := by
                intro e
                have hsum_eq : ∑ u : Fin p × Fin m, (Finsupp.single (hi.1, j) 1 : (Fin p × Fin m) →₀ ℕ) u =
                    ∑ u : Fin p × Fin m, (β + Finsupp.single (hi.1, j₀) 1 : (Fin p × Fin m) →₀ ℕ) u := by rw [e]
                simp only [Finsupp.add_apply] at hsum_eq
                rw [Finset.sum_add_distrib] at hsum_eq
                have h1 : ∑ u : Fin p × Fin m, (Finsupp.single (hi.1, j) 1 : (Fin p × Fin m) →₀ ℕ) u = 1 := by simp
                have h2 : ∑ u : Fin p × Fin m, (Finsupp.single (hi.1, j₀) 1 : (Fin p × Fin m) →₀ ℕ) u = 1 := by simp
                have hβsum : ∑ u : Fin p × Fin m, β u = 0 := by omega
                apply hβ0; ext u
                exact (Finset.sum_eq_zero_iff.mp hβsum) u (Finset.mem_univ u)
              rw [ite_eq_right hne, mul_zero]
            rw [hsum0, mul_zero]
        rw [hder, MvPolynomial.eval_C]
        have hW_eq : ∏ h : Fin p, W h ^ (blockDeg (Finsupp.single (hi.1, j₀) 1) h) = W hi.1 := by
          rw [Finset.prod_eq_single hi.1]
          · have hbd1 : blockDeg (Finsupp.single (hi.1, j₀) 1) hi.1 = 1 := by
              unfold blockDeg; rw [Finset.sum_eq_single j₀]
              · simp
              · intro j _ hj; exact Finsupp.single_eq_of_ne fun e => hj (Prod.mk.inj e).2
              · intro hm; exact absurd (Finset.mem_univ j₀) hm
            rw [hbd1, pow_one]
          · intro h _ hh
            have hbd0 : blockDeg (Finsupp.single (hi.1, j₀) 1) h = 0 := by
              unfold blockDeg; apply Finset.sum_eq_zero; intro j _
              exact Finsupp.single_eq_of_ne fun e => hh (Prod.mk.inj e).1
            rw [hbd0, pow_zero]
          · intro hm; exact absurd (Finset.mem_univ hi.1) hm
        rw [hW_eq]
        exact (hCM hi.2 j₀).trans (hC_le_GW hi)
      · rw [ite_eq_right (by tauto)]
        have hder0 : blockHasseDeriv I'
            (∑ j : Fin m, MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j)) = 0 := by
          ext β; rw [blockHasseDeriv_coeff, MvPolynomial.coeff_sum]
          have hsum0 : (∑ j : Fin m, (MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j) :
              MvPolynomial (Fin p × Fin m) ℝ).coeff (β + I')) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            have hne : Finsupp.single (hi.1, j) 1 ≠ β + I' := by
              intro e
              have hsum_eq : ∑ u : Fin p × Fin m, (Finsupp.single (hi.1, j) 1) u =
                  ∑ u : Fin p × Fin m, (β + I') u := by rw [e]
              simp only [Finsupp.add_apply] at hsum_eq
              rw [Finset.sum_add_distrib] at hsum_eq
              have h1 : ∑ u : Fin p × Fin m, (Finsupp.single (hi.1, j) 1) u = 1 := by simp
              have hI_pos : 1 ≤ ∑ u : Fin p × Fin m, I' u := by
                by_contra hlt; push Not at hlt; apply hI0; ext u
                exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ u : Fin p × Fin m, I' u = 0))
                  u (Finset.mem_univ u)
              have hβ0 : β = 0 := by
                ext u
                exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ u : Fin p × Fin m, β u = 0))
                  u (Finset.mem_univ u)
              subst hβ0; simp at e
              exact hex ⟨j, e.symm⟩
            rw [ite_eq_right hne, mul_zero]
          rw [hsum0, mul_zero]; simp
        rw [hder0, map_zero, abs_zero]
  -- Induction on a list of linear factors
  have hlist_bd : ∀ (L : List (Fin p × Fin m)) (I' : (Fin p × Fin m) →₀ ℕ),
      |MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
        (blockHasseDeriv I' ((L.map fun hi => blockLinearChange M (MvPolynomial.X hi)).prod))| ≤
      ((m + 1 : ℕ) : ℝ) ^ L.length * (L.map G).prod * ∏ h : Fin p, W h ^ (blockDeg I' h) := by
    intro L
    induction L with
    | nil =>
      intro I'
      simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul]
      by_cases hI0 : I' = 0
      · subst hI0
        have h0 : blockHasseDeriv 0 (1 : MvPolynomial (Fin p × Fin m) ℝ) = 1 := by
          ext α; rw [blockHasseDeriv_coeff]; simp
        rw [h0, map_one, abs_one]
        simp [blockDeg]
      · have h0 : blockHasseDeriv I' (1 : MvPolynomial (Fin p × Fin m) ℝ) = 0 := by
          ext α; rw [blockHasseDeriv_coeff]
          rw [show (1 : MvPolynomial (Fin p × Fin m) ℝ).coeff (α + I') = 0 by
            rw [show (1 : MvPolynomial (Fin p × Fin m) ℝ) = MvPolynomial.C 1 by rfl,
              MvPolynomial.coeff_C, ite_eq_right]
            intro heq; apply hI0; ext u
            have hadd0 : α u + I' u = 0 := by
              have h1 := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f u) heq
              simpa [Finsupp.add_apply] using h1.symm
            exact Nat.eq_zero_of_add_eq_zero_left hadd0]
          simp
        rw [h0, map_zero, abs_zero]
        exact Finset.prod_nonneg fun h _ => pow_nonneg (hW_nn h) _
    | cons hd tl ih =>
      intro I'
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [blockHasseDeriv_mul, map_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      let allowed : Finset ((Fin p × Fin m) →₀ ℕ) :=
        insert 0 (Finset.univ.image fun j : Fin m => Finsupp.single (hd.1, j) 1)
      have hall_card : allowed.card ≤ m + 1 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
          (f := fun j : Fin m => Finsupp.single (hd.1, j) 1)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      let rhs : ℝ := ((m + 1 : ℕ) : ℝ) ^ tl.length * (G hd * (tl.map G).prod) *
        ∏ h : Fin p, W h ^ (blockDeg I' h)
      have hterm : ∀ y ∈ Finset.antidiagonal I',
          |MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
            (blockHasseDeriv y.1 (blockLinearChange M (MvPolynomial.X hd))) *
           MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
            (blockHasseDeriv y.2 ((tl.map fun hi => blockLinearChange M (MvPolynomial.X hi)).prod))| ≤
          if y.1 ∈ allowed then rhs else 0 := by
        intro y hy
        rw [abs_mul]
        have hmem_iff : y.1 ∈ allowed ↔ y.1 = 0 ∨ ∃ j : Fin m, y.1 = Finsupp.single (hd.1, j) 1 := by
          simp [allowed, eq_comm]
        have hl := hL_bd hd y.1
        by_cases ha : y.1 ∈ allowed
        · rw [ite_eq_left ha]
          rw [ite_eq_left (hmem_iff.mp ha)] at hl
          have hW_split : (∏ h : Fin p, W h ^ (blockDeg y.1 h)) *
              (∏ h : Fin p, W h ^ (blockDeg y.2 h)) =
              ∏ h : Fin p, W h ^ (blockDeg I' h) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro h _
            rw [← pow_add]
            congr 1
            have hy_sum := Finset.mem_antidiagonal.mp hy
            unfold blockDeg; rw [← Finset.sum_add_distrib, ← hy_sum]
            apply Finset.sum_congr rfl; intro j _; rfl
          have hprod_nn : 0 ≤ (tl.map G).prod :=
            List.prod_nonneg fun z hz => by
              rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact (hG_pos _).le
          calc |MvPolynomial.eval _ (blockHasseDeriv y.1 _)| *
                |MvPolynomial.eval _ (blockHasseDeriv y.2 _)|
              ≤ (G hd * ∏ h : Fin p, W h ^ (blockDeg y.1 h)) *
                  (((m + 1 : ℕ) : ℝ) ^ tl.length * (tl.map G).prod *
                    ∏ h : Fin p, W h ^ (blockDeg y.2 h)) :=
                mul_le_mul hl (ih y.2) (abs_nonneg _)
                  (mul_nonneg (hG_pos hd).le
                    (Finset.prod_nonneg fun h _ => pow_nonneg (hW_nn h) _))
            _ = rhs := by dsimp [rhs]; rw [← hW_split]; ring
        · rw [ite_eq_right ha]
          rw [ite_eq_right (fun h => ha (hmem_iff.mpr h))] at hl
          rw [le_antisymm hl (abs_nonneg _), zero_mul]
      simp_rw [map_mul]
      refine (Finset.sum_le_sum hterm).trans ?_
      have hfilter_card : ((Finset.antidiagonal I').filter fun y => y.1 ∈ allowed).card ≤ m + 1 := by
        have hinj : Set.InjOn Prod.fst
            (((Finset.antidiagonal I').filter fun y => y.1 ∈ allowed) :
              Set (((Fin p × Fin m) →₀ ℕ) × ((Fin p × Fin m) →₀ ℕ))) := by
          intro y₁ hy₁ y₂ hy₂ hfst
          have hs1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy₁).1
          have hs2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy₂).1
          exact Prod.ext hfst (add_left_cancel (hs1.trans (by rw [← hs2, hfst])))
        calc ((Finset.antidiagonal I').filter fun y => y.1 ∈ allowed).card
            = (((Finset.antidiagonal I').filter fun y => y.1 ∈ allowed).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ allowed.card := Finset.card_le_card fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
              exact (Finset.mem_filter.mp hy).2
          _ ≤ m + 1 := hall_card
      calc ∑ y ∈ Finset.antidiagonal I', (if y.1 ∈ allowed then rhs else 0)
          = ∑ _y ∈ (Finset.antidiagonal I').filter (fun y => y.1 ∈ allowed), rhs := by
            rw [Finset.sum_filter]
        _ = (((Finset.antidiagonal I').filter fun y => y.1 ∈ allowed).card : ℝ) * rhs := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m + 1 : ℕ) : ℝ) * rhs := by
            have hrhs_nn : 0 ≤ rhs := mul_nonneg
              (mul_nonneg (by positivity)
                (mul_nonneg (hG_pos hd).le (List.prod_nonneg fun z hz => by
                  rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact (hG_pos _).le)))
              (Finset.prod_nonneg fun h _ => pow_nonneg (hW_nn h) _)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfilter_card) hrhs_nn
        _ = ((m + 1 : ℕ) : ℝ) ^ (tl.length + 1) * (G hd * (tl.map G).prod) *
              ∏ h : Fin p, W h ^ (blockDeg I' h) := by
            dsimp [rhs]; rw [pow_succ]; ring
  -- Bound `∏ h, W h ^ (blockDeg I h)`
  have hW_tot : ∏ h : Fin p, W h ^ (blockDeg I h) ≤
      C_M ^ (∑ h : Fin p, blockDeg I h) * Real.exp ((c_max + δ) * blockWeight r I * T₁) := by
    have hprod_eq : ∏ h : Fin p, W h ^ (blockDeg I h) =
        C_M ^ (∑ h : Fin p, blockDeg I h) *
          Real.exp ((c_max + δ) * ∑ h : Fin p, (blockDeg I h : ℝ) * Real.log (Qh h)) := by
      have hterm : ∀ h : Fin p, W h ^ (blockDeg I h) =
          C_M ^ (blockDeg I h) * Real.exp ((c_max + δ) * ((blockDeg I h : ℝ) * Real.log (Qh h))) := by
        intro h; dsimp [W]
        rw [mul_pow, Real.rpow_def_of_pos (hpos_Qh h), ← Real.exp_nat_mul]
        congr 2; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum,
        ← Finset.mul_sum]
    rw [hprod_eq]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    apply Real.exp_le_exp.mpr
    by_cases hm0 : m = 0
    · have h0_deg : ∀ h : Fin p, blockDeg I h = 0 := fun h => by
        unfold blockDeg; apply Finset.sum_eq_zero; intro j _
        exact absurd j.isLt (by omega)
      have hbw0 : blockWeight r I = 0 := by
        unfold blockWeight; apply Finset.sum_eq_zero; intro h _; simp [h0_deg h]
      simp [h0_deg, hbw0]
    · have hsum_le : ∑ h : Fin p, (blockDeg I h : ℝ) * Real.log (Qh h) ≤ blockWeight r I * T₁ := by
        unfold blockWeight; rw [Finset.sum_mul]
        apply Finset.sum_le_sum; intro h _
        have hr_ne : (r h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hr h; omega)
        calc (blockDeg I h : ℝ) * Real.log (Qh h)
            = ((blockDeg I h : ℝ) / (r h : ℝ)) * ((r h : ℝ) * Real.log (Qh h)) := by
              field_simp [hr_ne]
          _ ≤ ((blockDeg I h : ℝ) / (r h : ℝ)) * T₁ :=
              mul_le_mul_of_nonneg_left (hT_hi h) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hc_delta_nn : 0 ≤ c_max + δ := by
        linarith [(abs_nonneg (c ⟨0, by omega⟩)).trans (hc_max ⟨0, by omega⟩)]
      calc (c_max + δ) * ∑ h : Fin p, (blockDeg I h : ℝ) * Real.log (Qh h)
          ≤ (c_max + δ) * (blockWeight r I * T₁) := mul_le_mul_of_nonneg_left hsum_le hc_delta_nn
        _ = (c_max + δ) * blockWeight r I * T₁ := by ring
  -- Expand `Q` as a sum of monomials
  have hQ_sum : blockLinearChange M Q =
      ∑ β ∈ Q.support, MvPolynomial.C (Q.coeff β) *
        blockLinearChange M (MvPolynomial.monomial β 1) := by
    conv_lhs => rw [Q.as_sum, map_sum]
    apply Finset.sum_congr rfl; intro β _
    rw [show MvPolynomial.monomial β (Q.coeff β) =
        MvPolynomial.C (Q.coeff β) * MvPolynomial.monomial β 1 by
          rw [MvPolynomial.C_mul_monomial, mul_one],
      map_mul, show blockLinearChange M (MvPolynomial.C (Q.coeff β)) =
        MvPolynomial.C (Q.coeff β) by simp [blockLinearChange]]
  rw [hQ_sum, map_sum, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ β ∈ Q.support,
          |MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
            (blockHasseDeriv I (MvPolynomial.C (Q.coeff β) *
              blockLinearChange M (MvPolynomial.monomial β 1)))|
      ≤ ∑ β ∈ Q.support, |Q.coeff β| *
          ((((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) *
            Real.exp (-δ * (p : ℝ) * T₀ +
              (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
              (c_max + δ) * blockWeight r I * T₁)) := by
        apply Finset.sum_le_sum; intro β hβ
        have hC_pull : blockHasseDeriv I (MvPolynomial.C (Q.coeff β) *
            blockLinearChange M (MvPolynomial.monomial β 1)) =
            MvPolynomial.C (Q.coeff β) *
              blockHasseDeriv I (blockLinearChange M (MvPolynomial.monomial β 1)) := by
          rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]
        rw [hC_pull, map_mul, MvPolynomial.eval_C, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        -- Convert `monomial β 1` into a list of length `∑ h, r h`
        let L : List (Fin p × Fin m) :=
          β.support.toList.flatMap fun hj => List.replicate (β hj) hj
        have hlen : L.length = ∑ h : Fin p, r h := by
          rw [List.length_flatMap]; simp only [List.length_replicate]
          have h1 : (β.support.toList.map fun hj => β hj).sum = ∑ hj ∈ β.support, β hj := by
            simp
          have h2 : ∑ hj ∈ β.support, β hj = ∑ hj : Fin p × Fin m, β hj :=
            Finset.sum_subset (Finset.subset_univ _) fun hj _ hnot =>
              Finsupp.notMem_support_iff.mp hnot
          rw [h1, h2, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun h _ => hQ_hom β hβ h
        have hprod_flatMap : ∀ {γ : Type} [CommMonoid γ] (f : (Fin p × Fin m) → List γ)
            (l : List (Fin p × Fin m)),
            (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := fun f l => by
          induction l with
          | nil => simp
          | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
        have hprod_L : (L.map fun hi => blockLinearChange M (MvPolynomial.X hi)).prod =
            blockLinearChange M (MvPolynomial.monomial β 1) := by
          dsimp [L]
          rw [List.map_flatMap, hprod_flatMap]
          have hrep : ∀ hj, (List.map (fun hi => blockLinearChange M (MvPolynomial.X hi))
              (List.replicate (β hj) hj)).prod =
              blockLinearChange M (MvPolynomial.X hj) ^ β hj := fun hj => by
            rw [List.map_replicate, List.prod_replicate]
          simp_rw [hrep]
          rw [Finset.prod_map_toList β.support _, MvPolynomial.monomial_eq, map_mul,
            show blockLinearChange M (MvPolynomial.C (1 : ℝ)) = 1 by simp [blockLinearChange],
            one_mul, Finsupp.prod, map_prod]
          apply Finset.prod_congr rfl; intro hj _; rw [map_pow]
        have hG_L : (L.map G).prod = ∏ h : Fin p, ∏ i : Fin m, ((Qh h) ^ (c i - δ)) ^ β (h, i) := by
          dsimp [L]
          rw [List.map_flatMap, hprod_flatMap]
          have hrep : ∀ hj, (List.map G (List.replicate (β hj) hj)).prod = G hj ^ β hj := fun hj => by
            rw [List.map_replicate, List.prod_replicate]
          simp_rw [hrep]
          rw [Finset.prod_map_toList β.support _]
          have hsub : ∏ hj ∈ β.support, G hj ^ β hj = ∏ hj : Fin p × Fin m, G hj ^ β hj :=
            Finset.prod_subset (Finset.subset_univ _) fun hj _ hnot => by
              rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
          rw [hsub, Fintype.prod_prod_type]
        -- Bound `(L.map G).prod` using balancedness
        have hG_exp : (L.map G).prod ≤
            Real.exp (-δ * (p : ℝ) * T₀ +
              (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) := by
          rw [hG_L]
          have hlog_eq : ∏ h : Fin p, ∏ i : Fin m, ((Qh h) ^ (c i - δ)) ^ β (h, i) =
              Real.exp (-δ * (∑ h : Fin p, (r h : ℝ) * Real.log (Qh h)) +
                ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h)) := by
            have hterm : ∀ (h : Fin p) (i : Fin m),
                ((Qh h) ^ (c i - δ)) ^ β (h, i) =
                  Real.exp ((c i - δ) * ((β (h, i) : ℝ) * Real.log (Qh h))) := fun h i => by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos_Qh h).le,
                Real.rpow_def_of_pos (hpos_Qh h)]
              congr 1; ring
            simp_rw [hterm, ← Real.exp_sum]; congr 1
            calc ∑ h : Fin p, ∑ i : Fin m, (c i - δ) * ((β (h, i) : ℝ) * Real.log (Qh h))
                = (∑ h : Fin p, ∑ i : Fin m, -δ * ((β (h, i) : ℝ) * Real.log (Qh h))) +
                  (∑ h : Fin p, ∑ i : Fin m, c i * ((β (h, i) : ℝ) * Real.log (Qh h))) := by
                  simp_rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro h _
                  apply Finset.sum_congr rfl; intro i _; ring
              _ = -δ * (∑ h : Fin p, (r h : ℝ) * Real.log (Qh h)) +
                  ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) := by
                  congr 1
                  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
                    rw [← Finset.mul_sum, ← Finset.sum_mul]
                    have hdeg : (∑ i : Fin m, (β (h, i) : ℝ)) = (r h : ℝ) := by
                      exact_mod_cast hQ_hom β hβ h
                    rw [hdeg]
                  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
                    rw [← Finset.mul_sum]
          rw [hlog_eq]; apply Real.exp_le_exp.mpr
          have hδ_bd : -δ * (∑ h : Fin p, (r h : ℝ) * Real.log (Qh h)) ≤ -δ * (p : ℝ) * T₀ := by
            have hsum_lo : (p : ℝ) * T₀ ≤ ∑ h : Fin p, (r h : ℝ) * Real.log (Qh h) := by
              calc (p : ℝ) * T₀ = ∑ _h : Fin p, T₀ := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ ≤ ∑ h : Fin p, (r h : ℝ) * Real.log (Qh h) :=
                    Finset.sum_le_sum fun h _ => hT_lo h
            nlinarith
          have hc_bd : ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) ≤
              (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) := by
            have hshift : ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) =
                ∑ i : Fin m, c i * (∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
                  (p : ℝ) * T₀ / (m : ℝ)) := by
              have hzero : ∑ i : Fin m, c i * ((p : ℝ) * T₀ / (m : ℝ)) = 0 := by
                rw [← Finset.sum_mul, hc, zero_mul]
              rw [show ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) =
                  (∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h)) -
                    ∑ i : Fin m, c i * ((p : ℝ) * T₀ / (m : ℝ)) by rw [hzero, sub_zero],
                ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _; ring
            rw [hshift]
            calc ∑ i : Fin m, c i * (∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
                    (p : ℝ) * T₀ / (m : ℝ))
                ≤ ∑ i : Fin m, |c i| * |∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
                    (p : ℝ) * T₀ / (m : ℝ)| :=
                  Finset.sum_le_sum fun i _ => (le_abs_self _).trans_eq (abs_mul _ _)
              _ ≤ ∑ i : Fin m, |c i| * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) := by
                  apply Finset.sum_le_sum; intro i _
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  by_cases hp0 : p = 0
                  · subst hp0; simp
                  · have hT1_ge0 : 0 ≤ T₁ :=
                      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hQh_pos ⟨0, by omega⟩))).trans
                        (hT_hi ⟨0, by omega⟩)
                    have hdiff_nn : 0 ≤ T₁ - T₀ :=
                      sub_nonneg.mpr ((hT_lo ⟨0, by omega⟩).trans (hT_hi ⟨0, by omega⟩))
                    have hrew : ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
                        (p : ℝ) * T₀ / (m : ℝ) =
                        T₁ * (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))) +
                          (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                            ((r h : ℝ) * Real.log (Qh h) - T₁)) +
                          (p : ℝ) * (T₁ - T₀) / (m : ℝ) := by
                      have ht : ∀ h : Fin p,
                          T₁ * ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ)) +
                            ((β (h, i) : ℝ) / (r h : ℝ)) * ((r h : ℝ) * Real.log (Qh h) - T₁) =
                          (β (h, i) : ℝ) * Real.log (Qh h) - T₁ / (m : ℝ) := fun h => by
                        have hr_ne : (r h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hr h; omega)
                        field_simp [hr_ne]; ring
                      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_const,
                        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      ring
                    rw [hrew, add_assoc]
                    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                    · rw [abs_mul, abs_of_nonneg hT1_ge0]
                      linarith [mul_le_mul_of_nonneg_left (hQ_bal β hβ i) hT1_ge0]
                    · have hpart2 : |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                            ((r h : ℝ) * Real.log (Qh h) - T₁)| ≤ (p : ℝ) * (T₁ - T₀) := by
                        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                        calc ∑ h : Fin p, |((β (h, i) : ℝ) / (r h : ℝ)) *
                                ((r h : ℝ) * Real.log (Qh h) - T₁)|
                            ≤ ∑ _h : Fin p, (T₁ - T₀) := by
                              apply Finset.sum_le_sum; intro h _
                              rw [abs_mul]
                              have hr_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (by have := hr h; omega)
                              have hfrac : |(β (h, i) : ℝ) / (r h : ℝ)| ≤ 1 := by
                                rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hr_pos.le)]
                                have hle : (β (h, i) : ℝ) ≤ (r h : ℝ) := by
                                  exact_mod_cast (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                                    (Finset.mem_univ i)).trans_eq (hQ_hom β hβ h)
                                exact (div_le_one hr_pos).mpr hle
                              have hgap : |(r h : ℝ) * Real.log (Qh h) - T₁| ≤ T₁ - T₀ := by
                                rw [abs_le]; constructor <;> linarith [hT_lo h, hT_hi h]
                              calc _ ≤ 1 * (T₁ - T₀) := mul_le_mul hfrac hgap (abs_nonneg _) zero_le_one
                                _ = T₁ - T₀ := one_mul _
                          _ = (p : ℝ) * (T₁ - T₀) := by
                              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      have hnonpos : ∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                          ((r h : ℝ) * Real.log (Qh h) - T₁) ≤ 0 :=
                        Finset.sum_nonpos fun h _ => mul_nonpos_of_nonneg_of_nonpos
                          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith [hT_hi h])
                      have hpm_nn : 0 ≤ (p : ℝ) * (T₁ - T₀) / (m : ℝ) := by positivity
                      have hpm_le : (p : ℝ) * (T₁ - T₀) / (m : ℝ) ≤ (p : ℝ) * (T₁ - T₀) := by
                        by_cases hm0 : m = 0
                        · subst hm0; simp; positivity
                        · exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ m by omega))
                      rw [abs_le]; constructor <;> linarith [(abs_le.mp hpart2).1]
              _ = (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) :=
                  (Finset.sum_mul _ _ _).symm
          linarith
        rw [← hprod_L]
        refine (hlist_bd L I).trans ?_
        rw [hlen]
        calc ((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * (L.map G).prod *
                ∏ h : Fin p, W h ^ (blockDeg I h)
            ≤ ((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
                Real.exp (-δ * (p : ℝ) * T₀ +
                  (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) *
                (C_M ^ (∑ h : Fin p, blockDeg I h) *
                  Real.exp ((c_max + δ) * blockWeight r I * T₁)) := by
              apply mul_le_mul _ hW_tot
                (Finset.prod_nonneg fun h _ => pow_nonneg (hW_nn h) _)
                (mul_nonneg (by positivity) (Real.exp_pos _).le)
              exact mul_le_mul_of_nonneg_left hG_exp (by positivity)
          _ = (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) *
                Real.exp (-δ * (p : ℝ) * T₀ +
                  (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
                  (c_max + δ) * blockWeight r I * T₁) := by
              rw [show Real.exp (-δ * (p : ℝ) * T₀ +
                    (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
                    (c_max + δ) * blockWeight r I * T₁) =
                  Real.exp (-δ * (p : ℝ) * T₀ +
                    (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) *
                  Real.exp ((c_max + δ) * blockWeight r I * T₁) from Real.exp_add _ _]
              ring
    _ = (∑ β ∈ Q.support, |Q.coeff β|) *
          (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) *
          Real.exp (-δ * (p : ℝ) * T₀ +
            (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
            (c_max + δ) * blockWeight r I * T₁) := by
        rw [← Finset.sum_mul]; ring

/-- **Integrality vanishing criterion for small-weight Hasse derivatives**:
if the upper bound in `eval_blockHasseDeriv_balanced_abs_le` is strictly `< 1`,
then `blockHasseDeriv I P` vanishes identically at the integer point `x`. -/
theorem eval_blockHasseDeriv_balanced_eq_zero {p m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (P : MvPolynomial (Fin p × Fin m) ℤ)
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h)
    {ε δ T₀ T₁ : ℝ} (_hε : 0 ≤ ε) (_hδ : 0 < δ)
    (c : Fin m → ℝ) (hc : ∑ i : Fin m, c i = 0)
    (hQ_hom : isBlockHomog r (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)))
    (hQ_bal : ∀ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
      ∀ i : Fin m, |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤ ε * (p : ℝ))
    (I : (Fin p × Fin m) →₀ ℕ)
    (x : Fin p → Fin m → ℤ) (Qh : Fin p → ℝ) (hQh_pos : ∀ h, 1 ≤ Qh h)
    (hT_lo : ∀ h, T₀ ≤ (r h : ℝ) * Real.log (Qh h))
    (hT_hi : ∀ h, (r h : ℝ) * Real.log (Qh h) ≤ T₁)
    (hx_bd : ∀ h i, |(M.mulVec (intVecToReal (x h))) i| ≤ (Qh h) ^ (c i - δ))
    {C_M c_max : ℝ} (hCM1 : 1 ≤ C_M) (hCM : ∀ i j : Fin m, |M i j| ≤ C_M)
    (hc_max : ∀ i : Fin m, |c i| ≤ c_max)
    (hlt1 : (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
          |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
        (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) *
        Real.exp (-δ * (p : ℝ) * T₀ +
          (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
          (c_max + δ) * blockWeight r I * T₁) < 1) :
    MvPolynomial.eval (fun hj => x hj.1 hj.2) (blockHasseDeriv I P) = 0 := by
  have hbd := eval_blockHasseDeriv_balanced_abs_le M hdet P r hr _hε _hδ c hc
    hQ_hom hQ_bal I x Qh hQh_pos hT_lo hT_hi hx_bd hCM1 hCM hc_max
  have hreal_lt : |((MvPolynomial.eval (fun hj => x hj.1 hj.2) (blockHasseDeriv I P) : ℤ) : ℝ)| < 1 := by
    have hcast : ((MvPolynomial.eval (fun hj => x hj.1 hj.2) (blockHasseDeriv I P) : ℤ) : ℝ) =
        MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
          (MvPolynomial.map (Int.castRingHom ℝ) (blockHasseDeriv I P)) := by
      rw [MvPolynomial.eval_map]
      exact (MvPolynomial.hom_eval₂ (blockHasseDeriv I P) (RingHom.id ℤ) (Int.castRingHom ℝ)
        (fun hj => x hj.1 hj.2)).trans (by simp)
    rw [hcast]
    exact hbd.trans_lt hlt1
  by_contra hne
  have hge1 : (1 : ℝ) ≤ |((MvPolynomial.eval (fun hj => x hj.1 hj.2) (blockHasseDeriv I P) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  linarith

end BlockHasse

/-! ### 3. Finite-grid vanishing and hyperplane → primitive linear-form divisibility bridge -/

section HyperplaneDivisibility

/-- **Combinatorial Nullstellensatz / finite-grid vanishing** over any integral domain `K`:
if `P : MvPolynomial (Fin n) K` has partial degree `≤ d i` in each variable `i`, and vanishes
at every point of a product grid `∏ i, S i` with `d i < (S i).card`, then `P = 0`. -/
theorem mvPoly_eq_zero_of_vanish_on_grid {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) K) (d : Fin n → ℕ) (S : Fin n → Finset K),
      (∀ α ∈ P.support, ∀ i : Fin n, α i ≤ d i) →
      (∀ i : Fin n, d i < (S i).card) →
      (∀ x : Fin n → K, (∀ i : Fin n, x i ∈ S i) → MvPolynomial.eval x P = 0) →
      P = 0
  | 0, P, _, _, _, _, hvan => by
    have h0 := hvan Fin.elim0 (fun i => Fin.elim0 i)
    have hP : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      ext α
      have hα0 : α = 0 := by ext i; exact Fin.elim0 i
      subst hα0
      rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro β _ hβ; exfalso; apply hβ; ext i; exact Fin.elim0 i
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hP, h0, map_zero]
  | n + 1, P, d, S, hdeg, hcard, hvan => by
    let Q : Polynomial (MvPolynomial (Fin n) K) := MvPolynomial.finSuccEquiv K n P
    have hQ_zero : Q = 0 := by
      by_contra hQ_ne
      have hQ_deg : Q.natDegree ≤ d 0 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        ext β
        rw [MvPolynomial.finSuccEquiv_coeff_coeff]
        by_contra hne
        have hmem : Finsupp.cons k β ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
        have hle := hdeg (Finsupp.cons k β) hmem 0
        simp at hle; omega
      have hlead_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      have hlead_deg : ∀ β ∈ Q.leadingCoeff.support, ∀ i : Fin n, β i ≤ d i.succ := by
        intro β hβ i
        have hc := MvPolynomial.mem_support_iff.mp hβ
        rw [Polynomial.leadingCoeff, MvPolynomial.finSuccEquiv_coeff_coeff] at hc
        have hmem : Finsupp.cons Q.natDegree β ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
        have hle := hdeg (Finsupp.cons Q.natDegree β) hmem i.succ
        simpa using hle
      have hlead_van : ∀ y : Fin n → K, (∀ i : Fin n, y i ∈ S i.succ) →
          MvPolynomial.eval y Q.leadingCoeff = 0 := by
        intro y hy
        let q : Polynomial K := Q.map (MvPolynomial.eval y)
        have hq_deg : q.natDegree ≤ d 0 := Polynomial.natDegree_map_le.trans hQ_deg
        have hq_roots : ∀ a ∈ S 0, q.eval a = 0 := by
          intro a ha
          have heval : q.eval a = MvPolynomial.eval (Fin.cons a y) P := by
            dsimp [q, Q]
            rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map]
          rw [heval]
          exact hvan (Fin.cons a y) fun i => by
            cases i using Fin.cases with
            | zero => exact ha
            | succ i => exact hy i
        have hq_zero : q = 0 := by
          by_contra hq_ne
          have hsub : S 0 ⊆ q.roots.toFinset := fun a ha =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hq_roots a ha))
          have hle1 : (S 0).card ≤ q.roots.card :=
            (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
          have hle2 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
          have := hcard 0
          omega
        have hc := congrArg (fun p : Polynomial K => p.coeff Q.natDegree) hq_zero
        simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        exact hc
      exact hlead_ne (mvPoly_eq_zero_of_vanish_on_grid Q.leadingCoeff (fun i => d i.succ)
        (fun i => S i.succ) hlead_deg (fun i => hcard i.succ) hlead_van)
    have h1 := congrArg (MvPolynomial.finSuccEquiv K n).symm hQ_zero
    simpa [Q] using h1

/-- A polynomial over `ℚ` that vanishes at every point of `σ → ℚ` is identically zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero_rat {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℚ) (hvan : ∀ x : σ → ℚ, MvPolynomial.eval x P = 0) :
    P = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) ℚ := MvPolynomial.rename e P
  let d : Fin (Fintype.card σ) → ℕ := fun i => P'.support.sup fun α => α i
  let S : Fin (Fintype.card σ) → Finset ℚ := fun i =>
    (Finset.range (d i + 1)).image Nat.cast
  have hP'_zero : P' = 0 := by
    refine mvPoly_eq_zero_of_vanish_on_grid P' d S
      (fun α hα i => Finset.le_sup (f := fun a => a i) hα)
      (fun i => ?_)
      (fun x _ => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
    · dsimp [P']
      rw [MvPolynomial.eval_rename]
      exact hvan (x ∘ e)
  have := congrArg (MvPolynomial.rename e.symm) hP'_zero
  simpa [P', MvPolynomial.rename_rename] using this

/-- Rational block linear form `∑ j : Fin m, w j * X (h, j)`. -/
noncomputable def blockLinearFormMvQ {p m : ℕ} (h : Fin p) (w : Fin m → ℚ) :
    MvPolynomial (Fin p × Fin m) ℚ :=
  ∑ j : Fin m, MvPolynomial.C (w j) * MvPolynomial.X (h, j)

lemma blockLinearFormMvQ_map_int {p m : ℕ} (h : Fin p) (w : Fin m → ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv h w) =
      blockLinearFormMvQ h (fun j => (w j : ℚ)) := by
  unfold blockLinearFormMv blockLinearFormMvQ
  rw [map_sum]
  apply Finset.sum_congr rfl; intro j _; simp

/-- Simultaneous block-wise linear automorphism sending `X (h, j0 h) ↦ ∑ j, w h j * X (h, j)`. -/
noncomputable def blockHyperplaneMap {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m) :
    MvPolynomial (Fin p × Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin p × Fin m) ℚ :=
  MvPolynomial.aeval fun hj =>
    if hj.2 = j0 hj.1 then blockLinearFormMvQ hj.1 (w hj.1) else MvPolynomial.X hj

/-- Inverse of `blockHyperplaneMap`: sends `L_h ↦ X (h, j0 h)` when `∀ h, w h (j0 h) ≠ 0`. -/
noncomputable def blockHyperplaneMapInv {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m) :
    MvPolynomial (Fin p × Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin p × Fin m) ℚ :=
  MvPolynomial.aeval fun hj =>
    if hj.2 = j0 hj.1 then
      MvPolynomial.C (w hj.1 (j0 hj.1))⁻¹ *
        (MvPolynomial.X hj -
          ∑ j ∈ Finset.univ.erase (j0 hj.1), MvPolynomial.C (w hj.1 j) * MvPolynomial.X (hj.1, j))
    else
      MvPolynomial.X hj

lemma blockHyperplaneMap_comp_inv {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m) (hw : ∀ h : Fin p, w h (j0 h) ≠ 0)
    (P : MvPolynomial (Fin p × Fin m) ℚ) :
    blockHyperplaneMap w j0 (blockHyperplaneMapInv w j0 P) = P := by
  have hcomp : (blockHyperplaneMap w j0).comp (blockHyperplaneMapInv w j0) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h, j⟩
    simp only [AlgHom.comp_apply, AlgHom.id_apply, blockHyperplaneMapInv, MvPolynomial.aeval_X]
    by_cases hj : j = j0 h
    · subst hj
      simp only [↓reduceIte, map_mul, map_sub, map_sum, MvPolynomial.C_eq_algebraMap,
        AlgHom.commutes]
      have hX : blockHyperplaneMap w j0 (MvPolynomial.X (h, j0 h)) =
          blockLinearFormMvQ h (w h) := by simp [blockHyperplaneMap]
      have hsum_eq : ∑ j' ∈ Finset.univ.erase (j0 h),
          algebraMap ℚ (MvPolynomial (Fin p × Fin m) ℚ) (w h j') *
            blockHyperplaneMap w j0 (MvPolynomial.X (h, j')) =
          ∑ j' ∈ Finset.univ.erase (j0 h),
            MvPolynomial.C (w h j') * MvPolynomial.X (h, j') := by
        apply Finset.sum_congr rfl; intro j' hj'
        have hne : j' ≠ j0 h := (Finset.mem_erase.mp hj').1
        simp [blockHyperplaneMap, hne]
      rw [hX, hsum_eq]
      have hL_split : blockLinearFormMvQ h (w h) -
          ∑ j' ∈ Finset.univ.erase (j0 h), MvPolynomial.C (w h j') * MvPolynomial.X (h, j') =
          MvPolynomial.C (w h (j0 h)) * MvPolynomial.X (h, j0 h) := by
        unfold blockLinearFormMvQ
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j0 h))]
        ring
      rw [hL_split, ← MvPolynomial.C_eq_algebraMap, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (hw h), map_one, one_mul]
    · simp [hj, blockHyperplaneMap]
  exact congrArg (fun f => f P) hcomp

/-- Divisibility by `∏ h, X (h, j0 h) ^ (t h)` in `MvPolynomial (Fin p × Fin m) ℚ`
is equivalent to every monomial in `Q.support` having exponent `≥ t h` in `(h, j0 h)`. -/
lemma prod_X_pow_dvd_iff {p m : ℕ}
    (j0 : Fin p → Fin m) (t : Fin p → ℕ)
    (Q : MvPolynomial (Fin p × Fin m) ℚ) :
    (∏ h : Fin p, MvPolynomial.X (h, j0 h) ^ (t h)) ∣ Q ↔
      ∀ α ∈ Q.support, ∀ h : Fin p, t h ≤ α (h, j0 h) := by
  let idx : (Fin p × Fin m) →₀ ℕ := ∑ h : Fin p, Finsupp.single (h, j0 h) (t h)
  have hidx_apply : ∀ h : Fin p, idx (h, j0 h) = t h := fun h => by
    dsimp [idx]; rw [Finset.sum_apply', Finset.sum_eq_single h]
    · simp
    · intro b _ hb; exact Finsupp.single_eq_of_ne fun e => hb (Prod.mk.inj e).1.symm
    · intro hh; exact absurd (Finset.mem_univ h) hh
  have hidx_other : ∀ (hj : Fin p × Fin m), hj.2 ≠ j0 hj.1 → idx hj = 0 := fun hj hne => by
    dsimp [idx]; rw [Finset.sum_apply']
    apply Finset.sum_eq_zero; intro b _
    refine Finsupp.single_eq_of_ne fun e => ?_
    have h1 := (Prod.mk.inj e).1; have h2 := (Prod.mk.inj e).2
    subst h1; exact hne h2
  have hprod_eq : (∏ h : Fin p, MvPolynomial.X (h, j0 h) ^ (t h) :
      MvPolynomial (Fin p × Fin m) ℚ) = MvPolynomial.monomial idx 1 := by
    have haux : ∀ s : Finset (Fin p),
        (∏ h ∈ s, MvPolynomial.X (h, j0 h) ^ (t h) : MvPolynomial (Fin p × Fin m) ℚ) =
          MvPolynomial.monomial (∑ h ∈ s, Finsupp.single (h, j0 h) (t h)) 1 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact haux Finset.univ
  rw [hprod_eq]
  constructor
  · rintro ⟨R, hR⟩ α hα h
    have hc := MvPolynomial.mem_support_iff.mp hα
    rw [hR, MvPolynomial.coeff_monomial_mul'] at hc
    split_ifs at hc with hle
    · rw [← hidx_apply h]; exact hle (h, j0 h)
    · exact absurd rfl hc
  · intro hall
    refine ⟨∑ α ∈ Q.support, MvPolynomial.monomial (α - idx) (Q.coeff α), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    apply Finset.sum_congr rfl; intro α hα
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun u => MvPolynomial.monomial u (Q.coeff α)) <| Finsupp.ext fun ⟨h, j⟩ => by
      change α (h, j) = idx (h, j) + (α (h, j) - idx (h, j))
      by_cases hj : j = j0 h
      · subst hj; rw [hidx_apply h]; exact (Nat.add_sub_of_le (hall α hα h)).symm
      · rw [hidx_other (h, j) hj]; simp

/-- **Hyperplane vanishing → multi-block linear-form power divisibility**:
If after transforming each block `h` to hyperplane coordinates via `blockHyperplaneMapInv w j0`,
every single-variable Hasse derivative `D_{(h, j0 h)^k}` with `k < t h` vanishes identically on
`{x | x (h, j0 h) = 0}`, then `∏ h : Fin p, (blockLinearFormMvQ h (w h)) ^ (t h) ∣ P`
in `MvPolynomial (Fin p × Fin m) ℚ`. -/
theorem blockLinearForm_prod_pow_dvd_of_transformed_vanish {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m) (hw : ∀ h : Fin p, w h (j0 h) ≠ 0)
    (t : Fin p → ℕ)
    (P : MvPolynomial (Fin p × Fin m) ℚ)
    (hvan : ∀ (h : Fin p) (k : ℕ), k < t h →
      ∀ x : Fin p × Fin m → ℚ, x (h, j0 h) = 0 →
        MvPolynomial.eval x
          (blockHasseDeriv (Finsupp.single (h, j0 h) k) (blockHyperplaneMapInv w j0 P)) = 0) :
    (∏ h : Fin p, blockLinearFormMvQ h (w h) ^ (t h)) ∣ P := by
  let Q := blockHyperplaneMapInv w j0 P
  have hQ_dvd : (∏ h : Fin p, MvPolynomial.X (h, j0 h) ^ (t h)) ∣ Q := by
    rw [prod_X_pow_dvd_iff]
    intro α hα h
    by_contra hlt; push Not at hlt
    let k : ℕ := α (h, j0 h)
    let D_Q := blockHasseDeriv (Finsupp.single (h, j0 h) k) Q
    let proj : MvPolynomial (Fin p × Fin m) ℚ :=
      MvPolynomial.aeval (fun hj => if hj = (h, j0 h) then 0 else MvPolynomial.X hj) D_Q
    have hproj_eval : ∀ x : Fin p × Fin m → ℚ, MvPolynomial.eval x proj = 0 := by
      intro x
      dsimp [proj]
      have hcomp : (MvPolynomial.aeval x).comp
          (MvPolynomial.aeval (R := ℚ) fun hj : Fin p × Fin m =>
            if hj = (h, j0 h) then (0 : MvPolynomial (Fin p × Fin m) ℚ) else MvPolynomial.X hj) =
          MvPolynomial.aeval (Function.update x (h, j0 h) 0) := by
        apply MvPolynomial.algHom_ext; intro hj
        by_cases heq : hj = (h, j0 h) <;> simp [heq]
      have h1 := congrArg (fun f => f D_Q) hcomp
      change MvPolynomial.eval x _ = _
      simpa [D_Q, Q] using h1.trans (hvan h k hlt (Function.update x (h, j0 h) 0) (by simp))
    have hproj_zero : proj = 0 := mvPoly_eq_zero_of_eval_eq_zero_rat proj hproj_eval
    let β := α - Finsupp.single (h, j0 h) k
    have hβ_pivot : β (h, j0 h) = 0 := by
      change α (h, j0 h) - (Finsupp.single (h, j0 h) k) (h, j0 h) = 0
      rw [Finsupp.single_eq_same]; omega
    have hβ_add : β + Finsupp.single (h, j0 h) k = α := by
      ext hj
      change (α hj - (Finsupp.single (h, j0 h) k) hj) + (Finsupp.single (h, j0 h) k) hj = α hj
      by_cases heq : hj = (h, j0 h)
      · subst heq; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne heq]; simp
    have hch1 : (∏ hj : Fin p × Fin m,
        Nat.choose (β hj + (Finsupp.single (h, j0 h) k) hj) ((Finsupp.single (h, j0 h) k) hj) : ℕ) = 1 := by
      rw [Finset.prod_eq_single (h, j0 h)]
      · have : β (h, j0 h) + (Finsupp.single (h, j0 h) k) (h, j0 h) = k := by
          rw [hβ_pivot, zero_add, Finsupp.single_eq_same]
        rw [this, Finsupp.single_eq_same, Nat.choose_self]
      · intro hj _ hne; simp [Finsupp.single_eq_of_ne hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hproj_coeff : proj.coeff β = Q.coeff α := by
      dsimp [proj]
      conv_lhs => rw [D_Q.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single β]
      · have hmon : MvPolynomial.aeval (fun hj : Fin p × Fin m =>
            if hj = (h, j0 h) then (0 : MvPolynomial (Fin p × Fin m) ℚ) else MvPolynomial.X hj)
            (MvPolynomial.monomial β (D_Q.coeff β)) =
            MvPolynomial.monomial β (D_Q.coeff β) := by
          rw [MvPolynomial.monomial_eq, map_mul,
            show (MvPolynomial.aeval _ (MvPolynomial.C (D_Q.coeff β))) = MvPolynomial.C (D_Q.coeff β) by simp,
            Finsupp.prod, map_prod]
          congr 1; apply Finset.prod_congr rfl; intro hj hmem
          have hne : hj ≠ (h, j0 h) := by
            intro e; subst e; exact (Finsupp.mem_support_iff.mp hmem) hβ_pivot
          simp [hne]
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        dsimp [D_Q]; rw [blockHasseDeriv_coeff, hβ_add, hch1]; simp
      · intro γ _ hγ
        rw [MvPolynomial.monomial_eq, map_mul,
          MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
          Finsupp.prod, map_prod]
        by_cases hγ0 : γ (h, j0 h) = 0
        · have hmon : (∏ hj ∈ γ.support,
              (MvPolynomial.aeval fun u : Fin p × Fin m =>
                if u = (h, j0 h) then (0 : MvPolynomial (Fin p × Fin m) ℚ) else MvPolynomial.X u)
                ((MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) ℚ) ^ γ hj)) =
              ∏ hj ∈ γ.support, (MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) ℚ) ^ γ hj := by
            apply Finset.prod_congr rfl; intro hj hmem
            have hne : hj ≠ (h, j0 h) := fun e => (Finsupp.mem_support_iff.mp hmem) (e ▸ hγ0)
            simp [hne]
          rw [hmon, show MvPolynomial.C (D_Q.coeff γ) *
              ∏ hj ∈ γ.support, (MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) ℚ) ^ γ hj =
              MvPolynomial.monomial γ (D_Q.coeff γ) by rw [MvPolynomial.monomial_eq, Finsupp.prod],
            MvPolynomial.coeff_monomial, ite_eq_right hγ]
        · have hmem : (h, j0 h) ∈ γ.support := Finsupp.mem_support_iff.mpr hγ0
          have hprod0 : (∏ hj ∈ γ.support,
              (MvPolynomial.aeval fun u : Fin p × Fin m =>
                if u = (h, j0 h) then (0 : MvPolynomial (Fin p × Fin m) ℚ) else MvPolynomial.X u)
                ((MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) ℚ) ^ γ hj)) = 0 :=
            Finset.prod_eq_zero hmem (by simp [zero_pow hγ0])
          rw [hprod0, mul_zero]; simp
      · intro hnot; exfalso; apply hnot
        rw [MvPolynomial.mem_support_iff]
        dsimp [D_Q]; rw [blockHasseDeriv_coeff, hβ_add, hch1]
        simpa using MvPolynomial.mem_support_iff.mp hα
    have hc0 := congrArg (fun f : MvPolynomial (Fin p × Fin m) ℚ => f.coeff β) hproj_zero
    rw [hproj_coeff, show (0 : MvPolynomial (Fin p × Fin m) ℚ).coeff β = 0 by simp] at hc0
    exact (MvPolynomial.mem_support_iff.mp hα) hc0
  obtain ⟨R, hR⟩ := hQ_dvd
  refine ⟨blockHyperplaneMap w j0 R, ?_⟩
  have hmap := congrArg (blockHyperplaneMap w j0) hR
  rw [blockHyperplaneMap_comp_inv w j0 hw P, map_mul, map_prod] at hmap
  rw [hmap]
  congr 1; apply Finset.prod_congr rfl; intro h _
  rw [map_pow]; simp [blockHyperplaneMap]

/-- **Contradiction bridge to `MultiBlockRothsLemma.multi_block_linearForm_not_dvd`**:
combines `blockLinearForm_prod_pow_dvd_of_transformed_vanish` with
`multi_block_linearForm_not_dvd` to rule out vanishing to orders `⌈θ h * r h⌉₊` along
the primitive integer hyperplanes `L_h(X_h) = 0`. -/
theorem not_vanish_on_hyperplanes_of_height_lt {p m : ℕ}
    {w : Fin p → Fin m → ℤ}
    (hprim : ∀ h : Fin p, ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w h j))
    (j0 : Fin p → Fin m) (hw : ∀ h : Fin p, 2 ≤ (w h (j0 h)).natAbs)
    {P : MvPolynomial (Fin p × Fin m) ℤ} (hP : P ≠ 0)
    (r : Fin p → ℕ) (θ : Fin p → ℝ)
    (hH : ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ) <
      ∏ h : Fin p, ((w h (j0 h)).natAbs : ℝ) ^ (θ h * (r h : ℝ))) :
    ¬ (∀ (h : Fin p) (k : ℕ), k < ⌈θ h * (r h : ℝ)⌉₊ →
        ∀ x : Fin p × Fin m → ℚ, x (h, j0 h) = 0 →
          MvPolynomial.eval x
            (blockHasseDeriv (Finsupp.single (h, j0 h) k)
              (blockHyperplaneMapInv (fun h j => (w h j : ℚ)) j0
                (MvPolynomial.map (Int.castRingHom ℚ) P))) = 0) := by
  intro hvan
  have hw_ne : ∀ h : Fin p, (w h (j0 h) : ℚ) ≠ 0 := fun h => by
    have : 2 ≤ (w h (j0 h)).natAbs := hw h
    exact_mod_cast (show w h (j0 h) ≠ 0 by intro h0; simp [h0] at this)
  have hdvd := blockLinearForm_prod_pow_dvd_of_transformed_vanish
    (fun h j => (w h j : ℚ)) j0 hw_ne (fun h => ⌈θ h * (r h : ℝ)⌉₊)
    (MvPolynomial.map (Int.castRingHom ℚ) P) hvan
  have hdvd' : (∏ h : Fin p,
      MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv h (w h)) ^ ⌈θ h * (r h : ℝ)⌉₊) ∣
      MvPolynomial.map (Int.castRingHom ℚ) P := by
    convert hdvd using 2 with h _
    rw [blockLinearFormMvQ_map_int]
  exact multi_block_linearForm_not_dvd hprim j0 hw hP r θ hH hdvd'

end HyperplaneDivisibility

end Schmidt

end ExactOrderAlgebraic
