import ExactOrderAlgebraic.Schmidt.MultiBlockIndex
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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# Compound Matrices and Exterior-Power Geometry of Numbers (`⋀^p ℝ^m`)
(Schmidt 1980, Ch. IV, §6 & Ch. VI, §§3–6)

Implements the `p`-th compound matrix and exterior product `wedgeVec` over an
arbitrary commutative ring, indexed by strictly increasing tuples
`ComboIdx m p := { f : Fin p → Fin m // StrictMono f }`:
1. **`rectCauchyBinet`**: rectangular Cauchy–Binet formula for `(A * B).det` where
   `A : Matrix (Fin p) (Fin m) R` and `B : Matrix (Fin m) (Fin p) R`.
2. **`compoundMatrix`**: `p × p` minors `(M.submatrix I.1 J.1).det`, proving:
   - `compoundMatrix_one`, `compoundMatrix_diagonal`, `compoundMatrix_transpose`
   - `compoundMatrix_mul` (Cauchy–Binet: `C_p(A * B) = C_p(A) * C_p(B)`)
   - `compoundMatrix_isUnit_det` and `compoundMatrix_inv`
   - `compoundMatrix_preserves_algebraic` (algebraic entries preserved over `ℚ`)
3. **`wedgeVec`**: exterior product of `p` vectors in `R^m`, proving:
   - `compoundMatrix_mulVec_wedgeVec`: `C_p(M) *ᵥ (v_0 ∧ ... ∧ v_{p-1}) = (M v_0) ∧ ... ∧ (M v_{p-1})`
   - `wedgeVec_map`: compatibility with ring homomorphisms
4. **`compoundBounds`** and **`compound_wedgeVec_bound`**:
   if `|(M *ᵥ v l) i| ≤ B l * A i`, then
   `|(C_p(M) *ᵥ wedgeVec v) I| ≤ p! * (∏ l, B l) * compoundBounds A I`.
-/

open Matrix Equiv
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Strictly increasing `p`-tuples in `Fin m` -/

/-- Index type for `p`-element subsets of `Fin m`, represented as strictly increasing maps
`Fin p → Fin m`. -/
abbrev ComboIdx (m p : ℕ) := {f : Fin p → Fin m // StrictMono f}

/-- Every injective function `f : Fin p → Fin m` factors uniquely as `K.1 ∘ τ` where
`K : ComboIdx m p` is the sorted image of `f` and `τ : Equiv.Perm (Fin p)`. -/
lemma injective_factor_comboIdx {m p : ℕ} (f : Fin p → Fin m) (hf : Function.Injective f) :
    ∃! pair : ComboIdx m p × Equiv.Perm (Fin p), f = pair.1.1 ∘ pair.2 := by
  classical
  let s : Finset (Fin m) := Finset.univ.image f
  have hcard : s.card = p := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let e : Fin p ≃o s := s.orderIsoOfFin hcard
  let K : ComboIdx m p := ⟨fun k => (e k).1, fun a b hab => e.strictMono hab⟩
  have hmem : ∀ j : Fin p, f j ∈ s := fun j => Finset.mem_image_of_mem f (Finset.mem_univ j)
  let τ_fun : Fin p → Fin p := fun j => e.symm ⟨f j, hmem j⟩
  have hτ_inj : Function.Injective τ_fun := by
    intro a b hab
    apply hf
    have := congrArg (fun k => (e k).1) hab
    simpa [τ_fun] using this
  let τ : Equiv.Perm (Fin p) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
  have hfac : f = K.1 ∘ τ := by
    ext j
    simp [K, τ, τ_fun]
  refine ⟨(K, τ), hfac, ?_⟩
  rintro ⟨K', τ'⟩ hfac'
  have himg : Finset.univ.image K'.1 = s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, s]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨τ'.symm k, ?_⟩
      have := congrFun hfac' (τ'.symm k)
      simpa using this
    · rintro ⟨j, rfl⟩
      exact ⟨τ' j, (congrFun hfac' j).symm⟩
  have hK_eq : K' = K := by
    apply Subtype.ext
    have heq' : ∀ k : Fin p, K'.1 k = s.orderEmbOfFin hcard k := by
      have h := Finset.orderEmbOfFin_unique hcard (s := s) (f := K'.1)
        (fun k => by
          have : K'.1 k ∈ Finset.univ.image K'.1 := Finset.mem_image_of_mem _ (Finset.mem_univ k)
          exact himg ▸ this)
        K'.2
      exact congrFun h
    have heq : ∀ k : Fin p, K.1 k = s.orderEmbOfFin hcard k := by
      have h := Finset.orderEmbOfFin_unique hcard (s := s) (f := K.1)
        (fun k => (e k).2) K.2
      exact congrFun h
    ext k
    rw [heq' k, heq k]
  subst hK_eq
  have hτ_eq : τ' = τ := by
    apply Equiv.ext; intro j
    have h1 := congrFun hfac j
    have h2 := congrFun hfac' j
    exact K.2.injective (h2.symm.trans h1)
  subst hτ_eq
  rfl

/-! ### 2. Rectangular Cauchy–Binet Formula -/

/-- **Rectangular Cauchy–Binet Formula**:
for `A : Matrix (Fin p) (Fin m) R` and `B : Matrix (Fin m) (Fin p) R`,
`(A * B).det = ∑ K : ComboIdx m p, (A.submatrix id K.1).det * (B.submatrix K.1 id).det`. -/
theorem rectCauchyBinet {R : Type*} [CommRing R] {m p : ℕ}
    (A : Matrix (Fin p) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) :
    (A * B).det =
      ∑ K : ComboIdx m p,
        (A.submatrix id K.1).det * (B.submatrix K.1 id).det := by
  classical
  -- Step 1: expand `(A * B).det` over all `f : Fin p → Fin m` and `σ : Perm (Fin p)`
  have hstep1 : (A * B).det =
      ∑ f : Fin p → Fin m, (∏ i : Fin p, A i (f i)) *
        ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (f i) (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hexpand : ∀ σ : Equiv.Perm (Fin p),
        (∏ i : Fin p, (A * B)ᵀ (σ i) i) =
        ∑ f : Fin p → Fin m, (∏ i : Fin p, A i (f i)) * (∏ i : Fin p, B (f i) (σ i)) := by
      intro σ
      calc ∏ i : Fin p, (A * B)ᵀ (σ i) i
          = ∏ i : Fin p, ∑ k : Fin m, A i k * B k (σ i) := by
            apply Finset.prod_congr rfl; intro i _; rfl
        _ = ∑ f : Fin p → Fin m, ∏ i : Fin p, (A i (f i) * B (f i) (σ i)) := by
            rw [Fintype.prod_sum]
        _ = ∑ f : Fin p → Fin m, (∏ i : Fin p, A i (f i)) * (∏ i : Fin p, B (f i) (σ i)) := by
            apply Finset.sum_congr rfl; intro f _; exact Finset.prod_mul_distrib
    simp_rw [hexpand, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    simp [Units.smul_def, zsmul_eq_mul, mul_left_comm]
  rw [hstep1]
  -- Step 2: drop non-injective `f` (inner signed sum vanishes by swapping two colliding indices)
  have hvanish : ∀ f : Fin p → Fin m, ¬ Function.Injective f →
      ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (f i) (σ i) = 0 := by
    intro f hni
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hni
    let sw : Equiv.Perm (Fin p) := Equiv.swap a b
    let S := ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (f i) (σ i)
    let evenS := Finset.univ.filter fun σ : Equiv.Perm (Fin p) => Equiv.Perm.sign σ = 1
    let oddS := Finset.univ.filter fun σ : Equiv.Perm (Fin p) => Equiv.Perm.sign σ = -1
    have hpart : S = (∑ σ ∈ evenS, ∏ i : Fin p, B (f i) (σ i)) -
        (∑ σ ∈ oddS, ∏ i : Fin p, B (f i) (σ i)) := by
      have hdisj : Disjoint evenS oddS := by
        rw [Finset.disjoint_filter]
        intro σ _ h1 h2; rw [h1] at h2; norm_num at h2
      have hunion : evenS ∪ oddS = Finset.univ := by
        ext σ; simp only [evenS, oddS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact Int.units_eq_one_or (Equiv.Perm.sign σ)
      dsimp only [S]
      rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro σ hσ
        simp [(Finset.mem_filter.mp hσ).2]
      · apply Finset.sum_congr rfl; intro σ hσ
        simp [(Finset.mem_filter.mp hσ).2]
    have hbij : ∑ σ ∈ evenS, ∏ i : Fin p, B (f i) (σ i) =
        ∑ σ ∈ oddS, ∏ i : Fin p, B (f i) (σ i) := by
      refine Finset.sum_nbij' (· * sw) (· * sw) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [oddS, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, (Finset.mem_filter.mp hσ).2, Equiv.Perm.sign_swap hab_ne, one_mul]
      · intro σ hσ
        simp only [evenS, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, (Finset.mem_filter.mp hσ).2, Equiv.Perm.sign_swap hab_ne, neg_mul_neg, one_mul]
      · intro σ _; ext i; simp [sw]
      · intro σ _; ext i; simp [sw]
      · intro σ _
        rw [← Equiv.prod_comp sw (fun i => B (f i) (σ i))]
        apply Finset.prod_congr rfl; intro i _
        have hfi : f (sw i) = f i := by
          by_cases hia : i = a
          · subst hia; simp [sw, hab_eq]
          · by_cases hib : i = b
            · subst hib; simp [sw, hab_eq]
            · simp [sw, Equiv.swap_apply_of_ne_of_ne hia hib]
        simp [Equiv.Perm.mul_apply, hfi]
    exact hpart.trans (sub_eq_zero.mpr hbij)
  -- Step 3: reindex injective `f` via `(K, τ) : ComboIdx m p × Perm (Fin p)`
  let injSet : Finset (Fin p → Fin m) := Finset.univ.filter Function.Injective
  have hdrop : ∑ f : Fin p → Fin m, (∏ i : Fin p, A i (f i)) *
        ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (f i) (σ i) =
      ∑ f ∈ injSet, (∏ i : Fin p, A i (f i)) *
        ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (f i) (σ i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ hf
    have hni : ¬ Function.Injective f := by simpa [injSet] using hf
    rw [hvanish f hni, mul_zero]
  rw [hdrop]
  have hbij : ∑ f ∈ injSet, (∏ i : Fin p, A i (f i)) *
        ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (f i) (σ i) =
      ∑ pair : ComboIdx m p × Equiv.Perm (Fin p),
        (∏ i : Fin p, A i (pair.1.1 (pair.2 i))) *
        ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (pair.1.1 (pair.2 i)) (σ i) := by
    symm
    refine Finset.sum_bij (fun pair _ => pair.1.1 ∘ pair.2) ?_ ?_ ?_ ?_
    · intro pair _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pair.1.2.injective.comp pair.2.injective⟩
    · intro p1 _ p2 _ heq
      have huniq := injective_factor_comboIdx (p1.1.1 ∘ p1.2)
        (p1.1.2.injective.comp p1.2.injective)
      exact huniq.unique rfl heq
    · intro f hf
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      obtain ⟨pair, hfac, _⟩ := injective_factor_comboIdx f hfinj
      exact ⟨pair, Finset.mem_univ _, hfac.symm⟩
    · intro pair _; rfl
  rw [hbij, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro K _
  have hfactor : ∀ τ : Equiv.Perm (Fin p),
      ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (K.1 (τ i)) (σ i) =
      Equiv.Perm.sign τ • (B.submatrix K.1 id).det := by
    intro τ
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
    have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ * Equiv.Perm.sign (σ * τ⁻¹) := by
      rw [map_mul, map_inv, mul_comm (Equiv.Perm.sign σ), ← mul_assoc, mul_inv_cancel, one_mul]
    have hprod : ∏ i : Fin p, B (K.1 (τ i)) (σ i) =
        ∏ j : Fin p, B (K.1 j) ((σ * τ⁻¹) j) := by
      rw [← Equiv.prod_comp τ (fun j => B (K.1 j) ((σ * τ⁻¹) j))]
      apply Finset.prod_congr rfl; intro i _
      simp [Equiv.Perm.mul_apply]
    rw [hsign, hprod, mul_smul]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rfl
  simp_rw [hfactor]
  rw [← Matrix.det_transpose (A.submatrix id K.1), Matrix.det_apply (A.submatrix id K.1)ᵀ,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro τ _
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  ring

/-! ### 3. The `p`-th Compound Matrix -/

/-- The `p`-th compound matrix `C_p(M)` of `M : Matrix (Fin m) (Fin m) R`, whose
`(I, J)`-entry is the `p × p` minor `(M.submatrix I.1 J.1).det`. -/
def compoundMatrix {R : Type*} [CommRing R] {m p : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : Matrix (ComboIdx m p) (ComboIdx m p) R :=
  fun I J => (M.submatrix I.1 J.1).det

/-- **Cauchy–Binet for square compound matrices**: `C_p(A * B) = C_p(A) * C_p(B)`. -/
theorem compoundMatrix_mul {R : Type*} [CommRing R] {m p : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    compoundMatrix (p := p) (A * B) = compoundMatrix A * compoundMatrix B := by
  ext I J
  change ((A * B).submatrix I.1 J.1).det =
    ∑ K : ComboIdx m p, (A.submatrix I.1 K.1).det * (B.submatrix K.1 J.1).det
  have hsub : (A * B).submatrix I.1 J.1 = A.submatrix I.1 id * B.submatrix id J.1 := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, rectCauchyBinet]
  rfl

/-- `C_p(1) = 1`. -/
theorem compoundMatrix_one {R : Type*} [CommRing R] {m p : ℕ} :
    compoundMatrix (p := p) (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext I J
  simp only [compoundMatrix, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have hsub : (1 : Matrix (Fin m) (Fin m) R).submatrix I.1 I.1 = 1 := by
      ext i j; simp [Matrix.one_apply, I.2.injective.eq_iff]
    simp [hsub]
  · simp only [hIJ, ↓reduceIte]
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hex : ∃ i : Fin p, ∀ j : Fin p, I.1 i ≠ J.1 j := by
      by_contra hall
      push Not at hall
      have himg : Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hj⟩ := hall i
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
      have hcard_eq : (Finset.univ.image I.1).card = (Finset.univ.image J.1).card := by
        rw [Finset.card_image_of_injective _ I.2.injective,
          Finset.card_image_of_injective _ J.2.injective]
      have hset_eq : Finset.univ.image I.1 = Finset.univ.image J.1 :=
        Finset.eq_of_subset_of_card_le himg hcard_eq.ge
      apply hne
      have hcard : (Finset.univ.image I.1).card = p := by
        rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_univ, Fintype.card_fin]
      have h1 := Finset.orderEmbOfFin_unique hcard (s := Finset.univ.image I.1) (f := I.1)
        (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) I.2
      have h2 := Finset.orderEmbOfFin_unique hcard (s := Finset.univ.image I.1) (f := J.1)
        (fun k => hset_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) J.2
      exact h1.trans h2.symm
    obtain ⟨i0, hi0⟩ := hex
    apply Matrix.det_eq_zero_of_row_eq_zero i0
    intro j
    simp [hi0 j]

/-- `C_p(diagonal d) = diagonal (fun I => ∏ k, d (I.1 k))`. -/
theorem compoundMatrix_diagonal {R : Type*} [CommRing R] {m p : ℕ} (d : Fin m → R) :
    compoundMatrix (p := p) (Matrix.diagonal d) =
      Matrix.diagonal (fun I => ∏ k : Fin p, d (I.1 k)) := by
  ext I J
  simp only [compoundMatrix, Matrix.diagonal_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have hsub : (Matrix.diagonal d).submatrix I.1 I.1 = Matrix.diagonal (d ∘ I.1) := by
      ext i j; simp [Matrix.diagonal_apply, I.2.injective.eq_iff]
    simp [hsub]
  · simp only [hIJ, ↓reduceIte]
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hex : ∃ i : Fin p, ∀ j : Fin p, I.1 i ≠ J.1 j := by
      by_contra hall
      push Not at hall
      have himg : Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hj⟩ := hall i
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
      have hcard_eq : (Finset.univ.image I.1).card = (Finset.univ.image J.1).card := by
        rw [Finset.card_image_of_injective _ I.2.injective,
          Finset.card_image_of_injective _ J.2.injective]
      have hset_eq : Finset.univ.image I.1 = Finset.univ.image J.1 :=
        Finset.eq_of_subset_of_card_le himg hcard_eq.ge
      apply hne
      have hcard : (Finset.univ.image I.1).card = p := by
        rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_univ, Fintype.card_fin]
      have h1 := Finset.orderEmbOfFin_unique hcard (s := Finset.univ.image I.1) (f := I.1)
        (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) I.2
      have h2 := Finset.orderEmbOfFin_unique hcard (s := Finset.univ.image I.1) (f := J.1)
        (fun k => hset_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) J.2
      exact h1.trans h2.symm
    obtain ⟨i0, hi0⟩ := hex
    apply Matrix.det_eq_zero_of_row_eq_zero i0
    intro j
    simp [hi0 j]

/-- `C_p(Mᵀ) = C_p(M)ᵀ`. -/
theorem compoundMatrix_transpose {R : Type*} [CommRing R] {m p : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    compoundMatrix (p := p) Mᵀ = (compoundMatrix M)ᵀ := by
  ext I J
  change (Mᵀ.submatrix I.1 J.1).det = (M.submatrix J.1 I.1).det
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]

/-- If `IsUnit M.det`, then `C_p(M) * C_p(M⁻¹) = 1` and `IsUnit (C_p(M)).det`. -/
theorem compoundMatrix_isUnit_det {m p : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) :
    IsUnit (compoundMatrix (p := p) M).det := by
  have hmul : compoundMatrix (p := p) M * compoundMatrix M⁻¹ = 1 := by
    rw [← compoundMatrix_mul, Matrix.mul_nonsing_inv M hM, compoundMatrix_one]
  have hdet : (compoundMatrix (p := p) M).det * (compoundMatrix (p := p) M⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨(compoundMatrix (p := p) M⁻¹).det, hdet⟩

/-- `compoundMatrix` preserves `ℚ`-algebraicity of matrix entries. -/
theorem compoundMatrix_preserves_algebraic {m p : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j : Fin m, IsAlgebraic ℚ (M i j)) :
    ∀ I J : ComboIdx m p, IsAlgebraic ℚ (compoundMatrix M I J) := by
  intro I J
  unfold compoundMatrix
  rw [Matrix.det_apply]
  refine IsIntegral.isAlgebraic ?_
  apply IsIntegral.sum
  intro σ _
  have hprod : IsIntegral ℚ (∏ k : Fin p, M (I.1 (σ k)) (J.1 k)) :=
    IsIntegral.prod _ fun k _ => (hM (I.1 (σ k)) (J.1 k)).isIntegral
  have hsign : (Equiv.Perm.sign σ : ℤ) = 1 ∨ (Equiv.Perm.sign σ : ℤ) = -1 :=
    Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit
  rcases hsign with h1 | hm1
  · simpa [Units.smul_def, h1] using hprod
  · simpa [Units.smul_def, hm1] using hprod.neg

/-! ### 4. Exterior product `wedgeVec` and Mahler compound-body upper bound -/

/-- The exterior product `v_0 ∧ ... ∧ v_{p-1}` of `p` vectors in `R^m`, given by the
`p × p` minors of the `m × p` matrix with columns `v_0, ..., v_{p-1}`. -/
def wedgeVec {R : Type*} [CommRing R] {m p : ℕ} (v : Fin p → Fin m → R) :
    ComboIdx m p → R :=
  fun I => (Matrix.of fun k l : Fin p => v l (I.1 k)).det

/-- Equivariance of `wedgeVec` under `compoundMatrix` (immediate from `rectCauchyBinet`):
`C_p(M) *ᵥ (v_0 ∧ ... ∧ v_{p-1}) = (M v_0) ∧ ... ∧ (M v_{p-1})`. -/
theorem compoundMatrix_mulVec_wedgeVec {R : Type*} [CommRing R] {m p : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (v : Fin p → Fin m → R) :
    (compoundMatrix M).mulVec (wedgeVec v) = wedgeVec (fun l => M.mulVec (v l)) := by
  ext I
  let V : Matrix (Fin m) (Fin p) R := Matrix.of fun i l => v l i
  have hmul : (M.submatrix I.1 id) * V =
      Matrix.of (fun k l : Fin p => (M.mulVec (v l)) (I.1 k)) := by
    ext k l
    simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  change (∑ K : ComboIdx m p, (M.submatrix I.1 K.1).det * (V.submatrix K.1 id).det) =
    (Matrix.of fun k l : Fin p => (M.mulVec (v l)) (I.1 k)).det
  rw [← hmul, rectCauchyBinet]
  apply Finset.sum_congr rfl; intro K _; rfl

/-- The compound parallelepiped bounds `A_I := ∏ k, A (I.1 k)`. -/
def compoundBounds {m p : ℕ} (A : Fin m → ℝ) : ComboIdx m p → ℝ :=
  fun I => ∏ k : Fin p, A (I.1 k)

lemma compoundBounds_pos {m p : ℕ} {A : Fin m → ℝ} (hA : ∀ i, 0 < A i)
    (I : ComboIdx m p) : 0 < compoundBounds A I :=
  Finset.prod_pos fun k _ => hA (I.1 k)

/-- **Compound-body wedge-product bound** (Schmidt 1980, Ch. IV, Lemma 6A):
if `v : Fin p → (Fin m → ℤ)` satisfy `|(M *ᵥ v l) i| ≤ B l * A i` for all `l, i`
(with `0 ≤ B l`, `0 ≤ A i`), then for every `I : ComboIdx m p`,
`|(C_p(M) *ᵥ wedgeVec v) I| ≤ p! * (∏ l, B l) * compoundBounds A I`. -/
theorem compound_wedgeVec_bound {m p : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ)
    (A : Fin m → ℝ) (hA : ∀ i, 0 ≤ A i)
    (B : Fin p → ℝ) (hB : ∀ l, 0 ≤ B l)
    (v : Fin p → Fin m → ℤ)
    (hv : ∀ l i, |(M.mulVec (intVecToReal (v l))) i| ≤ B l * A i)
    (I : ComboIdx m p) :
    |((compoundMatrix M).mulVec (wedgeVec (fun l j => (v l j : ℝ)))) I| ≤
      (Nat.factorial p : ℝ) * (∏ l : Fin p, B l) * compoundBounds A I := by
  have heq := congrFun (compoundMatrix_mulVec_wedgeVec M (fun l => intVecToReal (v l))) I
  change |((compoundMatrix M).mulVec (wedgeVec (fun l => intVecToReal (v l)))) I| ≤ _
  rw [heq]
  unfold wedgeVec
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin p),
          Equiv.Perm.sign σ • ∏ l : Fin p, (M.mulVec (intVecToReal (v l))) (I.1 (σ l))|
      ≤ ∑ σ : Equiv.Perm (Fin p),
          |Equiv.Perm.sign σ • ∏ l : Fin p, (M.mulVec (intVecToReal (v l))) (I.1 (σ l))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin p),
          ∏ l : Fin p, |(M.mulVec (intVecToReal (v l))) (I.1 (σ l))| := by
        apply Finset.sum_congr rfl; intro σ _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
          · simp [h1]
          · simp [hm1]
        rw [hsign, one_mul, Finset.abs_prod]
    _ ≤ ∑ σ : Equiv.Perm (Fin p),
          ∏ l : Fin p, (B l * A (I.1 (σ l))) := by
        apply Finset.sum_le_sum; intro σ _
        exact Finset.induction_on (s := (Finset.univ : Finset (Fin p))) (by simp)
          (fun a s ha ih => by
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hv a (I.1 (σ a))) ih
              (Finset.prod_nonneg fun l _ => abs_nonneg _)
              (mul_nonneg (hB a) (hA (I.1 (σ a)))))
    _ = ∑ _σ : Equiv.Perm (Fin p), (∏ l : Fin p, B l) * compoundBounds A I := by
        apply Finset.sum_congr rfl; intro σ _
        rw [Finset.prod_mul_distrib]
        congr 1
        unfold compoundBounds
        exact Equiv.prod_comp σ (fun k => A (I.1 k))
    _ = (Nat.factorial p : ℝ) * (∏ l : Fin p, B l) * compoundBounds A I := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

end Schmidt

end ExactOrderAlgebraic
