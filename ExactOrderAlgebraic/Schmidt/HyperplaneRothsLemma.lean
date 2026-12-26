import ExactOrderAlgebraic.Schmidt.PenultimateTheorem

/-!
# Hyperplane Index, Exact Additivity, and Product-of-Hyperplanes Roth's Lemma
(Schmidt 1980, *Diophantine Approximation*, Ch. VI, §§7–10)

Builds on `PenultimateTheorem`, `SchmidtHasseIndex`, `MultiBlockRothsLemma`, and
`RothsLemmaFull` to formalize the product-of-hyperplanes index theory:

1. **Hyperplane index & coordinate characterization** (`hasHyperplaneIndexGe`):
   - `hasHyperplaneIndexGe P w r σ`: every `blockHasseDeriv I P` with `blockWeight r I < σ`
     vanishes on the product of hyperplanes `∏ h, {y | ∑ j, w h j * y j = 0}`.
   - `hasHyperplaneIndexGe_iff_transformed`: choosing pivot coordinates `j0 h` with
     `w h (j0 h) ≠ 0`, `hasHyperplaneIndexGe P w r σ` holds iff every monomial `α` in the
     support of `Q = blockHyperplaneMapInv w j0 P` satisfies
     `σ ≤ ∑ h : Fin p, (α (h, j0 h) : ℝ) / (r h : ℝ)`.

2. **Minimum pivot weight & exact additivity for disjoint-block products**:
   - `minPivotWeight j0 r Q hQ`: exact minimum of `∑ h, α (h, j0 h) / r h` over `Q.support`.
   - `hasHyperplaneIndexGe_iff_le_minPivotWeight`: for `P ≠ 0`,
     `hasHyperplaneIndexGe P w r σ ↔ σ ≤ minPivotWeight j0 r (blockHyperplaneMapInv w j0 P) hQ`.
   - `minPivotWeight_mul_split` and `not_hasHyperplaneIndexGe_mul_split`:
     exact additivity of `minPivotWeight` on products `U * V` with disjoint block variables
     (`Fin p₁` and `Fin 1` inside `Fin (p₁ + 1)`).

3. **Product-of-hyperplanes Roth's Lemma**:
   - `hyperplane_roths_lemma_one`: sharp `p = 1` base case for ALL `m : ℕ`
     (directly from `SchmidtHasseIndex.not_vanish_on_hyperplanes_of_height_lt`).
   - `hyperplane_roths_lemma_m2`: complete product-of-hyperplanes Roth's Lemma for `m = 2`
     and ALL `p ≥ 1`, `σ > 0` (by exact dehomogenization to `RothsLemmaFull.roths_lemma`
     with zero height loss).
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Hyperplane Index & Coordinate Characterization -/

/-- A rational polynomial `P : MvPolynomial (Fin p × Fin m) ℚ` has **hyperplane index `≥ σ`**
with respect to linear forms `w : Fin p → Fin m → ℚ` and block degrees `r : Fin p → ℕ` if
every block Hasse derivative `blockHasseDeriv I P` of weight `blockWeight r I < σ` vanishes
identically on the product of hyperplanes `∏ h, {y | ∑ j, w h j * y j = 0}`. -/
def hasHyperplaneIndexGe {p m : ℕ} (P : MvPolynomial (Fin p × Fin m) ℚ)
    (w : Fin p → Fin m → ℚ) (r : Fin p → ℕ) (σ : ℝ) : Prop :=
  ∀ I : (Fin p × Fin m) →₀ ℕ, blockWeight r I < σ →
    ∀ x : Fin p × Fin m → ℚ,
      (∀ h : Fin p, ∑ j : Fin m, w h j * x (h, j) = 0) →
      MvPolynomial.eval x (blockHasseDeriv I P) = 0

/-- Pivot-weighted exponent sum `∑ h : Fin p, (α (h, j0 h) : ℝ) / (r h : ℝ)`. -/
noncomputable def pivotWeight {p m : ℕ} (j0 : Fin p → Fin m) (r : Fin p → ℕ)
    (α : (Fin p × Fin m) →₀ ℕ) : ℝ :=
  ∑ h : Fin p, (α (h, j0 h) : ℝ) / (r h : ℝ)

lemma pivotWeight_add {p m : ℕ} (j0 : Fin p → Fin m) (r : Fin p → ℕ)
    (α β : (Fin p × Fin m) →₀ ℕ) :
    pivotWeight j0 r (α + β) = pivotWeight j0 r α + pivotWeight j0 r β := by
  unfold pivotWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro h _
  simp only [Finsupp.add_apply, Nat.cast_add, add_div]

lemma pivotWeight_le_blockWeight {p m : ℕ} (j0 : Fin p → Fin m) (r : Fin p → ℕ)
    (I : (Fin p × Fin m) →₀ ℕ) :
    pivotWeight j0 r I ≤ blockWeight r I := by
  unfold pivotWeight blockWeight
  apply Finset.sum_le_sum; intro h _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.single_le_sum (f := fun j : Fin m => I (h, j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j0 h)))

/-- Block-wise matrix implementing `blockHyperplaneMapInv w j0`. -/
noncomputable def hyperplaneInvMatrix {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m) (h : Fin p) :
    Matrix (Fin m) (Fin m) ℚ :=
  fun j j' =>
    if j = j0 h then
      if j' = j0 h then (w h (j0 h))⁻¹ else -(w h (j0 h))⁻¹ * w h j'
    else
      if j' = j then 1 else 0

/-- Block-wise matrix implementing `blockHyperplaneMap w j0`. -/
noncomputable def hyperplaneFwdMatrix {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m) (h : Fin p) :
    Matrix (Fin m) (Fin m) ℚ :=
  fun j j' =>
    if j = j0 h then w h j'
    else if j' = j then 1 else 0

lemma blockLinearChangeFamily_hyperplaneInvMatrix {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m)
    (P : MvPolynomial (Fin p × Fin m) ℚ) :
    blockLinearChangeFamily (hyperplaneInvMatrix w j0) P =
      blockHyperplaneMapInv w j0 P := by
  have hcomp : blockLinearChangeFamily (hyperplaneInvMatrix w j0) =
      blockHyperplaneMapInv w j0 := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h, j⟩
    simp only [blockLinearChangeFamily, blockHyperplaneMapInv, MvPolynomial.aeval_X,
      hyperplaneInvMatrix]
    by_cases hj : j = j0 h
    · subst hj
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j0 h))]
      simp only [↓reduceIte]
      rw [mul_sub, Finset.mul_sum]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro j' hj'
      have hne : j' ≠ j0 h := (Finset.mem_erase.mp hj').1
      simp only [hne, ↓reduceIte, map_mul, map_neg]
      ring
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · simp
  exact congrArg (fun f => f P) hcomp

lemma blockLinearChangeFamily_hyperplaneFwdMatrix {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m)
    (P : MvPolynomial (Fin p × Fin m) ℚ) :
    blockLinearChangeFamily (hyperplaneFwdMatrix w j0) P =
      blockHyperplaneMap w j0 P := by
  have hcomp : blockLinearChangeFamily (hyperplaneFwdMatrix w j0) =
      blockHyperplaneMap w j0 := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h, j⟩
    simp only [blockLinearChangeFamily, blockHyperplaneMap, MvPolynomial.aeval_X,
      hyperplaneFwdMatrix]
    by_cases hj : j = j0 h
    · subst hj
      simp [blockLinearFormMvQ]
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · simp
  exact congrArg (fun f => f P) hcomp

private lemma blockDeg_eq_imp_blockWeight_eq {p m : ℕ} (r : Fin p → ℕ)
    {I J : (Fin p × Fin m) →₀ ℕ}
    (h : ∀ k : Fin p, blockDeg J k = blockDeg I k) :
    blockWeight r J = blockWeight r I := by
  unfold blockWeight
  apply Finset.sum_congr rfl; intro k _
  rw [h k]

/-- **Coordinate characterization of `hasHyperplaneIndexGe`**:
Choosing pivot coordinates `j0 h : Fin m` with `w h (j0 h) ≠ 0`, `P` has hyperplane index `≥ σ`
iff every monomial `α` in the support of `Q = blockHyperplaneMapInv w j0 P` has
`pivotWeight j0 r α ≥ σ`. -/
theorem hasHyperplaneIndexGe_iff_transformed {p m : ℕ}
    (P : MvPolynomial (Fin p × Fin m) ℚ)
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m)
    (hw : ∀ h : Fin p, w h (j0 h) ≠ 0)
    (r : Fin p → ℕ) (σ : ℝ) :
    hasHyperplaneIndexGe P w r σ ↔
      ∀ α ∈ (blockHyperplaneMapInv w j0 P).support,
        σ ≤ pivotWeight j0 r α := by
  constructor
  · intro hidx
    refine blockWeight_ge_of_transformed_vanish j0 r σ (blockHyperplaneMapInv w j0 P) ?_
    intro I hI x hx
    rw [← blockLinearChangeFamily_hyperplaneInvMatrix w j0 P]
    apply eval_blockHasseDeriv_blockLinearChangeFamily_eq_zero
    intro J hJ
    apply hidx J (by rwa [blockDeg_eq_imp_blockWeight_eq r hJ])
    intro h
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j0 h))]
    simp only [hyperplaneInvMatrix, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j0 h))]
    simp only [↓reduceIte, hx h, mul_zero, zero_add]
    have hfirst : w h (j0 h) * ∑ j' ∈ Finset.univ.erase (j0 h),
        (if j' = j0 h then (w h (j0 h))⁻¹ else -(w h (j0 h))⁻¹ * w h j') * x (h, j') =
        - ∑ j ∈ Finset.univ.erase (j0 h), w h j * x (h, j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j' hj'
      have hjne : j' ≠ j0 h := (Finset.mem_erase.mp hj').1
      simp only [hjne, ↓reduceIte]
      have hne : w h (j0 h) ≠ 0 := hw h
      field_simp [hne]
    have hrest : ∑ j ∈ Finset.univ.erase (j0 h),
        w h j * ∑ j' : Fin m, (if j = j0 h then
          if j' = j0 h then (w h (j0 h))⁻¹ else -(w h (j0 h))⁻¹ * w h j'
          else if j' = j then 1 else 0) * x (h, j') =
        ∑ j ∈ Finset.univ.erase (j0 h), w h j * x (h, j) := by
      apply Finset.sum_congr rfl; intro j hj
      have hne : j ≠ j0 h := (Finset.mem_erase.mp hj).1
      simp only [hne, ↓reduceIte]
      rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [hfirst, hrest, neg_add_cancel]
  · intro hQ I hI y hy
    let Q := blockHyperplaneMapInv w j0 P
    have hP_eq : P = blockLinearChangeFamily (hyperplaneFwdMatrix w j0) Q := by
      rw [blockLinearChangeFamily_hyperplaneFwdMatrix]
      exact (blockHyperplaneMap_comp_inv w j0 hw P).symm
    rw [hP_eq]
    apply eval_blockHasseDeriv_blockLinearChangeFamily_eq_zero
    intro J hJ
    have hJ_lt : blockWeight r J < σ := by rwa [blockDeg_eq_imp_blockWeight_eq r hJ]
    let x : Fin p × Fin m → ℚ :=
      fun hj => ∑ j' : Fin m, hyperplaneFwdMatrix w j0 hj.1 hj.2 j' * y (hj.1, j')
    have hx_piv : ∀ h : Fin p, x (h, j0 h) = 0 := fun h => by
      dsimp [x, hyperplaneFwdMatrix]
      simpa using hy h
    change MvPolynomial.eval x (blockHasseDeriv J Q) = 0
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_eq_zero; intro β hβ
    have hsupp_α : β + J ∈ Q.support := by
      have hc := MvPolynomial.mem_support_iff.mp hβ
      rw [blockHasseDeriv_coeff] at hc
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
    have hα_ge : σ ≤ pivotWeight j0 r (β + J) := hQ (β + J) hsupp_α
    have hβ_pos : 0 < pivotWeight j0 r β := by
      rw [pivotWeight_add] at hα_ge
      linarith [pivotWeight_le_blockWeight j0 r J]
    obtain ⟨h, hh_pos⟩ : ∃ h : Fin p, 0 < β (h, j0 h) := by
      by_contra hall; push Not at hall
      have h0 : pivotWeight j0 r β = 0 := by
        unfold pivotWeight
        apply Finset.sum_eq_zero; intro h _
        rw [Nat.eq_zero_of_le_zero (hall h), Nat.cast_zero, zero_div]
      linarith
    have hprod0 : ∏ ij : Fin p × Fin m, x ij ^ β ij = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (h, j0 h)) (by rw [hx_piv h, zero_pow hh_pos.ne'])
    rw [hprod0, mul_zero]

/-! ### 2. Minimum Pivot Weight & Exact Additivity for Disjoint-Block Products -/

/-- Exact minimum of `pivotWeight j0 r α` over the support of a nonzero polynomial `Q`. -/
noncomputable def minPivotWeight {p m : ℕ} (j0 : Fin p → Fin m) (r : Fin p → ℕ)
    (Q : MvPolynomial (Fin p × Fin m) ℚ) (hQ : Q ≠ 0) : ℝ :=
  Q.support.inf' (MvPolynomial.support_nonempty.mpr hQ) (pivotWeight j0 r)

lemma blockHyperplaneMapInv_ne_zero {p m : ℕ}
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m) (hw : ∀ h : Fin p, w h (j0 h) ≠ 0)
    {P : MvPolynomial (Fin p × Fin m) ℚ} (hP : P ≠ 0) :
    blockHyperplaneMapInv w j0 P ≠ 0 := by
  intro h0
  apply hP
  rw [← blockHyperplaneMap_comp_inv w j0 hw P, h0, map_zero]

theorem hasHyperplaneIndexGe_iff_le_minPivotWeight {p m : ℕ}
    {P : MvPolynomial (Fin p × Fin m) ℚ} (hP : P ≠ 0)
    (w : Fin p → Fin m → ℚ) (j0 : Fin p → Fin m) (hw : ∀ h : Fin p, w h (j0 h) ≠ 0)
    (r : Fin p → ℕ) (σ : ℝ) :
    hasHyperplaneIndexGe P w r σ ↔
      σ ≤ minPivotWeight j0 r (blockHyperplaneMapInv w j0 P)
        (blockHyperplaneMapInv_ne_zero w j0 hw hP) := by
  rw [hasHyperplaneIndexGe_iff_transformed P w j0 hw r σ, minPivotWeight, Finset.le_inf'_iff]

/-- Embed `Fin p₁ × Fin m` into `Fin (p₁ + 1) × Fin m` via `Fin.castSucc`. -/
def castLeftBlock (p₁ m : ℕ) : Fin p₁ × Fin m → Fin (p₁ + 1) × Fin m :=
  fun ⟨h, j⟩ => (h.castSucc, j)

/-- Embed `Fin 1 × Fin m` into `Fin (p₁ + 1) × Fin m` via `Fin.last p₁`. -/
def castRightBlock (p₁ m : ℕ) : Fin 1 × Fin m → Fin (p₁ + 1) × Fin m :=
  fun ⟨_, j⟩ => (Fin.last p₁, j)

lemma castLeftBlock_injective (p₁ m : ℕ) : Function.Injective (castLeftBlock p₁ m) := by
  rintro ⟨h₁, j₁⟩ ⟨h₂, j₂⟩ heq
  have h1 := (Prod.mk.inj heq).1
  have h2 := (Prod.mk.inj heq).2
  exact Prod.ext (Fin.castSucc_injective p₁ h1) h2

lemma castRightBlock_injective (p₁ m : ℕ) : Function.Injective (castRightBlock p₁ m) := by
  rintro ⟨h₁, j₁⟩ ⟨h₂, j₂⟩ heq
  exact Prod.ext (Subsingleton.elim h₁ h₂) (Prod.mk.inj heq).2

lemma mapDomain_castLeft_last {p₁ m : ℕ} (α : (Fin p₁ × Fin m) →₀ ℕ) (j : Fin m) :
    Finsupp.mapDomain (castLeftBlock p₁ m) α (Fin.last p₁, j) = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨⟨h, j'⟩, heq⟩
  exact Fin.castSucc_ne_last h (Prod.mk.inj heq).1

lemma mapDomain_castRight_castSucc {p₁ m : ℕ} (β : (Fin 1 × Fin m) →₀ ℕ)
    (h : Fin p₁) (j : Fin m) :
    Finsupp.mapDomain (castRightBlock p₁ m) β (h.castSucc, j) = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨⟨_, j'⟩, heq⟩
  exact Fin.castSucc_ne_last h (Prod.mk.inj heq).1.symm

private lemma mapDomain_apply_of_inj {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    Finsupp.mapDomain f x (f a) = x a := by
  rw [Finsupp.mapDomain_apply]
  rw [Finsupp.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hf.ne hba]
  · simp

lemma pivotWeight_split_add {p₁ m : ℕ}
    (j0 : Fin (p₁ + 1) → Fin m) (r : Fin (p₁ + 1) → ℕ)
    (α : (Fin p₁ × Fin m) →₀ ℕ) (β : (Fin 1 × Fin m) →₀ ℕ) :
    pivotWeight j0 r
        (Finsupp.mapDomain (castLeftBlock p₁ m) α + Finsupp.mapDomain (castRightBlock p₁ m) β) =
      pivotWeight (fun h => j0 h.castSucc) (fun h => r h.castSucc) α +
      pivotWeight (fun _ => j0 (Fin.last p₁)) (fun _ => r (Fin.last p₁)) β := by
  unfold pivotWeight
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl; intro h _
    simp only [Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero]
    rw [show (h.castSucc, j0 h.castSucc) = castLeftBlock p₁ m (h, j0 h.castSucc) from rfl]
    congr 1
    exact_mod_cast mapDomain_apply_of_inj (castLeftBlock_injective p₁ m) α _
  · simp only [Fin.sum_univ_one, Finsupp.add_apply, mapDomain_castLeft_last, zero_add]
    rw [show (Fin.last p₁, j0 (Fin.last p₁)) = castRightBlock p₁ m (0, j0 (Fin.last p₁)) from rfl]
    congr 1
    exact_mod_cast mapDomain_apply_of_inj (castRightBlock_injective p₁ m) β _

lemma blockHyperplaneMapInv_rename_castLeft {p₁ m : ℕ}
    (w : Fin (p₁ + 1) → Fin m → ℚ) (j0 : Fin (p₁ + 1) → Fin m)
    (U : MvPolynomial (Fin p₁ × Fin m) ℚ) :
    blockHyperplaneMapInv w j0 (MvPolynomial.rename (castLeftBlock p₁ m) U) =
      MvPolynomial.rename (castLeftBlock p₁ m)
        (blockHyperplaneMapInv (fun h => w h.castSucc) (fun h => j0 h.castSucc) U) := by
  have hcomp : (blockHyperplaneMapInv w j0).comp (MvPolynomial.rename (castLeftBlock p₁ m)) =
      (MvPolynomial.rename (castLeftBlock p₁ m)).comp
        (blockHyperplaneMapInv (fun h => w h.castSucc) (fun h => j0 h.castSucc)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h, j⟩
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, blockHyperplaneMapInv,
      MvPolynomial.aeval_X, castLeftBlock]
    by_cases hj : j = j0 h.castSucc
    · subst hj; simp [map_mul, map_sub, map_sum, castLeftBlock]
    · simp [hj, castLeftBlock]
  exact congrArg (fun f => f U) hcomp

lemma blockHyperplaneMapInv_rename_castRight {p₁ m : ℕ}
    (w : Fin (p₁ + 1) → Fin m → ℚ) (j0 : Fin (p₁ + 1) → Fin m)
    (V : MvPolynomial (Fin 1 × Fin m) ℚ) :
    blockHyperplaneMapInv w j0 (MvPolynomial.rename (castRightBlock p₁ m) V) =
      MvPolynomial.rename (castRightBlock p₁ m)
        (blockHyperplaneMapInv (fun _ => w (Fin.last p₁)) (fun _ => j0 (Fin.last p₁)) V) := by
  have hcomp : (blockHyperplaneMapInv w j0).comp (MvPolynomial.rename (castRightBlock p₁ m)) =
      (MvPolynomial.rename (castRightBlock p₁ m)).comp
        (blockHyperplaneMapInv (fun _ => w (Fin.last p₁)) (fun _ => j0 (Fin.last p₁))) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h, j⟩
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, blockHyperplaneMapInv,
      MvPolynomial.aeval_X, castRightBlock]
    by_cases hj : j = j0 (Fin.last p₁)
    · subst hj; simp [map_mul, map_sub, map_sum, castRightBlock]
    · simp [hj, castRightBlock]
  exact congrArg (fun f => f V) hcomp

private lemma mem_support_rename_eq_mapDomain {σ τ R : Type*} [CommRing R] [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} (_hf : Function.Injective f) (P : MvPolynomial σ R) {γ : τ →₀ ℕ}
    (hγ : γ ∈ (MvPolynomial.rename f P).support) :
    ∃ α ∈ P.support, Finsupp.mapDomain f α = γ := by
  rw [MvPolynomial.mem_support_iff] at hγ
  have hEq : MvPolynomial.rename f P =
      ∑ α ∈ P.support, MvPolynomial.monomial (Finsupp.mapDomain f α) (P.coeff α) := by
    conv_lhs => rw [P.as_sum, map_sum]
    apply Finset.sum_congr rfl; intro α _; rw [MvPolynomial.rename_monomial]
  rw [hEq, MvPolynomial.coeff_sum] at hγ
  obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with heq
  · exact ⟨α, hα, heq⟩
  · exact absurd rfl hne

/-- Coefficient of a disjoint-block product `rename castLeft U * rename castRight V`. -/
lemma coeff_split_block_mul {p₁ m : ℕ}
    (U : MvPolynomial (Fin p₁ × Fin m) ℚ)
    (V : MvPolynomial (Fin 1 × Fin m) ℚ)
    (α : (Fin p₁ × Fin m) →₀ ℕ) (β : (Fin 1 × Fin m) →₀ ℕ) :
    (MvPolynomial.rename (castLeftBlock p₁ m) U * MvPolynomial.rename (castRightBlock p₁ m) V).coeff
      (Finsupp.mapDomain (castLeftBlock p₁ m) α + Finsupp.mapDomain (castRightBlock p₁ m) β) =
      U.coeff α * V.coeff β := by
  rw [MvPolynomial.coeff_mul,
    Finset.sum_eq_single (Finsupp.mapDomain (castLeftBlock p₁ m) α, Finsupp.mapDomain (castRightBlock p₁ m) β)]
  · rw [MvPolynomial.coeff_rename_mapDomain _ (castLeftBlock_injective p₁ m),
      MvPolynomial.coeff_rename_mapDomain _ (castRightBlock_injective p₁ m)]
  · rintro ⟨x, y⟩ hxy hne
    have hsum : x + y = Finsupp.mapDomain (castLeftBlock p₁ m) α +
        Finsupp.mapDomain (castRightBlock p₁ m) β := Finset.mem_antidiagonal.mp hxy
    by_cases hx0 : (MvPolynomial.rename (castLeftBlock p₁ m) U).coeff x = 0
    · simp [hx0]
    · by_cases hy0 : (MvPolynomial.rename (castRightBlock p₁ m) V).coeff y = 0
      · simp [hy0]
      · obtain ⟨x', _, hx'_eq⟩ := mem_support_rename_eq_mapDomain (castLeftBlock_injective p₁ m) U
          (MvPolynomial.mem_support_iff.mpr hx0)
        obtain ⟨y', _, hy'_eq⟩ := mem_support_rename_eq_mapDomain (castRightBlock_injective p₁ m) V
          (MvPolynomial.mem_support_iff.mpr hy0)
        subst hx'_eq; subst hy'_eq
        have hx_eq : x' = α := by
          ext ⟨h, j⟩
          have hh := congrArg (fun f : (Fin (p₁ + 1) × Fin m) →₀ ℕ => f (h.castSucc, j)) hsum
          simp only [Finsupp.add_apply, mapDomain_castRight_castSucc, add_zero] at hh
          have h1 : Finsupp.mapDomain (castLeftBlock p₁ m) x' (h.castSucc, j) = x' (h, j) :=
            mapDomain_apply_of_inj (castLeftBlock_injective p₁ m) x' (h, j)
          have h2 : Finsupp.mapDomain (castLeftBlock p₁ m) α (h.castSucc, j) = α (h, j) :=
            mapDomain_apply_of_inj (castLeftBlock_injective p₁ m) α (h, j)
          rw [h1, h2] at hh
          exact hh
        have hy_eq : y' = β := by
          ext ⟨h, j⟩
          rw [Subsingleton.elim h 0]
          have hh := congrArg (fun f : (Fin (p₁ + 1) × Fin m) →₀ ℕ => f (Fin.last p₁, j)) hsum
          simp only [Finsupp.add_apply, mapDomain_castLeft_last, zero_add] at hh
          have h1 : Finsupp.mapDomain (castRightBlock p₁ m) y' (Fin.last p₁, j) = y' (0, j) :=
            mapDomain_apply_of_inj (castRightBlock_injective p₁ m) y' (0, j)
          have h2 : Finsupp.mapDomain (castRightBlock p₁ m) β (Fin.last p₁, j) = β (0, j) :=
            mapDomain_apply_of_inj (castRightBlock_injective p₁ m) β (0, j)
          rw [h1, h2] at hh
          exact hh
        subst hx_eq; subst hy_eq
        exact absurd rfl hne
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

/-- **Exact additivity of `minPivotWeight` for disjoint-block products**:
`minPivotWeight (U' * V') = minPivotWeight U' + minPivotWeight V'`. -/
theorem minPivotWeight_mul_split {p₁ m : ℕ}
    (j0 : Fin (p₁ + 1) → Fin m) (r : Fin (p₁ + 1) → ℕ)
    {U : MvPolynomial (Fin p₁ × Fin m) ℚ} (hU : U ≠ 0)
    {V : MvPolynomial (Fin 1 × Fin m) ℚ} (hV : V ≠ 0) :
    have hUV : MvPolynomial.rename (castLeftBlock p₁ m) U *
        MvPolynomial.rename (castRightBlock p₁ m) V ≠ 0 :=
      mul_ne_zero
        (fun h0 => hU (MvPolynomial.rename_injective _ (castLeftBlock_injective p₁ m) (by simpa using h0)))
        (fun h0 => hV (MvPolynomial.rename_injective _ (castRightBlock_injective p₁ m) (by simpa using h0)))
    minPivotWeight j0 r
      (MvPolynomial.rename (castLeftBlock p₁ m) U * MvPolynomial.rename (castRightBlock p₁ m) V) hUV =
      minPivotWeight (fun h => j0 h.castSucc) (fun h => r h.castSucc) U hU +
      minPivotWeight (fun _ => j0 (Fin.last p₁)) (fun _ => r (Fin.last p₁)) V hV := by
  intro hUV
  let j0₁ : Fin p₁ → Fin m := fun h => j0 h.castSucc
  let r₁ : Fin p₁ → ℕ := fun h => r h.castSucc
  let j0₂ : Fin 1 → Fin m := fun _ => j0 (Fin.last p₁)
  let r₂ : Fin 1 → ℕ := fun _ => r (Fin.last p₁)
  apply le_antisymm
  · obtain ⟨α₀, hα₀, hα₀_min⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hU)
      (pivotWeight j0₁ r₁)
    obtain ⟨β₀, hβ₀, hβ₀_min⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hV)
      (pivotWeight j0₂ r₂)
    have hmem : Finsupp.mapDomain (castLeftBlock p₁ m) α₀ +
        Finsupp.mapDomain (castRightBlock p₁ m) β₀ ∈
        (MvPolynomial.rename (castLeftBlock p₁ m) U *
          MvPolynomial.rename (castRightBlock p₁ m) V).support := by
      rw [MvPolynomial.mem_support_iff, coeff_split_block_mul]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα₀) (MvPolynomial.mem_support_iff.mp hβ₀)
    have hle := Finset.inf'_le (pivotWeight j0 r) hmem
    rw [pivotWeight_split_add, ← hα₀_min, ← hβ₀_min] at hle
    exact hle
  · apply Finset.le_inf'
    intro γ hγ
    have hc := MvPolynomial.mem_support_iff.mp hγ
    rw [MvPolynomial.coeff_mul] at hc
    obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    obtain ⟨α, hα, rfl⟩ := mem_support_rename_eq_mapDomain (castLeftBlock_injective p₁ m) U
      (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
    obtain ⟨β, hβ, rfl⟩ := mem_support_rename_eq_mapDomain (castRightBlock_injective p₁ m) V
      (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    rw [← Finset.mem_antidiagonal.mp hxy, pivotWeight_split_add]
    exact add_le_add
      (Finset.inf'_le (pivotWeight j0₁ r₁) hα)
      (Finset.inf'_le (pivotWeight j0₂ r₂) hβ)

/-- Exact subadditivity contrapositive of `hasHyperplaneIndexGe` on disjoint-block products. -/
theorem not_hasHyperplaneIndexGe_mul_split {p₁ m : ℕ}
    (w : Fin (p₁ + 1) → Fin m → ℚ) (j0 : Fin (p₁ + 1) → Fin m)
    (hw : ∀ h : Fin (p₁ + 1), w h (j0 h) ≠ 0)
    (r : Fin (p₁ + 1) → ℕ)
    {U : MvPolynomial (Fin p₁ × Fin m) ℚ} (hU : U ≠ 0)
    {V : MvPolynomial (Fin 1 × Fin m) ℚ} (hV : V ≠ 0)
    {σ₁ σ₂ : ℝ}
    (hU_not : ¬ hasHyperplaneIndexGe U (fun h => w h.castSucc) (fun h => r h.castSucc) σ₁)
    (hV_not : ¬ hasHyperplaneIndexGe V (fun _ => w (Fin.last p₁)) (fun _ => r (Fin.last p₁)) σ₂) :
    ¬ hasHyperplaneIndexGe
      (MvPolynomial.rename (castLeftBlock p₁ m) U * MvPolynomial.rename (castRightBlock p₁ m) V)
      w r (σ₁ + σ₂) := by
  have hUV : MvPolynomial.rename (castLeftBlock p₁ m) U *
      MvPolynomial.rename (castRightBlock p₁ m) V ≠ 0 :=
    mul_ne_zero
      (fun h0 => hU (MvPolynomial.rename_injective _ (castLeftBlock_injective p₁ m) (by simpa using h0)))
      (fun h0 => hV (MvPolynomial.rename_injective _ (castRightBlock_injective p₁ m) (by simpa using h0)))
  rw [hasHyperplaneIndexGe_iff_le_minPivotWeight hUV w j0 hw r (σ₁ + σ₂)]
  rw [hasHyperplaneIndexGe_iff_le_minPivotWeight hU _ (fun h => j0 h.castSucc)
    (fun h => hw h.castSucc) _ σ₁, not_le] at hU_not
  rw [hasHyperplaneIndexGe_iff_le_minPivotWeight hV _ (fun _ => j0 (Fin.last p₁))
    (fun _ => hw (Fin.last p₁)) _ σ₂, not_le] at hV_not
  have hmap : blockHyperplaneMapInv w j0
      (MvPolynomial.rename (castLeftBlock p₁ m) U * MvPolynomial.rename (castRightBlock p₁ m) V) =
      MvPolynomial.rename (castLeftBlock p₁ m)
        (blockHyperplaneMapInv (fun h => w h.castSucc) (fun h => j0 h.castSucc) U) *
      MvPolynomial.rename (castRightBlock p₁ m)
        (blockHyperplaneMapInv (fun _ => w (Fin.last p₁)) (fun _ => j0 (Fin.last p₁)) V) := by
    rw [map_mul, blockHyperplaneMapInv_rename_castLeft, blockHyperplaneMapInv_rename_castRight]
  have hmin_congr : ∀ {Q₁ Q₂ : MvPolynomial (Fin (p₁ + 1) × Fin m) ℚ}
      (h₁ : Q₁ ≠ 0) (h₂ : Q₂ ≠ 0), Q₁ = Q₂ →
      minPivotWeight j0 r Q₁ h₁ = minPivotWeight j0 r Q₂ h₂ := by
    intro Q₁ Q₂ h₁ h₂ heq; subst heq; rfl
  have hmin_eq := (hmin_congr (blockHyperplaneMapInv_ne_zero w j0 hw hUV) _ hmap).trans <|
    minPivotWeight_mul_split j0 r
      (blockHyperplaneMapInv_ne_zero (fun h => w h.castSucc) (fun h => j0 h.castSucc)
        (fun h => hw h.castSucc) hU)
      (blockHyperplaneMapInv_ne_zero (fun _ => w (Fin.last p₁)) (fun _ => j0 (Fin.last p₁))
        (fun _ => hw (Fin.last p₁)) hV)
  rw [hmin_eq, not_le]
  linarith

/-! ### 3. Base Case `p = 1` (All `m`) & Full Product-of-Hyperplanes Roth's Lemma for `m = 2` -/

/-- **Sharp `p = 1` product-of-hyperplanes Roth's Lemma** (for ALL `m : ℕ`):
If `P : MvPolynomial (Fin 1 × Fin m) ℤ` is nonzero, `w 0` is primitive with
`2 ≤ (w 0 (j0 0)).natAbs`, and `H(P) < (w 0 (j0 0)).natAbs ^ (σ * r 0)`,
then `P` does NOT have hyperplane index `≥ σ`. -/
theorem hyperplane_roths_lemma_one {m : ℕ}
    {w : Fin 1 → Fin m → ℤ}
    (hprim : ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w 0 j))
    (j0 : Fin 1 → Fin m) (hw : 2 ≤ (w 0 (j0 0)).natAbs)
    {P : MvPolynomial (Fin 1 × Fin m) ℤ} (hP : P ≠ 0)
    (r : Fin 1 → ℕ) (hr : 1 ≤ r 0) (σ : ℝ)
    (hH : ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ) <
      ((w 0 (j0 0)).natAbs : ℝ) ^ (σ * (r 0 : ℝ))) :
    ¬ hasHyperplaneIndexGe (MvPolynomial.map (Int.castRingHom ℚ) P)
        (fun h j => (w h j : ℚ)) r σ := by
  intro hidx
  have hw_ne : ∀ h : Fin 1, (w h (j0 h) : ℚ) ≠ 0 := fun h => by
    rw [Subsingleton.elim h 0]
    have h2 : 2 ≤ (w 0 (j0 0)).natAbs := hw
    exact_mod_cast (show w 0 (j0 0) ≠ 0 by intro h0; simp [h0] at h2)
  have hQ := (hasHyperplaneIndexGe_iff_transformed
    (MvPolynomial.map (Int.castRingHom ℚ) P) (fun h j => (w h j : ℚ)) j0 hw_ne r σ).mp hidx
  apply not_vanish_on_hyperplanes_of_height_lt
    (fun h => by rw [Subsingleton.elim h 0]; exact hprim)
    j0
    (fun h => by rw [Subsingleton.elim h 0]; exact hw)
    hP r (fun _ => σ)
    (by simpa [Fin.prod_univ_one] using hH)
  intro h k hk x hx
  rw [Subsingleton.elim h 0] at hk hx ⊢
  let Q := blockHyperplaneMapInv (fun h' j => (w h' j : ℚ)) j0
    (MvPolynomial.map (Int.castRingHom ℚ) P)
  change MvPolynomial.eval x (blockHasseDeriv (Finsupp.single (0, j0 0) k) Q) = 0
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_eq_zero; intro β hβ
  have hsupp : β + Finsupp.single (0, j0 0) k ∈ Q.support := by
    have hc := MvPolynomial.mem_support_iff.mp hβ
    rw [blockHasseDeriv_coeff] at hc
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
  have hwt := hQ _ hsupp
  unfold pivotWeight at hwt
  rw [Fin.sum_univ_one] at hwt
  have hr_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr hr
  have hge_real : σ * (r 0 : ℝ) ≤ ((β (0, j0 0) + k : ℕ) : ℝ) := by
    have := (le_div_iff₀ hr_pos).mp hwt
    simpa [Finsupp.add_apply] using this
  have hge_nat : ⌈σ * (r 0 : ℝ)⌉₊ ≤ β (0, j0 0) + k := Nat.ceil_le.mpr hge_real
  have hβ_pos : 0 < β (0, j0 0) := by omega
  have hprod0 : ∏ ij : Fin 1 × Fin m, x ij ^ β ij = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (0, j0 0)) (by rw [hx, zero_pow hβ_pos.ne'])
  rw [hprod0, mul_zero]

/-- Dehomogenization of a `p`-block, `2`-variable-per-block polynomial at pivot `j0`:
sends `X (h, j0 h) ↦ X h` and `X (h, 1 - j0 h) ↦ 1`. -/
noncomputable def dehomog2 {p : ℕ} {R : Type*} [CommRing R]
    (j0 : Fin p → Fin 2) :
    MvPolynomial (Fin p × Fin 2) R →ₐ[R] MvPolynomial (Fin p) R :=
  MvPolynomial.aeval fun hj => if hj.2 = j0 hj.1 then MvPolynomial.X hj.1 else 1

/-- The complementary coordinate `1 - j0` in `Fin 2`. -/
def otherFin2 (j : Fin 2) : Fin 2 := ⟨1 - j.1, by omega⟩

lemma otherFin2_ne (j : Fin 2) : otherFin2 j ≠ j := by
  intro h; have := congrArg Fin.val h; simp [otherFin2] at this; omega

lemma fin2_eq_or_other (j j0 : Fin 2) : j = j0 ∨ j = otherFin2 j0 := by
  fin_cases j <;> fin_cases j0 <;> simp [otherFin2]

/-- On `blockHomogFinset p 2 r`, projecting to the pivot exponents `(α (h, j0 h))_h` is injective. -/
private lemma dehomog2_coeff_eq {p : ℕ} {R : Type*} [CommRing R]
    (j0 : Fin p → Fin 2) (r : Fin p → ℕ)
    {P : MvPolynomial (Fin p × Fin 2) R} (hP : isBlockHomog r P)
    (β : Fin p →₀ ℕ) (_hβ : ∀ h : Fin p, β h ≤ r h) :
    let α : (Fin p × Fin 2) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun hj =>
        if hj.2 = j0 hj.1 then β hj.1 else r hj.1 - β hj.1
    (dehomog2 j0 P).coeff β = P.coeff α := by
  intro α
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hmon_eq : ∀ γ ∈ P.support,
      dehomog2 j0 (MvPolynomial.monomial γ (P.coeff γ)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun h => γ (h, j0 h)) (P.coeff γ) := by
    intro γ _
    rw [MvPolynomial.monomial_eq, map_mul,
      show dehomog2 j0 (MvPolynomial.C (P.coeff γ)) = MvPolynomial.C (P.coeff γ) by simp [dehomog2],
      MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ => by simp),
      Finsupp.prod_of_support_subset (Finsupp.equivFunOnFinite.symm fun h => γ (h, j0 h))
        (Finset.subset_univ _) _ (fun _ _ => by simp),
      map_prod, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro h _
    rw [Finset.prod_eq_single (j0 h)]
    · simp [dehomog2]
    · intro j _ hj; simp [dehomog2, hj]
    · simp
  have hbij : ∀ γ ∈ P.support,
      (Finsupp.equivFunOnFinite.symm (fun h => γ (h, j0 h)) = β) ↔ γ = α := by
    intro γ hγ
    constructor
    · intro heq; ext ⟨h, j⟩
      have hpiv : γ (h, j0 h) = β h := by
        simpa using congrArg (fun f : Fin p →₀ ℕ => f h) heq
      have htot : γ (h, j0 h) + γ (h, otherFin2 (j0 h)) = r h := by
        have hs := hP γ hγ h
        unfold blockDeg at hs
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j0 h))] at hs
        have huniq : ∑ j' ∈ Finset.univ.erase (j0 h), γ (h, j') = γ (h, otherFin2 (j0 h)) := by
          rw [Finset.sum_eq_single (otherFin2 (j0 h))]
          · intro j' hj' hne
            rcases fin2_eq_or_other j' (j0 h) with rfl | rfl
            · exact absurd rfl (Finset.mem_erase.mp hj').1
            · exact absurd rfl hne
          · intro hnot
            exact absurd (Finset.mem_erase.mpr ⟨otherFin2_ne (j0 h), Finset.mem_univ _⟩) hnot
        omega
      rcases fin2_eq_or_other j (j0 h) with rfl | rfl
      · simpa [α] using hpiv
      · have hne := otherFin2_ne (j0 h)
        change γ (h, otherFin2 (j0 h)) = if otherFin2 (j0 h) = j0 h then β h else r h - β h
        rw [ite_eq_right hne]; omega
    · intro heq; subst heq; ext h; simp [α]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · rw [hmon_eq α hα, MvPolynomial.coeff_monomial, ite_eq_left ((hbij α hα).mpr rfl)]
    · intro γ hγ hne
      rw [hmon_eq γ hγ, MvPolynomial.coeff_monomial, ite_eq_right]
      exact fun heq => hne ((hbij γ hγ).mp heq)
    · intro hnot; exact absurd hα hnot
  · rw [MvPolynomial.notMem_support_iff.mp hα]
    apply Finset.sum_eq_zero; intro γ hγ
    rw [hmon_eq γ hγ, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have := (hbij γ hγ).mp heq
    subst this; exact hα hγ

/-- **Product-of-Hyperplanes Roth's Lemma for `m = 2`** (all `p ≥ 1`, `σ > 0`, zero height loss):
Directly reduces to `RothsLemmaFull.roths_lemma` by dehomogenization. -/
theorem hyperplane_roths_lemma_m2 (p : ℕ) (hp : 1 ≤ p) (σ : ℝ) (hσ : 0 < σ) :
    ∃ ω η : ℝ, 0 < ω ∧ 0 < η ∧
      ∀ (P : MvPolynomial (Fin p × Fin 2) ℤ), P ≠ 0 →
      ∀ (r : Fin p → ℕ), (∀ h, 1 ≤ r h) → isBlockHomog r P →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
      ∀ (w : Fin p → Fin 2 → ℤ) (j0 : Fin p → Fin 2),
        (∀ h, ∀ q : ℕ, q.Prime → ∃ j : Fin 2, ¬ ((q : ℤ) ∣ w h j)) →
        (∀ h, 2 ≤ (w h (j0 h)).natAbs) →
        (∀ h, ((w ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) ^ (r ⟨0, hp⟩) ≤
          ((w h (j0 h)).natAbs : ℝ) ^ (r h)) →
        ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ) ≤
          ((w ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) →
        (2 : ℝ) ^ (1 / η) ≤ ((w ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) →
        ¬ hasHyperplaneIndexGe (MvPolynomial.map (Int.castRingHom ℚ) P)
            (fun h j => (w h j : ℚ)) r σ := by
  obtain ⟨ω, η, hω, hη, hroth⟩ := roths_lemma p hp σ hσ
  refine ⟨ω, η, hω, hη, fun P hP r hr hhom hratio w j0 hprim hq hqr hH hq0 hidx => ?_⟩
  let Q : MvPolynomial (Fin p) ℤ := dehomog2 j0 P
  have hQ_deg : ∀ β ∈ Q.support, ∀ h : Fin p, β h ≤ r h := by
    intro β hβ h
    have haux : ∀ γ ∈ P.support,
        ∀ β' ∈ (dehomog2 j0 (MvPolynomial.monomial γ (P.coeff γ))).support, β' h ≤ r h := by
      intro γ hγ β' hβ'
      have hmon : dehomog2 j0 (MvPolynomial.monomial γ (P.coeff γ)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k => γ (k, j0 k)) (P.coeff γ) := by
        rw [MvPolynomial.monomial_eq, map_mul,
          show dehomog2 j0 (MvPolynomial.C (P.coeff γ)) = MvPolynomial.C (P.coeff γ) by simp [dehomog2],
          MvPolynomial.monomial_eq]
        congr 1
        rw [Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ => by simp),
          Finsupp.prod_of_support_subset (Finsupp.equivFunOnFinite.symm fun k => γ (k, j0 k))
            (Finset.subset_univ _) _ (fun _ _ => by simp),
          map_prod, Fintype.prod_prod_type]
        apply Finset.prod_congr rfl; intro k _
        rw [Finset.prod_eq_single (j0 k)]
        · simp [dehomog2]
        · intro j _ hj; simp [dehomog2, hj]
        · simp
      rw [hmon] at hβ'
      have hc := MvPolynomial.mem_support_iff.mp hβ'
      rw [MvPolynomial.coeff_monomial] at hc
      split_ifs at hc with heq
      · subst heq
        exact (Finset.single_le_sum (f := fun j : Fin 2 => γ (h, j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j0 h))).trans_eq (hhom γ hγ h)
      · exact absurd rfl hc
    have hQ_eq : Q = ∑ γ ∈ P.support, dehomog2 j0 (MvPolynomial.monomial γ (P.coeff γ)) := by
      dsimp [Q]; conv_lhs => rw [P.as_sum]; exact map_sum _ _ _
    rw [hQ_eq] at hβ
    obtain ⟨γ, hγ, hβγ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ)
    exact haux γ hγ β hβγ
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hP
    let β : Fin p →₀ ℕ := Finsupp.equivFunOnFinite.symm fun h => α (h, j0 h)
    have hβ_le : ∀ h : Fin p, β h ≤ r h := fun h => by
      simpa [β] using (Finset.single_le_sum (f := fun j : Fin 2 => α (h, j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j0 h))).trans_eq (hhom α hα h)
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin p) ℤ => f.coeff β) h0
    rw [dehomog2_coeff_eq j0 r hhom β hβ_le, show (0 : MvPolynomial (Fin p) ℤ).coeff β = 0 by simp] at hc
    have hα_eq : (Finsupp.equivFunOnFinite.symm fun hj : Fin p × Fin 2 =>
        if hj.2 = j0 hj.1 then β hj.1 else r hj.1 - β hj.1) = α := by
      ext ⟨h, j⟩
      have htot : α (h, j0 h) + α (h, otherFin2 (j0 h)) = r h := by
        have hs := hhom α hα h
        unfold blockDeg at hs
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j0 h))] at hs
        have huniq : ∑ j' ∈ Finset.univ.erase (j0 h), α (h, j') = α (h, otherFin2 (j0 h)) := by
          rw [Finset.sum_eq_single (otherFin2 (j0 h))]
          · intro j' hj' hne
            rcases fin2_eq_or_other j' (j0 h) with rfl | rfl
            · exact absurd rfl (Finset.mem_erase.mp hj').1
            · exact absurd rfl hne
          · intro hnot
            exact absurd (Finset.mem_erase.mpr ⟨otherFin2_ne (j0 h), Finset.mem_univ _⟩) hnot
        omega
      rcases fin2_eq_or_other j (j0 h) with rfl | rfl
      · simp [β]
      · change (if otherFin2 (j0 h) = j0 h then β h else r h - β h) = α (h, otherFin2 (j0 h))
        rw [ite_eq_right (otherFin2_ne (j0 h))]
        have hβh : β h = α (h, j0 h) := rfl
        rw [hβh]; omega
    rw [hα_eq] at hc
    exact (MvPolynomial.mem_support_iff.mp hα) hc
  have hQ_ht : (mvPolyHeight Q : ℝ) ≤
      ((w ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) := by
    refine le_trans ?_ hH
    apply Nat.cast_le.mpr
    unfold mvPolyHeight
    apply Finset.sup_le; intro β hβ
    rw [dehomog2_coeff_eq j0 r hhom β (hQ_deg β hβ)]
    exact Finset.le_sup (f := fun a => (P.coeff a).natAbs)
      (MvPolynomial.mem_support_iff.mpr (by
        rw [← dehomog2_coeff_eq j0 r hhom β (hQ_deg β hβ)]
        exact MvPolynomial.mem_support_iff.mp hβ))
  -- Define signed numerator a h and positive denominator q h
  let sgn : Fin p → ℤ := fun h => if 0 ≤ w h (j0 h) then 1 else -1
  let a : Fin p → ℤ := fun h => -(sgn h * w h (otherFin2 (j0 h)))
  let q : Fin p → ℕ := fun h => (w h (j0 h)).natAbs
  have hq_eq : ∀ h : Fin p, sgn h * w h (j0 h) = (q h : ℤ) := fun h => by
    dsimp [sgn, q]
    split_ifs with hnn
    · simp [abs_of_nonneg hnn]
    · simp [abs_of_neg (lt_of_not_ge hnn)]
  have hcop : ∀ h : Fin p, Int.gcd (a h) (q h) = 1 := fun h => by
    by_contra hne
    have hgt : 1 < Int.gcd (a h) (q h) :=
      Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero fun h0 => by
        have h2 := (Int.gcd_eq_zero_iff.mp h0).2
        have hqh := hq h
        simp only [Nat.cast_eq_zero, q] at h2
        omega) (Ne.symm hne)
    obtain ⟨pr, hpr, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : Int.gcd (a h) (q h) ≠ 1)
    obtain ⟨j, hj⟩ := hprim h pr hpr
    have hpr_a : (pr : ℤ) ∣ a h := (Int.natCast_dvd_natCast.mpr hdvd).trans (Int.gcd_dvd_left _ _)
    have hpr_q : (pr : ℤ) ∣ (q h : ℤ) := (Int.natCast_dvd_natCast.mpr hdvd).trans (Int.gcd_dvd_right _ _)
    rcases fin2_eq_or_other j (j0 h) with rfl | rfl
    · apply hj
      have h1 : (pr : ℤ) ∣ sgn h * w h (j0 h) := by rwa [hq_eq h]
      dsimp [sgn] at h1; split_ifs at h1 <;> simpa using h1
    · apply hj
      have h1 : (pr : ℤ) ∣ sgn h * w h (otherFin2 (j0 h)) := by
        simpa [a] using dvd_neg.mp hpr_a
      dsimp [sgn] at h1; split_ifs at h1 <;> simpa using h1
  apply hroth Q hQ_ne r hr hQ_deg hratio a q hcop hq hqr hQ_ht hq0
  intro I hI
  let I' : (Fin p × Fin 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun hj => if hj.2 = j0 hj.1 then I hj.1 else 0
  have hwt_eq : blockWeight r I' = mvWeight r I := by
    unfold blockWeight mvWeight
    apply Finset.sum_congr rfl; intro h _
    congr 1; exact_mod_cast (by
      unfold blockDeg; rw [Finset.sum_eq_single (j0 h)]
      · simp [I']
      · intro j _ hj; simp [I', hj]
      · simp : blockDeg I' h = I h)
  let x : Fin p × Fin 2 → ℚ := fun hj =>
    if hj.2 = j0 hj.1 then (a hj.1 : ℚ) / (q hj.1 : ℚ) else 1
  have hx_orth : ∀ h : Fin p, ∑ j : Fin 2, (w h j : ℚ) * x (h, j) = 0 := fun h => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j0 h))]
    have hrest : ∑ j ∈ Finset.univ.erase (j0 h), (w h j : ℚ) * x (h, j) =
        (w h (otherFin2 (j0 h)) : ℚ) := by
      rw [Finset.sum_eq_single (otherFin2 (j0 h))]
      · simp [x, otherFin2_ne]
      · intro j hj hne
        rcases fin2_eq_or_other j (j0 h) with rfl | rfl
        · exact absurd rfl (Finset.mem_erase.mp hj).1
        · exact absurd rfl hne
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨otherFin2_ne (j0 h), Finset.mem_univ _⟩) hnot
    rw [hrest]; dsimp [x]; simp only [↓reduceIte]
    have hq_ne : (q h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [q]; have := hq h; omega)
    have hrel : (w h (j0 h) : ℚ) * (a h : ℚ) + (w h (otherFin2 (j0 h)) : ℚ) * (q h : ℚ) = 0 := by
      have hz : ((w h (j0 h) * a h + w h (otherFin2 (j0 h)) * (q h : ℤ) : ℤ) : ℚ) = 0 := by
        have h0 : w h (j0 h) * a h + w h (otherFin2 (j0 h)) * (q h : ℤ) = 0 := by
          rw [← hq_eq h]; dsimp [a]; ring
        rw [h0, Int.cast_zero]
      push_cast at hz; exact hz
    field_simp [hq_ne]; linarith
  have heq_eval :
      MvPolynomial.eval (fun h => (a h : ℚ) / (q h : ℚ))
        (mvHasseDeriv I (MvPolynomial.map (Int.castRingHom ℚ) Q)) =
      MvPolynomial.eval x
        (blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)) := by
    have hdh_hd : dehomog2 j0 (blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)) =
        mvHasseDeriv I (dehomog2 j0 (MvPolynomial.map (Int.castRingHom ℚ) P)) := by
      ext β
      rw [mvHasseDeriv_coeff]
      by_cases hβ : ∀ h : Fin p, β h + I h ≤ r h
      · have hhom_d : isBlockHomog (fun h => r h - I h)
            (blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)) := by
          intro γ hγ h
          have hc := MvPolynomial.mem_support_iff.mp hγ
          rw [blockHasseDeriv_coeff, MvPolynomial.coeff_map] at hc
          have hmem : γ + I' ∈ P.support :=
            MvPolynomial.mem_support_iff.mpr (fun h0 => hc (by simp [h0]))
          have hs := hhom (γ + I') hmem h
          have hdeg_I' : blockDeg I' h = I h := by
            unfold blockDeg; rw [Finset.sum_eq_single (j0 h)]
            · simp [I']
            · intro j _ hj; simp [I', hj]
            · simp
          unfold blockDeg at hs ⊢
          have : ∑ j : Fin 2, (γ (h, j) + I' (h, j)) = r h := by simpa using hs
          rw [Finset.sum_add_distrib] at this
          have hdeg_I'' : ∑ j : Fin 2, I' (h, j) = I h := hdeg_I'
          dsimp only; omega
        have hβ' : ∀ h : Fin p, β h ≤ r h - I h := fun h => by have := hβ h; omega
        have hhom_p : isBlockHomog r (MvPolynomial.map (Int.castRingHom ℚ) P) := by
          intro γ hγ h
          have hc := MvPolynomial.mem_support_iff.mp hγ
          rw [MvPolynomial.coeff_map] at hc
          exact hhom γ (MvPolynomial.mem_support_iff.mpr (fun h0 => hc (by simp [h0]))) h
        rw [dehomog2_coeff_eq j0 (fun h => r h - I h) hhom_d β hβ',
          dehomog2_coeff_eq j0 r hhom_p (β + I) (fun h => by simpa using hβ h),
          blockHasseDeriv_coeff]
        have hidx_eq :
            (Finsupp.equivFunOnFinite.symm fun hj : Fin p × Fin 2 =>
              if hj.2 = j0 hj.1 then β hj.1 else r hj.1 - I hj.1 - β hj.1) + I' =
            Finsupp.equivFunOnFinite.symm fun hj : Fin p × Fin 2 =>
              if hj.2 = j0 hj.1 then (β + I) hj.1 else r hj.1 - (β + I) hj.1 := by
          ext ⟨h, j⟩
          by_cases hj : j = j0 h
          · subst hj; simp [I']
          · simp [I', hj]; omega
        rw [hidx_eq]
        congr 1; congr 1
        unfold mvChoose
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl; intro h _
        rw [Finset.prod_eq_single (j0 h)]
        · simp [I']
        · intro j _ hj; simp [I', hj]
        · simp
      · push Not at hβ
        obtain ⟨h, hh⟩ := hβ
        have hlhs0 : (dehomog2 j0 (blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P))).coeff β = 0 := by
          by_contra hne
          have hmem : β ∈ (dehomog2 j0 (blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P))).support :=
            MvPolynomial.mem_support_iff.mpr hne
          have hEq : dehomog2 j0 (blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)) =
              ∑ γ ∈ (blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)).support,
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k => γ (k, j0 k))
                  ((blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)).coeff γ) := by
            conv_lhs => rw [(blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)).as_sum]
            rw [map_sum]; apply Finset.sum_congr rfl; intro γ _
            rw [MvPolynomial.monomial_eq, map_mul,
              show dehomog2 j0 (MvPolynomial.C ((blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)).coeff γ)) =
                MvPolynomial.C ((blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P)).coeff γ) by simp [dehomog2],
              MvPolynomial.monomial_eq]
            congr 1
            rw [Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ => by simp),
              Finsupp.prod_of_support_subset (Finsupp.equivFunOnFinite.symm fun k => γ (k, j0 k))
                (Finset.subset_univ _) _ (fun _ _ => by simp),
              map_prod, Fintype.prod_prod_type]
            apply Finset.prod_congr rfl; intro k _
            rw [Finset.prod_eq_single (j0 k)]
            · simp [dehomog2]
            · intro j _ hj; simp [dehomog2, hj]
            · simp
          rw [hEq] at hmem
          obtain ⟨γ, hγ, hβγ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hmem)
          have hcg := MvPolynomial.mem_support_iff.mp hβγ
          rw [MvPolynomial.coeff_monomial] at hcg
          split_ifs at hcg with heq
          · subst heq
            have hc2 := MvPolynomial.mem_support_iff.mp hγ
            rw [blockHasseDeriv_coeff, MvPolynomial.coeff_map] at hc2
            have hmemP : γ + I' ∈ P.support :=
              MvPolynomial.mem_support_iff.mpr (fun h0 => hc2 (by simp [h0]))
            have hle := (Finset.single_le_sum (f := fun j : Fin 2 => (γ + I') (h, j))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j0 h))).trans_eq (hhom (γ + I') hmemP h)
            have hI'_val : I' (h, j0 h) = I h := by simp [I']
            have hγ_val : (Finsupp.equivFunOnFinite.symm fun k => γ (k, j0 k)) h = γ (h, j0 h) := by simp
            rw [Finsupp.add_apply, hI'_val] at hle
            rw [hγ_val] at hh
            omega
          · exact absurd rfl hcg
        have hrhs0 : (dehomog2 j0 (MvPolynomial.map (Int.castRingHom ℚ) P)).coeff (β + I) = 0 := by
          by_contra hne
          have hmap_eq : dehomog2 j0 (MvPolynomial.map (Int.castRingHom ℚ) P) =
              MvPolynomial.map (Int.castRingHom ℚ) Q := by
            have hcomm : (dehomog2 (R := ℚ) j0).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
                (MvPolynomial.map (Int.castRingHom ℚ)).comp (dehomog2 (R := ℤ) j0).toRingHom := by
              apply MvPolynomial.ringHom_ext
              · intro z; simp [dehomog2]
              · rintro ⟨k, j⟩; by_cases hj : j = j0 k <;> simp [dehomog2, hj]
            exact congrArg (fun f => f P) hcomm
          rw [hmap_eq, MvPolynomial.coeff_map] at hne
          have hle := hQ_deg (β + I) (MvPolynomial.mem_support_iff.mpr (fun h0 => hne (by simp [h0]))) h
          simp at hle; omega
        rw [hlhs0, hrhs0, mul_zero]
    have hmap_eq : dehomog2 j0 (MvPolynomial.map (Int.castRingHom ℚ) P) =
        MvPolynomial.map (Int.castRingHom ℚ) Q := by
      have hcomm : (dehomog2 (R := ℚ) j0).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
          (MvPolynomial.map (Int.castRingHom ℚ)).comp (dehomog2 (R := ℤ) j0).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro z; simp [dehomog2]
        · rintro ⟨k, j⟩; by_cases hj : j = j0 k <;> simp [dehomog2, hj]
      exact congrArg (fun f => f P) hcomm
    rw [← hmap_eq, ← hdh_hd]
    have hev : (MvPolynomial.aeval fun h : Fin p => (a h : ℚ) / (q h : ℚ)).comp (dehomog2 (R := ℚ) j0) =
        MvPolynomial.aeval x := by
      apply MvPolynomial.algHom_ext
      rintro ⟨k, j⟩
      by_cases hj : j = j0 k <;> simp [dehomog2, x, hj]
    exact congrArg (fun f => f (blockHasseDeriv I' (MvPolynomial.map (Int.castRingHom ℚ) P))) hev
  rw [heq_eval]
  exact hidx I' (by rwa [hwt_eq]) x hx_orth

end Schmidt

end ExactOrderAlgebraic
