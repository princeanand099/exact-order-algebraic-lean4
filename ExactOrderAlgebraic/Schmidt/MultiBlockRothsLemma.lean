import ExactOrderAlgebraic.Schmidt.RothsLemma
import ExactOrderAlgebraic.Schmidt.RothsLemmaFull
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Multi-Block Roth's Lemma and Linear-Form Divisibility Height Bounds

Generalizes `ExactOrderAlgebraic.Schmidt.roths_lemma` from `1` variable per block
to `m` variables per block (`MvPolynomial (Fin p × Fin m) ℤ` and
`MvPolynomial (Fin (p * m)) ℤ`), following Schmidt (1972/1980, Ch. VI, §§7–10):

1. **Block decomposition and tangential coefficient slices (`blockSlice`)**:
   Given pivot coordinates `j0 : Fin p → Fin (k + 1)`, every multi-index on
   `Fin p × Fin (k + 1)` decomposes uniquely into a normal part `α : Fin p →₀ ℕ`
   and a tangential part `β : (Fin p × Fin k) →₀ ℕ`. The slice `blockSlice j0 P β`
   is a `p`-variable polynomial with `mvPolyHeight (blockSlice j0 P β) ≤ mvPolyHeight P`
   (zero height loss) and `α h ≤ r h` whenever `P` has degree `≤ r h` in `(h, j0 h)`.
2. **Multi-Block Roth's Lemma for normal variables (`multi_block_roths_lemma`,
   `exists_small_weight_block_hasse_ne_zero`, `multi_block_roths_lemma_prod`)**:
   Direct generalization of `RothsLemmaFull.roths_lemma` to `p` blocks of `k + 1`
   variables with zero height loss.
3. **Linear-form primitivity descent and sharp product height bounds**:
   - `int_mvPoly_dvd_of_prim_of_rat_dvd` (and power/product versions): elementary
     mod-`p` proof over `ZMod p` that if `L ∈ ℤ[X]` is primitive and `L ∣ P` in `ℚ[X]`,
     then `L ∣ P` in `ℤ[X]`.
   - `natAbs_pow_le_mvPolyHeight_of_linearForm_pow_dvd`: if `w : Fin m → ℤ` is primitive
     and `(∑ j, w j * X j)^t ∣ P` in `ℚ[X]` for nonzero `P`, then
     `(w j).natAbs ^ t ≤ mvPolyHeight P` for every `j`.
   - `prod_natAbs_pow_le_mvPolyHeight_of_blockLinearForm_dvd`: multi-block version,
     giving `∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h) ≤ mvPolyHeight P`.
   - `roths_lemma_linearForm_one` and `multi_block_linearForm_not_dvd`: sharp
     contradiction forms for Roth's Lemma with primitive integer linear forms.
-/

open MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### Part 1: Block decomposition and tangential coefficient slices -/

/-- Normal/tangential index equivalence `Fin p × Fin (k + 1) ≃ Fin p ⊕ (Fin p × Fin k)`
determined by a choice of pivot coordinate `j0 h : Fin (k + 1)` in each block `h : Fin p`. -/
def blockSplitEquiv {p k : ℕ} (j0 : Fin p → Fin (k + 1)) :
    Fin p × Fin (k + 1) ≃ Fin p ⊕ (Fin p × Fin k) where
  toFun := fun ⟨h, j⟩ =>
    if hj : j = j0 h then Sum.inl h
    else if hlt : j.val < (j0 h).val then Sum.inr (h, ⟨j.val, by omega⟩)
    else Sum.inr (h, ⟨j.val - 1, by omega⟩)
  invFun := fun
    | Sum.inl h => (h, j0 h)
    | Sum.inr ⟨h, j⟩ => (h, Fin.succAbove (j0 h) j)
  left_inv := by
    rintro ⟨h, j⟩
    by_cases hj : j = j0 h
    · simp [hj]
    · by_cases hlt : j.val < (j0 h).val
      · simp only [hj, ↓reduceDIte, hlt, Prod.mk.injEq, true_and]
        have hlt' : (⟨j.val, by omega⟩ : Fin k).castSucc < j0 h := by
          change j.val < (j0 h).val; exact hlt
        simp [Fin.succAbove]
        intro hle
        exact absurd hlt (not_lt.mpr hle)
      · simp only [hj, ↓reduceDIte, hlt, Prod.mk.injEq, true_and]
        have hne : j.val ≠ (j0 h).val := fun e => hj (Fin.ext e)
        have hnot_lt : ¬ (⟨j.val - 1, by omega⟩ : Fin k).castSucc < j0 h := by
          change ¬ j.val - 1 < (j0 h).val; omega
        ext
        simp only [Fin.succAbove, hnot_lt, ↓reduceIte, Fin.val_succ]
        omega
  right_inv := by
    rintro (h | ⟨h, j⟩)
    · simp
    · have hne : Fin.succAbove (j0 h) j ≠ j0 h := Fin.succAbove_ne (j0 h) j
      simp only [hne, ↓reduceDIte]
      by_cases hlt : j.castSucc < j0 h
      · have hval : (Fin.succAbove (j0 h) j).val = j.val := by
          simp [Fin.succAbove, hlt]
        have hlt' : (Fin.succAbove (j0 h) j).val < (j0 h).val := by
          rw [hval]; exact hlt
        simp only [hlt', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
        ext; exact hval
      · have hval : (Fin.succAbove (j0 h) j).val = j.val + 1 := by
          simp [Fin.succAbove, hlt]
        have hnot_lt : ¬ (Fin.succAbove (j0 h) j).val < (j0 h).val := by
          rw [hval]
          have : (j0 h).val ≤ j.val := not_lt.mp hlt
          omega
        simp only [hnot_lt, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
        ext; dsimp; omega

/-- Combine a normal multi-index `α : Fin p →₀ ℕ` and a tangential multi-index
`β : (Fin p × Fin k) →₀ ℕ` into a multi-index on `Fin p × Fin (k + 1)`. -/
noncomputable def combineIdx {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    (α : Fin p →₀ ℕ) (β : (Fin p × Fin k) →₀ ℕ) : (Fin p × Fin (k + 1)) →₀ ℕ :=
  Finsupp.mapDomain (blockSplitEquiv j0).symm (Finsupp.sumElim α β)

/-- Embed a normal multi-index `I : Fin p →₀ ℕ` into `Fin p × Fin (k + 1)`
with zero tangential entries. -/
noncomputable def embedNormalIdx {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    (I : Fin p →₀ ℕ) : (Fin p × Fin (k + 1)) →₀ ℕ :=
  combineIdx j0 I 0

lemma combineIdx_apply_pivot {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    (α : Fin p →₀ ℕ) (β : (Fin p × Fin k) →₀ ℕ) (h : Fin p) :
    combineIdx j0 α β (h, j0 h) = α h := by
  unfold combineIdx
  have h1 : Finsupp.mapDomain (blockSplitEquiv j0).symm (Finsupp.sumElim α β) (h, j0 h) =
      (Finsupp.sumElim α β) (blockSplitEquiv j0 (h, j0 h)) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    simp [Finsupp.equivMapDomain_apply]
  rw [h1]
  simp [blockSplitEquiv, Finsupp.sumElim_apply]

lemma combineIdx_apply_tangential {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    (α : Fin p →₀ ℕ) (β : (Fin p × Fin k) →₀ ℕ) (h : Fin p) (j : Fin k) :
    combineIdx j0 α β (h, Fin.succAbove (j0 h) j) = β (h, j) := by
  unfold combineIdx
  have h1 : Finsupp.mapDomain (blockSplitEquiv j0).symm (Finsupp.sumElim α β)
      (h, Fin.succAbove (j0 h) j) =
      (Finsupp.sumElim α β) (blockSplitEquiv j0 (h, Fin.succAbove (j0 h) j)) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    simp [Finsupp.equivMapDomain_apply]
  rw [h1]
  have hinv : blockSplitEquiv j0 (h, Fin.succAbove (j0 h) j) = Sum.inr (h, j) :=
    (blockSplitEquiv j0).apply_symm_apply (Sum.inr (h, j))
  rw [hinv]
  simp [Finsupp.sumElim_apply]

lemma combineIdx_add {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    (α₁ α₂ : Fin p →₀ ℕ) (β₁ β₂ : (Fin p × Fin k) →₀ ℕ) :
    combineIdx j0 (α₁ + α₂) (β₁ + β₂) = combineIdx j0 α₁ β₁ + combineIdx j0 α₂ β₂ := by
  ext ⟨h, j⟩
  rw [Finsupp.add_apply]
  unfold combineIdx
  rw [← Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.equivMapDomain_eq_mapDomain,
      ← Finsupp.equivMapDomain_eq_mapDomain]
  simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm]
  cases blockSplitEquiv j0 (h, j) <;> simp [Finsupp.sumElim_apply]

lemma combineIdx_injective {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    {α₁ α₂ : Fin p →₀ ℕ} {β₁ β₂ : (Fin p × Fin k) →₀ ℕ}
    (h : combineIdx j0 α₁ β₁ = combineIdx j0 α₂ β₂) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · ext x
    have := congrArg (fun f : (Fin p × Fin (k + 1)) →₀ ℕ => f (x, j0 x)) h
    simpa [combineIdx_apply_pivot] using this
  · ext ⟨x, y⟩
    have := congrArg (fun f : (Fin p × Fin (k + 1)) →₀ ℕ => f (x, Fin.succAbove (j0 x) y)) h
    simpa [combineIdx_apply_tangential] using this

/-- Extract the normal part `α : Fin p →₀ ℕ` of a multi-index on `Fin p × Fin (k + 1)`. -/
noncomputable def normalPart {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    (γ : (Fin p × Fin (k + 1)) →₀ ℕ) : Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun h => γ (h, j0 h)

/-- Extract the tangential part `β : (Fin p × Fin k) →₀ ℕ` of a multi-index on
`Fin p × Fin (k + 1)`. -/
noncomputable def tangentialPart {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    (γ : (Fin p × Fin (k + 1)) →₀ ℕ) : (Fin p × Fin k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ⟨h, j⟩ => γ (h, Fin.succAbove (j0 h) j)

lemma combineIdx_normal_tangential {p k : ℕ} (j0 : Fin p → Fin (k + 1))
    (γ : (Fin p × Fin (k + 1)) →₀ ℕ) :
    combineIdx j0 (normalPart j0 γ) (tangentialPart j0 γ) = γ := by
  ext ⟨h, j⟩
  cases hs : blockSplitEquiv j0 (h, j) with
  | inl h' =>
    have heq : (h, j) = (h', j0 h') :=
      ((blockSplitEquiv j0).symm_apply_eq.mpr hs.symm).symm
    rw [heq, combineIdx_apply_pivot]
    simp [normalPart]
  | inr hj' =>
    rcases hj' with ⟨h', j'⟩
    have heq : (h, j) = (h', Fin.succAbove (j0 h') j') :=
      ((blockSplitEquiv j0).symm_apply_eq.mpr hs.symm).symm
    rw [heq, combineIdx_apply_tangential]
    simp [tangentialPart]

/-- The tangential coefficient slice of `P : MvPolynomial (Fin p × Fin (k + 1)) R`
at a tangential multi-index `β : (Fin p × Fin k) →₀ ℕ`, as a `p`-variable polynomial
in the pivot variables `X (h, j0 h)`. -/
noncomputable def blockSlice {p k : ℕ} {R : Type*} [CommRing R]
    (j0 : Fin p → Fin (k + 1))
    (P : MvPolynomial (Fin p × Fin (k + 1)) R)
    (β : (Fin p × Fin k) →₀ ℕ) : MvPolynomial (Fin p) R :=
  ∑ α ∈ P.support.image (normalPart j0),
    MvPolynomial.monomial α (P.coeff (combineIdx j0 α β))

lemma blockSlice_coeff {p k : ℕ} {R : Type*} [CommRing R]
    (j0 : Fin p → Fin (k + 1))
    (P : MvPolynomial (Fin p × Fin (k + 1)) R)
    (β : (Fin p × Fin k) →₀ ℕ) (α : Fin p →₀ ℕ) :
    (blockSlice j0 P β).coeff α = P.coeff (combineIdx j0 α β) := by
  unfold blockSlice
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : α ∈ P.support.image (normalPart j0)
  · rw [Finset.sum_eq_single α]
    · simp [MvPolynomial.coeff_monomial]
    · intro a _ ha
      simp [MvPolynomial.coeff_monomial, ha]
    · intro hna; exact absurd hmem hna
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      have hsupp : combineIdx j0 α β ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      apply hmem
      refine Finset.mem_image.mpr ⟨combineIdx j0 α β, hsupp, ?_⟩
      ext h
      simp [normalPart, combineIdx_apply_pivot]
    · intro a ha
      have hne : a ≠ α := fun heq => hmem (heq ▸ ha)
      simp [MvPolynomial.coeff_monomial, hne]

lemma blockSlice_map {p k : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (j0 : Fin p → Fin (k + 1))
    (P : MvPolynomial (Fin p × Fin (k + 1)) R)
    (β : (Fin p × Fin k) →₀ ℕ) :
    MvPolynomial.map f (blockSlice j0 P β) = blockSlice j0 (MvPolynomial.map f P) β := by
  ext α
  rw [MvPolynomial.coeff_map, blockSlice_coeff, blockSlice_coeff, MvPolynomial.coeff_map]

/-- If `P` is nonzero, then some tangential slice `blockSlice j0 P β` is nonzero. -/
theorem exists_blockSlice_ne_zero {p k : ℕ} {R : Type*} [CommRing R]
    (j0 : Fin p → Fin (k + 1))
    {P : MvPolynomial (Fin p × Fin (k + 1)) R} (hP : P ≠ 0) :
    ∃ β : (Fin p × Fin k) →₀ ℕ, blockSlice j0 P β ≠ 0 := by
  obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    exact hP (MvPolynomial.support_eq_empty.mp he))
  refine ⟨tangentialPart j0 γ, ?_⟩
  intro h0
  have hc := congrArg (fun q : MvPolynomial (Fin p) R => q.coeff (normalPart j0 γ)) h0
  rw [blockSlice_coeff, combineIdx_normal_tangential,
      show (0 : MvPolynomial (Fin p) R).coeff (normalPart j0 γ) = 0 by simp] at hc
  exact (MvPolynomial.mem_support_iff.mp hγ) hc

/-- Zero height loss: every tangential slice has height at most the height of `P`. -/
theorem mvPolyHeight_blockSlice_le {p k : ℕ}
    (j0 : Fin p → Fin (k + 1))
    (P : MvPolynomial (Fin p × Fin (k + 1)) ℤ)
    (β : (Fin p × Fin k) →₀ ℕ) :
    (blockSlice j0 P β).support.sup (fun α => (P.coeff (combineIdx j0 α β)).natAbs) ≤
      P.support.sup (fun γ => (P.coeff γ).natAbs) := by
  apply Finset.sup_le
  intro α hα
  have hc : (blockSlice j0 P β).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  rw [blockSlice_coeff] at hc
  exact Finset.le_sup (f := fun γ => (P.coeff γ).natAbs) (MvPolynomial.mem_support_iff.mpr hc)

/-- Height of a `blockSlice` (measured via `mvPolyHeight`) is at most the max coefficient
absolute value of `P`. -/
theorem mvPolyHeight_blockSlice_le_sup {p k : ℕ}
    (j0 : Fin p → Fin (k + 1))
    (P : MvPolynomial (Fin p × Fin (k + 1)) ℤ)
    (β : (Fin p × Fin k) →₀ ℕ) :
    mvPolyHeight (blockSlice j0 P β) ≤ P.support.sup (fun γ => (P.coeff γ).natAbs) := by
  unfold mvPolyHeight
  apply Finset.sup_le
  intro α hα
  have hc : (blockSlice j0 P β).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  rw [blockSlice_coeff] at hc ⊢
  exact Finset.le_sup (f := fun γ => (P.coeff γ).natAbs) (MvPolynomial.mem_support_iff.mpr hc)

/-- Partial degree bound passes directly from `P` to every tangential slice. -/
theorem mvDegree_blockSlice_le {p k : ℕ} {R : Type*} [CommRing R]
    (j0 : Fin p → Fin (k + 1))
    (P : MvPolynomial (Fin p × Fin (k + 1)) R)
    (r : Fin p → ℕ)
    (hdeg : ∀ γ ∈ P.support, ∀ h : Fin p, γ (h, j0 h) ≤ r h)
    (β : (Fin p × Fin k) →₀ ℕ) :
    ∀ α ∈ (blockSlice j0 P β).support, ∀ h : Fin p, α h ≤ r h := by
  intro α hα h
  have hc : (blockSlice j0 P β).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  rw [blockSlice_coeff] at hc
  have hmem : combineIdx j0 α β ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
  have := hdeg (combineIdx j0 α β) hmem h
  simpa [combineIdx_apply_pivot] using this

/-- Normal-direction block index `≥ σ`: for every tangential slice `blockSlice j0 P β`,
its `p`-variable weighted index at `ξ` with respect to `r` is `≥ σ`. -/
def hasBlockNormalIndexGe {p k : ℕ} {R : Type*} [CommRing R]
    (j0 : Fin p → Fin (k + 1))
    (P : MvPolynomial (Fin p × Fin (k + 1)) R)
    (ξ : Fin p → R) (r : Fin p → ℕ) (σ : ℝ) : Prop :=
  ∀ β : (Fin p × Fin k) →₀ ℕ, hasMvIndexGe (blockSlice j0 P β) ξ r σ

/-! ### Part 2: Multi-Block Roth's Lemma for Normal Variables -/

/-- **Multi-Block Roth's Lemma (Normal-Direction Index)** (Schmidt 1972/1980, Ch. VI):
For any `p ≥ 1`, `k : ℕ`, and `σ > 0`, there exist `ω > 0` and `η > 0` (independent of
the pivot choice `j0`, the polynomial `P`, the degrees `r`, and the points `a / q`)
such that if `P : MvPolynomial (Fin p × Fin (k + 1)) ℤ` is nonzero with pivot degree
`≤ r h` in block `h`, `1 ≤ r h`, `r (h + 1) ≤ ω * r h`, reduced rationals `a h / q h`
with `q h ≥ 2`, `q_0^{r_0} ≤ q_h^{r_h}`, `H(P) ≤ q_0^{η * r_0}`, and `2^{1/η} ≤ q_0`,
then `P` does NOT have normal-direction block index `≥ σ` at `a / q`. -/
theorem multi_block_roths_lemma (p k : ℕ) (hp : 1 ≤ p) (σ : ℝ) (hσ : 0 < σ) :
    ∃ ω η : ℝ, 0 < ω ∧ 0 < η ∧
      ∀ (j0 : Fin p → Fin (k + 1))
        (P : MvPolynomial (Fin p × Fin (k + 1)) ℤ), P ≠ 0 →
      ∀ (r : Fin p → ℕ), (∀ h, 1 ≤ r h) →
        (∀ γ ∈ P.support, ∀ h : Fin p, γ (h, j0 h) ≤ r h) →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
      ∀ (a : Fin p → ℤ) (q : Fin p → ℕ),
        (∀ h, Int.gcd (a h) (q h) = 1) →
        (∀ h, 2 ≤ q h) →
        (∀ h, (q ⟨0, hp⟩ : ℝ) ^ (r ⟨0, hp⟩) ≤ (q h : ℝ) ^ (r h)) →
        ((P.support.sup (fun γ => (P.coeff γ).natAbs) : ℕ) : ℝ) ≤
          (q ⟨0, hp⟩ : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) →
        (2 : ℝ) ^ (1 / η) ≤ (q ⟨0, hp⟩ : ℝ) →
        ¬ hasBlockNormalIndexGe j0 (MvPolynomial.map (Int.castRingHom ℚ) P)
            (fun h => (a h : ℚ) / (q h : ℚ)) r σ := by
  obtain ⟨ω, η, hω, hη, hroth⟩ := roths_lemma p hp σ hσ
  refine ⟨ω, η, hω, hη, fun j0 P hP r hr hdeg hratio a q hcop hq hqr hH hq0 hidx => ?_⟩
  obtain ⟨β, hβ_ne⟩ := exists_blockSlice_ne_zero j0 hP
  have hβ_deg := mvDegree_blockSlice_le j0 P r hdeg β
  have hβ_ht : (mvPolyHeight (blockSlice j0 P β) : ℝ) ≤
      (q ⟨0, hp⟩ : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) :=
    (Nat.cast_le.mpr (mvPolyHeight_blockSlice_le_sup j0 P β)).trans hH
  have hnot := hroth (blockSlice j0 P β) hβ_ne r hr hβ_deg hratio a q hcop hq hqr hβ_ht hq0
  apply hnot
  rw [blockSlice_map]
  exact hidx β

/-- Contrapositive form: there exist a tangential multi-index `β` and a normal multi-index
`I` with `mvWeight r I < σ` where `(D_I (blockSlice j0 P β))(a / q) ≠ 0`. -/
theorem exists_small_weight_block_hasse_ne_zero (p k : ℕ) (hp : 1 ≤ p) (σ : ℝ) (hσ : 0 < σ) :
    ∃ ω η : ℝ, 0 < ω ∧ 0 < η ∧
      ∀ (j0 : Fin p → Fin (k + 1))
        (P : MvPolynomial (Fin p × Fin (k + 1)) ℤ), P ≠ 0 →
      ∀ (r : Fin p → ℕ), (∀ h, 1 ≤ r h) →
        (∀ γ ∈ P.support, ∀ h : Fin p, γ (h, j0 h) ≤ r h) →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
      ∀ (a : Fin p → ℤ) (q : Fin p → ℕ),
        (∀ h, Int.gcd (a h) (q h) = 1) →
        (∀ h, 2 ≤ q h) →
        (∀ h, (q ⟨0, hp⟩ : ℝ) ^ (r ⟨0, hp⟩) ≤ (q h : ℝ) ^ (r h)) →
        ((P.support.sup (fun γ => (P.coeff γ).natAbs) : ℕ) : ℝ) ≤
          (q ⟨0, hp⟩ : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) →
        (2 : ℝ) ^ (1 / η) ≤ (q ⟨0, hp⟩ : ℝ) →
        ∃ (β : (Fin p × Fin k) →₀ ℕ) (I : Fin p →₀ ℕ), mvWeight r I < σ ∧
          MvPolynomial.eval (fun h => (a h : ℚ) / (q h : ℚ))
            (mvHasseDeriv I (MvPolynomial.map (Int.castRingHom ℚ) (blockSlice j0 P β))) ≠ 0 := by
  obtain ⟨ω, η, hω, hη, hmb⟩ := multi_block_roths_lemma p k hp σ hσ
  refine ⟨ω, η, hω, hη, fun j0 P hP r hr hdeg hratio a q hcop hq hqr hH hq0 => ?_⟩
  have hnot := hmb j0 P hP r hr hdeg hratio a q hcop hq hqr hH hq0
  by_contra hall
  push Not at hall
  apply hnot
  intro β I hI
  rw [← blockSlice_map]
  exact hall β I hI

/-- **`Fin (p * (k + 1))` version** of `multi_block_roths_lemma`, matching the flat
block-variable indexing used in `MultiBlockIndex.lean`. -/
theorem multi_block_roths_lemma_prod (p k : ℕ) (hp : 1 ≤ p) (σ : ℝ) (hσ : 0 < σ) :
    ∃ ω η : ℝ, 0 < ω ∧ 0 < η ∧
      ∀ (j0 : Fin p → Fin (k + 1))
        (P : MvPolynomial (Fin (p * (k + 1))) ℤ), P ≠ 0 →
      ∀ (r : Fin p → ℕ), (∀ h, 1 ≤ r h) →
        (∀ γ ∈ (MvPolynomial.rename finProdFinEquiv.symm P).support, ∀ h : Fin p, γ (h, j0 h) ≤ r h) →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
      ∀ (a : Fin p → ℤ) (q : Fin p → ℕ),
        (∀ h, Int.gcd (a h) (q h) = 1) →
        (∀ h, 2 ≤ q h) →
        (∀ h, (q ⟨0, hp⟩ : ℝ) ^ (r ⟨0, hp⟩) ≤ (q h : ℝ) ^ (r h)) →
        (mvPolyHeight P : ℝ) ≤ (q ⟨0, hp⟩ : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) →
        (2 : ℝ) ^ (1 / η) ≤ (q ⟨0, hp⟩ : ℝ) →
        ¬ hasBlockNormalIndexGe j0
            (MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.rename finProdFinEquiv.symm P))
            (fun h => (a h : ℚ) / (q h : ℚ)) r σ := by
  obtain ⟨ω, η, hω, hη, hmb⟩ := multi_block_roths_lemma p k hp σ hσ
  refine ⟨ω, η, hω, hη, fun j0 P hP r hr hdeg hratio a q hcop hq hqr hH hq0 => ?_⟩
  let P' : MvPolynomial (Fin p × Fin (k + 1)) ℤ := MvPolynomial.rename finProdFinEquiv.symm P
  have hP'_ne : P' ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (MvPolynomial.rename finProdFinEquiv) h0
    simpa [P', MvPolynomial.rename_rename] using this
  have hH' : ((P'.support.sup (fun γ => (P'.coeff γ).natAbs) : ℕ) : ℝ) ≤
      (q ⟨0, hp⟩ : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) := by
    refine le_trans ?_ hH
    apply Nat.cast_le.mpr
    unfold mvPolyHeight
    apply Finset.sup_le
    intro γ hγ
    have hcoeff : P'.coeff γ = P.coeff (Finsupp.mapDomain finProdFinEquiv γ) := by
      dsimp [P']
      have hsymm : γ = Finsupp.mapDomain finProdFinEquiv.symm
          (Finsupp.mapDomain finProdFinEquiv γ) := by
        rw [← Finsupp.mapDomain_comp]
        have : (⇑finProdFinEquiv.symm ∘ ⇑finProdFinEquiv :
            Fin p × Fin (k + 1) → Fin p × Fin (k + 1)) = id := by
          funext x; exact finProdFinEquiv.symm_apply_apply x
        rw [this, Finsupp.mapDomain_id]
      conv_lhs => rw [hsymm]
      exact MvPolynomial.coeff_rename_mapDomain _ finProdFinEquiv.symm.injective P _
    rw [hcoeff]
    have hmem : Finsupp.mapDomain finProdFinEquiv γ ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← hcoeff]
      exact MvPolynomial.mem_support_iff.mp hγ
    exact Finset.le_sup (f := fun α => (P.coeff α).natAbs) hmem
  exact hmb j0 P' hP'_ne r hr hdeg hratio a q hcop hq hqr hH' hq0

/-! ### Part 3: Linear-form primitivity descent and sharp product height bounds -/

/-- A multivariate integer polynomial is **primitive** if no prime divides all of its
coefficients. -/
def isPrimMvPoly {σ : Type*} (L : MvPolynomial σ ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ α : σ →₀ ℕ, ¬ ((p : ℤ) ∣ L.coeff α)

/-- Elementary Gauss-type divisibility descent for `MvPolynomial σ ℤ`:
if `L` is primitive and `L ∣ P` in `MvPolynomial σ ℚ`, then `L ∣ P` in `MvPolynomial σ ℤ`. -/
theorem int_mvPoly_dvd_of_prim_of_rat_dvd {σ : Type*}
    {L P : MvPolynomial σ ℤ} (hL : isPrimMvPoly L)
    (hdvd : MvPolynomial.map (Int.castRingHom ℚ) L ∣ MvPolynomial.map (Int.castRingHom ℚ) P) :
    L ∣ P := by
  classical
  obtain ⟨Q, hQ⟩ := hdvd
  -- Clear denominators of `Q` using the lcm of coefficient denominators
  let den : ℕ := Q.support.lcm fun α => (Q.coeff α).den
  have hden_pos : 0 < den := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨α, _, hα⟩ := h0
    exact (Q.coeff α).den_nz hα
  let S : MvPolynomial σ ℤ :=
    ∑ α ∈ Q.support, MvPolynomial.monomial α ((den : ℚ) * Q.coeff α).num
  have hS_map : MvPolynomial.map (Int.castRingHom ℚ) S = MvPolynomial.C (den : ℚ) * Q := by
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [S, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ Q.support
    · rw [Finset.sum_eq_single α]
      · simp only [↓reduceIte, Int.coe_castRingHom]
        have hd : (Q.coeff α).den ∣ den := Finset.dvd_lcm hα
        have hmul : (den : ℚ) * Q.coeff α =
            (((den / (Q.coeff α).den : ℕ) * (Q.coeff α).num : ℤ) : ℚ) := by
          have hdiv : (den : ℚ) = ((den / (Q.coeff α).den : ℕ) : ℚ) * ((Q.coeff α).den : ℚ) := by
            exact_mod_cast (Nat.div_mul_cancel hd).symm
          calc (den : ℚ) * Q.coeff α
              = ((den / (Q.coeff α).den : ℕ) : ℚ) * (((Q.coeff α).den : ℚ) * Q.coeff α) := by
                rw [hdiv]; ring
            _ = ((den / (Q.coeff α).den : ℕ) : ℚ) * ((Q.coeff α).num : ℚ) := by
                congr 1
                have := congrArg (fun x : ℚ => ((Q.coeff α).den : ℚ) * x)
                  (Rat.num_div_den (Q.coeff α)).symm
                simp at this ⊢
            _ = (((den / (Q.coeff α).den : ℕ) * (Q.coeff α).num : ℤ) : ℚ) := by push_cast; rfl
        rw [hmul, Rat.num_intCast]
      · intro b _ hb; simp [hb]
      · intro hna; exact absurd hα hna
    · rw [Finset.sum_eq_zero]
      · simp [MvPolynomial.notMem_support_iff.mp hα]
      · intro b hb; have hne : b ≠ α := fun heq => hα (heq ▸ hb); simp [hne]
  have heq_int : MvPolynomial.C (den : ℤ) * P = L * S := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [map_mul, MvPolynomial.map_C, Int.coe_castRingHom, hS_map, hQ]
    push_cast; ring
  -- Eliminate prime factors of `den` one by one
  suffices hstrip : ∀ (n : ℕ), 0 < n → ∀ (T : MvPolynomial σ ℤ),
      MvPolynomial.C (n : ℤ) * P = L * T → L ∣ P from hstrip den hden_pos S heq_int
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn T hT
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨T, by simpa using hT⟩
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      have hp_pos : 0 < p := hp.pos
      have : Fact p.Prime := ⟨hp⟩
      -- Reduce mod `p` in the integral domain `MvPolynomial σ (ZMod p)`
      have hmod : MvPolynomial.map (Int.castRingHom (ZMod p)) L *
          MvPolynomial.map (Int.castRingHom (ZMod p)) T = 0 := by
        have := congrArg (MvPolynomial.map (Int.castRingHom (ZMod p))) hT.symm
        simp only [map_mul, MvPolynomial.map_C, Int.coe_castRingHom] at this
        have hnp : ((n : ℤ) : ZMod p) = 0 := by
          rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
          exact hpn
        rw [hnp, map_zero, zero_mul] at this
        exact this
      have hL_ne : MvPolynomial.map (Int.castRingHom (ZMod p)) L ≠ 0 := by
        obtain ⟨α, hα⟩ := hL p hp
        intro h0
        have hc := congrArg (fun q : MvPolynomial σ (ZMod p) => q.coeff α) h0
        rw [MvPolynomial.coeff_map, Int.coe_castRingHom,
            show (0 : MvPolynomial σ (ZMod p)).coeff α = 0 by simp,
            ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
        exact hα hc
      have hT_zero : MvPolynomial.map (Int.castRingHom (ZMod p)) T = 0 :=
        (mul_eq_zero.mp hmod).resolve_left hL_ne
      have hp_dvd_T : ∀ α : σ →₀ ℕ, (p : ℤ) ∣ T.coeff α := by
        intro α
        have hc := congrArg (fun q : MvPolynomial σ (ZMod p) => q.coeff α) hT_zero
        rw [MvPolynomial.coeff_map, Int.coe_castRingHom,
            show (0 : MvPolynomial σ (ZMod p)).coeff α = 0 by simp,
            ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
        exact hc
      let T' : MvPolynomial σ ℤ :=
        ∑ α ∈ T.support, MvPolynomial.monomial α (T.coeff α / (p : ℤ))
      have hT_eq : T = MvPolynomial.C (p : ℤ) * T' := by
        ext α
        rw [MvPolynomial.coeff_C_mul]
        simp only [T', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hα : α ∈ T.support
        · rw [Finset.sum_eq_single α]
          · simp only [↓reduceIte]
            exact (Int.mul_ediv_cancel' (hp_dvd_T α)).symm
          · intro b _ hb; simp [hb]
          · intro hna; exact absurd hα hna
        · rw [Finset.sum_eq_zero]
          · simp [MvPolynomial.notMem_support_iff.mp hα]
          · intro b hb; have hne : b ≠ α := fun heq => hα (heq ▸ hb); simp [hne]
      let n' : ℕ := n / p
      have hn'_eq : n = p * n' := (Nat.mul_div_cancel' hpn).symm
      have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn hpn) hp_pos
      have hn'_lt : n' < n := Nat.div_lt_self hn hp.one_lt
      have hcancel : MvPolynomial.C (n' : ℤ) * P = L * T' := by
        have hstep : MvPolynomial.C (p : ℤ) * (MvPolynomial.C (n' : ℤ) * P) =
            MvPolynomial.C (p : ℤ) * (L * T') := by
          calc MvPolynomial.C (p : ℤ) * (MvPolynomial.C (n' : ℤ) * P)
              = MvPolynomial.C (n : ℤ) * P := by
                rw [← mul_assoc, ← map_mul, ← Nat.cast_mul, ← hn'_eq]
            _ = L * T := hT
            _ = L * (MvPolynomial.C (p : ℤ) * T') := by rw [hT_eq]
            _ = MvPolynomial.C (p : ℤ) * (L * T') := by ring
        have hpC_ne : MvPolynomial.C (p : ℤ) ≠ (0 : MvPolynomial σ ℤ) := by
          intro h0
          have := congrArg (fun q : MvPolynomial σ ℤ => q.coeff 0) h0
          rw [MvPolynomial.coeff_C, ite_eq_left rfl,
              show (0 : MvPolynomial σ ℤ).coeff 0 = 0 by simp] at this
          omega
        exact mul_left_cancel₀ hpC_ne hstep
      exact ih n' hn'_lt hn'_pos T' hcancel

/-- Powers of a primitive multivariate integer polynomial descend from `ℚ` to `ℤ`. -/
theorem int_mvPoly_pow_dvd_of_prim_of_rat_dvd {σ : Type*}
    {L P : MvPolynomial σ ℤ} (hL : isPrimMvPoly L) (t : ℕ)
    (hdvd : MvPolynomial.map (Int.castRingHom ℚ) L ^ t ∣
      MvPolynomial.map (Int.castRingHom ℚ) P) :
    L ^ t ∣ P := by
  induction t generalizing P with
  | zero => simp
  | succ t ih =>
    have h1 : MvPolynomial.map (Int.castRingHom ℚ) L ∣
        MvPolynomial.map (Int.castRingHom ℚ) P := by
      refine dvd_trans ?_ hdvd
      rw [pow_succ']
      exact dvd_mul_right _ _
    obtain ⟨Q, hQ⟩ := int_mvPoly_dvd_of_prim_of_rat_dvd hL h1
    have hQ_dvd : MvPolynomial.map (Int.castRingHom ℚ) L ^ t ∣
        MvPolynomial.map (Int.castRingHom ℚ) Q := by
      rw [hQ, map_mul, pow_succ'] at hdvd
      have hL_ne : MvPolynomial.map (Int.castRingHom ℚ) L ≠ 0 := by
        obtain ⟨α, hα⟩ := hL 2 Nat.prime_two
        intro h0
        have hc := congrArg (fun q : MvPolynomial σ ℚ => q.coeff α) h0
        rw [MvPolynomial.coeff_map, Int.coe_castRingHom,
            show (0 : MvPolynomial σ ℚ).coeff α = 0 by simp] at hc
        have : L.coeff α = 0 := Int.cast_eq_zero.mp hc
        exact hα (by rw [this]; exact dvd_zero _)
      exact (mul_dvd_mul_iff_left hL_ne).mp hdvd
    obtain ⟨R, hR⟩ := ih hQ_dvd
    exact ⟨R, by rw [hQ, hR, pow_succ']; ring⟩

/-- Linear form `∑ j : Fin m, w j * X j` in `MvPolynomial (Fin m) ℤ`. -/
noncomputable def linearFormMv {m : ℕ} (w : Fin m → ℤ) : MvPolynomial (Fin m) ℤ :=
  ∑ j : Fin m, MvPolynomial.C (w j) * MvPolynomial.X j

lemma linearFormMv_coeff_single {m : ℕ} (w : Fin m → ℤ) (j : Fin m) :
    (linearFormMv w).coeff (Finsupp.single j 1) = w j := by
  unfold linearFormMv
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
  · intro b _ hb
    have hne : Finsupp.single b 1 ≠ Finsupp.single j 1 := by
      intro heq
      have := congrArg (fun f : Fin m →₀ ℕ => f j) heq
      simp [Finsupp.single_eq_of_ne (Ne.symm hb)] at this
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right hne, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma isPrimMvPoly_linearFormMv {m : ℕ} (w : Fin m → ℤ)
    (hprim : ∀ p : ℕ, p.Prime → ∃ j : Fin m, ¬ ((p : ℤ) ∣ w j)) :
    isPrimMvPoly (linearFormMv w) := by
  intro p hp
  obtain ⟨j, hj⟩ := hprim p hp
  exact ⟨Finsupp.single j 1, by simpa [linearFormMv_coeff_single] using hj⟩

/-- Block linear form `∑ j : Fin m, w j * X (h, j)` in `MvPolynomial (Fin p × Fin m) ℤ`. -/
noncomputable def blockLinearFormMv {p m : ℕ} (h : Fin p) (w : Fin m → ℤ) :
    MvPolynomial (Fin p × Fin m) ℤ :=
  ∑ j : Fin m, MvPolynomial.C (w j) * MvPolynomial.X (h, j)

lemma blockLinearFormMv_coeff_single {p m : ℕ} (h : Fin p) (w : Fin m → ℤ) (j : Fin m) :
    (blockLinearFormMv h w).coeff (Finsupp.single (h, j) 1) = w j := by
  unfold blockLinearFormMv
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
  · intro b _ hb
    have hne : Finsupp.single (h, b) 1 ≠ Finsupp.single (h, j) 1 := by
      intro heq
      have := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f (h, j)) heq
      have hpair : (h, j) ≠ (h, b) := fun e => hb (Prod.mk.inj e).2.symm
      rw [Finsupp.single_eq_of_ne hpair, Finsupp.single_eq_same] at this
      omega
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right hne, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma isPrimMvPoly_blockLinearFormMv {p m : ℕ} (h : Fin p) (w : Fin m → ℤ)
    (hprim : ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j)) :
    isPrimMvPoly (blockLinearFormMv h w) := by
  intro q hq
  obtain ⟨j, hj⟩ := hprim q hq
  exact ⟨Finsupp.single (h, j) 1, by simpa [blockLinearFormMv_coeff_single] using hj⟩

/-- Leading coefficient extraction for a power `L^t * Q`: if `Q ≠ 0`, `L` has degree `≤ 1`
in `x` with unique `x`-degree-1 term `C c * X x`, then there exists `α` with
`Q.coeff α ≠ 0` such that `(L^t * Q).coeff (single x t + α) = c^t * Q.coeff α`. -/
private lemma exists_lead_coeff_pow_mul {σ : Type*} [DecidableEq σ]
    (x : σ) (L Q : MvPolynomial σ ℤ) (c : ℤ)
    (hL_deg : ∀ α ∈ L.support, α x ≤ 1)
    (hL_lead : ∀ α : σ →₀ ℕ, α x = 1 →
      L.coeff α = if α = Finsupp.single x 1 then c else 0)
    (t : ℕ) (hQ : Q ≠ 0) :
    ∃ α : σ →₀ ℕ, Q.coeff α ≠ 0 ∧
      (L ^ t * Q).coeff (Finsupp.single x t + α) = c ^ t * Q.coeff α := by
  have hQ_ne : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he => hQ (MvPolynomial.support_eq_empty.mp he))
  obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup Q.support hQ_ne (fun a => a x)
  have hα_ne : Q.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα_mem
  have hδ : ∀ γ ∈ Q.support, γ x ≤ α x := by
    intro γ hγ
    rw [← hα_max]
    exact Finset.le_sup (f := fun a => a x) hγ
  have hdeg_s : ∀ (s : ℕ) (γ : σ →₀ ℕ), γ ∈ (L ^ s * Q).support → γ x ≤ α x + s := by
    intro s
    induction s with
    | zero => intro γ hγ; simpa using hδ γ (by simpa using hγ)
    | succ s ihs =>
      intro γ hγ
      have hcoeff0 : (L ^ (s + 1) * Q).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
      rw [show L ^ (s + 1) * Q = L * (L ^ s * Q) by rw [pow_succ']; ring,
          MvPolynomial.coeff_mul] at hcoeff0
      obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff0
      have ha_le : a x ≤ 1 := hL_deg a (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have hb_le : b x ≤ α x + s :=
        ihs b (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
      have heq : a + b = γ := Finset.mem_antidiagonal.mp hab
      have : γ x = a x + b x := by rw [← heq, Finsupp.add_apply]
      omega
  refine ⟨α, hα_ne, ?_⟩
  induction t with
  | zero => simp
  | succ s ihs =>
    have hrew : L ^ (s + 1) * Q = L * (L ^ s * Q) := by rw [pow_succ']; ring
    have hidx : Finsupp.single x (s + 1) + α = Finsupp.single x 1 + (Finsupp.single x s + α) := by
      rw [← add_assoc, ← Finsupp.single_add]
      congr 1; congr 1; omega
    rw [hrew, MvPolynomial.coeff_mul, Finset.sum_eq_single (Finsupp.single x 1, Finsupp.single x s + α)]
    · rw [hL_lead (Finsupp.single x 1) (by simp), ite_eq_left rfl, ihs, pow_succ']
      ring
    · rintro ⟨a, b⟩ hab hne
      have hsum : a + b = Finsupp.single x (s + 1) + α := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : L.coeff a = 0
      · simp [ha0]
      · by_cases hb0 : (L ^ s * Q).coeff b = 0
        · simp [hb0]
        · have ha_le : a x ≤ 1 := hL_deg a (MvPolynomial.mem_support_iff.mpr ha0)
          have hb_le : b x ≤ α x + s := hdeg_s s b (MvPolynomial.mem_support_iff.mpr hb0)
          have hxsum : a x + b x = α x + s + 1 := by
            have := congrArg (fun f : σ →₀ ℕ => f x) hsum
            simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
            omega
          have ha1 : a x = 1 := by omega
          have hl := hL_lead a ha1
          by_cases ha_eq : a = Finsupp.single x 1
          · subst ha_eq
            have hb_eq : b = Finsupp.single x s + α :=
              add_left_cancel (hsum.trans hidx)
            subst hb_eq
            exact absurd rfl hne
          · rw [hl, ite_eq_right ha_eq, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hidx.symm) hnot

/-- **Sharp height lower bound for a primitive linear form power dividing `P`**
(generalizing `poly_mult_bound` from `1` variable to `m` variables, with constant `1`!):
If `w : Fin m → ℤ` is primitive, `P : MvPolynomial (Fin m) ℤ` is nonzero, and
`(linearFormMv w) ^ t ∣ P` in `MvPolynomial (Fin m) ℚ`, then for every `j : Fin m`,
`(w j).natAbs ^ t ≤ mvPolyHeight P`. -/
theorem natAbs_pow_le_mvPolyHeight_of_linearForm_pow_dvd {m : ℕ}
    {w : Fin m → ℤ} (hprim : ∀ p : ℕ, p.Prime → ∃ j : Fin m, ¬ ((p : ℤ) ∣ w j))
    {P : MvPolynomial (Fin m) ℤ} (hP : P ≠ 0) (t : ℕ)
    (hdvd : MvPolynomial.map (Int.castRingHom ℚ) (linearFormMv w) ^ t ∣
      MvPolynomial.map (Int.castRingHom ℚ) P) (j : Fin m) :
    (w j).natAbs ^ t ≤ mvPolyHeight P := by
  by_cases hw0 : w j = 0
  · by_cases ht0 : t = 0
    · subst ht0
      simp only [pow_zero]
      obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.mpr
        (fun he => hP (MvPolynomial.support_eq_empty.mp he))
      have hpos : 1 ≤ (P.coeff α).natAbs :=
        Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα)
      exact hpos.trans (Finset.le_sup (f := fun a => (P.coeff a).natAbs) hα)
    · rw [hw0, Int.natAbs_zero, zero_pow ht0]; exact Nat.zero_le _
  · obtain ⟨Q, hQ⟩ := int_mvPoly_pow_dvd_of_prim_of_rat_dvd (isPrimMvPoly_linearFormMv w hprim) t hdvd
    have hQ_ne : Q ≠ 0 := fun h0 => hP (by rw [hQ, h0, mul_zero])
    have hL_deg : ∀ α ∈ (linearFormMv w).support, α j ≤ 1 := by
      intro α hα
      have hc : (linearFormMv w).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
      unfold linearFormMv at hc
      rw [MvPolynomial.coeff_sum] at hc
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hb
      split_ifs at hb with heq
      · subst heq
        by_cases hbj : b = j
        · subst hbj; simp
        · rw [Finsupp.single_eq_of_ne (Ne.symm hbj)]; exact Nat.zero_le 1
      · simp at hb
    have hL_lead : ∀ α : Fin m →₀ ℕ, α j = 1 →
        (linearFormMv w).coeff α = if α = Finsupp.single j 1 then w j else 0 := by
      intro α hαj
      by_cases hα_eq : α = Finsupp.single j 1
      · rw [ite_eq_left hα_eq, hα_eq, linearFormMv_coeff_single]
      · rw [ite_eq_right hα_eq]
        unfold linearFormMv
        rw [MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro b _
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs with heq
        · subst heq
          by_cases hbj : b = j
          · subst hbj; exact absurd rfl hα_eq
          · rw [Finsupp.single_eq_of_ne (Ne.symm hbj)] at hαj
            omega
        · ring
    obtain ⟨α, hα_ne, hcoeff⟩ :=
      exists_lead_coeff_pow_mul j (linearFormMv w) Q (w j) hL_deg hL_lead t hQ_ne
    rw [← hQ] at hcoeff
    have hle : ((w j).natAbs ^ t) * (Q.coeff α).natAbs = (P.coeff (Finsupp.single j t + α)).natAbs := by
      rw [hcoeff, Int.natAbs_mul, Int.natAbs_pow]
    have hq_pos : 1 ≤ (Q.coeff α).natAbs := Int.natAbs_pos.mpr hα_ne
    calc (w j).natAbs ^ t
        = (w j).natAbs ^ t * 1 := (mul_one _).symm
      _ ≤ (w j).natAbs ^ t * (Q.coeff α).natAbs := Nat.mul_le_mul_left _ hq_pos
      _ = (P.coeff (Finsupp.single j t + α)).natAbs := hle
      _ ≤ mvPolyHeight P := natAbs_coeff_le_mvPolyHeight P _

/-- **Sharp `p = 1` Roth's Lemma for a primitive integer linear form** `L(X) = ∑ j, w j * X j`:
if `P ≠ 0`, `w` is primitive with `2 ≤ (w j0).natAbs`, and
`mvPolyHeight P < (w j0).natAbs ^ (σ * r)`, then `L ^ ⌈σ * r⌉₊` does NOT divide `P` in `ℚ[X]`. -/
theorem roths_lemma_linearForm_one {m : ℕ}
    {w : Fin m → ℤ} (hprim : ∀ p : ℕ, p.Prime → ∃ j : Fin m, ¬ ((p : ℤ) ∣ w j))
    (j0 : Fin m) (hw : 2 ≤ (w j0).natAbs)
    {P : MvPolynomial (Fin m) ℤ} (hP : P ≠ 0)
    (r : ℕ) {σ : ℝ}
    (hH : (mvPolyHeight P : ℝ) < ((w j0).natAbs : ℝ) ^ (σ * (r : ℝ))) :
    ¬ (MvPolynomial.map (Int.castRingHom ℚ) (linearFormMv w) ^ ⌈σ * (r : ℝ)⌉₊ ∣
        MvPolynomial.map (Int.castRingHom ℚ) P) := by
  intro hdvd
  let t : ℕ := ⌈σ * (r : ℝ)⌉₊
  have hbd : (w j0).natAbs ^ t ≤ mvPolyHeight P :=
    natAbs_pow_le_mvPolyHeight_of_linearForm_pow_dvd hprim hP t hdvd j0
  have hqt_le : ((w j0).natAbs : ℝ) ^ (σ * (r : ℝ)) ≤ (mvPolyHeight P : ℝ) := by
    calc ((w j0).natAbs : ℝ) ^ (σ * (r : ℝ))
        ≤ ((w j0).natAbs : ℝ) ^ (t : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ (w j0).natAbs by omega))
            (Nat.le_ceil _)
      _ = (((w j0).natAbs ^ t : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
      _ ≤ (mvPolyHeight P : ℝ) := Nat.cast_le.mpr hbd
  linarith

/-- **Multi-block primitive linear-form product descent**:
if each `blockLinearFormMv h (w h)` is primitive and
`∏ h : Fin p, (blockLinearFormMv h (w h)) ^ (t h) ∣ P` in `ℚ[X]`,
then the product divides `P` in `ℤ[X]`. -/
theorem int_mvPoly_prod_blockLinearForm_pow_dvd {p m : ℕ}
    {w : Fin p → Fin m → ℤ}
    (hprim : ∀ h : Fin p, ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w h j))
    (t : Fin p → ℕ) {P : MvPolynomial (Fin p × Fin m) ℤ}
    (hdvd : (∏ h : Fin p, MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv h (w h)) ^ (t h)) ∣
      MvPolynomial.map (Int.castRingHom ℚ) P) :
    (∏ h : Fin p, blockLinearFormMv h (w h) ^ (t h)) ∣ P := by
  have haux : ∀ (s : Finset (Fin p)) (R : MvPolynomial (Fin p × Fin m) ℤ),
      (∏ h ∈ s, MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv h (w h)) ^ (t h)) ∣
        MvPolynomial.map (Int.castRingHom ℚ) R →
      (∏ h ∈ s, blockLinearFormMv h (w h) ^ (t h)) ∣ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro R _; simp
    | insert a s ha ih =>
      intro R hR
      rw [Finset.prod_insert ha] at hR ⊢
      have h1 : MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv a (w a)) ^ (t a) ∣
          MvPolynomial.map (Int.castRingHom ℚ) R :=
        dvd_trans (dvd_mul_right _ _) hR
      obtain ⟨Q, hQ⟩ :=
        int_mvPoly_pow_dvd_of_prim_of_rat_dvd (isPrimMvPoly_blockLinearFormMv a (w a) (hprim a)) (t a) h1
      have hQ_dvd : (∏ h ∈ s, MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv h (w h)) ^ (t h)) ∣
          MvPolynomial.map (Int.castRingHom ℚ) Q := by
        rw [hQ, map_mul, map_pow] at hR
        have hLa_ne : MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv a (w a)) ≠ 0 := by
          obtain ⟨j, hj⟩ := hprim a 2 Nat.prime_two
          intro h0
          have hc := congrArg (fun q : MvPolynomial (Fin p × Fin m) ℚ => q.coeff (Finsupp.single (a, j) 1)) h0
          rw [MvPolynomial.coeff_map, Int.coe_castRingHom, blockLinearFormMv_coeff_single,
              show (0 : MvPolynomial (Fin p × Fin m) ℚ).coeff (Finsupp.single (a, j) 1) = 0 by simp] at hc
          exact hj (by rw [Int.cast_eq_zero.mp hc]; exact dvd_zero _)
        exact (mul_dvd_mul_iff_left (pow_ne_zero (t a) hLa_ne)).mp hR
      obtain ⟨S, hS⟩ := ih Q hQ_dvd
      exact ⟨S, by rw [hQ, hS]; ring⟩
  exact haux Finset.univ P hdvd

/-- **Sharp multi-block height lower bound for primitive linear forms dividing `P`**
(exact constant `1`):
if `P : MvPolynomial (Fin p × Fin m) ℤ` is nonzero, each `w h` is primitive, and
`∏ h : Fin p, (blockLinearFormMv h (w h)) ^ (t h) ∣ P` in `ℚ[X]`, then for any choice
of coordinates `j0 : Fin p → Fin m`,
`∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h) ≤ P.support.sup (fun α => (P.coeff α).natAbs)`. -/
theorem prod_natAbs_pow_le_height_of_blockLinearForm_dvd {p m : ℕ}
    {w : Fin p → Fin m → ℤ}
    (hprim : ∀ h : Fin p, ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w h j))
    (j0 : Fin p → Fin m) (t : Fin p → ℕ)
    {P : MvPolynomial (Fin p × Fin m) ℤ} (hP : P ≠ 0)
    (hdvd : (∏ h : Fin p, MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv h (w h)) ^ (t h)) ∣
      MvPolynomial.map (Int.castRingHom ℚ) P) :
    ∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h) ≤
      P.support.sup (fun α => (P.coeff α).natAbs) := by
  by_cases hzero : ∃ h : Fin p, w h (j0 h) = 0 ∧ t h ≠ 0
  · obtain ⟨h, hw0, ht0⟩ := hzero
    have hprod0 : ∏ h' : Fin p, (w h' (j0 h')).natAbs ^ (t h') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ h) (by rw [hw0, Int.natAbs_zero, zero_pow ht0])
    rw [hprod0]; exact Nat.zero_le _
  · push Not at hzero
    obtain ⟨Q, hQ⟩ := int_mvPoly_prod_blockLinearForm_pow_dvd hprim t hdvd
    have hQ_ne : Q ≠ 0 := fun h0 => hP (by rw [hQ, h0, mul_zero])
    -- Step 1: Total-degree and pivot-uniqueness for `∏ h, blockLinearFormMv h (w h) ^ (t h)`.
    let pivots : Finset (Fin p × Fin m) := Finset.univ.image (fun h => (h, j0 h))
    let pivotSum : ((Fin p × Fin m) →₀ ℕ) → ℕ := fun γ => ∑ h : Fin p, γ (h, j0 h)
    let totT : ℕ := ∑ h : Fin p, t h
    let topIdx : (Fin p × Fin m) →₀ ℕ := ∑ h : Fin p, Finsupp.single (h, j0 h) (t h)
    have htopIdx_apply : ∀ h : Fin p, topIdx (h, j0 h) = t h := by
      intro h
      dsimp [topIdx]
      rw [Finset.sum_apply', Finset.sum_eq_single h]
      · simp
      · intro b _ hb
        have hpair : (h, j0 h) ≠ (b, j0 b) := fun e => hb (Prod.mk.inj e).1.symm
        exact Finsupp.single_eq_of_ne hpair
      · intro hh; exact absurd (Finset.mem_univ h) hh
    have htopIdx_sum : pivotSum topIdx = totT := by
      dsimp [pivotSum, totT]
      apply Finset.sum_congr rfl; intro h _; exact htopIdx_apply h
    -- Helper: properties of a single `L_h`
    have hLh_tot : ∀ (h : Fin p) (γ : (Fin p × Fin m) →₀ ℕ),
        γ ∈ (blockLinearFormMv h (w h)).support → ∑ x : Fin p × Fin m, γ x = 1 := by
      intro h γ hγ
      have hc := MvPolynomial.mem_support_iff.mp hγ
      unfold blockLinearFormMv at hc
      rw [MvPolynomial.coeff_sum] at hc
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hb
      split_ifs at hb with heq
      · subst heq
        rw [Finset.sum_eq_single (h, b)]
        · simp
        · intro x _ hx; exact Finsupp.single_eq_of_ne hx
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp at hb
    have hLh_piv : ∀ (h : Fin p) (γ : (Fin p × Fin m) →₀ ℕ),
        γ ∈ (blockLinearFormMv h (w h)).support →
        pivotSum γ ≤ 1 ∧ (pivotSum γ = 1 → γ = Finsupp.single (h, j0 h) 1) := by
      intro h γ hγ
      have hc := MvPolynomial.mem_support_iff.mp hγ
      unfold blockLinearFormMv at hc
      rw [MvPolynomial.coeff_sum] at hc
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hb
      split_ifs at hb with heq
      · subst heq
        by_cases hbj : b = j0 h
        · subst hbj
          have hps : pivotSum (Finsupp.single (h, j0 h) 1) = 1 := by
            dsimp [pivotSum]
            rw [Finset.sum_eq_single h]
            · simp
            · intro h' _ hh'
              have hp : (h', j0 h') ≠ (h, j0 h) := fun e => hh' (Prod.mk.inj e).1
              exact Finsupp.single_eq_of_ne hp
            · intro hm; exact absurd (Finset.mem_univ h) hm
          exact ⟨by omega, fun _ => rfl⟩
        · have hps : pivotSum (Finsupp.single (h, b) 1) = 0 := by
            dsimp [pivotSum]
            apply Finset.sum_eq_zero; intro h' _
            have hp : (h', j0 h') ≠ (h, b) := by
              intro e
              have h1 := (Prod.mk.inj e).1
              have h2 := (Prod.mk.inj e).2
              subst h1; exact hbj h2.symm
            exact Finsupp.single_eq_of_ne hp
          exact ⟨by omega, fun h1 => by omega⟩
      · simp at hb
    -- Helper: `pivotSum` is additive
    have hps_add : ∀ u v : (Fin p × Fin m) →₀ ℕ, pivotSum (u + v) = pivotSum u + pivotSum v := by
      intro u v; dsimp [pivotSum]; rw [← Finset.sum_add_distrib]
    have hps_single : ∀ (h : Fin p) (n : ℕ), pivotSum (Finsupp.single (h, j0 h) n) = n := by
      intro h n; dsimp [pivotSum]; rw [Finset.sum_eq_single h]
      · simp
      · intro h' _ hh'
        have hp : (h', j0 h') ≠ (h, j0 h) := fun e => hh' (Prod.mk.inj e).1
        exact Finsupp.single_eq_of_ne hp
      · intro hm; exact absurd (Finset.mem_univ h) hm
    -- Lift to single power `L_h ^ n`
    have hpow_piv : ∀ (h : Fin p) (n : ℕ) (γ : (Fin p × Fin m) →₀ ℕ),
        γ ∈ (blockLinearFormMv h (w h) ^ n).support →
        pivotSum γ ≤ n ∧ (pivotSum γ = n → γ = Finsupp.single (h, j0 h) n) := by
      intro h n
      induction n with
      | zero =>
        intro γ hγ
        simp only [pow_zero] at hγ
        have hc := MvPolynomial.mem_support_iff.mp hγ
        rw [show (1 : MvPolynomial (Fin p × Fin m) ℤ) = MvPolynomial.C 1 by rfl,
            MvPolynomial.coeff_C] at hc
        split_ifs at hc with h0
        · subst h0; exact ⟨by simp [pivotSum], fun _ => by simp⟩
        · exact absurd rfl hc
      | succ n ihn =>
        intro γ hγ
        have hc := MvPolynomial.mem_support_iff.mp hγ
        rw [pow_succ', MvPolynomial.coeff_mul] at hc
        obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        have ha_mem := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have hb_mem := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
        have hsum : a + b = γ := Finset.mem_antidiagonal.mp hab
        have hpa : pivotSum γ = pivotSum a + pivotSum b := by rw [← hsum, hps_add]
        obtain ⟨ha_le, ha_eq⟩ := hLh_piv h a ha_mem
        obtain ⟨hb_le, hb_eq⟩ := ihn b hb_mem
        refine ⟨by omega, fun heq => ?_⟩
        rw [← hsum, ha_eq (by omega), hb_eq (by omega), ← Finsupp.single_add]
        congr 1; omega
    -- Lift to `∏ h ∈ s, L_h ^ (t h)`
    have hprod_piv : ∀ (s : Finset (Fin p)) (γ : (Fin p × Fin m) →₀ ℕ),
        γ ∈ (∏ h ∈ s, blockLinearFormMv h (w h) ^ (t h)).support →
        pivotSum γ ≤ ∑ h ∈ s, t h ∧
        (pivotSum γ = ∑ h ∈ s, t h → γ = ∑ h ∈ s, Finsupp.single (h, j0 h) (t h)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro γ hγ
        simp only [Finset.prod_empty, Finset.sum_empty] at hγ ⊢
        have hc := MvPolynomial.mem_support_iff.mp hγ
        rw [show (1 : MvPolynomial (Fin p × Fin m) ℤ) = MvPolynomial.C 1 by rfl,
            MvPolynomial.coeff_C] at hc
        split_ifs at hc with h0
        · subst h0; exact ⟨by simp [pivotSum], fun _ => rfl⟩
        · exact absurd rfl hc
      | insert a s ha ih =>
        intro γ hγ
        have hc := MvPolynomial.mem_support_iff.mp hγ
        rw [Finset.prod_insert ha, MvPolynomial.coeff_mul] at hc
        obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        have hx_mem := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have hy_mem := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
        have hsum : x + y = γ := Finset.mem_antidiagonal.mp hxy
        have hpa : pivotSum γ = pivotSum x + pivotSum y := by rw [← hsum, hps_add]
        obtain ⟨hx_le, hx_eq⟩ := hpow_piv a (t a) x hx_mem
        obtain ⟨hy_le, hy_eq⟩ := ih y hy_mem
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine ⟨by omega, fun heq => ?_⟩
        rw [← hsum, hx_eq (by omega), hy_eq (by omega)]
    -- Leading coefficient of `∏ h ∈ s, L_h ^ (t h)` at `∑ h ∈ s, single (h, j0 h) (t h)`
    have hprod_coeff : ∀ s : Finset (Fin p),
        (∏ h ∈ s, blockLinearFormMv h (w h) ^ (t h)).coeff
          (∑ h ∈ s, Finsupp.single (h, j0 h) (t h)) =
        ∏ h ∈ s, (w h (j0 h)) ^ (t h) := by
      have hpow_coeff : ∀ (h : Fin p) (n : ℕ),
          (blockLinearFormMv h (w h) ^ n).coeff (Finsupp.single (h, j0 h) n) =
          (w h (j0 h)) ^ n := by
        intro h n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ', MvPolynomial.coeff_mul]
          have hidx : Finsupp.single (h, j0 h) (n + 1) =
              Finsupp.single (h, j0 h) 1 + Finsupp.single (h, j0 h) n := by
            rw [← Finsupp.single_add]; congr 1; omega
          rw [Finset.sum_eq_single (Finsupp.single (h, j0 h) 1, Finsupp.single (h, j0 h) n)]
          · rw [blockLinearFormMv_coeff_single, ihn, pow_succ']
          · rintro ⟨a, b⟩ hab hne
            by_cases ha0 : (blockLinearFormMv h (w h)).coeff a = 0
            · simp [ha0]
            · by_cases hb0 : (blockLinearFormMv h (w h) ^ n).coeff b = 0
              · simp [hb0]
              · have hsum : a + b = Finsupp.single (h, j0 h) (n + 1) := Finset.mem_antidiagonal.mp hab
                have hps : pivotSum a + pivotSum b = n + 1 := by
                  rw [← hps_add, hsum, hps_single]
                obtain ⟨ha_le, ha_eq⟩ := hLh_piv h a (MvPolynomial.mem_support_iff.mpr ha0)
                obtain ⟨hb_le, hb_eq⟩ := hpow_piv h n b (MvPolynomial.mem_support_iff.mpr hb0)
                exact absurd (Prod.ext (ha_eq (by omega)) (hb_eq (by omega))) hne
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hidx.symm) hnot
      have hps_sum : ∀ s' : Finset (Fin p),
          pivotSum (∑ h ∈ s', Finsupp.single (h, j0 h) (t h)) = ∑ h ∈ s', t h := by
        intro s'
        induction s' using Finset.induction_on with
        | empty => simp [pivotSum]
        | insert x s'' hx ihs =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, hps_add, hps_single, ihs]
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, MvPolynomial.coeff_mul]
        rw [Finset.sum_eq_single (Finsupp.single (a, j0 a) (t a), ∑ h ∈ s, Finsupp.single (h, j0 h) (t h))]
        · rw [hpow_coeff a (t a), ih]
        · rintro ⟨x, y⟩ hxy hne
          by_cases hx0 : (blockLinearFormMv a (w a) ^ (t a)).coeff x = 0
          · simp [hx0]
          · by_cases hy0 : (∏ h ∈ s, blockLinearFormMv h (w h) ^ (t h)).coeff y = 0
            · simp [hy0]
            · have hsum : x + y = Finsupp.single (a, j0 a) (t a) + ∑ h ∈ s, Finsupp.single (h, j0 h) (t h) :=
                Finset.mem_antidiagonal.mp hxy
              obtain ⟨hx_le, hx_eq⟩ := hpow_piv a (t a) x (MvPolynomial.mem_support_iff.mpr hx0)
              obtain ⟨hy_le, hy_eq⟩ := hprod_piv s y (MvPolynomial.mem_support_iff.mpr hy0)
              have hps_eq : pivotSum x + pivotSum y = t a + ∑ h ∈ s, t h := by
                rw [← hps_add, hsum, hps_add, hps_single, hps_sum s]
              exact absurd (Prod.ext (hx_eq (by omega)) (hy_eq (by omega))) hne
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_antidiagonal.mpr rfl
    -- Now pick `α ∈ Q.support` maximizing `pivotSum α`
    have hQ_ne_supp : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun he => hQ_ne (MvPolynomial.support_eq_empty.mp he))
    obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup Q.support hQ_ne_supp pivotSum
    have hα_ne : Q.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα_mem
    have hcoeff : P.coeff (topIdx + α) = (∏ h : Fin p, (w h (j0 h)) ^ (t h)) * Q.coeff α := by
      rw [hQ, MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (topIdx, α)]
      · rw [hprod_coeff Finset.univ]
      · rintro ⟨x, y⟩ hxy hne
        by_cases hx0 : (∏ h : Fin p, blockLinearFormMv h (w h) ^ (t h)).coeff x = 0
        · simp [hx0]
        · by_cases hy0 : Q.coeff y = 0
          · simp [hy0]
          · have hsum : x + y = topIdx + α := Finset.mem_antidiagonal.mp hxy
            obtain ⟨hx_le, hx_eq⟩ := hprod_piv Finset.univ x (MvPolynomial.mem_support_iff.mpr hx0)
            have hy_le : pivotSum y ≤ pivotSum α := by
              rw [← hα_max]
              exact Finset.le_sup (f := pivotSum) (MvPolynomial.mem_support_iff.mpr hy0)
            have hps_eq : pivotSum x + pivotSum y = totT + pivotSum α := by
              rw [← hps_add, hsum, hps_add, htopIdx_sum]
            have hx' : x = topIdx := hx_eq (by omega)
            have hy' : y = α := add_left_cancel (hx' ▸ hsum)
            exact absurd (Prod.ext hx' hy') hne
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_antidiagonal.mpr rfl
    clear pivots hLh_tot htopIdx_apply
    have hq_pos : 1 ≤ (Q.coeff α).natAbs := Int.natAbs_pos.mpr hα_ne
    have hprod_eq : (∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h)) * (Q.coeff α).natAbs =
        (P.coeff (topIdx + α)).natAbs := by
      have hnp : ∀ s : Finset (Fin p),
          (∏ h ∈ s, (w h (j0 h)) ^ (t h)).natAbs = ∏ h ∈ s, (w h (j0 h)).natAbs ^ (t h) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, Int.natAbs_pow, ih]
      rw [hcoeff, Int.natAbs_mul, hnp Finset.univ]
    calc ∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h)
        = (∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h)) * 1 := (mul_one _).symm
      _ ≤ (∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h)) * (Q.coeff α).natAbs :=
          Nat.mul_le_mul_left _ hq_pos
      _ = (P.coeff (topIdx + α)).natAbs := hprod_eq
      _ ≤ P.support.sup (fun a => (P.coeff a).natAbs) :=
          Finset.le_sup (f := fun a => (P.coeff a).natAbs)
            (MvPolynomial.mem_support_iff.mpr (by
              intro h0
              have := congrArg Int.natAbs h0
              simp only [Int.natAbs_zero, ← hprod_eq, Nat.mul_eq_zero] at this
              rcases this with hp0 | hq0
              · rw [Finset.prod_eq_zero_iff] at hp0
                obtain ⟨b, _, hb0⟩ := hp0
                have hwt := pow_eq_zero_iff'.mp hb0
                exact hwt.2 (hzero b (Int.natAbs_eq_zero.mp hwt.1))
              · exact (by omega : ¬ (Q.coeff α).natAbs = 0) hq0))

/-- **Sharp multi-block Roth's Lemma contradiction for primitive linear forms**:
if `P : MvPolynomial (Fin p × Fin m) ℤ` is nonzero, each `w h` is primitive with
`2 ≤ (w h (j0 h)).natAbs`, and
`H(P) < ∏ h : Fin p, (w h (j0 h)).natAbs ^ (θ h * r h)`, then
`∏ h : Fin p, L_h ^ ⌈θ h * r h⌉₊` does NOT divide `P` in `ℚ[X]`. -/
theorem multi_block_linearForm_not_dvd {p m : ℕ}
    {w : Fin p → Fin m → ℤ}
    (hprim : ∀ h : Fin p, ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w h j))
    (j0 : Fin p → Fin m) (hw : ∀ h : Fin p, 2 ≤ (w h (j0 h)).natAbs)
    {P : MvPolynomial (Fin p × Fin m) ℤ} (hP : P ≠ 0)
    (r : Fin p → ℕ) (θ : Fin p → ℝ)
    (hH : ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ) <
      ∏ h : Fin p, ((w h (j0 h)).natAbs : ℝ) ^ (θ h * (r h : ℝ))) :
    ¬ ((∏ h : Fin p, MvPolynomial.map (Int.castRingHom ℚ) (blockLinearFormMv h (w h)) ^
          ⌈θ h * (r h : ℝ)⌉₊) ∣
        MvPolynomial.map (Int.castRingHom ℚ) P) := by
  intro hdvd
  let t : Fin p → ℕ := fun h => ⌈θ h * (r h : ℝ)⌉₊
  have hbd : ∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h) ≤
      P.support.sup (fun a => (P.coeff a).natAbs) :=
    prod_natAbs_pow_le_height_of_blockLinearForm_dvd hprim j0 t hP hdvd
  have hprod_le : ∏ h : Fin p, ((w h (j0 h)).natAbs : ℝ) ^ (θ h * (r h : ℝ)) ≤
      ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ) := by
    calc ∏ h : Fin p, ((w h (j0 h)).natAbs : ℝ) ^ (θ h * (r h : ℝ))
        ≤ ∏ h : Fin p, ((w h (j0 h)).natAbs : ℝ) ^ ((t h : ℕ) : ℝ) := by
          have haux : ∀ s : Finset (Fin p),
              ∏ h ∈ s, ((w h (j0 h)).natAbs : ℝ) ^ (θ h * (r h : ℝ)) ≤
                ∏ h ∈ s, ((w h (j0 h)).natAbs : ℝ) ^ ((t h : ℕ) : ℝ) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul
                (Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast (show 1 ≤ (w a (j0 a)).natAbs by have := hw a; omega))
                  (Nat.le_ceil _))
                ih
                (Finset.prod_nonneg fun h _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          exact haux Finset.univ
      _ = ((∏ h : Fin p, (w h (j0 h)).natAbs ^ (t h) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
          apply Finset.prod_congr rfl; intro h _
          rw [Real.rpow_natCast, Nat.cast_pow]
      _ ≤ ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ) := Nat.cast_le.mpr hbd
  exact not_lt_of_ge hprod_le hH

end Schmidt

end ExactOrderAlgebraic
