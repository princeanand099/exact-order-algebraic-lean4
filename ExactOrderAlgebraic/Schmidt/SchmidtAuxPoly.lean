import ExactOrderAlgebraic.Schmidt.PenultimateLowerBound
import ExactOrderAlgebraic.Schmidt.MultiBlockRothsLemma
import ExactOrderAlgebraic.Schmidt.MultiBlockIndex
import ExactOrderAlgebraic.Schmidt.SubspaceFinal
import ExactOrderAlgebraic.Schmidt.IndexTheorem
import ExactOrderAlgebraic.Schmidt.MinkowskiSecond
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Multi-Block Balanced Auxiliary Polynomial (Schmidt 1972/1980, Ch. VI, §§7–9)

Constructs the balanced multi-block auxiliary polynomial `P : MvPolynomial (Fin p × Fin m) ℤ`
homogeneous of degree `r h` in each block `h : Fin p` such that, in the algebraic linear-form
coordinates `Y_h = M X_h`, `P` is supported exclusively on balanced monomials:
`|∑ h : Fin p, (β (h, i) / r h - 1 / m)| ≤ ε * p` for every `i : Fin m`.

Main results:
1. **`singleBlockHomogFinset`** and **`blockHomogFinset`**: finite sets of block-homogeneous
   multi-indices of degree `r h` in block `h : Fin p`, with exact product-set equivalence.
2. **`card_blockHomog_unbalanced_lt_div`**: elementary Chebyshev/variance bound showing that
   the fraction of unbalanced block-homogeneous multi-indices is strictly `< 1 / K` whenever
   `m * K < ε^2 * p` (no `Nat.choose` asymptotics required).
3. **`blockLinearChange`** and its functorial identities (`eval_blockLinearChange`,
   `blockLinearChange_mul`, `blockLinearChange_one`, `blockLinearChange_inv_cancel`,
   `isBlockHomog_blockLinearChange`).
4. **`isAlgebraic_inv_matrix`**: entries of `M⁻¹` are `ℚ`-algebraic whenever `M` has
   `ℚ`-algebraic entries and `M.det ≠ 0`.
5. **`exists_balanced_multi_block_aux_poly`**: constructs a nonzero block-homogeneous
   `P : MvPolynomial (Fin p × Fin m) ℤ` whose `M⁻¹`-transformed polynomial `Q` is supported
   only on balanced multi-indices, with an explicit Siegel height bound.
6. **`eval_balanced_multi_block_abs_le`** and **`eval_balanced_multi_block_eq_zero`**:
   evaluation bound and integrality vanishing criterion for balanced multi-block polynomials
   evaluated at tuples `x : Fin p → Fin m → ℤ` in parallelepipeds `Q_h^{-δ} • Π(M, Q_h^c)`.
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Block-homogeneous multi-indices -/

/-- Total degree of a multi-index `α : (Fin p × Fin m) →₀ ℕ` in block `h : Fin p`. -/
def blockDeg {p m : ℕ} (α : (Fin p × Fin m) →₀ ℕ) (h : Fin p) : ℕ :=
  ∑ j : Fin m, α (h, j)

/-- A polynomial `P : MvPolynomial (Fin p × Fin m) R` is **block-homogeneous of degree `r`**
if every monomial in its support has degree `r h` in block `h : Fin p`. -/
def isBlockHomog {p m : ℕ} {R : Type*} [CommRing R]
    (r : Fin p → ℕ) (P : MvPolynomial (Fin p × Fin m) R) : Prop :=
  ∀ α ∈ P.support, ∀ h : Fin p, blockDeg α h = r h

/-- Finite set of exponent vectors `u : Fin m → ℕ` summing to `d`. -/
def singleBlockHomogFinset (m d : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (d + 1)).filter fun u => ∑ j : Fin m, u j = d

lemma mem_singleBlockHomogFinset {m d : ℕ} {u : Fin m → ℕ} :
    u ∈ singleBlockHomogFinset m d ↔ ∑ j : Fin m, u j = d := by
  unfold singleBlockHomogFinset
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun j => Finset.mem_range.mpr ?_, hsum⟩
    have hle : u j ≤ ∑ k : Fin m, u k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

lemma singleBlockHomogFinset_nonempty {m d : ℕ} (hm : 1 ≤ m) :
    (singleBlockHomogFinset m d).Nonempty := by
  refine ⟨Pi.single ⟨0, hm⟩ d, mem_singleBlockHomogFinset.mpr ?_⟩
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- By coordinate-permutation symmetry, the sum of `u i` over `singleBlockHomogFinset m d`
equals `d * card / m`. -/
lemma sum_coord_singleBlockHomogFinset {m d : ℕ} (_hm : 1 ≤ m) (i : Fin m) :
    (m : ℝ) * ∑ u ∈ singleBlockHomogFinset m d, (u i : ℝ) =
      (d : ℝ) * ((singleBlockHomogFinset m d).card : ℝ) := by
  have hsym : ∀ i₁ i₂ : Fin m,
      ∑ u ∈ singleBlockHomogFinset m d, (u i₁ : ℝ) =
      ∑ u ∈ singleBlockHomogFinset m d, (u i₂ : ℝ) := by
    intro i₁ i₂
    refine Finset.sum_bij (fun u _ => u ∘ Equiv.swap i₁ i₂) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_singleBlockHomogFinset] at hu ⊢
      simpa [Function.comp] using (Equiv.sum_comp (Equiv.swap i₁ i₂) u).trans hu
    · intro u₁ _ u₂ _ heq
      funext k
      have := congrFun heq (Equiv.swap i₁ i₂ k)
      simpa [Function.comp] using this
    · intro v hv
      refine ⟨v ∘ Equiv.swap i₁ i₂, ?_, ?_⟩
      · rw [mem_singleBlockHomogFinset] at hv ⊢
        simpa [Function.comp] using (Equiv.sum_comp (Equiv.swap i₁ i₂) v).trans hv
      · funext k; simp [Function.comp]
    · intro u _
      simp [Function.comp]
  calc (m : ℝ) * ∑ u ∈ singleBlockHomogFinset m d, (u i : ℝ)
      = ∑ _k : Fin m, ∑ u ∈ singleBlockHomogFinset m d, (u i : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ k : Fin m, ∑ u ∈ singleBlockHomogFinset m d, (u k : ℝ) :=
        Finset.sum_congr rfl fun k _ => hsym i k
    _ = ∑ u ∈ singleBlockHomogFinset m d, ∑ k : Fin m, (u k : ℝ) := Finset.sum_comm
    _ = ∑ _u ∈ singleBlockHomogFinset m d, (d : ℝ) := by
        apply Finset.sum_congr rfl; intro u hu
        have := mem_singleBlockHomogFinset.mp hu
        exact_mod_cast this
    _ = (d : ℝ) * ((singleBlockHomogFinset m d).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Centered coordinate `Z(u) = u i / d - 1 / m` has exact sum `0` over
`singleBlockHomogFinset m d`. -/
lemma sum_centered_singleBlockHomogFinset {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (i : Fin m) :
    ∑ u ∈ singleBlockHomogFinset m d, ((u i : ℝ) / (d : ℝ) - 1 / (m : ℝ)) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  have hmean := sum_coord_singleBlockHomogFinset (d := d) hm i
  have hdiv : (∑ u ∈ singleBlockHomogFinset m d, (u i : ℝ)) / (d : ℝ) =
      ((singleBlockHomogFinset m d).card : ℝ) / (m : ℝ) := by
    field_simp [hm_ne, hd_ne]
    linarith
  rw [hdiv]
  ring

/-- Convert a block tuple `β : Fin p → Fin m → ℕ` to a multi-index `(Fin p × Fin m) →₀ ℕ`. -/
noncomputable def blockTupleToFinsupp {p m : ℕ} (β : Fin p → Fin m → ℕ) :
    (Fin p × Fin m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun hj => β hj.1 hj.2

lemma blockTupleToFinsupp_apply {p m : ℕ} (β : Fin p → Fin m → ℕ) (h : Fin p) (j : Fin m) :
    blockTupleToFinsupp β (h, j) = β h j := rfl

lemma blockTupleToFinsupp_injective {p m : ℕ} :
    Function.Injective (blockTupleToFinsupp (p := p) (m := m)) := by
  intro β₁ β₂ heq
  funext h j
  have := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f (h, j)) heq
  exact this

/-- Finite set of all block-homogeneous multi-indices of degree `r h` in block `h : Fin p`. -/
noncomputable def blockHomogFinset (p m : ℕ) (r : Fin p → ℕ) :
    Finset ((Fin p × Fin m) →₀ ℕ) :=
  (Fintype.piFinset fun h : Fin p => singleBlockHomogFinset m (r h)).image blockTupleToFinsupp

lemma mem_blockHomogFinset {p m : ℕ} {r : Fin p → ℕ} {α : (Fin p × Fin m) →₀ ℕ} :
    α ∈ blockHomogFinset p m r ↔ ∀ h : Fin p, blockDeg α h = r h := by
  unfold blockHomogFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩ h
    rw [Fintype.mem_piFinset] at hβ
    have := mem_singleBlockHomogFinset.mp (hβ h)
    simpa [blockDeg, blockTupleToFinsupp_apply] using this
  · intro hall
    refine ⟨fun h j => α (h, j), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro h
      exact mem_singleBlockHomogFinset.mpr (hall h)
    · ext ⟨h, j⟩; rfl

lemma blockHomogFinset_card {p m : ℕ} (r : Fin p → ℕ) :
    (blockHomogFinset p m r).card = ∏ h : Fin p, (singleBlockHomogFinset m (r h)).card := by
  unfold blockHomogFinset
  rw [Finset.card_image_of_injective _ blockTupleToFinsupp_injective, Fintype.card_piFinset]

/-! ### 2. Elementary multi-block Chebyshev variance bound -/

/-- For a product finset `T = Fintype.piFinset S`, the sum of `f h (β h)` over `β ∈ T`
equals `(∏_{h' ≠ h} |S h'|) * ∑_{u ∈ S h} f h u`. -/
private lemma sum_piFinset_single {p : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin p → Finset α) (h : Fin p) (f : α → ℝ) :
    ∑ β ∈ Fintype.piFinset S, f (β h) =
      (∏ h' ∈ Finset.univ.erase h, ((S h').card : ℝ)) * ∑ u ∈ S h, f u := by
  have hrew : (∑ β ∈ Fintype.piFinset S, f (β h)) =
      ∑ u ∈ S h, ∑ _γ ∈ Fintype.piFinset (fun h' : {x : Fin p // x ≠ h} => S h'.1), f u := by
    let e : (Fin p → α) ≃ α × ({x : Fin p // x ≠ h} → α) :=
      { toFun := fun β => (β h, fun x => β x.1)
        invFun := fun ⟨u, γ⟩ k => if hk : k = h then u else γ ⟨k, hk⟩
        left_inv := fun β => by funext k; by_cases hk : k = h <;> simp [hk]
        right_inv := fun ⟨u, γ⟩ => by
          ext
          · simp
          · rename_i x; simp [x.2] }
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun β _ => e β) ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Fintype.mem_piFinset] at hβ
      exact Finset.mem_product.mpr ⟨hβ h, Fintype.mem_piFinset.mpr fun x => hβ x.1⟩
    · intro β₁ _ β₂ _ heq; exact e.injective heq
    · rintro ⟨u, γ⟩ hmem
      obtain ⟨hu, hγ⟩ := Finset.mem_product.mp hmem
      rw [Fintype.mem_piFinset] at hγ
      refine ⟨e.symm (u, γ), Fintype.mem_piFinset.mpr ?_, e.apply_symm_apply _⟩
      intro k
      by_cases hk : k = h
      · simp [e, hk, hu]
      · simp [e, hk, hγ ⟨k, hk⟩]
    · intro β _; rfl
  rw [hrew]
  have hcard : (Fintype.piFinset (fun h' : {x : Fin p // x ≠ h} => S h'.1)).card =
      ∏ h' ∈ Finset.univ.erase h, (S h').card := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
    · intro k hk; exact ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  calc ∑ u ∈ S h, ∑ _γ ∈ Fintype.piFinset (fun h' : {x : Fin p // x ≠ h} => S h'.1), f u
      = ∑ u ∈ S h, ((Fintype.piFinset (fun h' : {x : Fin p // x ≠ h} => S h'.1)).card : ℝ) * f u := by
        apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.piFinset (fun h' : {x : Fin p // x ≠ h} => S h'.1)).card : ℝ) * ∑ u ∈ S h, f u :=
        (Finset.mul_sum _ _ _).symm
    _ = (∏ h' ∈ Finset.univ.erase h, ((S h').card : ℝ)) * ∑ u ∈ S h, f u := by
        rw [hcard, Nat.cast_prod]

/-- For distinct `h₁ ≠ h₂`, the product sum of `f₁ (β h₁) * f₂ (β h₂)` factors. -/
private lemma sum_piFinset_pair {p : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin p → Finset α) {h₁ h₂ : Fin p} (hne : h₁ ≠ h₂) (f₁ f₂ : α → ℝ) :
    ∑ β ∈ Fintype.piFinset S, f₁ (β h₁) * f₂ (β h₂) =
      (∏ h' ∈ (Finset.univ.erase h₁).erase h₂, ((S h').card : ℝ)) *
        (∑ u ∈ S h₁, f₁ u) * (∑ v ∈ S h₂, f₂ v) := by
  let rest := {x : Fin p // x ≠ h₁ ∧ x ≠ h₂}
  let e : (Fin p → α) ≃ (α × α) × (rest → α) :=
    { toFun := fun β => ((β h₁, β h₂), fun x => β x.1)
      invFun := fun ⟨⟨u, v⟩, γ⟩ k =>
        if hk1 : k = h₁ then u
        else if hk2 : k = h₂ then v
        else γ ⟨k, hk1, hk2⟩
      left_inv := fun β => by
        funext k
        by_cases hk1 : k = h₁
        · simp [hk1]
        · by_cases hk2 : k = h₂
          · subst hk2; simp [hk1]
          · simp [hk1, hk2]
      right_inv := fun ⟨⟨u, v⟩, γ⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp [hne.symm])) ?_
        funext x; simp [x.2.1, x.2.2] }
  have hrew : ∑ β ∈ Fintype.piFinset S, f₁ (β h₁) * f₂ (β h₂) =
      ∑ u ∈ S h₁, ∑ v ∈ S h₂, ∑ _γ ∈ Fintype.piFinset (fun x : rest => S x.1), f₁ u * f₂ v := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun β _ => e β) ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Fintype.mem_piFinset] at hβ
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hβ h₁, hβ h₂⟩, Fintype.mem_piFinset.mpr fun x => hβ x.1⟩
    · intro β₁ _ β₂ _ heq; exact e.injective heq
    · rintro ⟨⟨u, v⟩, γ⟩ hmem
      obtain ⟨huv, hγ⟩ := Finset.mem_product.mp hmem
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      rw [Fintype.mem_piFinset] at hγ
      refine ⟨e.symm ((u, v), γ), Fintype.mem_piFinset.mpr ?_, e.apply_symm_apply _⟩
      intro k
      by_cases hk1 : k = h₁
      · simp [e, hk1, hu]
      · by_cases hk2 : k = h₂
        · subst hk2; simp [e, hne.symm, hv]
        · simp [e, hk1, hk2, hγ ⟨k, hk1, hk2⟩]
    · intro β _; rfl
  have hcard : (Fintype.piFinset (fun x : rest => S x.1)).card =
      ∏ h' ∈ (Finset.univ.erase h₁).erase h₂, (S h').card := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩
    · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
    · intro k hk
      have hk2 := (Finset.mem_erase.mp hk).1
      have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact ⟨⟨k, hk1, hk2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hrew]
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_prod]
  let c : ℝ := ∏ h' ∈ (Finset.univ.erase h₁).erase h₂, ((S h').card : ℝ)
  calc ∑ u ∈ S h₁, ∑ v ∈ S h₂, c * (f₁ u * f₂ v)
      = ∑ u ∈ S h₁, c * (f₁ u * ∑ v ∈ S h₂, f₂ v) := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = c * (∑ u ∈ S h₁, f₁ u) * (∑ v ∈ S h₂, f₂ v) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- **Multi-block Chebyshev variance bound** for homogeneous multi-indices:
for any `m ≥ 1`, `r : Fin p → ℕ` with `∀ h, 1 ≤ r h`, `ε > 0`, and `K ≥ 1` with
`m * K < ε^2 * p`, strictly fewer than `|blockHomogFinset p m r| / K` multi-indices
`β ∈ blockHomogFinset p m r` violate the balance condition
`∀ i : Fin m, |∑ h : Fin p, (β (h, i) / r h - 1 / m)| ≤ ε * p`. -/
theorem card_blockHomog_unbalanced_lt_div {p m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h) {ε : ℝ} (hε : 0 < ε)
    (hp_large : (m : ℝ) * (K : ℝ) < ε ^ 2 * (p : ℝ)) :
    let bad := (blockHomogFinset p m r).filter fun β =>
      ∃ i : Fin m, ε * (p : ℝ) < |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))|
    (K : ℝ) * (bad.card : ℝ) < ((blockHomogFinset p m r).card : ℝ) := by
  intro bad
  let S : Fin p → Finset (Fin m → ℕ) := fun h => singleBlockHomogFinset m (r h)
  let T : Finset (Fin p → Fin m → ℕ) := Fintype.piFinset S
  have hT_card : (T.card : ℝ) = ((blockHomogFinset p m r).card : ℝ) := by
    rw [blockHomogFinset_card, Fintype.card_piFinset]
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
    rw [hT_card, blockHomogFinset_card, Nat.cast_prod]
    exact Finset.prod_pos fun h _ => Nat.cast_pos.mpr (singleBlockHomogFinset_nonempty hm).card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [sq_pos_of_pos hε]
  -- Variance bound for a single coordinate `i : Fin m`
  have hvar_i : ∀ i : Fin m,
      ∑ β ∈ T, (∑ h : Fin p, ((β h i : ℝ) / (r h : ℝ) - 1 / (m : ℝ))) ^ 2 ≤
        (p : ℝ) * (T.card : ℝ) := by
    intro i
    let Z : Fin p → (Fin m → ℕ) → ℝ := fun h u => (u i : ℝ) / (r h : ℝ) - 1 / (m : ℝ)
    have hZ_mean : ∀ h : Fin p, ∑ u ∈ S h, Z h u = 0 :=
      fun h => sum_centered_singleBlockHomogFinset hm (hr h) i
    have hZ_sq : ∀ h : Fin p, ∀ u ∈ S h, (Z h u) ^ 2 ≤ 1 := by
      intro h u hu
      have hsum := mem_singleBlockHomogFinset.mp hu
      have hle : (u i : ℝ) ≤ (r h : ℝ) := by
        exact_mod_cast (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
      have hr_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (by have := hr h; omega)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h0 : 0 ≤ (u i : ℝ) / (r h : ℝ) := div_nonneg (Nat.cast_nonneg _) hr_pos.le
      have h1 : (u i : ℝ) / (r h : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hle
      have h0m : 0 ≤ 1 / (m : ℝ) := by positivity
      have h1m : 1 / (m : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hm_ge1
      have hZ_le : |Z h u| ≤ 1 := abs_le.mpr ⟨by dsimp [Z]; linarith, by dsimp [Z]; linarith⟩
      nlinarith [sq_abs (Z h u)]
    have hexpand : ∑ β ∈ T, (∑ h : Fin p, Z h (β h)) ^ 2 =
        ∑ h₁ : Fin p, ∑ h₂ : Fin p, ∑ β ∈ T, Z h₁ (β h₁) * Z h₂ (β h₂) := by
      calc ∑ β ∈ T, (∑ h : Fin p, Z h (β h)) ^ 2
          = ∑ β ∈ T, ∑ h₁ : Fin p, ∑ h₂ : Fin p, Z h₁ (β h₁) * Z h₂ (β h₂) := by
            apply Finset.sum_congr rfl; intro β _
            rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro h₁ _
            rw [Finset.mul_sum]
        _ = ∑ h₁ : Fin p, ∑ β ∈ T, ∑ h₂ : Fin p, Z h₁ (β h₁) * Z h₂ (β h₂) := Finset.sum_comm
        _ = ∑ h₁ : Fin p, ∑ h₂ : Fin p, ∑ β ∈ T, Z h₁ (β h₁) * Z h₂ (β h₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexpand]
    calc ∑ h₁ : Fin p, ∑ h₂ : Fin p, ∑ β ∈ T, Z h₁ (β h₁) * Z h₂ (β h₂)
        = ∑ h : Fin p, ∑ β ∈ T, (Z h (β h)) ^ 2 := by
          apply Finset.sum_congr rfl; intro h₁ _
          rw [Finset.sum_eq_single h₁]
          · apply Finset.sum_congr rfl; intro β _; rw [sq]
          · intro h₂ _ hne
            rw [sum_piFinset_pair S hne.symm (Z h₁) (Z h₂), hZ_mean h₁, hZ_mean h₂]
            ring
          · intro h; exact absurd (Finset.mem_univ h₁) h
      _ ≤ ∑ _h : Fin p, (T.card : ℝ) := by
          apply Finset.sum_le_sum; intro h _
          rw [sum_piFinset_single S h (fun u => (Z h u) ^ 2)]
          have hsq_sum : ∑ u ∈ S h, (Z h u) ^ 2 ≤ ((S h).card : ℝ) := by
            calc ∑ u ∈ S h, (Z h u) ^ 2
                ≤ ∑ _u ∈ S h, (1 : ℝ) := Finset.sum_le_sum fun u hu => hZ_sq h u hu
              _ = ((S h).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          calc (∏ h' ∈ Finset.univ.erase h, ((S h').card : ℝ)) * ∑ u ∈ S h, (Z h u) ^ 2
              ≤ (∏ h' ∈ Finset.univ.erase h, ((S h').card : ℝ)) * ((S h).card : ℝ) :=
                mul_le_mul_of_nonneg_left hsq_sum (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            _ = ∏ h' : Fin p, ((S h').card : ℝ) := by
                rw [mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
            _ = (T.card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
      _ = (p : ℝ) * (T.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Markov inequality for each `i : Fin m`
  let bad_i : Fin m → Finset (Fin p → Fin m → ℕ) := fun i =>
    T.filter fun β => ε * (p : ℝ) < |∑ h : Fin p, ((β h i : ℝ) / (r h : ℝ) - 1 / (m : ℝ))|
  have hmarkov_i : ∀ i : Fin m,
      (ε ^ 2 * (p : ℝ)) * ((bad_i i).card : ℝ) ≤ (T.card : ℝ) := by
    intro i
    have hstep : (ε * (p : ℝ)) ^ 2 * ((bad_i i).card : ℝ) ≤ (p : ℝ) * (T.card : ℝ) := by
      calc (ε * (p : ℝ)) ^ 2 * ((bad_i i).card : ℝ)
          = ∑ _β ∈ bad_i i, (ε * (p : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ β ∈ bad_i i, (∑ h : Fin p, ((β h i : ℝ) / (r h : ℝ) - 1 / (m : ℝ))) ^ 2 := by
            apply Finset.sum_le_sum; intro β hβ
            have hlt := (Finset.mem_filter.mp hβ).2
            have habs_sq : (ε * (p : ℝ)) ^ 2 ≤
                |∑ h : Fin p, ((β h i : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlt.le 2
            rwa [sq_abs] at habs_sq
        _ ≤ ∑ β ∈ T, (∑ h : Fin p, ((β h i : ℝ) / (r h : ℝ) - 1 / (m : ℝ))) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ (p : ℝ) * (T.card : ℝ) := hvar_i i
    nlinarith
  -- Union bound over `i : Fin m`
  have hbad_le : (bad.card : ℝ) ≤ ∑ i : Fin m, ((bad_i i).card : ℝ) := by
    have hbij : bad.card = (T.filter fun β =>
        ∃ i : Fin m, ε * (p : ℝ) < |∑ h : Fin p, ((β h i : ℝ) / (r h : ℝ) - 1 / (m : ℝ))|).card := by
      dsimp [bad, blockHomogFinset]
      rw [Finset.filter_image, Finset.card_image_of_injective _ blockTupleToFinsupp_injective]
      rfl
    rw [hbij]
    have hsub : (T.filter fun β =>
        ∃ i : Fin m, ε * (p : ℝ) < |∑ h : Fin p, ((β h i : ℝ) / (r h : ℝ) - 1 / (m : ℝ))|) ⊆
        Finset.univ.biUnion bad_i := by
      intro β hβ
      obtain ⟨hβT, i, hi⟩ := Finset.mem_filter.mp hβ
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hβT, hi⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have htot : (ε ^ 2 * (p : ℝ)) * (bad.card : ℝ) ≤ (m : ℝ) * (T.card : ℝ) := by
    calc (ε ^ 2 * (p : ℝ)) * (bad.card : ℝ)
        ≤ (ε ^ 2 * (p : ℝ)) * ∑ i : Fin m, ((bad_i i).card : ℝ) :=
          mul_le_mul_of_nonneg_left hbad_le (by positivity)
      _ = ∑ i : Fin m, (ε ^ 2 * (p : ℝ)) * ((bad_i i).card : ℝ) := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : Fin m, (T.card : ℝ) := Finset.sum_le_sum fun i _ => hmarkov_i i
      _ = (m : ℝ) * (T.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hT_card]
  have hpos_coeff : 0 < ε ^ 2 * (p : ℝ) := by positivity
  have hlt1 : (m : ℝ) * (K : ℝ) * (T.card : ℝ) < (ε ^ 2 * (p : ℝ)) * (T.card : ℝ) :=
    mul_lt_mul_of_pos_right hp_large hT_pos
  have hle2 : (K : ℝ) * ((ε ^ 2 * (p : ℝ)) * (bad.card : ℝ)) ≤ (K : ℝ) * ((m : ℝ) * (T.card : ℝ)) :=
    mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)
  have hlt3 : (ε ^ 2 * (p : ℝ)) * ((K : ℝ) * (bad.card : ℝ)) < (ε ^ 2 * (p : ℝ)) * (T.card : ℝ) := by
    linarith
  exact lt_of_mul_lt_mul_left hlt3 hpos_coeff.le

/-! ### 3. Block-wise linear coordinate change -/

/-- Applies the linear substitution `X (h, j) ↦ ∑ i, B j i * X (h, i)` in every block `h : Fin p`. -/
noncomputable def blockLinearChange {p m : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin m) (Fin m) R) :
    MvPolynomial (Fin p × Fin m) R →ₐ[R] MvPolynomial (Fin p × Fin m) R :=
  MvPolynomial.aeval fun hj => ∑ i : Fin m, MvPolynomial.C (B hj.2 i) * MvPolynomial.X (hj.1, i)

lemma eval_blockLinearChange {p m : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin m) (Fin m) R) (P : MvPolynomial (Fin p × Fin m) R)
    (y : Fin p × Fin m → R) :
    MvPolynomial.eval y (blockLinearChange B P) =
      MvPolynomial.eval (fun hj => (B.mulVec (fun i => y (hj.1, i))) hj.2) P := by
  unfold blockLinearChange
  have h := AlgHom.comp_apply (MvPolynomial.aeval y)
    (MvPolynomial.aeval fun hj => ∑ i : Fin m, MvPolynomial.C (B hj.2 i) * MvPolynomial.X (hj.1, i)) P
  change MvPolynomial.eval y _ = _
  have hcomp : (MvPolynomial.aeval y).comp
      (MvPolynomial.aeval fun hj : Fin p × Fin m =>
        ∑ i : Fin m, MvPolynomial.C (B hj.2 i) * MvPolynomial.X (hj.1, i)) =
      MvPolynomial.aeval (fun hj : Fin p × Fin m => (B.mulVec (fun i => y (hj.1, i))) hj.2) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h', j'⟩
    simp [Matrix.mulVec, dotProduct]
  have := congrArg (fun f => f P) hcomp
  simpa using this

lemma blockLinearChange_one {p m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin p × Fin m) R) :
    blockLinearChange (1 : Matrix (Fin m) (Fin m) R) P = P := by
  unfold blockLinearChange
  have hcomp : (MvPolynomial.aeval (R := R) fun hj : Fin p × Fin m =>
      ∑ i : Fin m, MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) R) hj.2 i) *
        MvPolynomial.X (hj.1, i)) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h', j'⟩
    simp [Matrix.one_apply]
  exact congrArg (fun f => f P) hcomp

lemma blockLinearChange_mul {p m : ℕ} {R : Type*} [CommRing R]
    (B₁ B₂ : Matrix (Fin m) (Fin m) R) (P : MvPolynomial (Fin p × Fin m) R) :
    blockLinearChange B₁ (blockLinearChange B₂ P) = blockLinearChange (B₂ * B₁) P := by
  unfold blockLinearChange
  have hcomp : (MvPolynomial.aeval (R := R) fun hj : Fin p × Fin m =>
        ∑ i : Fin m, MvPolynomial.C (B₁ hj.2 i) * MvPolynomial.X (hj.1, i)).comp
      (MvPolynomial.aeval fun hj : Fin p × Fin m =>
        ∑ i : Fin m, MvPolynomial.C (B₂ hj.2 i) * MvPolynomial.X (hj.1, i)) =
      MvPolynomial.aeval fun hj : Fin p × Fin m =>
        ∑ i : Fin m, MvPolynomial.C ((B₂ * B₁) hj.2 i) * MvPolynomial.X (hj.1, i) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h', j'⟩
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
      Matrix.mul_apply, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    ring
  exact congrArg (fun f => f P) hcomp

lemma blockLinearChange_inv_cancel {p m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (hM : IsUnit M.det)
    (P : MvPolynomial (Fin p × Fin m) R) :
    blockLinearChange M (blockLinearChange M⁻¹ P) = P := by
  rw [blockLinearChange_mul, Matrix.nonsing_inv_mul M hM, blockLinearChange_one]

/-- Block-homogeneity is preserved under `blockLinearChange`. -/
lemma isBlockHomog_blockLinearChange {p m : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin m) (Fin m) R) (r : Fin p → ℕ)
    {P : MvPolynomial (Fin p × Fin m) R} (hP : isBlockHomog r P) :
    isBlockHomog r (blockLinearChange B P) := by
  have hmul : ∀ (s₁ s₂ : Fin p → ℕ) (Q₁ Q₂ : MvPolynomial (Fin p × Fin m) R),
      isBlockHomog s₁ Q₁ → isBlockHomog s₂ Q₂ → isBlockHomog (s₁ + s₂) (Q₁ * Q₂) := by
    intro s₁ s₂ Q₁ Q₂ hQ₁ hQ₂ α hα h
    have hc := MvPolynomial.mem_support_iff.mp hα
    rw [MvPolynomial.coeff_mul] at hc
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have ha := hQ₁ a (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) h
    have hb := hQ₂ b (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) h
    have hsum := Finset.mem_antidiagonal.mp hab
    have hbd : blockDeg α h = blockDeg a h + blockDeg b h := by
      unfold blockDeg; rw [← hsum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; rfl
    simp [hbd, ha, hb]
  have hpow : ∀ (s : Fin p → ℕ) (Q : MvPolynomial (Fin p × Fin m) R) (n : ℕ),
      isBlockHomog s Q → isBlockHomog (n • s) (Q ^ n) := by
    intro s Q n hQ
    induction n with
    | zero =>
      intro α hα h
      simp only [pow_zero] at hα
      have hc := MvPolynomial.mem_support_iff.mp hα
      rw [show (1 : MvPolynomial (Fin p × Fin m) R) = MvPolynomial.C 1 by rfl,
          MvPolynomial.coeff_C] at hc
      split_ifs at hc with h0
      · subst h0; simp [blockDeg]
      · exact absurd rfl hc
    | succ n ih =>
      rw [pow_succ', show (n + 1) • s = s + n • s by rw [add_smul, one_smul, add_comm]]
      exact hmul s (n • s) Q (Q ^ n) hQ ih
  have hadd : ∀ (s : Fin p → ℕ) (Q₁ Q₂ : MvPolynomial (Fin p × Fin m) R),
      isBlockHomog s Q₁ → isBlockHomog s Q₂ → isBlockHomog s (Q₁ + Q₂) := by
    intro s Q₁ Q₂ hQ₁ hQ₂ α hα h
    have hc := MvPolynomial.mem_support_iff.mp hα
    have hca : (Q₁ + Q₂).coeff α = Q₁.coeff α + Q₂.coeff α := by
      exact congrArg (fun f : (Fin p × Fin m →₀ ℕ) →₀ R => f α) (AddMonoidAlgebra.coeff_add Q₁ Q₂)
    rw [hca] at hc
    by_cases h1 : Q₁.coeff α = 0
    · rw [h1, zero_add] at hc
      exact hQ₂ α (MvPolynomial.mem_support_iff.mpr hc) h
    · exact hQ₁ α (MvPolynomial.mem_support_iff.mpr h1) h
  have hsum : ∀ {ι : Type} (t : Finset ι) (s : Fin p → ℕ)
      (f : ι → MvPolynomial (Fin p × Fin m) R),
      (∀ x ∈ t, isBlockHomog s (f x)) → isBlockHomog s (∑ x ∈ t, f x) := by
    intro ι t s f hf
    classical
    induction t using Finset.induction_on with
    | empty => intro α hα; simp at hα
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd s _ _ (hf a (Finset.mem_insert_self a t))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hC : ∀ c : R, isBlockHomog 0 (MvPolynomial.C c : MvPolynomial (Fin p × Fin m) R) := by
    intro c α hα h
    have hc := MvPolynomial.mem_support_iff.mp hα
    rw [MvPolynomial.coeff_C] at hc
    split_ifs at hc with h0
    · subst h0; simp [blockDeg]
    · exact absurd rfl hc
  have hX : ∀ (h₀ : Fin p) (i : Fin m),
      isBlockHomog (Pi.single h₀ 1) (MvPolynomial.X (h₀, i) : MvPolynomial (Fin p × Fin m) R) := by
    intro h₀ i α hα h
    have hc := MvPolynomial.mem_support_iff.mp hα
    rw [MvPolynomial.coeff_X] at hc
    split_ifs at hc with heq
    · subst heq
      unfold blockDeg
      by_cases hh : h = h₀
      · subst hh
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          exact Finsupp.single_eq_of_ne (fun e => hj (Prod.mk.inj e).2)
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · simp only [Pi.single_eq_of_ne hh]
        apply Finset.sum_eq_zero; intro j _
        exact Finsupp.single_eq_of_ne (fun e => hh (Prod.mk.inj e).1)
    · exact absurd rfl hc
  have hL : ∀ hj : Fin p × Fin m,
      isBlockHomog (Pi.single hj.1 1) (blockLinearChange B (MvPolynomial.X hj)) := by
    intro hj
    unfold blockLinearChange
    rw [MvPolynomial.aeval_X]
    refine hsum (t := Finset.univ) (s := Pi.single hj.1 1)
      (f := fun i => MvPolynomial.C (B hj.2 i) * MvPolynomial.X (hj.1, i)) fun i _ => ?_
    have := hmul 0 (Pi.single hj.1 1) _ _ (hC (B hj.2 i)) (hX hj.1 i)
    simpa using this
  have hmon : ∀ α ∈ P.support,
      isBlockHomog r (blockLinearChange B (MvPolynomial.monomial α (P.coeff α))) := by
    intro α hα
    rw [MvPolynomial.monomial_eq, map_mul, show blockLinearChange B (MvPolynomial.C (P.coeff α)) =
        MvPolynomial.C (P.coeff α) by simp [blockLinearChange]]
    have hprod_hom : ∀ t : Finset (Fin p × Fin m),
        isBlockHomog (fun h => ∑ hj ∈ t, if hj.1 = h then α hj else 0)
          (∏ hj ∈ t, blockLinearChange B (MvPolynomial.X hj) ^ α hj) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro β hβ h
        simp only [Finset.prod_empty] at hβ
        have hc := MvPolynomial.mem_support_iff.mp hβ
        rw [show (1 : MvPolynomial (Fin p × Fin m) R) = MvPolynomial.C 1 by rfl,
            MvPolynomial.coeff_C] at hc
        split_ifs at hc with h0
        · subst h0; simp [blockDeg]
        · exact absurd rfl hc
      | insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have hstep := hmul (α a • Pi.single a.1 1) _ _ _ (hpow _ _ _ (hL a)) ih
        have hfun : α a • Pi.single a.1 1 +
            (fun h => ∑ hj ∈ t, if hj.1 = h then α hj else 0) =
            (fun h => ∑ hj ∈ insert a t, if hj.1 = h then α hj else 0) := by
          funext h
          rw [Pi.add_apply, Finset.sum_insert ha, Pi.smul_apply, smul_eq_mul]
          by_cases ha' : a.1 = h <;> simp [ha']
        rwa [hfun] at hstep
    have hdeg_eq : (fun h => ∑ hj ∈ α.support, if hj.1 = h then α hj else 0) = r := by
      funext h
      have h1 : (∑ hj ∈ α.support, if hj.1 = h then α hj else 0) =
          ∑ hj : Fin p × Fin m, if hj.1 = h then α hj else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun hj _ hnot => ?_
        simp [Finsupp.notMem_support_iff.mp hnot]
      rw [h1, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single h]
      · simp only [↓reduceIte]; exact hP α hα h
      · intro h' _ hh'; simp [hh']
      · intro hm; exact absurd (Finset.mem_univ h) hm
    have hprod_fin : blockLinearChange B (α.prod fun x e => MvPolynomial.X x ^ e) =
        ∏ hj ∈ α.support, blockLinearChange B (MvPolynomial.X hj) ^ α hj := by
      unfold Finsupp.prod
      rw [map_prod]
      apply Finset.prod_congr rfl; intro hj _
      rw [map_pow]
    rw [hprod_fin]
    have hfinal := hmul 0 _ _ _ (hC (P.coeff α)) (hdeg_eq ▸ hprod_hom α.support)
    simpa using hfinal
  have hP_sum : blockLinearChange B P =
      ∑ α ∈ P.support, blockLinearChange B (MvPolynomial.monomial α (P.coeff α)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hP_sum]
  exact hsum P.support r _ hmon

/-! ### 4. Algebraicity of inverse matrix entries -/

/-- If `M : Matrix (Fin m) (Fin m) ℝ` has `ℚ`-algebraic entries and `M.det ≠ 0`,
then every entry of `M⁻¹` is `ℚ`-algebraic. -/
theorem isAlgebraic_inv_matrix {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hdet : M.det ≠ 0)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j)) :
    ∀ i j : Fin m, IsAlgebraic ℚ (M⁻¹ i j) := by
  let α : Fin m × Fin m → ℝ := fun ij => M ij.1 ij.2
  let K : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range α)
  have hα_mem : ∀ i j, M i j ∈ K := fun i j =>
    Algebra.subset_adjoin (Set.mem_range_self (i, j))
  have hdet_mem : M.det ∈ K := by
    rw [Matrix.det_apply]
    refine Subalgebra.sum_mem K fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Subalgebra.mul_mem K ?_ (Subalgebra.prod_mem K fun i _ => hα_mem (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hadj_mem : ∀ i j, M.adjugate i j ∈ K := by
    intro i j
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Subalgebra.sum_mem K fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Subalgebra.mul_mem K ?_ (Subalgebra.prod_mem K fun k _ => ?_)
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · by_cases hk : σ k = j
      · simp [Matrix.updateRow_apply, hk]
        by_cases hi : k = i
        · simp [hi]
        · simp [hi]
      · simp [Matrix.updateRow_apply, hk, hα_mem]
  have hfin : Module.Finite ℚ K := by
    obtain ⟨D, _, b, _⟩ := exists_finite_rat_basis_of_algebraic_entries α
      (fun ij => hM_alg ij.1 ij.2)
    exact Module.Finite.of_basis b
  have hdet_alg : IsAlgebraic ℚ M.det := by
    have hi : IsIntegral ℚ (⟨M.det, hdet_mem⟩ : K) := Algebra.IsIntegral.isIntegral _
    exact ((isIntegral_algHom_iff (Subalgebra.val K) Subtype.val_injective).mpr hi).isAlgebraic
  have hdet_inv_alg : IsAlgebraic ℚ (M.det)⁻¹ := by
    obtain ⟨p, hp_ne, hp_eval⟩ := hdet_alg
    refine ⟨p.reverse, fun hq0 => hp_ne (Polynomial.reverse_eq_zero.mp hq0), ?_⟩
    rw [Polynomial.aeval_def]
    let : Invertible M.det := invertibleOfNonzero hdet
    rw [show M.det⁻¹ = ⅟ M.det from (invOf_eq_inv M.det).symm,
        Polynomial.eval₂_reverse_eq_zero_iff]
    simpa [Polynomial.aeval_def] using hp_eval
  intro i j
  have hadj_alg : IsAlgebraic ℚ (M.adjugate i j) := by
    have hi : IsIntegral ℚ (⟨M.adjugate i j, hadj_mem i j⟩ : K) := Algebra.IsIntegral.isIntegral _
    exact ((isIntegral_algHom_iff (Subalgebra.val K) Subtype.val_injective).mpr hi).isAlgebraic
  have hinv_eq : M⁻¹ i j = (M.det)⁻¹ * M.adjugate i j := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_inv_alg.isIntegral.mul hadj_alg.isIntegral).isAlgebraic

/-! ### 5. Balanced multi-block auxiliary polynomial construction -/

/-- **Balanced multi-block auxiliary polynomial** (Schmidt 1972/1980, Ch. VI, §§7–8):
Given `m ≥ 1`, an invertible `ℚ`-algebraic matrix `M : Matrix (Fin m) (Fin m) ℝ`,
`ε > 0`, `r : Fin p → ℕ` with `∀ h, 1 ≤ r h`, and `p` large enough that
`m * D < ε^2 * p` (where `D = [ℚ(M⁻¹) : ℚ]`), there exists a nonzero block-homogeneous
integer polynomial `P : MvPolynomial (Fin p × Fin m) ℤ` of degree `r h` in block `h`
such that `Q := blockLinearChange M⁻¹ (map (Int.castRingHom ℝ) P)` is supported ONLY on
balanced multi-indices:
`∀ β ∈ Q.support, ∀ i : Fin m, |∑ h : Fin p, (β (h, i) / r h - 1 / m)| ≤ ε * p`. -/
theorem exists_balanced_multi_block_aux_poly {p m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h)
    {ε : ℝ} (hε : 0 < ε)
    (hp_large :
      (m : ℝ) * (Module.finrank ℚ
        (Algebra.adjoin ℚ (Set.range fun ij : Fin m × Fin m => M⁻¹ ij.1 ij.2)) : ℝ) <
      ε ^ 2 * (p : ℝ)) :
    ∃ (P : MvPolynomial (Fin p × Fin m) ℤ),
      P ≠ 0 ∧
      isBlockHomog r P ∧
      let Q := blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)
      isBlockHomog r Q ∧
      (∀ β ∈ Q.support, ∀ i : Fin m,
        |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤ ε * (p : ℝ)) := by
  classical
  let α_inv : Fin m × Fin m → ℝ := fun ij => M⁻¹ ij.1 ij.2
  have hα_alg : ∀ ij : Fin m × Fin m, IsAlgebraic ℚ (α_inv ij) :=
    fun ij => isAlgebraic_inv_matrix hdet hM_alg ij.1 ij.2
  let K : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range α_inv)
  let D : ℕ := Module.finrank ℚ K
  have hD_pos : 0 < D := by
    obtain ⟨D', hD'_pos, b, _⟩ := exists_finite_rat_basis_of_algebraic_entries α_inv hα_alg
    have : D' = D := by simpa using (Module.finrank_eq_card_basis b).symm
    omega
  let B_K : Matrix (Fin m) (Fin m) K := fun i j =>
    ⟨M⁻¹ i j, Algebra.subset_adjoin (Set.mem_range_self (i, j))⟩
  let H : Finset ((Fin p × Fin m) →₀ ℕ) := blockHomogFinset p m r
  let bad : Finset ((Fin p × Fin m) →₀ ℕ) := H.filter fun β =>
    ∃ i : Fin m, ε * (p : ℝ) < |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))|
  let s : ℕ := H.card
  let q : ℕ := bad.card
  have hdim_lt : D * q < s := by
    have hcb := card_blockHomog_unbalanced_lt_div hm hD_pos r hr hε hp_large
    have hlt_r : (D : ℝ) * (q : ℝ) < (s : ℝ) := by simpa [D, q, s, bad, H] using hcb
    exact_mod_cast hlt_r
  by_cases hq0 : q = 0
  · -- No unbalanced monomials at all: pick any monomial in `H`!
    have hH_ne : H.Nonempty := by
      have hs_pos : 0 < s := by omega
      exact Finset.card_pos.mp hs_pos
    obtain ⟨α₀, hα₀⟩ := hH_ne
    let P : MvPolynomial (Fin p × Fin m) ℤ := MvPolynomial.monomial α₀ 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have := congrArg (fun f : MvPolynomial (Fin p × Fin m) ℤ => f.coeff α₀) h0
      simp [P] at this
    have hP_hom : isBlockHomog r P := by
      intro β hβ h
      have hc := MvPolynomial.mem_support_iff.mp hβ
      rw [MvPolynomial.coeff_monomial] at hc
      split_ifs at hc with heq
      · subst heq; exact mem_blockHomogFinset.mp hα₀ h
      · exact absurd rfl hc
    have hQ_hom : isBlockHomog r (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)) := by
      apply isBlockHomog_blockLinearChange
      intro β hβ h
      have hc := MvPolynomial.mem_support_iff.mp hβ
      rw [MvPolynomial.coeff_map] at hc
      exact hP_hom β (MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])) h
    refine ⟨P, hP_ne, hP_hom, hQ_hom, ?_⟩
    intro β hβ i
    have hβH : β ∈ H := mem_blockHomogFinset.mpr (hQ_hom β hβ)
    by_contra hgt; push Not at hgt
    have : β ∈ bad := Finset.mem_filter.mpr ⟨hβH, i, hgt⟩
    have : 0 < bad.card := Finset.card_pos.mpr ⟨β, this⟩
    omega
  · -- General case `0 < q`: solve the `K`-linear system via `exists_aux_poly_of_alg_equations_with_height`
    have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    let eH : Fin s ≃ H := H.equivFin.symm
    let eBad : Fin q ≃ bad := bad.equivFin.symm
    let E : Fin s → (Fin (p * m) →₀ ℕ) :=
      fun j => Finsupp.mapDomain finProdFinEquiv (eH j).1
    have hE_inj : Function.Injective E := by
      intro j₁ j₂ heq
      have hcomp : (⇑finProdFinEquiv.symm ∘ ⇑finProdFinEquiv : Fin p × Fin m → Fin p × Fin m) = id := by
        funext x; exact finProdFinEquiv.symm_apply_apply x
      have h1 : (eH j₁).1 = (eH j₂).1 := by
        have := congrArg (Finsupp.mapDomain finProdFinEquiv.symm) heq
        have h' := this
        dsimp [E] at h'
        rw [← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id,
            ← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id] at h'
        exact h'
      exact eH.injective (Subtype.ext h1)
    let eqs : Fin q → Fin s → K := fun t j =>
      (blockLinearChange B_K (MvPolynomial.monomial (eH j).1 1)).coeff (eBad t).1
    obtain ⟨P_flat, _B, _hB1, hPflat_ne, hPflat_supp, hPflat_eqs, _hht⟩ :=
      exists_aux_poly_of_alg_equations_with_height α_inv hα_alg hq_pos E hE_inj eqs hdim_lt
    let P : MvPolynomial (Fin p × Fin m) ℤ := MvPolynomial.rename finProdFinEquiv.symm P_flat
    have hP_ne : P ≠ 0 := by
      intro h0; apply hPflat_ne
      have := congrArg (MvPolynomial.rename finProdFinEquiv) h0
      simpa [P, MvPolynomial.rename_rename] using this
    have hP_coeff : ∀ j : Fin s, P.coeff (eH j).1 = P_flat.coeff (E j) := by
      intro j
      dsimp [P, E]
      have hsymm : (eH j).1 = Finsupp.mapDomain finProdFinEquiv.symm
          (Finsupp.mapDomain finProdFinEquiv (eH j).1) := by
        rw [← Finsupp.mapDomain_comp]
        have : (⇑finProdFinEquiv.symm ∘ ⇑finProdFinEquiv : Fin p × Fin m → Fin p × Fin m) = id := by
          funext x; exact finProdFinEquiv.symm_apply_apply x
        rw [this, Finsupp.mapDomain_id]
      conv_lhs => rw [hsymm]
      exact MvPolynomial.coeff_rename_mapDomain _ finProdFinEquiv.symm.injective P_flat _
    have hP_supp_H : ∀ α ∈ P.support, α ∈ H := by
      intro α hα
      have hc : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
      have hcomp : (⇑finProdFinEquiv.symm ∘ ⇑finProdFinEquiv : Fin p × Fin m → Fin p × Fin m) = id := by
        funext x; exact finProdFinEquiv.symm_apply_apply x
      have hmap : Finsupp.mapDomain finProdFinEquiv α ∈ P_flat.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0; apply hc
        have hsymm : α = Finsupp.mapDomain finProdFinEquiv.symm (Finsupp.mapDomain finProdFinEquiv α) := by
          rw [← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id]
        conv_lhs => rw [hsymm]
        rw [MvPolynomial.coeff_rename_mapDomain _ finProdFinEquiv.symm.injective, h0]
      obtain ⟨j, hj⟩ := hPflat_supp _ hmap
      have hα_eq : α = (eH j).1 := by
        have := congrArg (Finsupp.mapDomain finProdFinEquiv.symm) hj
        have h' := this.symm
        dsimp [E] at h'
        rw [← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id,
            ← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id] at h'
        exact h'
      rw [hα_eq]; exact (eH j).2
    have hP_hom : isBlockHomog r P := fun α hα h => mem_blockHomogFinset.mp (hP_supp_H α hα) h
    let Q := blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)
    have hQ_hom : isBlockHomog r Q := by
      apply isBlockHomog_blockLinearChange
      intro β hβ h
      have hc := MvPolynomial.mem_support_iff.mp hβ
      rw [MvPolynomial.coeff_map] at hc
      exact hP_hom β (MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])) h
    have hmap_val : ∀ γ : (Fin p × Fin m) →₀ ℕ,
        (MvPolynomial.map (K.val.toRingHom) (blockLinearChange (p := p) B_K (MvPolynomial.monomial γ 1))) =
          blockLinearChange (p := p) M⁻¹ (MvPolynomial.monomial γ 1) := by
      intro γ
      have hcomm : (MvPolynomial.map (σ := Fin p × Fin m) K.val.toRingHom).comp
          (blockLinearChange (p := p) B_K).toRingHom =
          (blockLinearChange (p := p) M⁻¹).toRingHom.comp
            (MvPolynomial.map (σ := Fin p × Fin m) K.val.toRingHom) := by
        apply MvPolynomial.ringHom_ext
        · intro k; simp [blockLinearChange]
        · rintro ⟨h', j'⟩
          simp [blockLinearChange, B_K]
      have := congrArg (fun f => f (MvPolynomial.monomial γ 1)) hcomm
      simpa [MvPolynomial.map_monomial] using this
    refine ⟨P, hP_ne, hP_hom, hQ_hom, ?_⟩
    intro β hβ i
    have hβH : β ∈ H := mem_blockHomogFinset.mpr (hQ_hom β hβ)
    by_contra hgt; push Not at hgt
    have hβ_bad : β ∈ bad := Finset.mem_filter.mpr ⟨hβH, i, hgt⟩
    let t : Fin q := eBad.symm ⟨β, hβ_bad⟩
    have hcoeff_zero : Q.coeff β = 0 := by
      have hsum_P : MvPolynomial.map (Int.castRingHom ℝ) P =
          ∑ j : Fin s, MvPolynomial.C (P.coeff (eH j).1 : ℝ) * MvPolynomial.monomial (eH j).1 1 := by
        conv_lhs => rw [P.as_sum, map_sum]
        have hsub : ∑ α ∈ P.support, MvPolynomial.map (Int.castRingHom ℝ) (MvPolynomial.monomial α (P.coeff α)) =
            ∑ α ∈ H, MvPolynomial.C (P.coeff α : ℝ) * MvPolynomial.monomial α 1 := by
          rw [show (∑ α ∈ P.support, MvPolynomial.map (Int.castRingHom ℝ) (MvPolynomial.monomial α (P.coeff α))) =
              ∑ α ∈ P.support, MvPolynomial.C (P.coeff α : ℝ) * MvPolynomial.monomial α 1 by
            apply Finset.sum_congr rfl; intro α _
            rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, mul_one]; rfl]
          refine Finset.sum_subset hP_supp_H fun α _ hnot => ?_
          rw [MvPolynomial.notMem_support_iff.mp hnot]; simp
        rw [hsub, ← Finset.sum_coe_sort H]
        exact (Equiv.sum_comp eH fun x => MvPolynomial.C (P.coeff x.1 : ℝ) * MvPolynomial.monomial x.1 1).symm
      dsimp [Q]
      rw [hsum_P, map_sum, MvPolynomial.coeff_sum]
      calc ∑ j : Fin s,
              (blockLinearChange M⁻¹ (MvPolynomial.C (P.coeff (eH j).1 : ℝ) *
                MvPolynomial.monomial (eH j).1 1)).coeff β
          = ∑ j : Fin s,
              (blockLinearChange M⁻¹ (MvPolynomial.monomial (eH j).1 1)).coeff β *
                (P.coeff (eH j).1 : ℝ) := by
            apply Finset.sum_congr rfl; intro j _
            rw [map_mul, show blockLinearChange M⁻¹ (MvPolynomial.C (P.coeff (eH j).1 : ℝ)) =
                MvPolynomial.C (P.coeff (eH j).1 : ℝ) by simp [blockLinearChange],
                MvPolynomial.coeff_C_mul, mul_comm]
        _ = ∑ j : Fin s, (eqs t j : ℝ) * (P_flat.coeff (E j) : ℝ) := by
            apply Finset.sum_congr rfl; intro j _
            rw [hP_coeff j]
            congr 1
            have := congrArg (fun f : MvPolynomial (Fin p × Fin m) ℝ => f.coeff β) (hmap_val (eH j).1)
            rw [MvPolynomial.coeff_map] at this
            simpa [eqs, t] using this.symm
        _ = 0 := hPflat_eqs t
    exact MvPolynomial.mem_support_iff.mp hβ hcoeff_zero

/-! ### 6. Evaluation bound and integrality vanishing for balanced polynomials -/

/-- **Evaluation bound for a balanced multi-block polynomial**:
if `Q = blockLinearChange M⁻¹ (map (Int.castRingHom ℝ) P)` is block-homogeneous of degree `r`
and supported on balanced multi-indices `|∑ h, (β (h, i) / r h - 1 / m)| ≤ ε * p`,
and `x : Fin p → Fin m → ℤ` satisfies `|(M.mulVec (intVecToReal (x h))) i| ≤ Q_h^{-δ} * Q_h^{c i}`
with `∑ i, c i = 0`, `1 ≤ Q_h`, and `T₀ ≤ r h * log Q_h ≤ T₁`, then `|P(x)|` is explicitly bounded. -/
theorem eval_balanced_multi_block_abs_le {p m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (P : MvPolynomial (Fin p × Fin m) ℤ)
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h)
    {ε δ T₀ T₁ : ℝ} (_hε : 0 ≤ ε) (hδ : 0 < δ)
    (c : Fin m → ℝ) (hc : ∑ i : Fin m, c i = 0)
    (hQ_hom : isBlockHomog r (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)))
    (hQ_bal : ∀ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
      ∀ i : Fin m, |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤ ε * (p : ℝ))
    (x : Fin p → Fin m → ℤ) (Qh : Fin p → ℝ) (hQh_pos : ∀ h, 1 ≤ Qh h)
    (hT_lo : ∀ h, T₀ ≤ (r h : ℝ) * Real.log (Qh h))
    (hT_hi : ∀ h, (r h : ℝ) * Real.log (Qh h) ≤ T₁)
    (hx_bd : ∀ h i, |(M.mulVec (intVecToReal (x h))) i| ≤ (Qh h) ^ (c i - δ)) :
    let Q := blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)
    |MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
        (MvPolynomial.map (Int.castRingHom ℝ) P)| ≤
      (∑ β ∈ Q.support, |Q.coeff β|) *
        Real.exp (-δ * (p : ℝ) * T₀ +
          (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) := by
  intro Q
  have heval_eq : MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
        (MvPolynomial.map (Int.castRingHom ℝ) P) =
      MvPolynomial.eval (fun hj => (M.mulVec (intVecToReal (x hj.1))) hj.2) Q := by
    have hinv : MvPolynomial.map (Int.castRingHom ℝ) P = blockLinearChange M Q :=
      (blockLinearChange_inv_cancel M (isUnit_iff_ne_zero.mpr hdet) _).symm
    rw [hinv, eval_blockLinearChange]
    rfl
  rw [heval_eq]
  have hQ_eval : MvPolynomial.eval (fun hj => (M.mulVec (intVecToReal (x hj.1))) hj.2) Q =
      ∑ β ∈ Q.support, Q.coeff β * ∏ hj : Fin p × Fin m,
        ((M.mulVec (intVecToReal (x hj.1))) hj.2) ^ β hj := by
    rw [MvPolynomial.eval_eq']
  rw [hQ_eval]
  have hterm_bd : ∀ β ∈ Q.support,
      |∏ hj : Fin p × Fin m, ((M.mulVec (intVecToReal (x hj.1))) hj.2) ^ β hj| ≤
        Real.exp (-δ * (p : ℝ) * T₀ +
          (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) := by
    intro β hβ
    have hprod_le :
        |∏ hj : Fin p × Fin m, ((M.mulVec (intVecToReal (x hj.1))) hj.2) ^ β hj| ≤
        ∏ h : Fin p, ∏ i : Fin m, ((Qh h) ^ (c i - δ)) ^ β (h, i) := by
      rw [Finset.abs_prod, Fintype.prod_prod_type]
      have hrow : ∀ h : Fin p,
          ∏ i : Fin m, |(M.mulVec (intVecToReal (x h))) i| ^ β (h, i) ≤
            ∏ i : Fin m, ((Qh h) ^ (c i - δ)) ^ β (h, i) := by
        intro h
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx_bd h i) _) ih
            (Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
            (pow_nonneg (Real.rpow_nonneg (by linarith [hQh_pos h]) _) _)
      have hconv : (∏ h : Fin p, ∏ i : Fin m, |(M.mulVec (intVecToReal (x h))) i ^ β (h, i)|) =
          ∏ h : Fin p, ∏ i : Fin m, |(M.mulVec (intVecToReal (x h))) i| ^ β (h, i) := by
        apply Finset.prod_congr rfl; intro h _
        apply Finset.prod_congr rfl; intro i _
        exact abs_pow _ _
      rw [hconv]
      induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
      | empty => simp
      | insert h s hh ih =>
        rw [Finset.prod_insert hh, Finset.prod_insert hh]
        exact mul_le_mul (hrow h) ih
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (Real.rpow_nonneg (by linarith [hQh_pos h]) _) _)
    have hpos_Qh : ∀ h, 0 < Qh h := fun h => by linarith [hQh_pos h]
    have hlog_eq : ∏ h : Fin p, ∏ i : Fin m, ((Qh h) ^ (c i - δ)) ^ β (h, i) =
        Real.exp (-δ * (∑ h : Fin p, (r h : ℝ) * Real.log (Qh h)) +
          ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h)) := by
      have hterm : ∀ (h : Fin p) (i : Fin m),
          ((Qh h) ^ (c i - δ)) ^ β (h, i) =
            Real.exp ((c i - δ) * ((β (h, i) : ℝ) * Real.log (Qh h))) := by
        intro h i
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos_Qh h).le, Real.rpow_def_of_pos (hpos_Qh h)]
        congr 1; ring
      simp_rw [hterm, ← Real.exp_sum]
      congr 1
      calc ∑ h : Fin p, ∑ i : Fin m, (c i - δ) * ((β (h, i) : ℝ) * Real.log (Qh h))
          = ∑ h : Fin p, ∑ i : Fin m,
              (-δ * ((β (h, i) : ℝ) * Real.log (Qh h)) +
                c i * ((β (h, i) : ℝ) * Real.log (Qh h))) := by
            apply Finset.sum_congr rfl; intro h _
            apply Finset.sum_congr rfl; intro i _; ring
        _ = (∑ h : Fin p, ∑ i : Fin m, -δ * ((β (h, i) : ℝ) * Real.log (Qh h))) +
            (∑ h : Fin p, ∑ i : Fin m, c i * ((β (h, i) : ℝ) * Real.log (Qh h))) := by
            simp_rw [Finset.sum_add_distrib]
        _ = -δ * (∑ h : Fin p, (r h : ℝ) * Real.log (Qh h)) +
            ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) := by
            congr 1
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro h _
              rw [← Finset.mul_sum, ← Finset.sum_mul]
              have hdeg : (∑ i : Fin m, (β (h, i) : ℝ)) = (r h : ℝ) := by
                have := hQ_hom β hβ h
                exact_mod_cast this
              rw [hdeg]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              rw [← Finset.mul_sum]
    have hδ_bound : -δ * (∑ h : Fin p, (r h : ℝ) * Real.log (Qh h)) ≤ -δ * (p : ℝ) * T₀ := by
      have hsum_lo : (p : ℝ) * T₀ ≤ ∑ h : Fin p, (r h : ℝ) * Real.log (Qh h) := by
        calc (p : ℝ) * T₀ = ∑ _h : Fin p, T₀ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ h : Fin p, (r h : ℝ) * Real.log (Qh h) := Finset.sum_le_sum fun h _ => hT_lo h
      nlinarith
    have hc_bound : ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) ≤
        (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) := by
      have hshift : ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) =
          ∑ i : Fin m, c i * (∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
            (p : ℝ) * T₀ / (m : ℝ)) := by
        have hzero : ∑ i : Fin m, c i * ((p : ℝ) * T₀ / (m : ℝ)) = 0 := by
          rw [← Finset.sum_mul, hc, zero_mul]
        calc ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h)
            = (∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h)) -
              ∑ i : Fin m, c i * ((p : ℝ) * T₀ / (m : ℝ)) := by rw [hzero, sub_zero]
          _ = ∑ i : Fin m, c i * (∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
                (p : ℝ) * T₀ / (m : ℝ)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _; ring
      rw [hshift]
      calc ∑ i : Fin m, c i * (∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
              (p : ℝ) * T₀ / (m : ℝ))
          ≤ ∑ i : Fin m, |c i| * |∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
              (p : ℝ) * T₀ / (m : ℝ)| := by
            apply Finset.sum_le_sum; intro i _
            exact (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ ∑ i : Fin m, |c i| * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have hT0_le_T1 : ∀ h, T₀ ≤ T₁ := fun h => (hT_lo h).trans (hT_hi h)
            have hT1_nn : ∀ h, 0 ≤ T₁ := fun h =>
              (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hQh_pos h))).trans (hT_hi h)
            have hrew : ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) - (p : ℝ) * T₀ / (m : ℝ) =
                (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ)) *
                    ((r h : ℝ) * Real.log (Qh h))) +
                  (1 / (m : ℝ)) * ∑ h : Fin p, ((r h : ℝ) * Real.log (Qh h) - T₀) := by
              have hterm : ∀ h : Fin p,
                  ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ)) * ((r h : ℝ) * Real.log (Qh h)) =
                    (β (h, i) : ℝ) * Real.log (Qh h) -
                      (1 / (m : ℝ)) * ((r h : ℝ) * Real.log (Qh h)) := by
                intro h
                have hr_ne : (r h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hr h; omega)
                field_simp [hr_ne]
              simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            -- Note: bound by replacing `r_h * log Q_h` with `T_1` plus error `(T_1 - T_0)`
            have hrew2 : ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) - (p : ℝ) * T₀ / (m : ℝ) =
                T₁ * (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))) +
                  (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                    ((r h : ℝ) * Real.log (Qh h) - T₁)) +
                  (p : ℝ) * (T₁ - T₀) / (m : ℝ) := by
              have hterm : ∀ h : Fin p,
                  T₁ * ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ)) +
                    ((β (h, i) : ℝ) / (r h : ℝ)) * ((r h : ℝ) * Real.log (Qh h) - T₁) =
                  (β (h, i) : ℝ) * Real.log (Qh h) - T₁ / (m : ℝ) := by
                intro h
                have hr_ne : (r h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hr h; omega)
                field_simp [hr_ne]; ring
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            by_cases hp0 : p = 0
            · subst hp0; simp
            · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
              have hT1_ge0 : 0 ≤ T₁ := hT1_nn ⟨0, by omega⟩
              have hdiff_nn : 0 ≤ T₁ - T₀ := sub_nonneg.mpr (hT0_le_T1 ⟨0, by omega⟩)
              rw [hrew2]
              have hpart1 : |T₁ * ∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤
                  ε * (p : ℝ) * T₁ := by
                rw [abs_mul, abs_of_nonneg hT1_ge0]
                have := mul_le_mul_of_nonneg_left (hQ_bal β hβ i) hT1_ge0
                linarith
              have hpart2 : |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                    ((r h : ℝ) * Real.log (Qh h) - T₁)| ≤ (p : ℝ) * (T₁ - T₀) := by
                calc |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                        ((r h : ℝ) * Real.log (Qh h) - T₁)|
                    ≤ ∑ h : Fin p, |((β (h, i) : ℝ) / (r h : ℝ)) *
                        ((r h : ℝ) * Real.log (Qh h) - T₁)| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _h : Fin p, (T₁ - T₀) := by
                      apply Finset.sum_le_sum; intro h _
                      rw [abs_mul]
                      have hr_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (by have := hr h; omega)
                      have hfrac_le : |(β (h, i) : ℝ) / (r h : ℝ)| ≤ 1 := by
                        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hr_pos.le)]
                        have hsum_deg := hQ_hom β hβ h
                        have hle : (β (h, i) : ℝ) ≤ (r h : ℝ) := by
                          exact_mod_cast (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                            (Finset.mem_univ i)).trans_eq hsum_deg
                        exact (div_le_one hr_pos).mpr hle
                      have hgap_le : |(r h : ℝ) * Real.log (Qh h) - T₁| ≤ T₁ - T₀ := by
                        rw [abs_le]; constructor <;> linarith [hT_lo h, hT_hi h]
                      calc |(β (h, i) : ℝ) / (r h : ℝ)| * |(r h : ℝ) * Real.log (Qh h) - T₁|
                          ≤ 1 * (T₁ - T₀) := mul_le_mul hfrac_le hgap_le (abs_nonneg _) zero_le_one
                        _ = T₁ - T₀ := one_mul _
                  _ = (p : ℝ) * (T₁ - T₀) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hpart23 : |(∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                    ((r h : ℝ) * Real.log (Qh h) - T₁)) + (p : ℝ) * (T₁ - T₀) / (m : ℝ)| ≤
                  (p : ℝ) * (T₁ - T₀) := by
                have hnonpos : ∀ h : Fin p,
                    ((β (h, i) : ℝ) / (r h : ℝ)) * ((r h : ℝ) * Real.log (Qh h) - T₁) ≤ 0 := by
                  intro h
                  have hr_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (by have := hr h; omega)
                  exact mul_nonpos_of_nonneg_of_nonpos
                    (div_nonneg (Nat.cast_nonneg _) hr_pos.le) (by linarith [hT_hi h])
                have hsum_nonpos : ∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                    ((r h : ℝ) * Real.log (Qh h) - T₁) ≤ 0 :=
                  Finset.sum_nonpos fun h _ => hnonpos h
                have hpm_nn : 0 ≤ (p : ℝ) * (T₁ - T₀) / (m : ℝ) := by positivity
                have hpm_le : (p : ℝ) * (T₁ - T₀) / (m : ℝ) ≤ (p : ℝ) * (T₁ - T₀) := by
                  by_cases hm0 : m = 0
                  · subst hm0; simp; positivity
                  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
                    exact div_le_self (by positivity) hm1
                rw [abs_le]
                constructor
                · linarith [(abs_le.mp hpart2).1]
                · linarith
              calc |T₁ * (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))) +
                      (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                        ((r h : ℝ) * Real.log (Qh h) - T₁)) +
                      (p : ℝ) * (T₁ - T₀) / (m : ℝ)|
                  = |T₁ * (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))) +
                      ((∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                        ((r h : ℝ) * Real.log (Qh h) - T₁)) +
                        (p : ℝ) * (T₁ - T₀) / (m : ℝ))| := by rw [add_assoc]
                _ ≤ |T₁ * (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ)))| +
                      |(∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                        ((r h : ℝ) * Real.log (Qh h) - T₁)) +
                        (p : ℝ) * (T₁ - T₀) / (m : ℝ)| := abs_add_le _ _
                _ ≤ ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀) := add_le_add hpart1 hpart23
        _ = (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) :=
            (Finset.sum_mul _ _ _).symm
    exact hprod_le.trans (by
      rw [hlog_eq]
      exact Real.exp_le_exp.mpr (add_le_add hδ_bound hc_bound))
  calc |∑ β ∈ Q.support, Q.coeff β * ∏ hj : Fin p × Fin m,
          ((M.mulVec (intVecToReal (x hj.1))) hj.2) ^ β hj|
      ≤ ∑ β ∈ Q.support, |Q.coeff β * ∏ hj : Fin p × Fin m,
          ((M.mulVec (intVecToReal (x hj.1))) hj.2) ^ β hj| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ β ∈ Q.support, |Q.coeff β| * |∏ hj : Fin p × Fin m,
          ((M.mulVec (intVecToReal (x hj.1))) hj.2) ^ β hj| := by
        apply Finset.sum_congr rfl; intro β _; exact abs_mul _ _
    _ ≤ ∑ β ∈ Q.support, |Q.coeff β| *
          Real.exp (-δ * (p : ℝ) * T₀ +
            (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) :=
        Finset.sum_le_sum fun β hβ => mul_le_mul_of_nonneg_left (hterm_bd β hβ) (abs_nonneg _)
    _ = (∑ β ∈ Q.support, |Q.coeff β|) *
          Real.exp (-δ * (p : ℝ) * T₀ +
            (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) :=
        (Finset.sum_mul _ _ _).symm

/-- **Integrality vanishing criterion for balanced multi-block polynomials**:
if the upper bound in `eval_balanced_multi_block_abs_le` is strictly `< 1`,
then `P` vanishes identically at the integer point `x`. -/
theorem eval_balanced_multi_block_eq_zero {p m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (P : MvPolynomial (Fin p × Fin m) ℤ)
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h)
    {ε δ T₀ T₁ : ℝ} (_hε : 0 ≤ ε) (_hδ : 0 < δ)
    (c : Fin m → ℝ) (hc : ∑ i : Fin m, c i = 0)
    (hQ_hom : isBlockHomog r (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)))
    (hQ_bal : ∀ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
      ∀ i : Fin m, |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤ ε * (p : ℝ))
    (x : Fin p → Fin m → ℤ) (Qh : Fin p → ℝ) (hQh_pos : ∀ h, 1 ≤ Qh h)
    (hT_lo : ∀ h, T₀ ≤ (r h : ℝ) * Real.log (Qh h))
    (hT_hi : ∀ h, (r h : ℝ) * Real.log (Qh h) ≤ T₁)
    (hx_bd : ∀ h i, |(M.mulVec (intVecToReal (x h))) i| ≤ (Qh h) ^ (c i - δ))
    (hlt1 : (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
          |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
        Real.exp (-δ * (p : ℝ) * T₀ +
          (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) < 1) :
    MvPolynomial.eval (fun hj => x hj.1 hj.2) P = 0 := by
  have hbd := eval_balanced_multi_block_abs_le M hdet P r hr _hε _hδ c hc
    hQ_hom hQ_bal x Qh hQh_pos hT_lo hT_hi hx_bd
  have hreal_lt : |((MvPolynomial.eval (fun hj => x hj.1 hj.2) P : ℤ) : ℝ)| < 1 := by
    have hcast : ((MvPolynomial.eval (fun hj => x hj.1 hj.2) P : ℤ) : ℝ) =
        MvPolynomial.eval (fun hj => (x hj.1 hj.2 : ℝ))
          (MvPolynomial.map (Int.castRingHom ℝ) P) := by
      rw [MvPolynomial.eval_map]
      exact (MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ)
        (fun hj => x hj.1 hj.2)).trans (by simp)
    rw [hcast]
    exact hbd.trans_lt hlt1
  by_contra hne
  have hge1 : (1 : ℝ) ≤ |((MvPolynomial.eval (fun hj => x hj.1 hj.2) P : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  linarith

end Schmidt

end ExactOrderAlgebraic
