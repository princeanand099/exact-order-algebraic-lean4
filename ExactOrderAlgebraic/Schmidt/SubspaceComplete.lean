import ExactOrderAlgebraic.Schmidt.RothTheorem
import ExactOrderAlgebraic.Schmidt.SubspaceFinal
import ExactOrderAlgebraic.Schmidt.SubspaceTheorem
import ExactOrderAlgebraic.Schmidt.SubspaceReduction
import ExactOrderAlgebraic.Schmidt.DefsAndReduction

/-!
# Schmidt Subspace Theorem: Reduction Chain and Unconditional `m = 2` / `n = 1` Case

This module provides:
1. **General-`m` reduction chain** (`m ≥ 2`):
   - `schmidt_subspace_theorem_of_normalized_dual_normals`
   - `schmidt_linear_form_of_normalized_dual_normals`
   - `schmidt_algebraic_approx_of_normalized_dual_normals`
     (matching the exact `hSchmidt` hypothesis of
     `ExactOrderAlgebraic.theorem_1_2_of_pillars` in `CantorAssembly.lean`).
   These wire `SubspaceFinal.isAlgebraic_normalizedLinearFormMatrix` into
   `SubspaceTheorem.schmidt_subspace_theorem_of_finite_dual_normals`,
   `SubspaceReduction.schmidt_linear_form_of_subspace_theorem`, and
   `DefsAndReduction.schmidt_algebraic_approx_of_linear_form`.

2. **Unconditional `m = 2` / `n = 1` theorems** (proved from
   `ExactOrderAlgebraic.Schmidt.roth_theorem_unconditional`):
   - `schmidt_linear_form_dim2`
   - `roth_approx_of_deg_gt_one` (exact `n = 1` specialization of `hSchmidt`).

## Unformalized gap for unconditional `m ≥ 3`
`RothsLemmaFull.roths_lemma` is formulated for 1-variable-per-block polynomials
`MvPolynomial (Fin p) ℤ`. An unconditional proof of the general `m ≥ 3` finite
dual-normals condition requires a generalized multi-block Roth's Lemma / Schmidt
Ch. VI §9 Index Theorem for `p` blocks of `m - 1` variables, which is not yet
formalized in this repository.
-/

noncomputable section

namespace ExactOrderAlgebraic.Schmidt

open scoped BigOperators Polynomial

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-! ### 1. General-`m` reduction chain -/

/-- **Conditional Schmidt Subspace Theorem (general `m ≥ 2`)**:
reduces directly to the finite dual-normals property for `ℚ`-algebraic
linearly independent linear forms `L` whose normalized matrix
`normalizedLinearFormMatrix L` has `ℚ`-algebraic entries and `|det| = 1`. -/
theorem schmidt_subspace_theorem_of_normalized_dual_normals
    (h_norm_dual : ∀ (m : ℕ), 2 ≤ m →
      ∀ (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ),
        LinearIndependent ℝ L →
        (∀ i j : Fin m, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j)) →
        ∀ (c : Fin m → ℝ), (∑ i : Fin m, c i = 0) →
          ∀ (δ : ℝ), 0 < δ →
          ∃ (W : Finset (Fin m → ℤ)) (H1 : ℕ),
            (∀ w ∈ W, w ≠ 0) ∧
            ∀ x : Fin m → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
              (∀ i : Fin m, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
              ∃ w ∈ W, dotProduct x w = 0) :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ),
      LinearIndependent ℝ L →
      (∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) →
      ∀ (ε : ℝ), 0 < ε →
      ∃ (S : Finset (Submodule ℚ (Fin m → ℚ))),
        (∀ T ∈ S, T ≠ ⊤) ∧
        ∀ x : Fin m → ℤ, x ≠ 0 →
          |∏ i : Fin m, L i (fun j => (x j : ℝ))| <
            (vecHeight x : ℝ) ^ (-ε) →
          ∃ T ∈ S, (fun j => (x j : ℚ)) ∈ T := by
  intro m hm L hL_indep hL_alg ε hε
  have hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j) :=
    isAlgebraic_normalizedLinearFormMatrix (by omega) hL_indep hL_alg
  exact schmidt_subspace_theorem_of_finite_dual_normals m hm L hL_indep ε hε
    (h_norm_dual m hm L hL_indep hM_alg)

/-- **Conditional Linear-Form Theorem (general `m ≥ 1`)**:
composes `schmidt_subspace_theorem_of_normalized_dual_normals` with
`SubspaceReduction.schmidt_linear_form_of_subspace_theorem`. -/
theorem schmidt_linear_form_of_normalized_dual_normals
    (h_norm_dual : ∀ (m : ℕ), 2 ≤ m →
      ∀ (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ),
        LinearIndependent ℝ L →
        (∀ i j : Fin m, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j)) →
        ∀ (c : Fin m → ℝ), (∑ i : Fin m, c i = 0) →
          ∀ (δ : ℝ), 0 < δ →
          ∃ (W : Finset (Fin m → ℤ)) (H1 : ℕ),
            (∀ w ∈ W, w ≠ 0) ∧
            ∀ x : Fin m → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
              (∀ i : Fin m, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
              ∃ w ∈ W, dotProduct x w = 0) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (α : Fin m → ℝ),
      (∀ i, IsAlgebraic ℚ (α i)) → LinearIndependent ℚ α →
      ∀ (ε : ℝ), 0 < ε →
      {x : Fin m → ℤ | x ≠ 0 ∧
        |∑ i, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-((m : ℝ) - 1) - ε)}.Finite :=
  schmidt_linear_form_of_subspace_theorem
    (schmidt_subspace_theorem_of_normalized_dual_normals h_norm_dual)

/-- **Conditional Algebraic-Approximation Theorem (exact `CantorAssembly` `hSchmidt` shape)**:
composes `schmidt_linear_form_of_normalized_dual_normals` with
`DefsAndReduction.schmidt_algebraic_approx_of_linear_form`. -/
theorem schmidt_algebraic_approx_of_normalized_dual_normals
    (h_norm_dual : ∀ (m : ℕ), 2 ≤ m →
      ∀ (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ),
        LinearIndependent ℝ L →
        (∀ i j : Fin m, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j)) →
        ∀ (c : Fin m → ℝ), (∑ i : Fin m, c i = 0) →
          ∀ (δ : ℝ), 0 < δ →
          ∃ (W : Finset (Fin m → ℤ)) (H1 : ℕ),
            (∀ w ∈ W, w ≠ 0) ∧
            ∀ x : Fin m → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
              (∀ i : Fin m, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
              ∃ w ∈ W, dotProduct x w = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ (ξ : ℝ), IsAlgebraic ℚ (ξ : ℂ) → n < (minpoly ℚ (ξ : ℂ)).natDegree →
      ∀ ε : ℝ, 0 < ε →
        {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧
          ‖(ξ : ℂ) - α‖ < (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε)}.Finite := by
  intro ξ hξ_alg hξ_deg ε hε
  exact schmidt_algebraic_approx_of_linear_form
    (schmidt_linear_form_of_normalized_dual_normals h_norm_dual)
    n hn ξ hξ_alg hξ_deg ε hε

/-! ### 2. Unconditional `m = 2` / `n = 1` theorems from Roth's Theorem -/

/-- Helper: for any `α : Fin 2 → ℝ` with `α 0 ≠ 0`, the set of solutions `x ∈ ℤ²` with
`|x 1| < Q` and `|x 0 * α 0 + x 1 * α 1| ≤ 1` is finite. -/
private lemma finite_dim2_bounded_second (α : Fin 2 → ℝ) (hα0 : α 0 ≠ 0) (Q : ℕ) :
    {x : Fin 2 → ℤ | (x 1).natAbs < Q ∧ |∑ i : Fin 2, (x i : ℝ) * α i| ≤ 1}.Finite := by
  let M0 : ℕ := max Q (⌈(|α 1| * (Q : ℝ) + 1) / |α 0|⌉₊ + 1)
  have hbox_fin : ({x : Fin 2 → ℤ | ∀ i : Fin 2, -(M0 : ℤ) ≤ x i ∧ x i ≤ (M0 : ℤ)}).Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (-(M0 : ℤ)) (M0 : ℤ))
      fun _ => Set.finite_Icc _ _).subset ?_
    intro x hx i _
    exact hx i
  refine hbox_fin.subset ?_
  intro x ⟨hx1_lt, hx_le1⟩
  have hsum_eq : (x 0 : ℝ) * α 0 + (x 1 : ℝ) * α 1 = ∑ i : Fin 2, (x i : ℝ) * α i :=
    (Fin.sum_univ_two (fun i : Fin 2 => (x i : ℝ) * α i)).symm
  have hx0_bd : |(x 0 : ℝ)| ≤ (M0 : ℝ) := by
    have h1 : |(x 0 : ℝ) * α 0| ≤ |(x 1 : ℝ) * α 1| + 1 := by
      have htri := abs_add_le ((x 0 : ℝ) * α 0 + (x 1 : ℝ) * α 1) (-(x 1 : ℝ) * α 1)
      have heq : ((x 0 : ℝ) * α 0 + (x 1 : ℝ) * α 1) + -(x 1 : ℝ) * α 1 = (x 0 : ℝ) * α 0 := by ring
      rw [heq, neg_mul, abs_neg] at htri
      linarith [hsum_eq.symm ▸ hx_le1]
    rw [abs_mul, abs_mul] at h1
    have hx1_r : |(x 1 : ℝ)| ≤ (Q : ℝ) := by
      rw [abs_intCast_eq_natAbs]; exact_mod_cast hx1_lt.le
    have h2 : |(x 0 : ℝ)| * |α 0| ≤ |α 1| * (Q : ℝ) + 1 := by nlinarith [abs_nonneg (α 1)]
    have hdiv : |(x 0 : ℝ)| ≤ (|α 1| * (Q : ℝ) + 1) / |α 0| :=
      (le_div_iff₀ (abs_pos.mpr hα0)).mpr h2
    have hceil : (|α 1| * (Q : ℝ) + 1) / |α 0| ≤ (M0 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right _ _)))
    exact hdiv.trans hceil
  intro i; fin_cases i
  · have := abs_le.mp hx0_bd
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · have hx1_le : |(x 1 : ℝ)| ≤ (M0 : ℝ) := by
      rw [abs_intCast_eq_natAbs]
      exact_mod_cast (hx1_lt.le.trans (le_max_left _ _))
    have := abs_le.mp hx1_le
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩


/-- **Unconditional `m = 2` linear-form theorem** (direct corollary of
`roth_theorem_unconditional`). For any two `ℚ`-linearly independent `ℚ`-algebraic
reals `α 0, α 1` and any `ε > 0`, only finitely many nonzero `x ∈ ℤ²` satisfy
`|x 0 * α 0 + x 1 * α 1| < (vecHeight x) ^ (-1 - ε)`. -/
theorem schmidt_linear_form_dim2 (α : Fin 2 → ℝ)
    (hα_alg : ∀ i, IsAlgebraic ℚ (α i))
    (hα_li : LinearIndependent ℚ α)
    {ε : ℝ} (hε : 0 < ε) :
    {x : Fin 2 → ℤ | x ≠ 0 ∧
      |∑ i : Fin 2, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-1 - ε)}.Finite := by
  have hα0_ne : α 0 ≠ 0 := hα_li.ne_zero 0
  have hα1_ne : α 1 ≠ 0 := hα_li.ne_zero 1
  let β : ℝ := -α 1 / α 0
  have hβ_alg : IsAlgebraic ℚ β := by
    have : β = -(α 1) * (α 0)⁻¹ := by dsimp [β]; ring
    rw [this]; exact (hα_alg 1).neg.mul (hα_alg 0).inv
  have hβ_irr : Irrational β := by
    intro ⟨q, hq⟩
    have hrel : (q : ℝ) * α 0 + α 1 = 0 := by
      have := congrArg (· * α 0) (hq : (q : ℝ) = -α 1 / α 0)
      rw [div_mul_cancel₀ _ hα0_ne] at this
      linarith
    have hcomb : ∑ i : Fin 2, (if i = 0 then q else (1 : ℚ)) • α i = 0 := by
      rw [Fin.sum_univ_two]
      simp [Rat.smul_def, hrel]
    have hzero := Fintype.linearIndependent_iff.mp hα_li (fun i => if i = 0 then q else (1 : ℚ)) hcomb 1
    simp at hzero
  have hfin_roth := roth_theorem_unconditional hβ_alg hβ_irr (ε := ε / 2) (by linarith)
  let G0 : ℕ := max 2 (⌈(1 / |α 0|) ^ (1 / (2 + ε))⌉₊ + 1)
  let Q1 : ℕ := max 2 (⌈(1 / |α 0|) ^ (2 / ε)⌉₊ + 1)
  -- Piece 1: small `|x 1| < G0 * Q1`
  have hP1 : {x : Fin 2 → ℤ | x ≠ 0 ∧ (x 1).natAbs < G0 * Q1 ∧
      |∑ i : Fin 2, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-1 - ε)}.Finite := by
    refine (finite_dim2_bounded_second α hα0_ne (G0 * Q1)).subset ?_
    intro x ⟨hx_ne, hx1_lt, hx_lt⟩
    refine ⟨hx1_lt, ?_⟩
    have hH_ge1 : (1 : ℝ) ≤ (vecHeight x : ℝ) := by
      have hpos : 0 < vecHeight x := by
        by_contra h0; push Not at h0
        apply hx_ne; ext i
        have hi : (x i).natAbs ≤ vecHeight x :=
          Finset.le_sup (f := fun j : Fin 2 => (x j).natAbs) (Finset.mem_univ i)
        have hzero : (x i).natAbs = 0 := Nat.eq_zero_of_le_zero (hi.trans h0)
        exact Int.natAbs_eq_zero.mp hzero
      exact_mod_cast hpos
    exact hx_lt.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hH_ge1 (by linarith))
  -- Piece 2: `q = 1` with `|β - a| < 1`
  let A_int : Set ℤ := Set.Icc (⌊β⌋ - 1) (⌈β⌉ + 1)
  have hP2 : (⋃ a ∈ A_int,
      {x : Fin 2 → ℤ | x ≠ 0 ∧ x 1 ≠ 0 ∧
        (x 0 : ℝ) / (x 1 : ℝ) = (a : ℝ) / ((1 : ℕ) : ℝ) ∧
        |∑ i : Fin 2, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-1 - ε)}).Finite := by
    refine (Set.finite_Icc (⌊β⌋ - 1) (⌈β⌉ + 1)).biUnion fun a _ => ?_
    let d : ℝ := |β - (a : ℝ)|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr fun heq => hβ_irr ⟨a, by simpa using heq.symm⟩)
    let Q : ℕ := ⌈((1 : ℝ) / (|α 0| * d)) ^ (1 / (2 + ε))⌉₊ + 1
    refine (finite_dim2_bounded_second α hα0_ne Q).subset ?_
    intro x ⟨_, hx1_ne, hrat, hlt⟩
    have hx1_r_ne : (x 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx1_ne
    have hqraw_pos : (0 : ℝ) < ((x 1).natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hx1_ne)
    have hqraw_le_H : ((x 1).natAbs : ℝ) ≤ (vecHeight x : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun j : Fin 2 => (x j).natAbs) (Finset.mem_univ (1 : Fin 2)))
    have hsum_eq : |∑ i : Fin 2, (x i : ℝ) * α i| = |α 0| * d * ((x 1).natAbs : ℝ) := by
      rw [Fin.sum_univ_two]
      have h1 : (x 0 : ℝ) * α 0 + (x 1 : ℝ) * α 1 =
          -(α 0 * (x 1 : ℝ)) * (β - (x 0 : ℝ) / (x 1 : ℝ)) := by
        dsimp only [β]; field_simp [hα0_ne, hx1_r_ne]; ring
      rw [h1, hrat, Nat.cast_one, div_one, abs_mul, abs_neg, abs_mul, abs_intCast_eq_natAbs]
      dsimp only [d]; ring
    have hpow_le : (vecHeight x : ℝ) ^ (-1 - ε) ≤ ((x 1).natAbs : ℝ) ^ (-1 - ε) :=
      Real.rpow_le_rpow_of_nonpos hqraw_pos hqraw_le_H (by linarith)
    have hineq : |α 0| * d * ((x 1).natAbs : ℝ) < ((x 1).natAbs : ℝ) ^ (-1 - ε) :=
      (hsum_eq ▸ hlt).trans_le hpow_le
    have hpow_lt : ((x 1).natAbs : ℝ) ^ (2 + ε) < 1 / (|α 0| * d) := by
      have h1 : ((x 1).natAbs : ℝ) ^ (2 + ε) =
          ((x 1).natAbs : ℝ) * ((x 1).natAbs : ℝ) ^ (1 + ε) := by
        conv_lhs => rw [show (2 + ε : ℝ) = 1 + (1 + ε) by ring]
        rw [Real.rpow_add hqraw_pos, Real.rpow_one]
      have h2 : ((x 1).natAbs : ℝ) ^ (-1 - ε) * ((x 1).natAbs : ℝ) ^ (1 + ε) = 1 := by
        rw [← Real.rpow_add hqraw_pos, show (-1 - ε) + (1 + ε) = (0 : ℝ) by ring, Real.rpow_zero]
      have hmul := mul_lt_mul_of_pos_right hineq (Real.rpow_pos_of_pos hqraw_pos (1 + ε))
      rw [h2] at hmul
      rw [lt_div_iff₀ (by positivity : 0 < |α 0| * d), mul_comm, h1]
      linarith
    have hle_Q : ((x 1).natAbs : ℝ) < (Q : ℝ) := by
      have h1 : ((x 1).natAbs : ℝ) < (1 / (|α 0| * d)) ^ (1 / (2 + ε)) := by
        have hr := Real.rpow_lt_rpow (by positivity) hpow_lt (show (0 : ℝ) < 1 / (2 + ε) by positivity)
        rw [← Real.rpow_mul hqraw_pos.le] at hr
        have hc : (2 + ε) * (1 / (2 + ε)) = (1 : ℝ) := by field_simp [show (2 + ε : ℝ) ≠ 0 by linarith]
        rwa [hc, Real.rpow_one] at hr
      calc ((x 1).natAbs : ℝ) < (1 / (|α 0| * d)) ^ (1 / (2 + ε)) := h1
        _ ≤ (⌈(1 / (|α 0| * d)) ^ (1 / (2 + ε))⌉₊ : ℝ) := Nat.le_ceil _
        _ < (Q : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    have hH_ge1 : (1 : ℝ) ≤ (vecHeight x : ℝ) := by
      have hpos : 0 < vecHeight x :=
        lt_of_lt_of_le (Int.natAbs_pos.mpr hx1_ne)
          (Finset.le_sup (f := fun j : Fin 2 => (x j).natAbs) (Finset.mem_univ (1 : Fin 2)))
      exact_mod_cast hpos
    exact ⟨by exact_mod_cast hle_Q, hlt.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hH_ge1 (by linarith))⟩
  -- Piece 3: `(a, q) ∈ S_roth`
  let S_roth : Set (ℤ × ℕ) := {pq | 2 ≤ pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
    |β - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-2 - ε / 2)}
  have hP3 : (⋃ pq ∈ S_roth,
      {x : Fin 2 → ℤ | x ≠ 0 ∧ x 1 ≠ 0 ∧
        (x 0 : ℝ) / (x 1 : ℝ) = (pq.1 : ℝ) / (pq.2 : ℝ) ∧
        |∑ i : Fin 2, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-1 - ε)}).Finite := by
    refine hfin_roth.biUnion fun pq _ => ?_
    let d : ℝ := |β - (pq.1 : ℝ) / (pq.2 : ℝ)|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr fun heq =>
      hβ_irr ⟨(pq.1 : ℚ) / (pq.2 : ℚ), by push_cast; exact heq.symm⟩)
    let Q : ℕ := ⌈((1 : ℝ) / (|α 0| * d)) ^ (1 / (2 + ε))⌉₊ + 1
    refine (finite_dim2_bounded_second α hα0_ne Q).subset ?_
    intro x ⟨_, hx1_ne, hrat, hlt⟩
    have hx1_r_ne : (x 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx1_ne
    have hqraw_pos : (0 : ℝ) < ((x 1).natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hx1_ne)
    have hqraw_le_H : ((x 1).natAbs : ℝ) ≤ (vecHeight x : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun j : Fin 2 => (x j).natAbs) (Finset.mem_univ (1 : Fin 2)))
    have hsum_eq : |∑ i : Fin 2, (x i : ℝ) * α i| = |α 0| * d * ((x 1).natAbs : ℝ) := by
      rw [Fin.sum_univ_two]
      have h1 : (x 0 : ℝ) * α 0 + (x 1 : ℝ) * α 1 =
          -(α 0 * (x 1 : ℝ)) * (β - (x 0 : ℝ) / (x 1 : ℝ)) := by
        dsimp only [β]; field_simp [hα0_ne, hx1_r_ne]; ring
      rw [h1, hrat, abs_mul, abs_neg, abs_mul, abs_intCast_eq_natAbs]
      dsimp only [d]; ring
    have hpow_le : (vecHeight x : ℝ) ^ (-1 - ε) ≤ ((x 1).natAbs : ℝ) ^ (-1 - ε) :=
      Real.rpow_le_rpow_of_nonpos hqraw_pos hqraw_le_H (by linarith)
    have hineq : |α 0| * d * ((x 1).natAbs : ℝ) < ((x 1).natAbs : ℝ) ^ (-1 - ε) :=
      (hsum_eq ▸ hlt).trans_le hpow_le
    have hpow_lt : ((x 1).natAbs : ℝ) ^ (2 + ε) < 1 / (|α 0| * d) := by
      have h1 : ((x 1).natAbs : ℝ) ^ (2 + ε) =
          ((x 1).natAbs : ℝ) * ((x 1).natAbs : ℝ) ^ (1 + ε) := by
        conv_lhs => rw [show (2 + ε : ℝ) = 1 + (1 + ε) by ring]
        rw [Real.rpow_add hqraw_pos, Real.rpow_one]
      have h2 : ((x 1).natAbs : ℝ) ^ (-1 - ε) * ((x 1).natAbs : ℝ) ^ (1 + ε) = 1 := by
        rw [← Real.rpow_add hqraw_pos, show (-1 - ε) + (1 + ε) = (0 : ℝ) by ring, Real.rpow_zero]
      have hmul := mul_lt_mul_of_pos_right hineq (Real.rpow_pos_of_pos hqraw_pos (1 + ε))
      rw [h2] at hmul
      rw [lt_div_iff₀ (by positivity : 0 < |α 0| * d), mul_comm, h1]
      linarith
    have hle_Q : ((x 1).natAbs : ℝ) < (Q : ℝ) := by
      have h1 : ((x 1).natAbs : ℝ) < (1 / (|α 0| * d)) ^ (1 / (2 + ε)) := by
        have hr := Real.rpow_lt_rpow (by positivity) hpow_lt (show (0 : ℝ) < 1 / (2 + ε) by positivity)
        rw [← Real.rpow_mul hqraw_pos.le] at hr
        have hc : (2 + ε) * (1 / (2 + ε)) = (1 : ℝ) := by field_simp [show (2 + ε : ℝ) ≠ 0 by linarith]
        rwa [hc, Real.rpow_one] at hr
      calc ((x 1).natAbs : ℝ) < (1 / (|α 0| * d)) ^ (1 / (2 + ε)) := h1
        _ ≤ (⌈(1 / (|α 0| * d)) ^ (1 / (2 + ε))⌉₊ : ℝ) := Nat.le_ceil _
        _ < (Q : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    have hH_ge1 : (1 : ℝ) ≤ (vecHeight x : ℝ) := by
      have hpos : 0 < vecHeight x :=
        lt_of_lt_of_le (Int.natAbs_pos.mpr hx1_ne)
          (Finset.le_sup (f := fun j : Fin 2 => (x j).natAbs) (Finset.mem_univ (1 : Fin 2)))
      exact_mod_cast hpos
    exact ⟨by exact_mod_cast hle_Q, hlt.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hH_ge1 (by linarith))⟩
  refine ((hP1.union hP2).union hP3).subset ?_
  intro x ⟨hx_ne, hx_lt⟩
  by_cases hsmall : (x 1).natAbs < G0 * Q1
  · left; left; exact ⟨hx_ne, hsmall, hx_lt⟩
  · push Not at hsmall
    have hx1_ne : x 1 ≠ 0 := by
      intro h0
      have h1 : 2 ≤ G0 := le_max_left _ _
      have h2 : 2 ≤ Q1 := le_max_left _ _
      have hpos : 0 < G0 * Q1 := Nat.mul_pos (by omega) (by omega)
      simp [h0] at hsmall; omega
    set q_raw : ℕ := (x 1).natAbs
    set p_raw : ℤ := if 0 ≤ x 1 then x 0 else -x 0
    set g : ℕ := Int.gcd p_raw q_raw
    have hq_raw_pos : 0 < q_raw := Int.natAbs_pos.mpr hx1_ne
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 => by
      have := Int.gcd_eq_zero_iff.mp hg0
      exact hq_raw_pos.ne' (by exact_mod_cast this.2)
    have hg_dvd_q : g ∣ q_raw := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right p_raw q_raw)
    set a : ℤ := p_raw / (g : ℤ)
    set q : ℕ := q_raw / g
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hq_raw_pos hg_dvd_q) hg_pos
    have hgcd_aq : Int.gcd a q = 1 := by
      have h := Int.gcd_div_gcd_div_gcd (i := p_raw) (j := (q_raw : ℤ)) (by exact_mod_cast hg_pos)
      simpa [a, q, g, Int.natCast_ediv] using h
    have hq_mul : q_raw = g * q := (Nat.mul_div_cancel' hg_dvd_q).symm
    have ha_mul : (g : ℤ) * a = p_raw :=
      Int.mul_ediv_cancel' (Int.gcd_dvd_left p_raw q_raw)
    have hfrac_eq : (x 0 : ℝ) / (x 1 : ℝ) = (a : ℝ) / (q : ℝ) := by
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have h1 : (p_raw : ℝ) / (q_raw : ℝ) = (a : ℝ) / (q : ℝ) := by
        have hp_r : (p_raw : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha_mul.symm
        have hq_r : (q_raw : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq_mul
        rw [hp_r, hq_r]; field_simp [hg_ne, hq_ne]
      rw [← h1]
      dsimp only [p_raw, q_raw]
      by_cases hx1_nn : 0 ≤ x 1
      · rw [ite_eq_left hx1_nn]
        have : ((x 1).natAbs : ℝ) = (x 1 : ℝ) := by
          rw [← abs_intCast_eq_natAbs, abs_of_nonneg (show (0 : ℝ) ≤ (x 1 : ℝ) by exact_mod_cast hx1_nn)]
        rw [this]
      · rw [ite_eq_right hx1_nn]; push Not at hx1_nn
        have : ((x 1).natAbs : ℝ) = -(x 1 : ℝ) := by
          rw [← abs_intCast_eq_natAbs, abs_of_neg (Int.cast_lt_zero.mpr hx1_nn)]
        rw [this, Int.cast_neg, neg_div_neg_eq]
    have hβ_diff : |β - (a : ℝ) / (q : ℝ)| < (1 / |α 0|) * (q_raw : ℝ) ^ (-2 - ε) := by
      have hx1_r_ne : (x 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx1_ne
      have hqraw_pos : (0 : ℝ) < (q_raw : ℝ) := Nat.cast_pos.mpr hq_raw_pos
      have hqraw_le_H : (q_raw : ℝ) ≤ (vecHeight x : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := fun j : Fin 2 => (x j).natAbs) (Finset.mem_univ (1 : Fin 2)))
      have hdiff_eq : |β - (a : ℝ) / (q : ℝ)| =
          |∑ i : Fin 2, (x i : ℝ) * α i| / (|α 0| * (q_raw : ℝ)) := by
        rw [← hfrac_eq, Fin.sum_univ_two]
        have h : β - (x 0 : ℝ) / (x 1 : ℝ) =
            -((x 0 : ℝ) * α 0 + (x 1 : ℝ) * α 1) / (α 0 * (x 1 : ℝ)) := by
          dsimp only [β]; field_simp [hα0_ne, hx1_r_ne]; ring
        rw [h, abs_div, abs_neg, abs_mul, abs_intCast_eq_natAbs]
      rw [hdiff_eq]
      have hpow_le : (vecHeight x : ℝ) ^ (-1 - ε) ≤ (q_raw : ℝ) ^ (-1 - ε) :=
        Real.rpow_le_rpow_of_nonpos hqraw_pos hqraw_le_H (by linarith)
      calc |∑ i : Fin 2, (x i : ℝ) * α i| / (|α 0| * (q_raw : ℝ))
          < (q_raw : ℝ) ^ (-1 - ε) / (|α 0| * (q_raw : ℝ)) :=
            div_lt_div_of_pos_right (hx_lt.trans_le hpow_le) (by positivity)
        _ = (1 / |α 0|) * ((q_raw : ℝ) ^ (-1 - ε) * (q_raw : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [(abs_pos.mpr hα0_ne).ne', hqraw_pos.ne']
        _ = (1 / |α 0|) * (q_raw : ℝ) ^ (-2 - ε) := by
            rw [← Real.rpow_add hqraw_pos]; congr 2; ring
    have hg_or_q : G0 ≤ g ∨ Q1 ≤ q := by
      by_contra h; push Not at h
      have : g * q < G0 * Q1 := Nat.mul_lt_mul_of_lt_of_lt h.1 h.2
      omega
    by_cases hq1 : q = 1
    · left; right
      have hg_ge : G0 ≤ g := by
        rcases hg_or_q with hg | hq'
        · exact hg
        · have : 2 ≤ Q1 := le_max_left _ _; omega
      have hG0_pow : 1 / |α 0| ≤ (g : ℝ) ^ (2 + ε) := by
        have h1 : (1 / |α 0|) ^ (1 / (2 + ε)) ≤ (g : ℝ) := by
          calc (1 / |α 0|) ^ (1 / (2 + ε))
              ≤ (⌈(1 / |α 0|) ^ (1 / (2 + ε))⌉₊ : ℝ) := Nat.le_ceil _
            _ ≤ (G0 : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right _ _))
            _ ≤ (g : ℝ) := by exact_mod_cast hg_ge
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 2 + ε by linarith)
        rw [← Real.rpow_mul (by positivity)] at h2
        have hc : (1 / (2 + ε)) * (2 + ε) = (1 : ℝ) := by field_simp [show (2 + ε : ℝ) ≠ 0 by linarith]
        rwa [hc, Real.rpow_one] at h2
      have hdist1 : |β - (a : ℝ)| < 1 := by
        have hqraw_eq : q_raw = g := by rw [hq_mul, hq1, mul_one]
        have hlt1 : |β - (a : ℝ)| < (1 / |α 0|) * (g : ℝ) ^ (-2 - ε) := by
          simpa [hq1, hqraw_eq] using hβ_diff
        have hle1 : (1 / |α 0|) * (g : ℝ) ^ (-2 - ε) ≤ 1 := by
          have hg_pos_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
          calc (1 / |α 0|) * (g : ℝ) ^ (-2 - ε)
              ≤ (g : ℝ) ^ (2 + ε) * (g : ℝ) ^ (-2 - ε) :=
                mul_le_mul_of_nonneg_right hG0_pow (by positivity)
            _ = (g : ℝ) ^ (0 : ℝ) := by
                rw [← Real.rpow_add hg_pos_r]; congr 1; ring
            _ = 1 := Real.rpow_zero _
        exact hlt1.trans_le hle1
      have ha_mem : a ∈ A_int := by
        have ⟨hl, hu⟩ := abs_lt.mp hdist1
        refine ⟨?_, ?_⟩
        · have : ((⌊β⌋ - 1 : ℤ) : ℝ) < (a : ℝ) := by
            push_cast; linarith [Int.floor_le β]
          exact_mod_cast this.le
        · have : (a : ℝ) < ((⌈β⌉ + 1 : ℤ) : ℝ) := by
            push_cast; linarith [Int.le_ceil β]
          exact_mod_cast this.le
      exact Set.mem_iUnion₂.mpr ⟨a, ha_mem, hx_ne, hx1_ne, by simpa [hq1] using hfrac_eq, hx_lt⟩
    · right
      have hq_ge2 : 2 ≤ q := by omega
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hg_pos_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
      have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      have hcoef_le1 : (1 / |α 0|) * (g : ℝ) ^ (-2 - ε) * (q : ℝ) ^ (-(ε / 2)) ≤ 1 := by
        rcases hg_or_q with hg_ge | hq_ge
        · have hG0_pow : 1 / |α 0| ≤ (g : ℝ) ^ (2 + ε) := by
            have h1 : (1 / |α 0|) ^ (1 / (2 + ε)) ≤ (g : ℝ) := by
              calc (1 / |α 0|) ^ (1 / (2 + ε))
                  ≤ (⌈(1 / |α 0|) ^ (1 / (2 + ε))⌉₊ : ℝ) := Nat.le_ceil _
                _ ≤ (G0 : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right _ _))
                _ ≤ (g : ℝ) := by exact_mod_cast hg_ge
            have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 2 + ε by linarith)
            rw [← Real.rpow_mul (by positivity)] at h2
            have hc : (1 / (2 + ε)) * (2 + ε) = (1 : ℝ) := by
              field_simp [show (2 + ε : ℝ) ≠ 0 by linarith]
            rwa [hc, Real.rpow_one] at h2
          have h1 : (1 / |α 0|) * (g : ℝ) ^ (-2 - ε) ≤ 1 := by
            calc (1 / |α 0|) * (g : ℝ) ^ (-2 - ε)
                ≤ (g : ℝ) ^ (2 + ε) * (g : ℝ) ^ (-2 - ε) :=
                  mul_le_mul_of_nonneg_right hG0_pow (by positivity)
              _ = 1 := by rw [← Real.rpow_add hg_pos_r, show (2 + ε) + (-2 - ε) = (0 : ℝ) by ring, Real.rpow_zero]
          have h2 : (q : ℝ) ^ (-(ε / 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith)
          exact (mul_le_of_le_one_right (by positivity) h2).trans h1
        · have hQ1_pow : 1 / |α 0| ≤ (q : ℝ) ^ (ε / 2) := by
            have h1 : (1 / |α 0|) ^ (2 / ε) ≤ (q : ℝ) := by
              calc (1 / |α 0|) ^ (2 / ε)
                  ≤ (⌈(1 / |α 0|) ^ (2 / ε)⌉₊ : ℝ) := Nat.le_ceil _
                _ ≤ (Q1 : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right _ _))
                _ ≤ (q : ℝ) := by exact_mod_cast hq_ge
            have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 2 by linarith)
            rw [← Real.rpow_mul (by positivity)] at h2
            have hc : (2 / ε) * (ε / 2) = (1 : ℝ) := by field_simp [hε.ne']
            rwa [hc, Real.rpow_one] at h2
          have h1 : (1 / |α 0|) * (q : ℝ) ^ (-(ε / 2)) ≤ 1 := by
            calc (1 / |α 0|) * (q : ℝ) ^ (-(ε / 2))
                ≤ (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (-(ε / 2)) :=
                  mul_le_mul_of_nonneg_right hQ1_pow (by positivity)
              _ = 1 := by rw [← Real.rpow_add hq_pos_r, show ε / 2 + -(ε / 2) = (0 : ℝ) by ring, Real.rpow_zero]
          have h2 : (g : ℝ) ^ (-2 - ε) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hg_ge1 (by linarith)
          have hre : (1 / |α 0|) * (g : ℝ) ^ (-2 - ε) * (q : ℝ) ^ (-(ε / 2)) =
              ((1 / |α 0|) * (q : ℝ) ^ (-(ε / 2))) * (g : ℝ) ^ (-2 - ε) := by ring
          rw [hre]
          exact (mul_le_of_le_one_right (by positivity) h2).trans h1
      have hroth_mem : (a, q) ∈ S_roth := by
        refine ⟨hq_ge2, hgcd_aq, hβ_diff.trans_le ?_⟩
        have hmul_r : (q_raw : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq_mul
        rw [hmul_r, Real.mul_rpow hg_pos_r.le hq_pos_r.le]
        have hsplit_q : (q : ℝ) ^ (-2 - ε) = (q : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-2 - ε / 2) := by
          rw [← Real.rpow_add hq_pos_r]; congr 1; ring
        rw [hsplit_q]
        have heq : (1 / |α 0|) * ((g : ℝ) ^ (-2 - ε) * ((q : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-2 - ε / 2))) =
            ((1 / |α 0|) * (g : ℝ) ^ (-2 - ε) * (q : ℝ) ^ (-(ε / 2))) * (q : ℝ) ^ (-2 - ε / 2) := by ring
        rw [heq]
        exact mul_le_of_le_one_left (by positivity) hcoef_le1
      exact Set.mem_iUnion₂.mpr ⟨(a, q), hroth_mem, hx_ne, hx1_ne, hfrac_eq, hx_lt⟩

/-- **Unconditional Roth's algebraic-approximation theorem (`n = 1`)**:
exact `n = 1` specialization of the `hSchmidt` hypothesis of
`ExactOrderAlgebraic.theorem_1_2_of_pillars` in `CantorAssembly.lean`. -/
theorem roth_approx_of_deg_gt_one :
    ∀ (ξ : ℝ), IsAlgebraic ℚ (ξ : ℂ) → 1 < (minpoly ℚ (ξ : ℂ)).natDegree →
      ∀ ε : ℝ, 0 < ε →
        {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ 1 ∧
          ‖(ξ : ℂ) - α‖ < (naiveHeight α : ℝ) ^ (-2 - ε)}.Finite := by
  classical
  intro ξ hξ_alg hξ_deg ε hε
  have hξ_real_alg : IsAlgebraic ℚ ξ := by
    obtain ⟨p, hp0, hp⟩ := hξ_alg
    refine ⟨p, hp0, ?_⟩
    have h1 : (Polynomial.aeval (ξ : ℂ) p) = ((Polynomial.aeval ξ p : ℝ) : ℂ) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rw [h1] at hp
    exact_mod_cast hp
  have hξ_irr : Irrational ξ := by
    intro ⟨q, hq⟩
    have hC : (ξ : ℂ) = algebraMap ℚ ℂ q := by simp [← hq]
    have hdeg1 : (minpoly ℚ (ξ : ℂ)).natDegree ≤ 1 := by
      have hdvd : minpoly ℚ (ξ : ℂ) ∣ Polynomial.X - Polynomial.C q :=
        minpoly.dvd ℚ (ξ : ℂ) (by simp [hC])
      have hne : Polynomial.X - Polynomial.C q ≠ 0 := Polynomial.X_sub_C_ne_zero q
      exact (Polynomial.natDegree_le_of_dvd hdvd hne).trans (by simp)
    omega
  have hfin_roth := roth_theorem_unconditional hξ_real_alg hξ_irr hε
  -- Any degree-≤1 algebraic `α : ℂ` is rational
  have hrat_of_deg1 : ∀ α : ℂ, IsAlgebraic ℚ α → (minpoly ℚ α).natDegree ≤ 1 →
      ∃ q : ℚ, (q : ℂ) = α := by
    intro α hα_alg hα_deg
    have hdeg1 : (minpoly ℚ α).natDegree = 1 :=
      le_antisymm hα_deg (minpoly.natDegree_pos hα_alg.isIntegral)
    let p := minpoly ℚ α
    have hmonic : p.Monic := minpoly.monic hα_alg.isIntegral
    have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_degree_le_one
        (by rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg1]; simp)
      have hc1 : p.coeff 1 = 1 := by
        have := hmonic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg1] at this
      rw [hc1, map_one, one_mul] at h
      exact h
    refine ⟨-p.coeff 0, ?_⟩
    have hroot : Polynomial.aeval α p = 0 := minpoly.aeval ℚ α
    rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    have hcast : ((-p.coeff 0 : ℚ) : ℂ) = -algebraMap ℚ ℂ (p.coeff 0) := by
      simp [Rat.cast_def, neg_div]
    rw [hcast]; linear_combination -hroot
  -- For any `q : ℚ`, `naiveHeight (q : ℂ) = max q.num.natAbs q.den`
  have hH_rat : ∀ q : ℚ, naiveHeight (q : ℂ) = max q.num.natAbs q.den := by
    intro q
    let P : ℤ[X] := Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num
    have hP_coeff0 : P.coeff 0 = -q.num := by simp [P]
    have hP_coeff1 : P.coeff 1 = (q.den : ℤ) := by
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        Polynomial.coeff_C, one_ne_zero, ↓reduceIte, mul_one, sub_zero]
    have hP_coeff_ge2 : ∀ k, 2 ≤ k → P.coeff k = 0 := by
      intro k hk
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      have h1 : 1 ≠ k := by omega
      have h2 : k ≠ 0 := by omega
      simp [h1, h2]
    have hP_deg : P.natDegree = 1 := by
      have h1 : (Polynomial.C (q.den : ℤ) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ (Nat.cast_ne_zero.mpr q.pos.ne')
      have h2 : (Polynomial.C q.num).natDegree = 0 := Polynomial.natDegree_C _
      have hlt : (Polynomial.C q.num).natDegree < (Polynomial.C (q.den : ℤ) * Polynomial.X).natDegree := by
        rw [h1, h2]; exact zero_lt_one
      have hsub := Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
      exact hsub.trans h1
    have hP_lc : P.leadingCoeff = (q.den : ℤ) := by
      rw [Polynomial.leadingCoeff, hP_deg, hP_coeff1]
    have hP_prim : P.IsPrimitive := by
      intro r hr
      have hdvd0 : r ∣ -q.num := by
        obtain ⟨Q, hQ⟩ := hr
        have := congrArg (fun p => Polynomial.coeff p 0) hQ
        simp only [hP_coeff0, Polynomial.coeff_C_mul] at this
        exact ⟨Q.coeff 0, this⟩
      have hdvd1 : r ∣ (q.den : ℤ) := by
        obtain ⟨Q, hQ⟩ := hr
        have := congrArg (fun p => Polynomial.coeff p 1) hQ
        simp only [hP_coeff1, Polynomial.coeff_C_mul] at this
        exact ⟨Q.coeff 1, this⟩
      have hdvd_g : r.natAbs ∣ Int.gcd q.num q.den :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr (Int.dvd_neg.mp hdvd0))
          (Int.natAbs_dvd_natAbs.mpr hdvd1)
      have hred : Int.gcd q.num q.den = 1 := by simpa [Int.gcd] using q.reduced
      rw [hred] at hdvd_g
      exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hdvd_g)
    have hP_irr : Irreducible P := by
      refine ⟨?_, ?_⟩
      · intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · intro A B hAB
        have hAB_ne : A ≠ 0 ∧ B ≠ 0 := by
          constructor <;> intro h0
          · rw [h0, zero_mul] at hAB; have : P.leadingCoeff = 0 := by simp [hAB]
            rw [hP_lc] at this; exact q.pos.ne' (by exact_mod_cast this)
          · rw [h0, mul_zero] at hAB; have : P.leadingCoeff = 0 := by simp [hAB]
            rw [hP_lc] at this; exact q.pos.ne' (by exact_mod_cast this)
        have hdeg_sum : A.natDegree + B.natDegree = 1 := by
          rw [← Polynomial.natDegree_mul hAB_ne.1 hAB_ne.2, ← hAB, hP_deg]
        rcases (show A.natDegree = 0 ∨ B.natDegree = 0 by omega) with hA0 | hB0
        · left
          have hA_eq : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA0
          have hc_dvd : A.coeff 0 ∣ P.content := by
            rw [Polynomial.dvd_content_iff_C_dvd]
            exact ⟨B, by rw [← hA_eq, hAB]⟩
          rw [Polynomial.isPrimitive_iff_content_eq_one.mp hP_prim] at hc_dvd
          rw [hA_eq]; exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_one hc_dvd)
        · right
          have hB_eq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB0
          have hc_dvd : B.coeff 0 ∣ P.content := by
            rw [Polynomial.dvd_content_iff_C_dvd]
            exact ⟨A, by rw [← hB_eq, mul_comm, hAB]⟩
          rw [Polynomial.isPrimitive_iff_content_eq_one.mp hP_prim] at hc_dvd
          rw [hB_eq]; exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_one hc_dvd)
    have hP_min : IsMinimalIntPoly (q : ℂ) P := by
      refine ⟨hP_prim, hP_irr, ?_, ?_⟩
      · rw [hP_lc]; exact Nat.cast_pos.mpr q.pos
      · rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
        have hden_ne : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        have hcast : (q : ℂ) = (q.num : ℂ) / (q.den : ℂ) := by
          have : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
          exact_mod_cast this
        simp only [eq_intCast, Int.cast_natCast, hcast]; field_simp [hden_ne]; ring
    rw [naiveHeight_eq_polyHeight hP_min]
    unfold polyHeight
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      match k with
      | 0 => rw [hP_coeff0, Int.natAbs_neg]; exact le_max_left _ _
      | 1 => rw [hP_coeff1, Int.natAbs_natCast]; exact le_max_right _ _
      | k + 2 => rw [hP_coeff_ge2 (k + 2) (by omega), Int.natAbs_zero]; exact Nat.zero_le _
    · apply max_le
      · have := natAbs_coeff_le_polyHeight P 0
        unfold polyHeight at this; rwa [hP_coeff0, Int.natAbs_neg] at this
      · have := natAbs_coeff_le_polyHeight P 1
        unfold polyHeight at this; rwa [hP_coeff1, Int.natAbs_natCast] at this
  -- Split into `q.den = 1` (finitely many integers near `ξ`) and `q.den ≥ 2` (Roth's theorem)
  let S_int : Set ℂ := ((Set.Icc (⌊ξ⌋ - 1) (⌈ξ⌉ + 1)).image (fun z : ℤ => (z : ℂ)))
  have hS_int : S_int.Finite := (Set.finite_Icc _ _).image _
  let S_frac : Set ℂ :=
    {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ 1 ∧
      ‖(ξ : ℂ) - α‖ < (naiveHeight α : ℝ) ^ (-2 - ε) ∧
      ∃ q : ℚ, (q : ℂ) = α ∧ 2 ≤ q.den}
  have hS_frac : S_frac.Finite := by
    let f : ℂ → ℤ × ℕ := fun α =>
      if h : ∃ q : ℚ, (q : ℂ) = α then (h.choose.num, h.choose.den) else (0, 0)
    have hf_maps : f '' S_frac ⊆
        {pq : ℤ × ℕ | 2 ≤ pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
          |ξ - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-2 - ε)} := by
      rintro _ ⟨α, ⟨_, _, hlt, q0, hq0_eq, hq0_ge2⟩, rfl⟩
      have hex : ∃ q : ℚ, (q : ℂ) = α := ⟨q0, hq0_eq⟩
      have hch_eq : hex.choose = q0 := by
        have : (hex.choose : ℂ) = (q0 : ℂ) := hex.choose_spec.trans hq0_eq.symm
        exact_mod_cast this
      simp only [f, dite_eq_left hex, hch_eq]
      have hH_eq : naiveHeight α = max q0.num.natAbs q0.den := by
        rw [← hq0_eq]; exact hH_rat q0
      have hq_den_le_H : (q0.den : ℝ) ≤ (naiveHeight α : ℝ) := by
        rw [hH_eq]; exact_mod_cast le_max_right _ _
      have hnorm_eq : ‖(ξ : ℂ) - α‖ = |ξ - (q0.num : ℝ) / (q0.den : ℝ)| := by
        rw [← hq0_eq]
        have hq0_r : (q0 : ℝ) = (q0.num : ℝ) / (q0.den : ℝ) := by
          have : (q0 : ℚ) = (q0.num : ℚ) / (q0.den : ℚ) := (Rat.num_div_den q0).symm
          exact_mod_cast this
        rw [show (q0 : ℂ) = ((q0 : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, hq0_r]
      refine ⟨hq0_ge2, q0.reduced, ?_⟩
      rw [← hnorm_eq]
      exact hlt.trans_le (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr q0.pos) hq_den_le_H (by linarith))
    refine (hfin_roth.subset hf_maps).of_finite_image ?_
    intro α₁ hα₁ α₂ hα₂ hfeq
    have h1 : ∃ q : ℚ, (q : ℂ) = α₁ := ⟨hα₁.2.2.2.choose, hα₁.2.2.2.choose_spec.1⟩
    have h2 : ∃ q : ℚ, (q : ℂ) = α₂ := ⟨hα₂.2.2.2.choose, hα₂.2.2.2.choose_spec.1⟩
    simp only [f, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq] at hfeq
    have hqeq : h1.choose = h2.choose := Rat.ext hfeq.1 hfeq.2
    rw [← h1.choose_spec, ← h2.choose_spec, hqeq]
  refine (hS_int.union hS_frac).subset ?_
  intro α ⟨hα_alg, hα_deg, hlt⟩
  obtain ⟨q, hq_eq⟩ := hrat_of_deg1 α hα_alg hα_deg
  by_cases hq2 : 2 ≤ q.den
  · right; exact ⟨hα_alg, hα_deg, hlt, q, hq_eq, hq2⟩
  · left
    have hd1 : q.den = 1 := by have := q.pos; omega
    have hq_num : (q : ℂ) = (q.num : ℂ) := by
      have : (q : ℚ) = (q.num : ℚ) := by rw [← Rat.num_div_den q, hd1]; simp
      exact_mod_cast this
    have hH_ge1 : (1 : ℝ) ≤ (naiveHeight α : ℝ) := by
      have hH_eq : naiveHeight α = max q.num.natAbs q.den := by
        rw [← hq_eq]; exact hH_rat q
      rw [hH_eq, hd1]; exact_mod_cast le_max_right _ _
    have hdist1 : |ξ - (q.num : ℝ)| < 1 := by
      have h1 : ‖(ξ : ℂ) - α‖ = |ξ - (q.num : ℝ)| := by
        rw [← hq_eq, hq_num, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      rw [← h1]
      exact hlt.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hH_ge1 (by linarith))
    refine ⟨q.num, ?_, by rw [← hq_eq, hq_num]⟩
    have ⟨hl, hu⟩ := abs_lt.mp hdist1
    refine ⟨?_, ?_⟩
    · have : ((⌊ξ⌋ - 1 : ℤ) : ℝ) < (q.num : ℝ) := by push_cast; linarith [Int.floor_le ξ]
      exact_mod_cast this.le
    · have : (q.num : ℝ) < ((⌈ξ⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil ξ]
      exact_mod_cast this.le

end ExactOrderAlgebraic.Schmidt
