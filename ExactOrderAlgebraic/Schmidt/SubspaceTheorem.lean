import ExactOrderAlgebraic.Schmidt.IndexTheorem
import ExactOrderAlgebraic.Schmidt.SubspaceReduction
import ExactOrderAlgebraic.Schmidt.DefsAndReduction
import ExactOrderAlgebraic.Schmidt.SiegelLemma
import ExactOrderAlgebraic.Schmidt.GeometryOfNumbers
import ExactOrderAlgebraic.Schmidt.MinkowskiSecond
import ExactOrderAlgebraic.Schmidt.RothsLemma
import ExactOrderAlgebraic.Schmidt.RothsLemmaFull

/-!
# Geometry-of-Numbers Descent and Reduction for Schmidt's Subspace Theorem
(Schmidt 1980, Ch. VI, §§10–12)

Builds on the prebuilt modules `IndexTheorem`, `GeometryOfNumbers`, `MinkowskiSecond`,
`RothsLemmaFull`, and `SubspaceReduction` to provide:
1. `hyperplaneOf` and `hyperplaneOf_ne_top`: proper rational hyperplane from any nonzero `w : Fin m → ℤ`.
2. `span_line_ne_top` and `finite_union_lines_subspace_cover`: covering any finite set of
   nonzero integer vectors in `ℤ^m` (`m ≥ 2`) by finitely many proper `ℚ`-subspaces.
3. `orth_of_small_dual_pairing`: pairing orthogonality criterion from `one_le_mul_succMin_dual`.
4. `dualMatrix_det`, `dualMatrix_dualMatrix`, and `mahler_dual_first_min_bounds`:
   exact transference bounds relating `succMin (dualMatrix M) A⁻¹ 0` and `(succMin M A ⟨m-1, _⟩)⁻¹`.
5. `exists_rescaled_balanced_minima`: applies `exists_balanced_rescaling` and `davenport_lemma`
   to the normalized parallelepiped `Π(Q, c)`.
6. `schmidt_subspace_theorem_of_finite_dual_normals`: proves the exact `schmidt_subspace_theorem`
   signature (matching `SubspaceReduction.schmidt_linear_form_of_subspace_theorem`) from the
   dual-normal finiteness statement for each grid exponent tuple `c`.
-/

open Matrix
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Proper rational hyperplanes and finite sets of lines -/

/-- The rational hyperplane `{ y ∈ ℚ^m | ∑ j, w_j y_j = 0 }` defined by `w : Fin m → ℤ`. -/
def hyperplaneOf {m : ℕ} (w : Fin m → ℤ) : Submodule ℚ (Fin m → ℚ) where
  carrier := {y | ∑ j : Fin m, (w j : ℚ) * y j = 0}
  add_mem' := by
    intro a b ha hb
    change ∑ j : Fin m, (w j : ℚ) * (a j + b j) = 0
    simp_rw [mul_add, Finset.sum_add_distrib]
    change (∑ j : Fin m, (w j : ℚ) * a j) + (∑ j : Fin m, (w j : ℚ) * b j) = 0
    rw [ha, hb, add_zero]
  zero_mem' := by
    change ∑ j : Fin m, (w j : ℚ) * 0 = 0
    simp
  smul_mem' := by
    intro r a ha
    change ∑ j : Fin m, (w j : ℚ) * (r * a j) = 0
    have h : ∑ j : Fin m, (w j : ℚ) * (r * a j) = r * ∑ j : Fin m, (w j : ℚ) * a j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h, ha, mul_zero]

lemma mem_hyperplaneOf_iff {m : ℕ} (w : Fin m → ℤ) (y : Fin m → ℚ) :
    y ∈ hyperplaneOf w ↔ ∑ j : Fin m, (w j : ℚ) * y j = 0 := Iff.rfl

lemma mem_hyperplaneOf_of_dotProduct_eq_zero {m : ℕ} {w x : Fin m → ℤ}
    (h : dotProduct x w = 0) : (fun j => (x j : ℚ)) ∈ hyperplaneOf w := by
  rw [mem_hyperplaneOf_iff]
  have hq : ((dotProduct x w : ℤ) : ℚ) = 0 := by rw [h, Int.cast_zero]
  simpa [dotProduct, mul_comm] using hq

theorem hyperplaneOf_ne_top {m : ℕ} {w : Fin m → ℤ} (hw : w ≠ 0) :
    hyperplaneOf w ≠ ⊤ := by
  intro htop
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, w j0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  have hmem : (Pi.single j0 (1 : ℚ)) ∈ hyperplaneOf w := htop ▸ Submodule.mem_top
  rw [mem_hyperplaneOf_iff] at hmem
  rw [Finset.sum_eq_single j0] at hmem
  · simp at hmem
    exact hj0 hmem
  · intro j _ hj
    simp [hj]
  · intro h0; exact absurd (Finset.mem_univ j0) h0

/-- In dimension `m ≥ 2`, the 1-dimensional `ℚ`-span of any single vector is proper. -/
theorem span_line_ne_top {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℚ) :
    Submodule.span ℚ {v} ≠ ⊤ := by
  intro htop
  have h1 : Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin m → ℚ))) ≤ 1 := by
    calc Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin m → ℚ)))
        ≤ ({v} : Set (Fin m → ℚ)).toFinset.card := finrank_span_le_card _
      _ = 1 := by simp
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  omega

/-- Any finite set of integer vectors in `ℤ^m` (`m ≥ 2`) is covered by a finite set
of proper `ℚ`-subspaces of `ℚ^m`. -/
theorem finite_union_lines_subspace_cover {m : ℕ} (hm : 2 ≤ m) (F : Finset (Fin m → ℤ)) :
    ∃ (S : Finset (Submodule ℚ (Fin m → ℚ))),
      (∀ T ∈ S, T ≠ ⊤) ∧
      ∀ x ∈ F, ∃ T ∈ S, (fun j => (x j : ℚ)) ∈ T := by
  classical
  let line : (Fin m → ℤ) → Submodule ℚ (Fin m → ℚ) :=
    fun x => Submodule.span ℚ {fun j => (x j : ℚ)}
  refine ⟨F.image line, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT
    exact span_line_ne_top hm _
  · intro x hx
    exact ⟨line x, Finset.mem_image_of_mem line hx, Submodule.subset_span (Set.mem_singleton _)⟩

/-! ### 2. Pairing orthogonality and dual matrix identities -/

/-- If `x ∈ ℤ^m` lies in `λ • Π(M, A)` and `w ∈ ℤ^m` lies in `μ • Π*(M, A)` with
`m * λ * μ < 1`, then `x` and `w` are orthogonal (`dotProduct x w = 0`). -/
theorem orth_of_small_dual_pairing {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) {A : Fin m → ℝ} (hA : ∀ i, 0 < A i)
    {lam mu : ℝ} {x w : Fin m → ℤ}
    (hx : ∀ i, |(M.mulVec (intVecToReal x)) i| ≤ lam * A i)
    (hw : ∀ i, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤ mu * (A i)⁻¹)
    (hsmall : (m : ℝ) * lam * mu < 1) :
    dotProduct x w = 0 := by
  by_contra hne
  have hge := one_le_mul_succMin_dual (isUnit_iff_ne_zero.mpr hdet) hA hne hx hw
  linarith

/-- Determinant of the dual matrix `(M⁻¹)ᵀ`. -/
lemma dualMatrix_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (dualMatrix M).det = (M.det)⁻¹ := by
  unfold dualMatrix
  rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

/-- Involution property of the dual matrix: `dualMatrix (dualMatrix M) = M`. -/
lemma dualMatrix_dualMatrix {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hdet : M.det ≠ 0) :
    dualMatrix (dualMatrix M) = M := by
  unfold dualMatrix
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)]

/-- Combined **Mahler transference bounds** for the first dual minimum `λ_0^*(M*, A⁻¹)`
and the last primal minimum `λ_{m-1}(M, A)`:
`1 ≤ m * λ_{m-1} * λ_0^*` and `λ_{m-1} * λ_0^* ≤ m!`. -/
theorem mahler_dual_first_min_bounds {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) :
    (1 : ℝ) ≤ (m : ℝ) * succMin M A ⟨m - 1, by omega⟩ *
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ ∧
    succMin M A ⟨m - 1, by omega⟩ *
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, hm⟩ ≤ (Nat.factorial m : ℝ) := by
  constructor
  · have h := mahler_lower_bound (isUnit_iff_ne_zero.mpr hdet) hA ⟨m - 1, by omega⟩
    have hidx : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, hm⟩ := by ext; simp
    simpa [hidx] using h
  · have h := mahler_upper_bound hm M hdet A hA ⟨m - 1, by omega⟩
    have hrev : Fin.rev (⟨m - 1, by omega⟩ : Fin m) = ⟨0, hm⟩ := by
      ext; simp only [Fin.rev]; omega
    simpa [hrev] using h

/-! ### 3. Normalized parallelepiped and balanced rescaling -/

/-- The parallelepiped scale vector `A_i = Q ^ (c_i)` has product `1` whenever `∑ c_i = 0`
and `Q > 0`. -/
lemma prod_rpow_eq_one_of_sum_eq_zero {m : ℕ} {Q : ℝ} (hQ : 0 < Q)
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0) :
    ∏ i : Fin m, Q ^ (c i) = 1 := by
  rw [← Real.rpow_sum_of_pos hQ, hc, Real.rpow_zero]

/-- **Balanced rescaling of `Π(Q, c)`**:
given `L` linearly independent (`m > 0`), `c : Fin m → ℝ` with `∑ c_i = 0`, and `Q > 0`,
for the unit-determinant matrix `M' = normalizedLinearFormMatrix L` and `A_i = Q^(c_i)`,
there exist positive scaling factors `ρ : Fin m → ℝ` with `∏ ρ_i = 1` such that
`ρ_k * succMin M' A k ≤ 1` for all `k` and Davenport's inequality holds:
`(∏ k, succMin (diagonal ρ * M') A k) ≤ 1`. -/
theorem exists_rescaled_balanced_minima {m : ℕ} (hm : 0 < m)
    {L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ} (hL : LinearIndependent ℝ L)
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {Q : ℝ} (hQ : 0 < Q) :
    let M' := normalizedLinearFormMatrix L
    let A : Fin m → ℝ := fun i => Q ^ (c i)
    ∃ ρ : Fin m → ℝ, (∀ i, 0 < ρ i) ∧ (∏ i : Fin m, ρ i = 1) ∧
      (∀ k : Fin m, ρ k * succMin M' A k ≤ 1) ∧
      (∏ k : Fin m, succMin (Matrix.diagonal ρ * M') A k) ≤ 1 := by
  intro M' A
  have hM'_abs : |M'.det| = 1 := abs_det_normalizedLinearFormMatrix hm hL
  have hM'_det : M'.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hM'_abs; norm_num at hM'_abs
  have hA_pos : ∀ i : Fin m, 0 < A i := fun i => Real.rpow_pos_of_pos hQ _
  have hA_prod : ∏ i : Fin m, A i = 1 := prod_rpow_eq_one_of_sum_eq_zero hQ hc
  have hlam_pos : ∀ k : Fin m, 0 < succMin M' A k := succMin_pos hM'_det hA_pos
  set P : ℝ := ∏ j : Fin m, succMin M' A j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => hlam_pos j
  have hP_le1 : P ≤ 1 := by
    have := minkowski_second_theorem_parallelepiped hm M' hM'_det A hA_pos
    simpa [P, hA_prod, hM'_abs] using this
  set g : ℝ := P ^ (1 / (m : ℝ))
  have hg_pos : 0 < g := Real.rpow_pos_of_pos hP_pos _
  have hg_le1 : g ≤ 1 := Real.rpow_le_one hP_pos.le hP_le1 (by positivity)
  let ρ : Fin m → ℝ := fun i => (succMin M' A i)⁻¹ * g
  have hρ_pos : ∀ i : Fin m, 0 < ρ i := fun i => mul_pos (inv_pos.mpr (hlam_pos i)) hg_pos
  have hρ_prod : ∏ i : Fin m, ρ i = 1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hg_pow : g ^ m = P := by
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp [one_div, inv_mul_cancel₀ hm_ne]
    rw [hg_pow, inv_mul_cancel₀ hP_pos.ne']
  have hbal : ∀ k : Fin m, ρ k * succMin M' A k ≤ 1 := by
    intro k
    have hmul : ρ k * succMin M' A k = g := by
      dsimp only [ρ]; field_simp [(hlam_pos k).ne']
    rw [hmul]; exact hg_le1
  have hdav := (davenport_lemma hm M' hM'_det A hA_pos ρ hρ_pos hρ_prod).2
  rw [hA_prod, mul_one, hM'_abs] at hdav
  exact ⟨ρ, hρ_pos, hρ_prod, hbal, hdav⟩

/-! ### 4. Reduction of `schmidt_subspace_theorem` to finite dual normals per grid cell -/

/-- **Conditional Schmidt's Subspace Theorem (exact `SubspaceReduction` signature)**:
Given the exponent-grid covering from `IndexTheorem.exists_exponent_grid_cover`,
if for every grid exponent tuple `c : Fin m → ℝ` with `∑ c_i = 0` and every `δ > 0`,
there is a finite set `W_c` of nonzero integer normal vectors `w : Fin m → ℤ` such that
every sufficiently large `x ∈ ℤ^m` with `∀ i, |L i x| ≤ (vecHeight x)^(c_i - δ)` is
orthogonal to some `w ∈ W_c`, then `schmidt_subspace_theorem` holds with the exact
signature expected by `SubspaceReduction.schmidt_linear_form_of_subspace_theorem`. -/
theorem schmidt_subspace_theorem_of_finite_dual_normals
    (m : ℕ) (hm : 2 ≤ m)
    (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (hL_indep : LinearIndependent ℝ L)
    (ε : ℝ) (hε : 0 < ε)
    (h_dual : ∀ (c : Fin m → ℝ), (∑ i : Fin m, c i = 0) →
      ∀ (δ : ℝ), 0 < δ →
      ∃ (W : Finset (Fin m → ℤ)) (H1 : ℕ),
        (∀ w ∈ W, w ≠ 0) ∧
        ∀ x : Fin m → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
          (∀ i : Fin m, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
          ∃ w ∈ W, dotProduct x w = 0) :
    ∃ (S : Finset (Submodule ℚ (Fin m → ℚ))),
      (∀ T ∈ S, T ≠ ⊤) ∧
      ∀ x : Fin m → ℤ, x ≠ 0 →
        |∏ i : Fin m, L i (fun j => (x j : ℝ))| <
          (vecHeight x : ℝ) ^ (-ε) →
        ∃ T ∈ S, (fun j => (x j : ℚ)) ∈ T := by
  classical
  let δ : ℝ := ε / (4 * (m : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨C, H0, hC_sum, hC_cover⟩ := exists_exponent_grid_cover hm L hL_indep hε
  -- For each `c ∈ C`, obtain finite set of nonzero dual normals `W c` and threshold `H1 c`
  let getW : (Fin m → ℝ) → Finset (Fin m → ℤ) := fun c =>
    if hc : ∑ i : Fin m, c i = 0 then (h_dual c hc δ hδ_pos).choose else ∅
  let getH1 : (Fin m → ℝ) → ℕ := fun c =>
    if hc : ∑ i : Fin m, c i = 0 then (h_dual c hc δ hδ_pos).choose_spec.choose else 0
  have hW_ne : ∀ c ∈ C, ∀ w ∈ getW c, w ≠ 0 := by
    intro c hc w hw
    have hsum : ∑ i : Fin m, c i = 0 := hC_sum c hc
    simp only [getW, dite_eq_left hsum] at hw
    exact (h_dual c hsum δ hδ_pos).choose_spec.choose_spec.1 w hw
  have hW_cover : ∀ c ∈ C, ∀ x : Fin m → ℤ, x ≠ 0 → getH1 c ≤ vecHeight x →
      (∀ i : Fin m, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
      ∃ w ∈ getW c, dotProduct x w = 0 := by
    intro c hc x hx hH hx_bd
    have hsum : ∑ i : Fin m, c i = 0 := hC_sum c hc
    simp only [getW, getH1, dite_eq_left hsum] at hH ⊢
    exact (h_dual c hsum δ hδ_pos).choose_spec.choose_spec.2 x hx hH hx_bd
  -- Uniform height threshold `Hmax`
  let Hmax : ℕ := max H0 (C.sup getH1)
  -- Finite box of small-height vectors `vecHeight x < Hmax`
  let smallBox : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(Hmax : ℤ)) (Hmax : ℤ)
  obtain ⟨S_small, hS_small_prop, hS_small_cov⟩ :=
    finite_union_lines_subspace_cover hm smallBox
  -- Finite set of hyperplanes from all `W c`, `c ∈ C`
  let S_hyp : Finset (Submodule ℚ (Fin m → ℚ)) :=
    C.biUnion fun c => (getW c).image hyperplaneOf
  refine ⟨S_small ∪ S_hyp, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_union.mp hT with h1 | h2
    · exact hS_small_prop T h1
    · obtain ⟨c, hc, hTc⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hTc
      exact hyperplaneOf_ne_top (hW_ne c hc w hw)
  · intro x hx_ne hprod
    by_cases hlt : vecHeight x < Hmax
    · have hmem : x ∈ smallBox := by
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_Icc]
        have := (natAbs_le_vecHeight x j).trans hlt.le
        constructor <;> omega
      obtain ⟨T, hT_mem, hxT⟩ := hS_small_cov x hmem
      exact ⟨T, Finset.mem_union_left _ hT_mem, hxT⟩
    · have hge : Hmax ≤ vecHeight x := le_of_not_gt hlt
      have hH0 : H0 ≤ vecHeight x := (le_max_left _ _).trans hge
      obtain ⟨c, hc_mem, hcx⟩ := hC_cover x hx_ne hH0 hprod
      have hH1 : getH1 c ≤ vecHeight x :=
        ((Finset.le_sup hc_mem).trans (le_max_right _ _)).trans hge
      obtain ⟨w, hw_mem, hdot⟩ := hW_cover c hc_mem x hx_ne hH1 hcx
      refine ⟨hyperplaneOf w, Finset.mem_union_right _ ?_,
        mem_hyperplaneOf_of_dotProduct_eq_zero hdot⟩
      exact Finset.mem_biUnion.mpr ⟨c, hc_mem, Finset.mem_image_of_mem hyperplaneOf hw_mem⟩

end Schmidt

end ExactOrderAlgebraic
