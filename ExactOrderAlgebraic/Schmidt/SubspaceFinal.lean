import ExactOrderAlgebraic.Schmidt.CompoundDescent
import ExactOrderAlgebraic.Schmidt.CompoundBody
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

/-!
# Schmidt's Subspace Theorem: Compound–Dual Dichotomy, Stability, and Rapid-Growth Descent
(Schmidt 1980, Ch. VI, §§7–12)

Builds on `CompoundDescent`, `MultiBlockIndex`, `PenultimateMin`, `SubspaceTheorem`,
and all upstream Schmidt `.olean`s to provide:
1. **`succMin_monotone`**: successive minima are monotone non-decreasing.
2. **`abs_coord_le_of_dual_bound`** and **`dual_vecHeight_le_of_bound`**:
   explicit `ℓ^∞` height bounds for dual vectors in `μ • Π*(M, A)`.
3. **`succMin_dual_le_of_penultimate_min_le`** and
   **`exists_orthogonal_normal_of_small_penultimate_min`**:
   compound-body / Hodge–star duality bridge turning small `λ_{m-1}(M, A)` into
   small `λ_0^*(M*, A⁻¹)` and an orthogonal integer normal vector.
4. **`hyperplaneOf_eq_of_common_orth`** and **`hyperplaneOf_eq_of_nearby_scale`**:
   uniqueness and scale-stability of the rational hyperplane when `λ_{m-1}` is small.
5. **`exists_rapid_growth_scales`**: extracts arbitrarily long rapidly growing
   sequences `Q_0 ≤ Q_1, Q_{h+1} ≥ Q_h^ρ` from any unbounded set of scales.
6. **`isAlgebraic_normalizedLinearFormMatrix`**: the determinant-normalized matrix
   `normalizedLinearFormMatrix L` preserves `ℚ`-algebraicity of its entries.
7. **`exists_unbounded_scales_of_not_finite_dual_normals`**: converts failure of
   `h_dual` into arbitrarily large solutions.
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Monotonicity of successive minima and dual inverse bound -/

/-- Successive minima `succMin M A` are monotone non-decreasing in the index `k`. -/
lemma succMin_monotone {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hdet : M.det ≠ 0)
    {A : Fin m → ℝ} (hA : ∀ i, 0 < A i) :
    Monotone (succMin M A) := by
  intro k l hkl
  have hset :
      {lam : ℝ | 0 < lam ∧ ∃ v : Fin (l.1 + 1) → (Fin m → ℤ),
        LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
        ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ lam * A i} ⊆
      {lam : ℝ | 0 < lam ∧ ∃ v : Fin (k.1 + 1) → (Fin m → ℤ),
        LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
        ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ lam * A i} := by
    rintro lam ⟨hlam, v, hli, hbd⟩
    let ι : Fin (k.1 + 1) → Fin (l.1 + 1) :=
      fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hkl)⟩
    have hι_inj : Function.Injective ι :=
      fun a b h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
    exact ⟨hlam, v ∘ ι, hli.comp ι hι_inj, fun j i => hbd (ι j) i⟩
  obtain ⟨v, hli, hbd⟩ := succMin_attained hdet hA l
  have hne : {lam : ℝ | 0 < lam ∧ ∃ v : Fin (l.1 + 1) → (Fin m → ℤ),
      LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
      ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ lam * A i}.Nonempty :=
    ⟨succMin M A l, succMin_pos hdet hA l, v, hli, hbd⟩
  exact csInf_le_csInf ⟨0, fun _ h => h.1.le⟩ hne hset

/-- Inverse bound for the dual matrix: `(dualMatrix M)⁻¹ = Mᵀ`, so any vector `w`
with `|((dualMatrix M).mulVec w) i| ≤ μ * (A i)⁻¹` has bounded `ℓ^∞` norm. -/
lemma abs_coord_le_of_dual_bound {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) {A : Fin m → ℝ}
    {μ : ℝ} {w : Fin m → ℤ}
    (hw : ∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤ μ * (A i)⁻¹)
    (j : Fin m) :
    |(w j : ℝ)| ≤ μ * ∑ i : Fin m, |M i j| * (A i)⁻¹ := by
  have hinv : Mᵀ * dualMatrix M = 1 := by
    unfold dualMatrix
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.transpose_one]
  have hw_eq : (w j : ℝ) = (Mᵀ.mulVec ((dualMatrix M).mulVec (intVecToReal w))) j := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]; rfl
  rw [hw_eq]
  change |∑ i : Fin m, M i j * ((dualMatrix M).mulVec (intVecToReal w)) i| ≤ _
  calc |∑ i : Fin m, M i j * ((dualMatrix M).mulVec (intVecToReal w)) i|
      ≤ ∑ i : Fin m, |M i j * ((dualMatrix M).mulVec (intVecToReal w)) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |M i j| * |((dualMatrix M).mulVec (intVecToReal w)) i| := by
        apply Finset.sum_congr rfl; intro i _; exact abs_mul _ _
    _ ≤ ∑ i : Fin m, |M i j| * (μ * (A i)⁻¹) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
    _ = μ * ∑ i : Fin m, |M i j| * (A i)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

/-- `ℓ^∞` height bound for dual vectors `w : Fin m → ℤ` satisfying
`|((dualMatrix M).mulVec w) i| ≤ μ * (A i)⁻¹`. -/
theorem dual_vecHeight_le_of_bound {m : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) {A : Fin m → ℝ}
    {μ : ℝ} (hμ : 0 ≤ μ) {w : Fin m → ℤ}
    (hw : ∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤ μ * (A i)⁻¹) :
    (vecHeight w : ℝ) ≤
      μ * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun j : Fin m => ∑ i : Fin m, |M i j| * (A i)⁻¹) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsup_le : ∀ j : Fin m,
      ∑ i : Fin m, |M i j| * (A i)⁻¹ ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin m => ∑ i : Fin m, |M i j| * (A i)⁻¹) :=
    fun j => Finset.le_sup' (fun j : Fin m => ∑ i : Fin m, |M i j| * (A i)⁻¹)
      (Finset.mem_univ j)
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin m => (w j).natAbs)
  have hvh : vecHeight w = (w j0).natAbs := hj0
  rw [hvh]
  have habs : ((w j0).natAbs : ℝ) = |(w j0 : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [habs]
  exact (abs_coord_le_of_dual_bound hdet hw j0).trans
    (mul_le_mul_of_nonneg_left (hsup_le j0) hμ)

/-! ### 2. Compound-body to dual-minimum upper bound & orthogonal normal extraction -/

/-- When `|M.det| = 1` and `∏ A_i = 1`, if the penultimate minimum satisfies
`succMin M A ⟨n - 1, _⟩ ≤ B` (for `n ≥ 1`), then the first dual minimum satisfies
`succMin (dualMatrix M) A⁻¹ 0 ≤ n! * B ^ n`. -/
theorem succMin_dual_le_of_penultimate_min_le {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (habs : |M.det| = 1)
    (A : Fin (n + 1) → ℝ) (hA : ∀ i, 0 < A i) (hAprod : ∏ i : Fin (n + 1), A i = 1)
    {B : ℝ} (hB : succMin M A ⟨n - 1, by omega⟩ ≤ B) :
    succMin (dualMatrix M) (fun i => (A i)⁻¹) 0 ≤ (Nat.factorial n : ℝ) * B ^ n := by
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have h1 := succMin_dual_le_compoundFirstMin M hdet A hA
  rw [habs, inv_one, hAprod, mul_one, one_mul] at h1
  have h2 := compound_first_min_upper_bound (Nat.le_succ n) M hdet A hA
  have hprod_le : ∏ k : Fin n, succMin M A ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_succ n)⟩ ≤ B ^ n := by
    have hstep : ∀ k : Fin n, succMin M A ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_succ n)⟩ ≤ B := fun k =>
      (succMin_monotone hdet hA (show (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_succ n)⟩ : Fin (n + 1)) ≤
        ⟨n - 1, by omega⟩ by change k.1 ≤ n - 1; omega)).trans hB
    have hind : ∀ s : Finset (Fin n),
        ∏ k ∈ s, succMin M A ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_succ n)⟩ ≤ ∏ _k ∈ s, B := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hstep a) ih
        (Finset.prod_nonneg fun k _ => (succMin_pos hdet hA _).le)
        (le_trans (succMin_pos hdet hA ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_succ n)⟩).le (hstep a))
    calc ∏ k : Fin n, succMin M A ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_succ n)⟩
        ≤ ∏ _k : Fin n, B := hind Finset.univ
      _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc succMin (dualMatrix M) (fun i => (A i)⁻¹) 0
      ≤ compoundFirstMin (p := n) M A := h1
    _ ≤ (Nat.factorial n : ℝ) *
          ∏ k : Fin n, succMin M A ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_succ n)⟩ := h2
    _ ≤ (Nat.factorial n : ℝ) * B ^ n :=
        mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)

/-- **Penultimate-minimum orthogonal normal extraction** (via compound bodies & Hodge duality):
if `|M.det| = 1`, `∏ A_i = 1`, `succMin M A ⟨n - 1, _⟩ ≤ B`, and
`(n + 1) * n! * B ^ n < Q ^ δ`, then any `x ∈ ℤ^{n+1}` in `Q^{-δ} • Π(M, A)` is orthogonal
to a nonzero integer dual minimum vector `w`. -/
theorem exists_orthogonal_normal_of_small_penultimate_min {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (habs : |M.det| = 1)
    (A : Fin (n + 1) → ℝ) (hA : ∀ i, 0 < A i) (hAprod : ∏ i : Fin (n + 1), A i = 1)
    {Q δ B : ℝ} (hQ : 0 < Q)
    (hB : succMin M A ⟨n - 1, by omega⟩ ≤ B)
    (hsmall : ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) * B ^ n < Q ^ δ)
    {x : Fin (n + 1) → ℤ}
    (hx : ∀ i : Fin (n + 1), |(M.mulVec (intVecToReal x)) i| ≤ Q ^ (-δ) * A i) :
    ∃ w : Fin (n + 1) → ℤ, w ≠ 0 ∧
      (∀ i : Fin (n + 1), |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
        succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, Nat.succ_pos n⟩ * (A i)⁻¹) ∧
      dotProduct x w = 0 := by
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hdual_le := succMin_dual_le_of_penultimate_min_le hn M habs A hA hAprod hB
  have hdual_lt : ((n + 1 : ℕ) : ℝ) *
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, Nat.succ_pos n⟩ < Q ^ δ := by
    calc ((n + 1 : ℕ) : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, Nat.succ_pos n⟩
        ≤ ((n + 1 : ℕ) : ℝ) * ((Nat.factorial n : ℝ) * B ^ n) :=
          mul_le_mul_of_nonneg_left hdual_le (Nat.cast_nonneg _)
      _ = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) * B ^ n := by ring
      _ < Q ^ δ := hsmall
  exact exists_orthogonal_normal_of_small_dual_min (Nat.succ_pos n) M hdet A hA hQ hdual_lt hx

/-! ### 3. Uniqueness of the rational hyperplane when `λ_{m-1}` is small -/

/-- If `v : Fin n → (Fin (n + 1) → ℤ)` are `n` `ℝ`-linearly independent integer vectors
and both `w₁, w₂ : Fin (n + 1) → ℤ` (nonzero) are orthogonal to every `v k`,
then they define the same rational hyperplane. -/
theorem hyperplaneOf_eq_of_common_orth {n : ℕ}
    {v : Fin n → (Fin (n + 1) → ℤ)}
    (hv_li : LinearIndependent ℝ (fun k => intVecToReal (v k)))
    {w₁ w₂ : Fin (n + 1) → ℤ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (h1 : ∀ k : Fin n, dotProduct (v k) w₁ = 0)
    (h2 : ∀ k : Fin n, dotProduct (v k) w₂ = 0) :
    hyperplaneOf w₁ = hyperplaneOf w₂ := by
  let S : Submodule ℚ (Fin (n + 1) → ℚ) :=
    Submodule.span ℚ (Set.range fun k : Fin n => fun j : Fin (n + 1) => (v k j : ℚ))
  have hv_q_li : LinearIndependent ℚ (fun k : Fin n => fun j : Fin (n + 1) => (v k j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc_r : ∑ l : Fin n, (c l : ℝ) • intVecToReal (v l) = 0 := by
      ext j
      have hj := congrFun hc j
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) hj
      simpa [intVecToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcast
    have := Fintype.linearIndependent_iff.mp hv_li (fun l => (c l : ℝ)) hc_r k
    exact_mod_cast this
  have hS_finrank : Module.finrank ℚ S = n := by
    have := finrank_span_eq_card hv_q_li
    simpa [S] using this
  have hS_le : ∀ w : Fin (n + 1) → ℤ, (∀ k : Fin n, dotProduct (v k) w = 0) →
      S ≤ hyperplaneOf w := by
    intro w hw
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact mem_hyperplaneOf_of_dotProduct_eq_zero (hw k)
  have hhyp_finrank : ∀ w : Fin (n + 1) → ℤ, w ≠ 0 →
      Module.finrank ℚ (hyperplaneOf w) = n := by
    intro w hw
    let φ : (Fin (n + 1) → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun y => ∑ j : Fin (n + 1), (w j : ℚ) * y j
        map_add' := fun a b => by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring }
    have hker : LinearMap.ker φ = hyperplaneOf w := by ext y; rfl
    have hrange_top : LinearMap.range φ = ⊤ := by
      obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), w j0 ≠ 0 := by
        by_contra h; push Not at h; exact hw (funext h)
      have hne0 : (w j0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj0
      refine eq_top_iff.mpr fun q _ => ?_
      refine ⟨Pi.single (M := fun _ : Fin (n + 1) => ℚ) j0 (q / (w j0 : ℚ)), ?_⟩
      change ∑ j : Fin (n + 1),
        (w j : ℚ) * (Pi.single (M := fun _ : Fin (n + 1) => ℚ) j0 (q / (w j0 : ℚ)) j) = q
      rw [Finset.sum_eq_single j0]
      · rw [Pi.single_eq_same, mul_div_cancel₀ _ hne0]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have hdim := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, hker, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hdim
    omega
  have hS_eq1 : S = hyperplaneOf w₁ :=
    Submodule.eq_of_le_of_finrank_eq (hS_le w₁ h1) (by rw [hS_finrank, hhyp_finrank w₁ hw₁])
  have hS_eq2 : S = hyperplaneOf w₂ :=
    Submodule.eq_of_le_of_finrank_eq (hS_le w₂ h2) (by rw [hS_finrank, hhyp_finrank w₂ hw₂])
  exact hS_eq1.symm.trans hS_eq2

/-- **Hyperplane stability across nearby scales**:
if `w₁, w₂ ∈ ℤ^{n+1} \ {0}` satisfy small dual bounds relative to `A` and `A'`, and
`succMin M A ⟨n - 1, _⟩ ≤ B` with `(n + 1) * B * μ₂ * (A i / A' i) < 1` for all `i`,
then `w₂` defines the exact same hyperplane as `w₁` (whenever `(n + 1) * B * μ₁ < 1`). -/
theorem hyperplaneOf_eq_of_nearby_scale {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hdet : M.det ≠ 0)
    {A A' : Fin (n + 1) → ℝ} (hA : ∀ i, 0 < A i) (hA' : ∀ i, 0 < A' i)
    {B μ₁ μ₂ : ℝ} (hB : succMin M A ⟨n - 1, by omega⟩ ≤ B)
    (hB_pos : 0 < B)
    {w₁ w₂ : Fin (n + 1) → ℤ} (hw₁_ne : w₁ ≠ 0) (hw₂_ne : w₂ ≠ 0)
    (hw₁ : ∀ i, |((dualMatrix M).mulVec (intVecToReal w₁)) i| ≤ μ₁ * (A i)⁻¹)
    (hw₂ : ∀ i, |((dualMatrix M).mulVec (intVecToReal w₂)) i| ≤ μ₂ * (A' i)⁻¹)
    (hsmall₁ : ((n + 1 : ℕ) : ℝ) * B * μ₁ < 1)
    (hsmall₂ : ∀ i : Fin (n + 1),
      ((n + 1 : ℕ) : ℝ) * B * μ₂ * (A i / A' i) < 1) :
    hyperplaneOf w₁ = hyperplaneOf w₂ := by
  obtain ⟨v0, hv0_li, hv0_bd⟩ := succMin_attained hdet hA ⟨n - 1, by omega⟩
  let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (Nat.sub_add_cancel hn).symm
  let v : Fin n → (Fin (n + 1) → ℤ) := v0 ∘ e
  have hv_li : LinearIndependent ℝ (fun k => intVecToReal (v k)) :=
    hv0_li.comp e e.injective
  have hv_bd : ∀ k i, |(M.mulVec (intVecToReal (v k))) i| ≤ B * A i :=
    fun k i => (hv0_bd (e k) i).trans (mul_le_mul_of_nonneg_right hB (hA i).le)
  have h1 : ∀ k : Fin n, dotProduct (v k) w₁ = 0 :=
    fun k => orth_of_small_dual_pairing hdet hA (hv_bd k) hw₁ hsmall₁
  have h2 : ∀ k : Fin n, dotProduct (v k) w₂ = 0 := by
    intro k
    by_contra hne
    have hge_int : (1 : ℝ) ≤ |((dotProduct (v k) w₂ : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |dotProduct (v k) w₂| := Int.one_le_abs hne
      have := Int.cast_le (R := ℝ).mpr this
      simpa using this
    have hdot_eq : ((dotProduct (v k) w₂ : ℤ) : ℝ) =
        ∑ i : Fin (n + 1),
          (M.mulVec (intVecToReal (v k))) i * ((dualMatrix M).mulVec (intVecToReal w₂)) i := by
      have hinv : Mᵀ * dualMatrix M = 1 := by
        unfold dualMatrix
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
          Matrix.transpose_one]
      have hstep :
          dotProduct (M.mulVec (intVecToReal (v k))) ((dualMatrix M).mulVec (intVecToReal w₂)) =
          dotProduct (intVecToReal (v k)) ((Mᵀ * dualMatrix M).mulVec (intVecToReal w₂)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (intVecToReal (v k)) Mᵀ,
          Matrix.vecMul_transpose]
      rw [hinv, Matrix.one_mulVec] at hstep
      have hlhs : ((dotProduct (v k) w₂ : ℤ) : ℝ) =
          dotProduct (intVecToReal (v k)) (intVecToReal w₂) := by
        simp [dotProduct, intVecToReal]
      exact hlhs.trans hstep.symm
    have hlt_one : |((dotProduct (v k) w₂ : ℤ) : ℝ)| < 1 := by
      rw [hdot_eq]
      calc |∑ i : Fin (n + 1),
              (M.mulVec (intVecToReal (v k))) i * ((dualMatrix M).mulVec (intVecToReal w₂)) i|
          ≤ ∑ i : Fin (n + 1),
              |(M.mulVec (intVecToReal (v k))) i * ((dualMatrix M).mulVec (intVecToReal w₂)) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (n + 1),
              |(M.mulVec (intVecToReal (v k))) i| * |((dualMatrix M).mulVec (intVecToReal w₂)) i| := by
            apply Finset.sum_congr rfl; intro i _; exact abs_mul _ _
        _ < ∑ _i : Fin (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) := by
            apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            intro i _
            have hprod : |(M.mulVec (intVecToReal (v k))) i| *
                |((dualMatrix M).mulVec (intVecToReal w₂)) i| ≤
                (B * A i) * (μ₂ * (A' i)⁻¹) :=
              mul_le_mul (hv_bd k i) (hw₂ i) (abs_nonneg _) (mul_nonneg hB_pos.le (hA i).le)
            have hrew : (B * A i) * (μ₂ * (A' i)⁻¹) =
                (((n + 1 : ℕ) : ℝ) * B * μ₂ * (A i / A' i)) / ((n + 1 : ℕ) : ℝ) := by
              have hne_n : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hne_n, (hA' i).ne']
            rw [hrew] at hprod
            have hlt_i : (((n + 1 : ℕ) : ℝ) * B * μ₂ * (A i / A' i)) / ((n + 1 : ℕ) : ℝ) <
                1 / ((n + 1 : ℕ) : ℝ) :=
              div_lt_div_of_pos_right (hsmall₂ i) (by positivity)
            exact lt_of_le_of_lt hprod hlt_i
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hne_n : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne_n]
    linarith
  exact hyperplaneOf_eq_of_common_orth hv_li hw₁_ne hw₂_ne h1 h2

/-! ### 4. Rapid-growth subsequence extraction from unbounded scales -/

/-- From any unbounded set of positive scales `S ⊆ ℝ`, for any `p ≥ 1`, `Q₀ ≥ 2`, and
growth ratio `ρ > 1`, there exists a strictly increasing `p`-tuple of scales
`Q : Fin p → ℝ` in `S` with `Q₀ ≤ Q 0` and `Q (h + 1) ≥ Q h ^ ρ` for all `h`. -/
theorem exists_rapid_growth_scales {S : Set ℝ}
    (hunb : ∀ M : ℝ, ∃ q ∈ S, M ≤ q)
    {p : ℕ} (hp : 1 ≤ p) {Q₀ ρ : ℝ} (hQ₀ : 2 ≤ Q₀) (hρ : 1 < ρ) :
    ∃ Q : Fin p → ℝ,
      (∀ h : Fin p, Q h ∈ S) ∧
      Q₀ ≤ Q ⟨0, hp⟩ ∧
      ∀ (h : Fin p) (hh : h.val + 1 < p), Q h ^ ρ ≤ Q ⟨h.val + 1, hh⟩ := by
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      obtain ⟨q0, hq0_mem, hq0_ge⟩ := hunb Q₀
      exact ⟨fun _ => q0, fun _ => hq0_mem, hq0_ge, fun h hh => by omega⟩
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      obtain ⟨Qprev, hmem_prev, h0_prev, hgrow_prev⟩ := ih hk_pos
      have _hlast_ge : Q₀ ≤ Qprev ⟨k - 1, by omega⟩ := by
        have hstep : ∀ j : ℕ, (hj : j < k) → Q₀ ≤ Qprev ⟨j, hj⟩ := by
          intro j
          induction j with
          | zero => intro _; exact h0_prev
          | succ j ihj =>
            intro hj
            have h1 := ihj (by omega)
            have h2 := hgrow_prev ⟨j, by omega⟩ hj
            have hpos : (1 : ℝ) ≤ Qprev ⟨j, by omega⟩ := by linarith
            have hself : Qprev ⟨j, by omega⟩ ≤ Qprev ⟨j, by omega⟩ ^ ρ := by
              have h := Real.rpow_le_rpow_of_exponent_le hpos hρ.le
              simpa [Real.rpow_one] using h
            exact h1.trans (hself.trans h2)
        exact hstep (k - 1) (by omega)
      obtain ⟨qlast, hqlast_mem, hqlast_ge⟩ := hunb (Qprev ⟨k - 1, by omega⟩ ^ ρ)
      let Q : Fin (k + 1) → ℝ := fun h =>
        if hh : h.val < k then Qprev ⟨h.val, hh⟩ else qlast
      refine ⟨Q, ?_, ?_, ?_⟩
      · intro h
        dsimp only [Q]
        by_cases hh : h.val < k
        · simp [hh, hmem_prev]
        · simp [hh, hqlast_mem]
      · simp only [Q, dite_true, show (0 : ℕ) < k by omega]
        exact h0_prev
      · intro h hh
        dsimp only [Q]
        by_cases h1 : h.val + 1 < k
        · have h0 : h.val < k := by omega
          simp only [h0, h1, dite_true]
          exact hgrow_prev ⟨h.val, h0⟩ h1
        · have h0 : h.val < k := by omega
          have heq : h.val = k - 1 := by omega
          simp only [h0, h1, dite_true, dite_false]
          have : (⟨h.val, h0⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext heq
          rw [this]
          exact hqlast_ge

/-! ### 5. Algebraicity of normalized linear-form matrices -/

/-- If `L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ` is `ℝ`-linearly independent with `ℚ`-algebraic
coefficients, then `normalizedLinearFormMatrix L` also has `ℚ`-algebraic entries. -/
theorem isAlgebraic_normalizedLinearFormMatrix {m : ℕ} (hm : 0 < m)
    {L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ}
    (hL_indep : LinearIndependent ℝ L)
    (hL_alg : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) :
    ∀ i j : Fin m, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j) := by
  have hdet_alg : IsAlgebraic ℚ (linearFormMatrix L).det := by
    rw [Matrix.det_apply]
    have hsum_int : IsIntegral ℚ
        (∑ σ : Equiv.Perm (Fin m),
          Equiv.Perm.sign σ • ∏ i : Fin m, linearFormMatrix L (σ i) i) := by
      refine IsIntegral.sum _ fun σ _ => ?_
      have hprod : IsIntegral ℚ (∏ i : Fin m, linearFormMatrix L (σ i) i) :=
        IsIntegral.prod _ fun i _ => (hL_alg (σ i) i).isIntegral
      have hz : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, linearFormMatrix L (σ i) i =
          Equiv.Perm.sign σ • ∏ i : Fin m, linearFormMatrix L (σ i) i := by
        rw [Units.smul_def, zsmul_eq_mul]
      rw [← hz]
      exact (isIntegral_intCast (Equiv.Perm.sign σ : ℤ)).mul hprod
    exact hsum_int.isAlgebraic
  have habs_alg : IsAlgebraic ℚ |(linearFormMatrix L).det| := by
    rcases le_or_gt 0 (linearFormMatrix L).det with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact hdet_alg.neg
  have hdet_ne : (linearFormMatrix L).det ≠ 0 := linearFormMatrix_det_ne_zero hL_indep
  have hdet_pos : 0 < |(linearFormMatrix L).det| := abs_pos.mpr hdet_ne
  set s : ℝ := |(linearFormMatrix L).det| ^ (-(1 : ℝ) / (m : ℝ))
  have hs_pow : s ^ m = |(linearFormMatrix L).det|⁻¹ := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hexp : -(1 : ℝ) / (m : ℝ) * (m : ℝ) = -1 := by field_simp [hm_ne]
    rw [hexp, Real.rpow_neg_one]
  have hs_alg : IsAlgebraic ℚ s := by
    have hinv_alg : IsAlgebraic ℚ (|(linearFormMatrix L).det|⁻¹) := habs_alg.inv
    obtain ⟨p, hp_ne, hp_eval⟩ := hinv_alg
    refine ⟨p.comp (Polynomial.X ^ m), ?_, ?_⟩
    · intro h0
      have hnat := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hnat
      have hp_deg : p.natDegree = 0 := by
        rcases mul_eq_zero.mp hnat with h | h
        · exact h
        · exact absurd h hm.ne'
      have hp_eq := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
      rw [hp_eq, Polynomial.aeval_C] at hp_eval
      have hc0 : p.coeff 0 = 0 := by
        have := congrArg (algebraMap ℚ ℝ) (show p.coeff 0 = p.coeff 0 from rfl)
        exact (algebraMap ℚ ℝ).injective (by simpa using hp_eval)
      rw [hp_eq, hc0, map_zero] at hp_ne
      exact hp_ne rfl
    · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hs_pow, hp_eval]
  intro i j
  change IsAlgebraic ℚ (s * L i (Pi.single j 1))
  exact hs_alg.mul (hL_alg i j)

/-! ### 6. Unbounded solution extraction from failure of `h_dual` -/

/-- If `h_dual` fails (no finite `W, H1` covers all large `x` in `Q^{-δ} • Π(M, A(Q))`),
then there exist arbitrarily large nonzero integer solutions `x`. -/
theorem exists_unbounded_scales_of_not_finite_dual_normals {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ}
    {c : Fin m → ℝ} {δ : ℝ}
    (hnot : ¬ ∃ (W : Finset (Fin m → ℤ)) (H1 : ℕ),
      (∀ w ∈ W, w ≠ 0) ∧
      ∀ x : Fin m → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
        (∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤
          (vecHeight x : ℝ) ^ (c i - δ)) →
        ∃ w ∈ W, dotProduct x w = 0) :
    ∀ R : ℝ, ∃ x : Fin m → ℤ, x ≠ 0 ∧ R ≤ (vecHeight x : ℝ) ∧
      ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤
        (vecHeight x : ℝ) ^ (c i - δ) := by
  intro R
  by_contra hnone
  push Not at hnone
  let H1 : ℕ := Nat.ceil (max 1 R)
  apply hnot
  refine ⟨∅, H1, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
  intro x hx hH hx_bd
  have hR : R ≤ (vecHeight x : ℝ) :=
    (le_max_right 1 R).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hH))
  obtain ⟨i, hi⟩ := hnone x hx hR
  exact absurd (hx_bd i) (not_le_of_gt hi)

end Schmidt

end ExactOrderAlgebraic
