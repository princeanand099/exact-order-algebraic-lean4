import ExactOrderAlgebraic.Schmidt.SchmidtHasseIndex
import ExactOrderAlgebraic.Schmidt.PenultimateLowerBound
import ExactOrderAlgebraic.Schmidt.CompoundDescent

/-!
# Grid-Vanishing on Products of Hyperplanes, Hyperplane-Coordinate Index Transfer,
# and Penultimate-Minimum / Hodge–Star Bridges (Schmidt 1972/1980, Ch. VI, §§7–12)

Advances the unconditional proof of Schmidt's Subspace Theorem for `m ≥ 3`
(`h_norm_dual_ge3` in `ExactOrderAlgebraic.Schmidt.PenultimateLowerBound`) by proving
three complete, zero-`sorry` building blocks on top of `SchmidtHasseIndex`,
`MultiBlockRothsLemma`, `PenultimateLowerBound`, `CompoundDescent`, and `MinkowskiSecond`:

1. **Grid-vanishing on products of hyperplanes from `m - 1` linearly independent small vectors**:
   - `blockLinComb_mulVec_abs_le` and `blockLinComb_mulVec_abs_le_rpow`:
     integer linear combinations `v h = ∑ k, a h k • u h k` with `a h k ≤ r h` satisfy
     `|(M *ᵥ v h) i| ≤ ((m - 1) * r h) * (Qh h) ^ (c i - δ)`.
   - `span_eq_ker_of_linearIndependent_orth`:
     `m - 1` linearly independent vectors orthogonal to a nonzero `w : Fin m → ℚ` span `ker(w)`.
   - `blockTangentialSubst`:
     tangential coordinate substitution `MvPolynomial (Fin p × Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin p × Fin (m - 1)) ℚ`
     with exact evaluation and partial-degree bounds.
   - `eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_grid`:
     using `SchmidtHasseIndex.mvPoly_eq_zero_of_vanish_on_grid`, vanishing of `blockHasseDeriv I P`
     on the finite grid `{0, ..., r h}^{p * (m - 1)}` forces `blockHasseDeriv I P` to vanish
     identically on `∏ h, {y : Fin m → ℚ | ∑ j, (w h j : ℚ) * y j = 0}`.
   - `eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_small_vectors`:
     connects `SchmidtHasseIndex.eval_blockHasseDeriv_balanced_eq_zero` directly to
     hyperplane-product vanishing for every multi-index `I` whose balanced bound is `< 1`.

2. **Hyperplane-coordinate transformation & index transfer**:
   - `blockLinearChangeFamily`:
     general block-wise linear algebra homomorphism sending `X (h, j) ↦ ∑ j', B h j j' * X (h, j')`.
   - `eval_blockHasseDeriv_blockLinearChangeFamily_eq_zero`:
     preserves vanishing of all `blockHasseDeriv I` with `blockWeight r I < σ` on any product
     of subspaces mapped to each other by `B` (in particular, `blockHyperplaneMapInv` sends
     `{x | ∀ h, x (h, j0 h) = 0}` to `∏ h, ker(w h)`).
   - `blockWeight_ge_of_transformed_vanish`:
     if `blockHasseDeriv I Q` vanishes on `{x | ∀ h, x (h, j0 h) = 0}` for all `I` with
     `blockWeight r I < σ`, then every monomial `α ∈ Q.support` satisfies
     `σ ≤ ∑ h : Fin p, (α (h, j0 h) : ℝ) / (r h : ℝ)`.

3. **Penultimate-minimum & Hodge–star dual-normal bridges for `m ≥ 3`**:
   - `exists_orth_basis_of_small_penultimate_min`:
     when `m * succMin M A ⟨m - 2, _⟩ * succMin (dualMatrix M) A⁻¹ 0 < 1`, there exist a
     primitive nonzero dual normal `w : Fin m → ℤ` and `m - 1` linearly independent integer
     vectors `u : Fin (m - 1) → Fin m → ℤ` orthogonal to `w` with
     `|(M *ᵥ u k) i| ≤ succMin M A ⟨m - 2, _⟩ * A i`.
   - `compound_hodge_dual_normal_of_small_vectors`:
     for `m = n + 1 ≥ 2`, `n` linearly independent integer vectors `v : Fin n → Fin (n + 1) → ℤ`
     with `|(M *ᵥ v k) i| ≤ λ * A i` produce a primitive nonzero dual normal `w` orthogonal to
     every `v k` with `|(dualMatrix M *ᵥ w) i| ≤ |M.det|⁻¹ * (∏ j, A j) * n! * λ^n * (A i)⁻¹`.
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Block-wise linear combinations and grid-vanishing on products of hyperplanes -/

section HyperplaneGridVanishing

/-- Any integer linear combination `v h = ∑ k : Fin (m - 1), (a h k : ℤ) • u h k`
with `a h k ≤ r h` satisfies `|(M *ᵥ v h) i| ≤ ((m - 1) * r h) * (Qh h) ^ (c i - δ)`. -/
lemma blockLinComb_mulVec_abs_le {p m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin p → Fin (m - 1) → Fin m → ℤ)
    (Qh : Fin p → ℝ) (_hQh_pos : ∀ h, 0 < Qh h)
    (c : Fin m → ℝ) (δ : ℝ)
    (hu_bd : ∀ h k i, |(M.mulVec (intVecToReal (u h k))) i| ≤ (Qh h) ^ (c i - δ))
    (r : Fin p → ℕ)
    (a : Fin p → Fin (m - 1) → ℕ) (ha_le : ∀ h k, a h k ≤ r h)
    (h : Fin p) (i : Fin m) :
    |(M.mulVec (intVecToReal (fun j => ∑ k : Fin (m - 1), (a h k : ℤ) * u h k j))) i| ≤
      (((m - 1 : ℕ) * r h : ℕ) : ℝ) * (Qh h) ^ (c i - δ) := by
  have hvec : intVecToReal (fun j => ∑ k : Fin (m - 1), (a h k : ℤ) * u h k j) =
      ∑ k : Fin (m - 1), (a h k : ℝ) • intVecToReal (u h k) := by
    ext j
    simp [intVecToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hvec, Matrix.mulVec_sum, Finset.sum_apply]
  calc |∑ k : Fin (m - 1), (M.mulVec ((a h k : ℝ) • intVecToReal (u h k))) i|
      ≤ ∑ k : Fin (m - 1), |(M.mulVec ((a h k : ℝ) • intVecToReal (u h k))) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (m - 1), (a h k : ℝ) * |(M.mulVec (intVecToReal (u h k))) i| := by
        apply Finset.sum_congr rfl; intro k _
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ _k : Fin (m - 1), (r h : ℝ) * (Qh h) ^ (c i - δ) := by
        apply Finset.sum_le_sum; intro k _
        exact mul_le_mul (Nat.cast_le.mpr (ha_le h k)) (hu_bd h k i)
          (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (((m - 1 : ℕ) * r h : ℕ) : ℝ) * (Qh h) ^ (c i - δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Exponent-absorbed version of `blockLinComb_mulVec_abs_le`:
if `((m - 1) * r h : ℝ) ≤ (Qh h) ^ (δ - δ')`, then `|(M *ᵥ v h) i| ≤ (Qh h) ^ (c i - δ')`. -/
lemma blockLinComb_mulVec_abs_le_rpow {p m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin p → Fin (m - 1) → Fin m → ℤ)
    (Qh : Fin p → ℝ) (hQh_pos : ∀ h, 0 < Qh h)
    (c : Fin m → ℝ) {δ δ' : ℝ}
    (hu_bd : ∀ h k i, |(M.mulVec (intVecToReal (u h k))) i| ≤ (Qh h) ^ (c i - δ))
    (r : Fin p → ℕ)
    (habs : ∀ h, (((m - 1 : ℕ) * r h : ℕ) : ℝ) ≤ (Qh h) ^ (δ - δ'))
    (a : Fin p → Fin (m - 1) → ℕ) (ha_le : ∀ h k, a h k ≤ r h)
    (h : Fin p) (i : Fin m) :
    |(M.mulVec (intVecToReal (fun j => ∑ k : Fin (m - 1), (a h k : ℤ) * u h k j))) i| ≤
      (Qh h) ^ (c i - δ') := by
  calc |(M.mulVec (intVecToReal (fun j => ∑ k : Fin (m - 1), (a h k : ℤ) * u h k j))) i|
      ≤ (((m - 1 : ℕ) * r h : ℕ) : ℝ) * (Qh h) ^ (c i - δ) :=
        blockLinComb_mulVec_abs_le M u Qh hQh_pos c δ hu_bd r a ha_le h i
    _ ≤ (Qh h) ^ (δ - δ') * (Qh h) ^ (c i - δ) :=
        mul_le_mul_of_nonneg_right (habs h) (Real.rpow_pos_of_pos (hQh_pos h) _).le
    _ = (Qh h) ^ (c i - δ') := by
        rw [← Real.rpow_add (hQh_pos h)]; congr 1; ring

/-- Any `m - 1` linearly independent vectors orthogonal to a nonzero vector `w : Fin m → ℚ`
span the entire hyperplane `ker(w) = {y : Fin m → ℚ | ∑ j, w j * y j = 0}`. -/
lemma span_eq_ker_of_linearIndependent_orth {m : ℕ} (hm : 1 ≤ m)
    {w : Fin m → ℚ} (hw : w ≠ 0)
    {u : Fin (m - 1) → Fin m → ℚ} (hu_li : LinearIndependent ℚ u)
    (hu_orth : ∀ k : Fin (m - 1), ∑ j : Fin m, w j * u k j = 0)
    {y : Fin m → ℚ} (hy : ∑ j : Fin m, w j * y j = 0) :
    ∃ t : Fin (m - 1) → ℚ, ∀ j : Fin m, y j = ∑ k : Fin (m - 1), t k * u k j := by
  let φ : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ j : Fin m, w j * v j
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring }
  have hrange_top : LinearMap.range φ = ⊤ := by
    have hex : ∃ j0 : Fin m, w j0 ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    obtain ⟨j0, hj0⟩ := hex
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / w j0) • Pi.single j0 (1 : ℚ), ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j0]
    · simp [Pi.single_eq_same]; field_simp [hj0]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have hfinrank_ker : Module.finrank ℚ (LinearMap.ker φ) = m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  let S : Submodule ℚ (Fin m → ℚ) := Submodule.span ℚ (Set.range u)
  have hS_le : S ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hu_orth k
  have hfinrank_S : Module.finrank ℚ S = m - 1 := by
    rw [finrank_span_eq_card hu_li, Fintype.card_fin]
  have hS_eq : S = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hS_le (hfinrank_S.trans hfinrank_ker.symm)
  have hy_mem : y ∈ S := by rw [hS_eq]; exact hy
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy_mem
  refine ⟨t, fun j => ?_⟩
  have := congrFun ht j
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm

/-- Block-wise tangential substitution sending `X (h, j) ↦ ∑ k : Fin (m - 1), u h k j * X (h, k)`. -/
noncomputable def blockTangentialSubst {p m : ℕ}
    (u : Fin p → Fin (m - 1) → Fin m → ℚ) :
    MvPolynomial (Fin p × Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin p × Fin (m - 1)) ℚ :=
  MvPolynomial.aeval fun hj =>
    ∑ k : Fin (m - 1), MvPolynomial.C (u hj.1 k hj.2) * MvPolynomial.X (hj.1, k)

lemma eval_blockTangentialSubst {p m : ℕ}
    (u : Fin p → Fin (m - 1) → Fin m → ℚ)
    (t : Fin p × Fin (m - 1) → ℚ)
    (F : MvPolynomial (Fin p × Fin m) ℚ) :
    MvPolynomial.eval t (blockTangentialSubst u F) =
      MvPolynomial.eval (fun hj => ∑ k : Fin (m - 1), t (hj.1, k) * u hj.1 k hj.2) F := by
  have hcomp : (MvPolynomial.aeval t).comp (blockTangentialSubst u) =
      MvPolynomial.aeval (fun hj : Fin p × Fin m => ∑ k : Fin (m - 1), t (hj.1, k) * u hj.1 k hj.2) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h, j⟩
    simp only [AlgHom.comp_apply, blockTangentialSubst, MvPolynomial.aeval_X,
      map_sum, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    apply Finset.sum_congr rfl; intro k _
    change u h k j * t (h, k) = t (h, k) * u h k j
    ring
  exact congrArg (fun f => f F) hcomp

/-- Partial-degree bound for `blockTangentialSubst`: if every monomial in `F.support`
has block degree `≤ r h` in block `h`, then every monomial in `(blockTangentialSubst u F).support`
has degree `≤ r h` in every tangential variable `(h, k)`. -/
lemma deg_blockTangentialSubst_le {p m : ℕ}
    (u : Fin p → Fin (m - 1) → Fin m → ℚ)
    (r : Fin p → ℕ)
    {F : MvPolynomial (Fin p × Fin m) ℚ}
    (hdeg : ∀ α ∈ F.support, ∀ h : Fin p, blockDeg α h ≤ r h) :
    ∀ γ ∈ (blockTangentialSubst u F).support, ∀ hk : Fin p × Fin (m - 1), γ hk ≤ r hk.1 := by
  have hblock_add : ∀ (f g : MvPolynomial (Fin p × Fin (m - 1)) ℚ) (b : Fin p → ℕ),
      (∀ γ ∈ f.support, ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ b h) →
      (∀ γ ∈ g.support, ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ b h) →
      ∀ γ ∈ (f + g).support, ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ b h := by
    intro f g b hf hg γ hγ h
    rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h1 | h2
    · exact hf γ h1 h
    · exact hg γ h2 h
  have hblock_mul : ∀ (f g : MvPolynomial (Fin p × Fin (m - 1)) ℚ) (b₁ b₂ : Fin p → ℕ),
      (∀ γ ∈ f.support, ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ b₁ h) →
      (∀ γ ∈ g.support, ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ b₂ h) →
      ∀ γ ∈ (f * g).support, ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ b₁ h + b₂ h := by
    intro f g b₁ b₂ hf hg γ hγ h
    have hc := MvPolynomial.mem_support_iff.mp hγ
    rw [MvPolynomial.coeff_mul] at hc
    obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hx := hf x (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) h
    have hy := hg y (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) h
    have hsum : ∑ k : Fin (m - 1), γ (h, k) =
        (∑ k : Fin (m - 1), x (h, k)) + (∑ k : Fin (m - 1), y (h, k)) := by
      rw [← Finset.sum_add_distrib, ← Finset.mem_antidiagonal.mp hxy]
      apply Finset.sum_congr rfl; intro k _; rfl
    omega
  have hblock_lin : ∀ (hj : Fin p × Fin m) (γ : (Fin p × Fin (m - 1)) →₀ ℕ),
      γ ∈ (blockTangentialSubst u (MvPolynomial.X hj)).support →
      ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ if h = hj.1 then 1 else 0 := by
    intro hj γ hγ h
    have hc := MvPolynomial.mem_support_iff.mp hγ
    simp only [blockTangentialSubst, MvPolynomial.aeval_X, MvPolynomial.coeff_sum] at hc
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hk₀
    split_ifs at hk₀ with heq
    · subst heq
      by_cases hh : h = hj.1
      · subst hh
        rw [ite_eq_left rfl, Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk; exact Finsupp.single_eq_of_ne fun e => hk (Prod.mk.inj e).2
        · simp
      · rw [ite_eq_right hh]
        have : ∑ k : Fin (m - 1), (Finsupp.single (hj.1, k₀) 1 : (Fin p × Fin (m - 1)) →₀ ℕ) (h, k) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          exact Finsupp.single_eq_of_ne fun e => hh (Prod.mk.inj e).1
        omega
    · simp at hk₀
  have hblock_pow : ∀ (hj : Fin p × Fin m) (n : ℕ) (γ : (Fin p × Fin (m - 1)) →₀ ℕ),
      γ ∈ (blockTangentialSubst u (MvPolynomial.X hj ^ n)).support →
      ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ if h = hj.1 then n else 0 := by
    intro hj n
    induction n with
    | zero =>
      intro γ hγ h
      simp only [pow_zero, map_one] at hγ
      have hc := MvPolynomial.mem_support_iff.mp hγ
      rw [show (1 : MvPolynomial (Fin p × Fin (m - 1)) ℚ) = MvPolynomial.C 1 by rfl,
          MvPolynomial.coeff_C] at hc
      split_ifs at hc with h0
      · subst h0; simp
      · exact absurd rfl hc
    | succ n ih =>
      intro γ hγ h
      rw [pow_succ', map_mul] at hγ
      have h1 := hblock_mul _ _ (fun h' => if h' = hj.1 then 1 else 0)
        (fun h' => if h' = hj.1 then n else 0) (hblock_lin hj) ih γ hγ h
      split_ifs at h1 ⊢ <;> omega
  have hblock_prod : ∀ (s : Finset (Fin p × Fin m)) (α : (Fin p × Fin m) →₀ ℕ)
      (γ : (Fin p × Fin (m - 1)) →₀ ℕ),
      γ ∈ (∏ hj ∈ s, blockTangentialSubst u (MvPolynomial.X hj ^ α hj)).support →
      ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ ∑ hj ∈ s, if h = hj.1 then α hj else 0 := by
    intro s α
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro γ hγ h
      simp only [Finset.prod_empty, Finset.sum_empty] at hγ ⊢
      have hc := MvPolynomial.mem_support_iff.mp hγ
      rw [show (1 : MvPolynomial (Fin p × Fin (m - 1)) ℚ) = MvPolynomial.C 1 by rfl,
          MvPolynomial.coeff_C] at hc
      split_ifs at hc with h0
      · subst h0; simp
      · exact absurd rfl hc
    | insert a s ha ih =>
      intro γ hγ h
      rw [Finset.prod_insert ha] at hγ
      rw [Finset.sum_insert ha]
      exact hblock_mul _ _ (fun h' => if h' = a.1 then α a else 0)
        (fun h' => ∑ hj ∈ s, if h' = hj.1 then α hj else 0)
        (hblock_pow a (α a)) ih γ hγ h
  have hblock_sum : ∀ (s : Finset ((Fin p × Fin m) →₀ ℕ))
      (f : ((Fin p × Fin m) →₀ ℕ) → MvPolynomial (Fin p × Fin (m - 1)) ℚ),
      (∀ α ∈ s, ∀ γ ∈ (f α).support, ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ r h) →
      ∀ γ ∈ (∑ α ∈ s, f α).support, ∀ h : Fin p, (∑ k : Fin (m - 1), γ (h, k)) ≤ r h := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => intro γ hγ; simp at hγ
    | insert a s ha ih =>
      intro γ hγ h
      rw [Finset.sum_insert ha] at hγ
      exact hblock_add _ _ r (hf a (Finset.mem_insert_self a s))
        (ih fun α hα => hf α (Finset.mem_insert_of_mem hα)) γ hγ h
  have htot : ∀ γ ∈ (blockTangentialSubst u F).support, ∀ h : Fin p,
      (∑ k : Fin (m - 1), γ (h, k)) ≤ r h := by
    have hF_eq : blockTangentialSubst u F =
        ∑ α ∈ F.support, blockTangentialSubst u (MvPolynomial.monomial α (F.coeff α)) := by
      conv_lhs => rw [F.as_sum]
      exact map_sum (blockTangentialSubst u) _ _
    rw [hF_eq]
    refine hblock_sum F.support _ fun α hα γ hγ h => ?_
    rw [MvPolynomial.monomial_eq, map_mul,
      show blockTangentialSubst u (MvPolynomial.C (F.coeff α)) = MvPolynomial.C (F.coeff α) by
        simp [blockTangentialSubst],
      Finsupp.prod, map_prod] at hγ
    have hγ' : γ ∈ (∏ hj ∈ α.support, blockTangentialSubst u (MvPolynomial.X hj ^ α hj)).support := by
      have hc := MvPolynomial.mem_support_iff.mp hγ
      rw [MvPolynomial.coeff_C_mul] at hc
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
    have hbd := hblock_prod α.support α γ hγ' h
    have hsum_le : ∑ hj ∈ α.support, (if h = hj.1 then α hj else 0) ≤ blockDeg α h := by
      calc ∑ hj ∈ α.support, (if h = hj.1 then α hj else 0)
          ≤ ∑ hj : Fin p × Fin m, (if h = hj.1 then α hj else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = ∑ h' : Fin p, ∑ j : Fin m, (if h = h' then α (h', j) else 0) := Fintype.sum_prod_type _
        _ = blockDeg α h := by
            rw [Finset.sum_eq_single h]
            · simp [blockDeg]
            · intro h' _ hh'; simp [Ne.symm hh']
            · simp
    exact hbd.trans (hsum_le.trans (hdeg α hα h))
  intro γ hγ ⟨h, k⟩
  exact (Finset.single_le_sum (f := fun k' : Fin (m - 1) => γ (h, k'))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans (htot γ hγ h)

/-- **Grid-vanishing on products of hyperplanes**:
If `P : MvPolynomial (Fin p × Fin m) ℤ` is block-homogeneous of degree `r`,
each `u h : Fin (m - 1) → Fin m → ℤ` is `ℚ`-linearly independent and orthogonal to a nonzero
`w h : Fin m → ℤ`, and `blockHasseDeriv I P` vanishes at every grid combination
`v h = ∑ k, a h k • u h k` (`a h k ≤ r h`), then
`MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv I P)` vanishes identically on
`∏ h, {y : Fin m → ℚ | ∑ j, (w h j : ℚ) * y j = 0}`. -/
theorem eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_grid {p m : ℕ} (hm : 1 ≤ m)
    (r : Fin p → ℕ)
    {P : MvPolynomial (Fin p × Fin m) ℤ} (hP : isBlockHomog r P)
    (I : (Fin p × Fin m) →₀ ℕ)
    (w : Fin p → Fin m → ℤ) (hw_ne : ∀ h, w h ≠ 0)
    (u : Fin p → Fin (m - 1) → Fin m → ℤ)
    (hu_li : ∀ h, LinearIndependent ℚ (fun k j => (u h k j : ℚ)))
    (hu_orth : ∀ h k, dotProduct (u h k) (w h) = 0)
    (hgrid : ∀ a : Fin p → Fin (m - 1) → ℕ, (∀ h k, a h k ≤ r h) →
      MvPolynomial.eval
        (fun hj => ∑ k : Fin (m - 1), (a hj.1 k : ℤ) * u hj.1 k hj.2)
        (blockHasseDeriv I P) = 0) :
    ∀ y : Fin p → Fin m → ℚ,
      (∀ h, ∑ j : Fin m, (w h j : ℚ) * y h j = 0) →
      MvPolynomial.eval (fun hj => y hj.1 hj.2)
        (MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv I P)) = 0 := by
  let uq : Fin p → Fin (m - 1) → Fin m → ℚ := fun h k j => (u h k j : ℚ)
  let F : MvPolynomial (Fin p × Fin m) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv I P)
  have hF_deg : ∀ α ∈ F.support, ∀ h : Fin p, blockDeg α h ≤ r h := by
    intro α hα h
    have hc := MvPolynomial.mem_support_iff.mp hα
    rw [MvPolynomial.coeff_map] at hc
    have hmem : α ∈ (blockHasseDeriv I P).support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])
    have heq := isBlockHomog_blockHasseDeriv I r hP α hmem h
    rw [heq]
    exact Nat.sub_le _ _
  let G : MvPolynomial (Fin p × Fin (m - 1)) ℚ := blockTangentialSubst uq F
  have hG_deg : ∀ γ ∈ G.support, ∀ hk : Fin p × Fin (m - 1), γ hk ≤ r hk.1 :=
    deg_blockTangentialSubst_le uq r hF_deg
  let G' : MvPolynomial (Fin (p * (m - 1))) ℚ := MvPolynomial.rename finProdFinEquiv G
  let d : Fin (p * (m - 1)) → ℕ := fun idx => r (finProdFinEquiv.symm idx).1
  let S : Fin (p * (m - 1)) → Finset ℚ := fun idx => (Finset.range (d idx + 1)).image Nat.cast
  have hG'_zero : G' = 0 := by
    refine mvPoly_eq_zero_of_vanish_on_grid G' d S ?_ ?_ ?_
    · intro γ hγ idx
      have hsymm : γ = Finsupp.mapDomain finProdFinEquiv
          (Finsupp.mapDomain finProdFinEquiv.symm γ) := by
        rw [← Finsupp.mapDomain_comp]
        have : (⇑finProdFinEquiv ∘ ⇑finProdFinEquiv.symm :
            Fin (p * (m - 1)) → Fin (p * (m - 1))) = id := by
          funext x; exact finProdFinEquiv.apply_symm_apply x
        rw [this, Finsupp.mapDomain_id]
      have hcoeff : G'.coeff γ = G.coeff (Finsupp.mapDomain finProdFinEquiv.symm γ) := by
        dsimp [G']; conv_lhs => rw [hsymm]
        exact MvPolynomial.coeff_rename_mapDomain _ finProdFinEquiv.injective G _
      have hmem : Finsupp.mapDomain finProdFinEquiv.symm γ ∈ G.support :=
        MvPolynomial.mem_support_iff.mpr (hcoeff ▸ MvPolynomial.mem_support_iff.mp hγ)
      have := hG_deg _ hmem (finProdFinEquiv.symm idx)
      have happly : (Finsupp.mapDomain finProdFinEquiv.symm γ) (finProdFinEquiv.symm idx) = γ idx := by
        have h1 := Finsupp.mapDomain_apply_of_injective finProdFinEquiv.symm.injective γ idx
        exact h1
      rwa [happly] at this
    · intro idx
      dsimp [S]
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
    · intro x hx
      have ha_ex : ∀ hk : Fin p × Fin (m - 1), ∃ a : ℕ, a ≤ r hk.1 ∧ (a : ℚ) = x (finProdFinEquiv hk) := by
        intro hk
        have hm := hx (finProdFinEquiv hk)
        obtain ⟨a, ha_rng, ha_eq⟩ := Finset.mem_image.mp hm
        refine ⟨a, ?_, ha_eq⟩
        have hlt := Finset.mem_range.mp ha_rng
        have : d (finProdFinEquiv hk) = r hk.1 := by
          dsimp [d]; rw [finProdFinEquiv.symm_apply_apply]
        omega
      choose a ha_le ha_eq using ha_ex
      dsimp [G']
      rw [MvPolynomial.eval_rename]
      have hcomp : x ∘ finProdFinEquiv = fun hk => (a hk : ℚ) := funext fun hk => (ha_eq hk).symm
      rw [hcomp, eval_blockTangentialSubst]
      have hcast : MvPolynomial.eval
          (fun hj => ∑ k : Fin (m - 1), (a (hj.1, k) : ℚ) * uq hj.1 k hj.2) F =
          ((MvPolynomial.eval
            (fun hj => ∑ k : Fin (m - 1), (a (hj.1, k) : ℤ) * u hj.1 k hj.2)
            (blockHasseDeriv I P) : ℤ) : ℚ) := by
        dsimp [F, uq]
        rw [MvPolynomial.eval_map]
        have := MvPolynomial.hom_eval₂ (blockHasseDeriv I P) (RingHom.id ℤ) (Int.castRingHom ℚ)
          (fun hj => ∑ k : Fin (m - 1), (a (hj.1, k) : ℤ) * u hj.1 k hj.2)
        simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this.symm
      rw [hcast, hgrid (fun h k => a (h, k)) (fun h k => ha_le (h, k)), Int.cast_zero]
  have hG_zero : G = 0 := by
    have := congrArg (MvPolynomial.rename finProdFinEquiv.symm) hG'_zero
    simpa [G', MvPolynomial.rename_rename] using this
  intro y hy
  have hrep : ∀ h : Fin p, ∃ t : Fin (m - 1) → ℚ,
      ∀ j : Fin m, y h j = ∑ k : Fin (m - 1), t k * uq h k j := by
    intro h
    have hwq_ne : (fun j : Fin m => (w h j : ℚ)) ≠ 0 := by
      intro h0; apply hw_ne h; ext j
      exact Int.cast_eq_zero.mp (congrFun h0 j)
    have huq_orth : ∀ k : Fin (m - 1), ∑ j : Fin m, (w h j : ℚ) * uq h k j = 0 := by
      intro k
      have hdot : ((dotProduct (u h k) (w h) : ℤ) : ℚ) = 0 := by
        rw [hu_orth h k, Int.cast_zero]
      simpa [dotProduct, uq, mul_comm] using hdot
    exact span_eq_ker_of_linearIndependent_orth hm hwq_ne (hu_li h) huq_orth (hy h)
  choose t ht using hrep
  have hy_eq : (fun hj : Fin p × Fin m => y hj.1 hj.2) =
      (fun hj => ∑ k : Fin (m - 1), t hj.1 k * uq hj.1 k hj.2) :=
    funext fun hj => ht hj.1 hj.2
  rw [hy_eq, ← eval_blockTangentialSubst uq (fun hk => t hk.1 hk.2) F]
  change MvPolynomial.eval (fun hk => t hk.1 hk.2) G = 0
  rw [hG_zero, map_zero]

/-- **Balanced auxiliary polynomial vanishing on products of hyperplanes**:
Combines `SchmidtHasseIndex.eval_blockHasseDeriv_balanced_eq_zero`,
`blockLinComb_mulVec_abs_le_rpow`, and `eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_grid`. -/
theorem eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_small_vectors {p m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (P : MvPolynomial (Fin p × Fin m) ℤ)
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h)
    (hP_hom : isBlockHomog r P)
    {ε δ δ' T₀ T₁ : ℝ} (hε : 0 ≤ ε) (hδ' : 0 < δ')
    (c : Fin m → ℝ) (hc : ∑ i : Fin m, c i = 0)
    (hQ_hom : isBlockHomog r (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)))
    (hQ_bal : ∀ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
      ∀ i : Fin m, |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤ ε * (p : ℝ))
    (I : (Fin p × Fin m) →₀ ℕ)
    (w : Fin p → Fin m → ℤ) (hw_ne : ∀ h, w h ≠ 0)
    (u : Fin p → Fin (m - 1) → Fin m → ℤ)
    (hu_li : ∀ h, LinearIndependent ℚ (fun k j => (u h k j : ℚ)))
    (hu_orth : ∀ h k, dotProduct (u h k) (w h) = 0)
    (Qh : Fin p → ℝ) (hQh_pos : ∀ h, 1 ≤ Qh h)
    (hT_lo : ∀ h, T₀ ≤ (r h : ℝ) * Real.log (Qh h))
    (hT_hi : ∀ h, (r h : ℝ) * Real.log (Qh h) ≤ T₁)
    (hu_bd : ∀ h k i, |(M.mulVec (intVecToReal (u h k))) i| ≤ (Qh h) ^ (c i - δ))
    (habs : ∀ h, (((m - 1 : ℕ) * r h : ℕ) : ℝ) ≤ (Qh h) ^ (δ - δ'))
    {C_M c_max : ℝ} (hCM1 : 1 ≤ C_M) (hCM : ∀ i j : Fin m, |M i j| ≤ C_M)
    (hc_max : ∀ i : Fin m, |c i| ≤ c_max)
    (hlt1 : (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
          |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
        (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) *
        Real.exp (-δ' * (p : ℝ) * T₀ +
          (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
          (c_max + δ') * blockWeight r I * T₁) < 1) :
    ∀ y : Fin p → Fin m → ℚ,
      (∀ h, ∑ j : Fin m, (w h j : ℚ) * y h j = 0) →
      MvPolynomial.eval (fun hj => y hj.1 hj.2)
        (MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv I P)) = 0 := by
  refine eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_grid hm r hP_hom I w hw_ne u hu_li hu_orth ?_
  intro a ha_le
  exact eval_blockHasseDeriv_balanced_eq_zero M hdet P r hr hε hδ' c hc
    hQ_hom hQ_bal I (fun h j => ∑ k : Fin (m - 1), (a h k : ℤ) * u h k j)
    Qh hQh_pos hT_lo hT_hi
    (blockLinComb_mulVec_abs_le_rpow M u Qh (fun h => by linarith [hQh_pos h]) c hu_bd r habs a ha_le)
    hCM1 hCM hc_max hlt1

end HyperplaneGridVanishing

/-! ### 2. Hyperplane-coordinate transformation & index transfer -/

section BlockLinearTransfer

/-- General block-wise linear algebra homomorphism over `ℚ`:
sends `X (h, j) ↦ ∑ j' : Fin m, B h j j' * X (h, j')`. -/
noncomputable def blockLinearChangeFamily {p m : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin m) ℚ) :
    MvPolynomial (Fin p × Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin p × Fin m) ℚ :=
  MvPolynomial.aeval fun hj =>
    ∑ j' : Fin m, MvPolynomial.C (B hj.1 hj.2 j') * MvPolynomial.X (hj.1, j')

lemma eval_blockLinearChangeFamily {p m : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin m) ℚ)
    (x : Fin p × Fin m → ℚ)
    (P : MvPolynomial (Fin p × Fin m) ℚ) :
    MvPolynomial.eval x (blockLinearChangeFamily B P) =
      MvPolynomial.eval (fun hj => ∑ j' : Fin m, B hj.1 hj.2 j' * x (hj.1, j')) P := by
  have hcomp : (MvPolynomial.aeval x).comp (blockLinearChangeFamily B) =
      MvPolynomial.aeval (fun hj : Fin p × Fin m => ∑ j' : Fin m, B hj.1 hj.2 j' * x (hj.1, j')) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨h, j⟩
    simp [blockLinearChangeFamily]
  exact congrArg (fun f => f P) hcomp

private lemma blockDeg_add {p m : ℕ} (I₁ I₂ : (Fin p × Fin m) →₀ ℕ) (h : Fin p) :
    blockDeg (I₁ + I₂) h = blockDeg I₁ h + blockDeg I₂ h := by
  unfold blockDeg; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; rfl

private lemma blockDeg_zero {p m : ℕ} (h : Fin p) :
    blockDeg (0 : (Fin p × Fin m) →₀ ℕ) h = 0 := by
  simp [blockDeg]

private lemma blockDeg_single_same {p m : ℕ} (h : Fin p) (j : Fin m) :
    blockDeg (Finsupp.single (h, j) 1) h = 1 := by
  unfold blockDeg
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; exact Finsupp.single_eq_of_ne fun e => hj' (Prod.mk.inj e).2
  · simp

private lemma blockDeg_single_ne {p m : ℕ} {h h' : Fin p} (hne : h' ≠ h) (j : Fin m) :
    blockDeg (Finsupp.single (h, j) 1) h' = 0 := by
  unfold blockDeg
  apply Finset.sum_eq_zero; intro j' _
  exact Finsupp.single_eq_of_ne fun e => hne (Prod.mk.inj e).1

private lemma blockHasseDeriv_zero_eq {p m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin p × Fin m) R) :
    blockHasseDeriv 0 P = P := by
  ext β; rw [blockHasseDeriv_coeff]; simp

private lemma blockHasseDeriv_C {p m : ℕ} {R : Type*} [CommRing R]
    (I : (Fin p × Fin m) →₀ ℕ) (c : R) :
    blockHasseDeriv I (MvPolynomial.C c) = if I = 0 then MvPolynomial.C c else 0 := by
  by_cases hI : I = 0
  · subst hI; simp [blockHasseDeriv_zero_eq]
  · rw [ite_eq_right hI]
    ext β; rw [blockHasseDeriv_coeff, MvPolynomial.coeff_C, ite_eq_right]
    · simp
    · intro h0; apply hI; ext u
      have := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f u) h0
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at this
      exact Nat.eq_zero_of_add_eq_zero_left this.symm

private lemma blockHasseDeriv_X_eval {p m : ℕ} {R : Type*} [CommRing R]
    (I : (Fin p × Fin m) →₀ ℕ) (hj : Fin p × Fin m) :
    blockHasseDeriv I (MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) R) =
      if I = 0 then MvPolynomial.X hj
      else if I = Finsupp.single hj 1 then 1
      else 0 := by
  by_cases hI0 : I = 0
  · subst hI0; simp [blockHasseDeriv_zero_eq]
  · rw [ite_eq_right hI0]
    by_cases hI1 : I = Finsupp.single hj 1
    · subst hI1; rw [ite_eq_left rfl]
      ext β; rw [blockHasseDeriv_coeff, MvPolynomial.coeff_X]
      by_cases hβ0 : β = 0
      · subst hβ0; simp
      · rw [show (1 : MvPolynomial (Fin p × Fin m) R).coeff β = 0 by
            rw [show (1 : MvPolynomial (Fin p × Fin m) R) = MvPolynomial.C 1 by rfl,
              MvPolynomial.coeff_C, ite_eq_right (Ne.symm hβ0)],
          ite_eq_right]
        · ring
        · intro heq; apply hβ0
          exact add_right_cancel (heq.symm.trans (zero_add _).symm)
    · rw [ite_eq_right hI1]
      ext β; rw [blockHasseDeriv_coeff, MvPolynomial.coeff_X, ite_eq_right]
      · simp
      · intro heq
        have hsum_eq : ∑ u : Fin p × Fin m, (Finsupp.single hj 1 : (Fin p × Fin m) →₀ ℕ) u =
            ∑ u : Fin p × Fin m, (β + I) u := by rw [heq]
        simp only [Finsupp.add_apply] at hsum_eq
        rw [Finset.sum_add_distrib] at hsum_eq
        have h1 : ∑ u : Fin p × Fin m, (Finsupp.single hj 1 : (Fin p × Fin m) →₀ ℕ) u = 1 := by simp
        have hI_pos : 1 ≤ ∑ u : Fin p × Fin m, I u := by
          by_contra hlt; push Not at hlt; apply hI0; ext u
          exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ u : Fin p × Fin m, I u = 0))
            u (Finset.mem_univ u)
        have hβ0 : β = 0 := by
          ext u
          exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ u : Fin p × Fin m, β u = 0))
            u (Finset.mem_univ u)
        subst hβ0; simp at heq
        exact hI1 heq.symm

/-- Taylor shift algebra homomorphism sending `X hj ↦ C (a hj) + X hj`. -/
noncomputable def blockShift {p m : ℕ} (a : Fin p × Fin m → ℚ) :
    MvPolynomial (Fin p × Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin p × Fin m) ℚ :=
  MvPolynomial.aeval fun hj => MvPolynomial.C (a hj) + MvPolynomial.X hj

/-- Key Taylor identity: `(blockShift a P).coeff I = eval a (blockHasseDeriv I P)`. -/
lemma coeff_blockShift_eq_eval_blockHasseDeriv {p m : ℕ}
    (a : Fin p × Fin m → ℚ) (P : MvPolynomial (Fin p × Fin m) ℚ)
    (I : (Fin p × Fin m) →₀ ℕ) :
    (blockShift a P).coeff I = MvPolynomial.eval a (blockHasseDeriv I P) := by
  induction P using MvPolynomial.induction_on generalizing I with
  | C c =>
    rw [show blockShift a (MvPolynomial.C c) = MvPolynomial.C c by simp [blockShift],
      MvPolynomial.coeff_C, blockHasseDeriv_C]
    by_cases h0 : I = 0
    · subst h0; simp
    · simp [h0, Ne.symm h0]
  | add f g ihf ihg =>
    rw [map_add, show ((blockShift a f + blockShift a g).coeff I) =
        (blockShift a f).coeff I + (blockShift a g).coeff I from
          congrArg (fun p => p I) (AddMonoidAlgebra.coeff_add (blockShift a f) (blockShift a g)),
      map_add, map_add, ihf, ihg]
  | mul_X f hj ihf =>
    rw [map_mul, show blockShift a (MvPolynomial.X hj) = MvPolynomial.C (a hj) + MvPolynomial.X hj by
        simp [blockShift],
      blockHasseDeriv_mul, map_sum]
    have hlhs : (blockShift a f * (MvPolynomial.C (a hj) + MvPolynomial.X hj)).coeff I =
        a hj * (blockShift a f).coeff I +
          if 1 ≤ I hj then (blockShift a f).coeff (I - Finsupp.single hj 1) else 0 := by
      rw [mul_add]
      have hadd : (blockShift a f * MvPolynomial.C (a hj) + blockShift a f * MvPolynomial.X hj).coeff I =
          (blockShift a f * MvPolynomial.C (a hj)).coeff I + (blockShift a f * MvPolynomial.X hj).coeff I :=
        congrArg (fun q => q I) (AddMonoidAlgebra.coeff_add
          (blockShift a f * MvPolynomial.C (a hj)) (blockShift a f * MvPolynomial.X hj))
      rw [hadd, mul_comm (blockShift a f) (MvPolynomial.C (a hj)), MvPolynomial.coeff_C_mul]
      congr 1
      rw [show MvPolynomial.X hj = MvPolynomial.monomial (Finsupp.single hj 1) (1 : ℚ) by
          simp [MvPolynomial.X],
        mul_comm, MvPolynomial.coeff_monomial_mul']
      by_cases hle : Finsupp.single hj 1 ≤ I
      · have h1 : 1 ≤ I hj := by simpa using hle hj
        simp [hle, h1]
      · have h1 : ¬ 1 ≤ I hj := by
          intro hge; apply hle; intro u
          by_cases hu : u = hj
          · subst hu; simpa using hge
          · simp [Finsupp.single_eq_of_ne hu]
        simp [hle, h1]
    rw [hlhs]
    have hrhs : ∑ x ∈ Finset.antidiagonal I,
        MvPolynomial.eval a (blockHasseDeriv x.1 f * blockHasseDeriv x.2 (MvPolynomial.X hj)) =
        a hj * MvPolynomial.eval a (blockHasseDeriv I f) +
          if 1 ≤ I hj then MvPolynomial.eval a (blockHasseDeriv (I - Finsupp.single hj 1) f) else 0 := by
      by_cases h1 : 1 ≤ I hj
      · rw [ite_eq_left h1]
        have hmem0 : (I, (0 : (Fin p × Fin m) →₀ ℕ)) ∈ Finset.antidiagonal I :=
          Finset.mem_antidiagonal.mpr (add_zero I)
        have hmem1 : (I - Finsupp.single hj 1, Finsupp.single hj 1) ∈ Finset.antidiagonal I := by
          rw [Finset.mem_antidiagonal]; ext u
          by_cases hu : u = hj
          · subst hu; simp; omega
          · simp [Finsupp.single_eq_of_ne hu]
        have hne_pair : (I, (0 : (Fin p × Fin m) →₀ ℕ)) ≠
            (I - Finsupp.single hj 1, Finsupp.single hj 1) := by
          intro e
          have := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f hj) (Prod.mk.inj e).2
          simp at this
        have hsub : ({(I, 0), (I - Finsupp.single hj 1, Finsupp.single hj 1)} :
            Finset (((Fin p × Fin m) →₀ ℕ) × ((Fin p × Fin m) →₀ ℕ))) ⊆ Finset.antidiagonal I := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hmem0
          · rw [Finset.mem_singleton.mp hx2]; exact hmem1
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hne_pair, blockHasseDeriv_X_eval, blockHasseDeriv_X_eval]
          have hs_ne : Finsupp.single hj 1 ≠ (0 : (Fin p × Fin m) →₀ ℕ) := by
            intro e
            have := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f hj) e
            simp at this
          simp [hs_ne, mul_comm]
        · rintro ⟨x1, x2⟩ hx hnot
          have hx_sum := Finset.mem_antidiagonal.mp hx
          rw [blockHasseDeriv_X_eval]
          split_ifs with hx0 hx1
          · dsimp only at hx0; subst hx0; simp at hx_sum; subst hx_sum
            exact absurd (Finset.mem_insert_self _ _) hnot
          · dsimp only at hx1; subst hx1
            have hx1_eq : x1 = I - Finsupp.single hj 1 := by
              ext u
              have hu := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f u) hx_sum
              simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hu ⊢
              omega
            subst hx1_eq
            exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)) hnot
          · simp
      · rw [ite_eq_right h1, add_zero]
        rw [Finset.sum_eq_single (I, 0)]
        · rw [blockHasseDeriv_X_eval]; simp [mul_comm]
        · rintro ⟨x1, x2⟩ hx hne
          have hx_sum := Finset.mem_antidiagonal.mp hx
          rw [blockHasseDeriv_X_eval]
          split_ifs with hx0 hx1
          · dsimp only at hx0; subst hx0; simp at hx_sum; subst hx_sum; exact absurd rfl hne
          · dsimp only at hx1; subst hx1
            have := congrArg (fun f : (Fin p × Fin m) →₀ ℕ => f hj) hx_sum
            simp at this; omega
          · simp
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero I)) hnot
    rw [hrhs, ihf]
    split_ifs with h1
    · rw [ihf]
    · rfl

/-- `blockShift` commutes with `blockLinearChangeFamily`. -/
lemma blockShift_comp_blockLinearChangeFamily {p m : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin m) ℚ)
    (x : Fin p × Fin m → ℚ) :
    (blockShift x).comp (blockLinearChangeFamily B) =
      (blockLinearChangeFamily B).comp
        (blockShift (fun hj => ∑ j' : Fin m, B hj.1 hj.2 j' * x (hj.1, j'))) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨h, j⟩
  simp only [AlgHom.comp_apply, blockLinearChangeFamily, blockShift, MvPolynomial.aeval_X,
    map_sum, map_mul, map_add, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, mul_add,
    Finset.sum_add_distrib]

/-- `blockLinearChangeFamily` preserves block degrees of every monomial. -/
lemma blockDeg_mem_support_blockLinearChangeFamily {p m : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin m) ℚ)
    (J : (Fin p × Fin m) →₀ ℕ)
    {I : (Fin p × Fin m) →₀ ℕ}
    (hI : I ∈ (blockLinearChangeFamily B (MvPolynomial.monomial J 1)).support)
    (h : Fin p) :
    blockDeg I h = blockDeg J h := by
  have hmul : ∀ (f g : MvPolynomial (Fin p × Fin m) ℚ) (d₁ d₂ : Fin p → ℕ),
      (∀ α ∈ f.support, ∀ h', blockDeg α h' = d₁ h') →
      (∀ α ∈ g.support, ∀ h', blockDeg α h' = d₂ h') →
      ∀ α ∈ (f * g).support, ∀ h', blockDeg α h' = d₁ h' + d₂ h' := by
    intro f g d₁ d₂ hf hg α hα h'
    have hc := MvPolynomial.mem_support_iff.mp hα
    rw [MvPolynomial.coeff_mul] at hc
    obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hu := hf u (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) h'
    have hv := hg v (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) h'
    rw [← Finset.mem_antidiagonal.mp huv, blockDeg_add, hu, hv]
  have hlin : ∀ (hj : Fin p × Fin m) (α : (Fin p × Fin m) →₀ ℕ),
      α ∈ (blockLinearChangeFamily B (MvPolynomial.X hj)).support →
      ∀ h', blockDeg α h' = if h' = hj.1 then 1 else 0 := by
    intro hj α hα h'
    have hc := MvPolynomial.mem_support_iff.mp hα
    simp only [blockLinearChangeFamily, MvPolynomial.aeval_X, MvPolynomial.coeff_sum] at hc
    obtain ⟨j', _, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hj'
    split_ifs at hj' with heq
    · subst heq
      by_cases hh : h' = hj.1
      · subst hh; simp [blockDeg_single_same]
      · simp [hh, blockDeg_single_ne hh]
    · simp at hj'
  have hpow : ∀ (hj : Fin p × Fin m) (n : ℕ) (α : (Fin p × Fin m) →₀ ℕ),
      α ∈ (blockLinearChangeFamily B (MvPolynomial.X hj ^ n)).support →
      ∀ h', blockDeg α h' = if h' = hj.1 then n else 0 := by
    intro hj n
    induction n with
    | zero =>
      intro α hα h'
      simp only [pow_zero, map_one] at hα
      have hc := MvPolynomial.mem_support_iff.mp hα
      rw [show (1 : MvPolynomial (Fin p × Fin m) ℚ) = MvPolynomial.C 1 by rfl,
        MvPolynomial.coeff_C] at hc
      split_ifs at hc with h0
      · subst h0; simp [blockDeg_zero]
      · exact absurd rfl hc
    | succ n ih =>
      intro α hα h'
      rw [pow_succ', map_mul] at hα
      have := hmul _ _ (fun u => if u = hj.1 then 1 else 0)
        (fun u => if u = hj.1 then n else 0) (hlin hj) ih α hα h'
      split_ifs at this ⊢ <;> omega
  have hprod : ∀ (s : Finset (Fin p × Fin m)) (α : (Fin p × Fin m) →₀ ℕ),
      α ∈ (∏ hj ∈ s, blockLinearChangeFamily B (MvPolynomial.X hj ^ J hj)).support →
      ∀ h', blockDeg α h' = ∑ hj ∈ s, if h' = hj.1 then J hj else 0 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      intro α hα h'
      simp only [Finset.prod_empty, Finset.sum_empty] at hα ⊢
      have hc := MvPolynomial.mem_support_iff.mp hα
      rw [show (1 : MvPolynomial (Fin p × Fin m) ℚ) = MvPolynomial.C 1 by rfl,
        MvPolynomial.coeff_C] at hc
      split_ifs at hc with h0
      · subst h0; simp [blockDeg_zero]
      · exact absurd rfl hc
    | insert a s ha ih =>
      intro α hα h'
      rw [Finset.prod_insert ha] at hα
      rw [Finset.sum_insert ha]
      exact hmul _ _ (fun u => if u = a.1 then J a else 0)
        (fun u => ∑ hj ∈ s, if u = hj.1 then J hj else 0)
        (hpow a (J a)) ih α hα h'
  rw [MvPolynomial.monomial_eq, map_mul,
    show blockLinearChangeFamily B (MvPolynomial.C (1 : ℚ)) = 1 by simp [blockLinearChangeFamily],
    one_mul, Finsupp.prod, map_prod] at hI
  rw [hprod J.support I hI h]
  have hsum_eq : ∑ hj ∈ J.support, (if h = hj.1 then J hj else 0) =
      ∑ hj : Fin p × Fin m, (if h = hj.1 then J hj else 0) :=
    Finset.sum_subset (Finset.subset_univ _) fun hj _ hnot => by
      simp [Finsupp.notMem_support_iff.mp hnot]
  rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_eq_single h]
  · simp [blockDeg]
  · intro h' _ hh'; simp [Ne.symm hh']
  · simp

/-- **Exact chain-rule vanishing under block-wise linear coordinate changes**:
If `blockHasseDeriv J P` vanishes at `B x` for every multi-index `J` with the same block
degrees as `I` (`∀ h, blockDeg J h = blockDeg I h`), then
`blockHasseDeriv I (blockLinearChangeFamily B P)` vanishes at `x`. -/
theorem eval_blockHasseDeriv_blockLinearChangeFamily_eq_zero {p m : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin m) ℚ)
    (x : Fin p × Fin m → ℚ)
    (P : MvPolynomial (Fin p × Fin m) ℚ)
    (I : (Fin p × Fin m) →₀ ℕ)
    (hvan : ∀ J : (Fin p × Fin m) →₀ ℕ, (∀ h : Fin p, blockDeg J h = blockDeg I h) →
      MvPolynomial.eval (fun hj => ∑ j' : Fin m, B hj.1 hj.2 j' * x (hj.1, j'))
        (blockHasseDeriv J P) = 0) :
    MvPolynomial.eval x (blockHasseDeriv I (blockLinearChangeFamily B P)) = 0 := by
  let y : Fin p × Fin m → ℚ := fun hj => ∑ j' : Fin m, B hj.1 hj.2 j' * x (hj.1, j')
  rw [← coeff_blockShift_eq_eval_blockHasseDeriv]
  have hcomm := congrArg (fun f => f P) (blockShift_comp_blockLinearChangeFamily B x)
  change (blockShift x (blockLinearChangeFamily B P)).coeff I = 0
  have hcomm' : blockShift x (blockLinearChangeFamily B P) =
      blockLinearChangeFamily B (blockShift y P) := hcomm
  rw [hcomm']
  conv_lhs => rw [(blockShift y P).as_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro J hJ
  have hne_deg : ∃ h : Fin p, blockDeg J h ≠ blockDeg I h := by
    by_contra hall; push Not at hall
    have hc : (blockShift y P).coeff J = 0 := by
      rw [coeff_blockShift_eq_eval_blockHasseDeriv]
      exact hvan J hall
    exact MvPolynomial.mem_support_iff.mp hJ hc
  obtain ⟨h, hh⟩ := hne_deg
  rw [show MvPolynomial.monomial J ((blockShift y P).coeff J) =
      MvPolynomial.C ((blockShift y P).coeff J) * MvPolynomial.monomial J 1 by
        rw [MvPolynomial.C_mul_monomial, mul_one],
    map_mul, show blockLinearChangeFamily B (MvPolynomial.C ((blockShift y P).coeff J)) =
      MvPolynomial.C ((blockShift y P).coeff J) by simp [blockLinearChangeFamily],
    MvPolynomial.coeff_C_mul]
  have h0 : (blockLinearChangeFamily B (MvPolynomial.monomial J 1)).coeff I = 0 := by
    by_contra hne
    have hdeg := blockDeg_mem_support_blockLinearChangeFamily B J
      (MvPolynomial.mem_support_iff.mpr hne) h
    exact hh hdeg.symm
  rw [h0, mul_zero]

/-- **Transformed hyperplane vanishing → lower bound on pivot-degree weight**:
If `Q : MvPolynomial (Fin p × Fin m) ℚ` satisfies that `blockHasseDeriv I Q` vanishes on
`{x | ∀ h, x (h, j0 h) = 0}` for every `I` with `blockWeight r I < σ`, then every
monomial `α ∈ Q.support` satisfies `σ ≤ ∑ h : Fin p, (α (h, j0 h) : ℝ) / (r h : ℝ)`. -/
theorem blockWeight_ge_of_transformed_vanish {p m : ℕ}
    (j0 : Fin p → Fin m) (r : Fin p → ℕ) (σ : ℝ)
    (Q : MvPolynomial (Fin p × Fin m) ℚ)
    (hvan : ∀ I : (Fin p × Fin m) →₀ ℕ, blockWeight r I < σ →
      ∀ x : Fin p × Fin m → ℚ, (∀ h : Fin p, x (h, j0 h) = 0) →
        MvPolynomial.eval x (blockHasseDeriv I Q) = 0) :
    ∀ α ∈ Q.support, σ ≤ ∑ h : Fin p, (α (h, j0 h) : ℝ) / (r h : ℝ) := by
  intro α hα
  by_contra hlt; push Not at hlt
  let I : (Fin p × Fin m) →₀ ℕ := ∑ h : Fin p, Finsupp.single (h, j0 h) (α (h, j0 h))
  have hI_piv : ∀ h : Fin p, I (h, j0 h) = α (h, j0 h) := fun h => by
    dsimp [I]; rw [Finset.sum_apply', Finset.sum_eq_single h]
    · simp
    · intro b _ hb; exact Finsupp.single_eq_of_ne fun e => hb (Prod.mk.inj e).1.symm
    · simp
  have hI_other : ∀ hj : Fin p × Fin m, hj.2 ≠ j0 hj.1 → I hj = 0 := fun hj hne => by
    dsimp [I]; rw [Finset.sum_apply']
    apply Finset.sum_eq_zero; intro b _
    exact Finsupp.single_eq_of_ne fun e => by
      have h1 := (Prod.mk.inj e).1; have h2 := (Prod.mk.inj e).2
      subst h1; exact hne h2
  have hI_wt : blockWeight r I = ∑ h : Fin p, (α (h, j0 h) : ℝ) / (r h : ℝ) := by
    unfold blockWeight
    apply Finset.sum_congr rfl; intro h _
    congr 1; exact_mod_cast (by
      unfold blockDeg; rw [Finset.sum_eq_single (j0 h)]
      · exact hI_piv h
      · intro j _ hj; exact hI_other (h, j) hj
      · simp : blockDeg I h = α (h, j0 h))
  have hI_lt : blockWeight r I < σ := hI_wt.symm ▸ hlt
  let D_Q := blockHasseDeriv I Q
  let proj : MvPolynomial (Fin p × Fin m) ℚ :=
    MvPolynomial.aeval (fun hj => if hj.2 = j0 hj.1 then 0 else MvPolynomial.X hj) D_Q
  have hproj_eval : ∀ x : Fin p × Fin m → ℚ, MvPolynomial.eval x proj = 0 := by
    intro x
    let x' : Fin p × Fin m → ℚ := fun hj => if hj.2 = j0 hj.1 then 0 else x hj
    have hcomp : (MvPolynomial.aeval x).comp
        (MvPolynomial.aeval (R := ℚ) fun hj : Fin p × Fin m =>
          if hj.2 = j0 hj.1 then (0 : MvPolynomial (Fin p × Fin m) ℚ) else MvPolynomial.X hj) =
        MvPolynomial.aeval x' := by
      apply MvPolynomial.algHom_ext; intro hj
      by_cases heq : hj.2 = j0 hj.1 <;> simp [x', heq]
    have h1 := congrArg (fun f => f D_Q) hcomp
    have h2 : MvPolynomial.eval x proj = MvPolynomial.eval x' D_Q := by
      simpa [proj, AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using h1
    exact h2.trans (hvan I hI_lt x' fun h => by simp [x'])
  have hproj_zero : proj = 0 := mvPoly_eq_zero_of_eval_eq_zero_rat proj hproj_eval
  let β := α - I
  have hβ_piv : ∀ h : Fin p, β (h, j0 h) = 0 := fun h => by
    change α (h, j0 h) - I (h, j0 h) = 0; rw [hI_piv h]; omega
  have hβ_add : β + I = α := by
    ext ⟨h, j⟩
    change (α (h, j) - I (h, j)) + I (h, j) = α (h, j)
    by_cases hj : j = j0 h
    · subst hj; rw [hI_piv h]; omega
    · rw [hI_other (h, j) hj]; simp
  have hch1 : (∏ hj : Fin p × Fin m, Nat.choose (β hj + I hj) (I hj) : ℕ) = 1 := by
    apply Finset.prod_eq_one; intro ⟨h, j⟩ _
    by_cases hj : j = j0 h
    · subst hj; rw [hβ_piv h, zero_add, Nat.choose_self]
    · rw [hI_other (h, j) hj, Nat.choose_zero_right]
  have hproj_coeff : proj.coeff β = Q.coeff α := by
    dsimp [proj]
    conv_lhs => rw [D_Q.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single β]
    · have hmon : MvPolynomial.aeval (fun hj : Fin p × Fin m =>
          if hj.2 = j0 hj.1 then (0 : MvPolynomial (Fin p × Fin m) ℚ) else MvPolynomial.X hj)
          (MvPolynomial.monomial β (D_Q.coeff β)) =
          MvPolynomial.monomial β (D_Q.coeff β) := by
        rw [MvPolynomial.monomial_eq, map_mul,
          show MvPolynomial.aeval _ (MvPolynomial.C (D_Q.coeff β)) = MvPolynomial.C (D_Q.coeff β) by simp,
          Finsupp.prod, map_prod]
        congr 1; apply Finset.prod_congr rfl; intro ⟨h, j⟩ hmem
        have hne : j ≠ j0 h := fun e => by
          subst e; exact (Finsupp.mem_support_iff.mp hmem) (hβ_piv h)
        simp [hne]
      rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      dsimp [D_Q]; rw [blockHasseDeriv_coeff, hβ_add, hch1]; simp
    · intro γ _ hγ
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
        Finsupp.prod, map_prod]
      by_cases hzero : ∃ h : Fin p, γ (h, j0 h) ≠ 0
      · obtain ⟨h, hh⟩ := hzero
        have hmem : (h, j0 h) ∈ γ.support := Finsupp.mem_support_iff.mpr hh
        have hprod0 : (∏ hj ∈ γ.support,
            (MvPolynomial.aeval fun u : Fin p × Fin m =>
              if u.2 = j0 u.1 then (0 : MvPolynomial (Fin p × Fin m) ℚ) else MvPolynomial.X u)
              ((MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) ℚ) ^ γ hj)) = 0 :=
          Finset.prod_eq_zero hmem (by simp [zero_pow hh])
        rw [hprod0, mul_zero]; simp
      · push Not at hzero
        have hmon : (∏ hj ∈ γ.support,
            (MvPolynomial.aeval fun u : Fin p × Fin m =>
              if u.2 = j0 u.1 then (0 : MvPolynomial (Fin p × Fin m) ℚ) else MvPolynomial.X u)
              ((MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) ℚ) ^ γ hj)) =
            ∏ hj ∈ γ.support, (MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) ℚ) ^ γ hj := by
          apply Finset.prod_congr rfl; intro ⟨h, j⟩ hmem
          have hne : j ≠ j0 h := fun e => by
            subst e; exact (Finsupp.mem_support_iff.mp hmem) (hzero h)
          simp [hne]
        rw [hmon, show MvPolynomial.C (D_Q.coeff γ) *
            ∏ hj ∈ γ.support, (MvPolynomial.X hj : MvPolynomial (Fin p × Fin m) ℚ) ^ γ hj =
            MvPolynomial.monomial γ (D_Q.coeff γ) by rw [MvPolynomial.monomial_eq, Finsupp.prod],
          MvPolynomial.coeff_monomial, ite_eq_right hγ]
    · intro hnot; exfalso; apply hnot
      rw [MvPolynomial.mem_support_iff]
      dsimp [D_Q]; rw [blockHasseDeriv_coeff, hβ_add, hch1]
      simpa using MvPolynomial.mem_support_iff.mp hα
  have hc0 := congrArg (fun f : MvPolynomial (Fin p × Fin m) ℚ => f.coeff β) hproj_zero
  rw [hproj_coeff, show (0 : MvPolynomial (Fin p × Fin m) ℚ).coeff β = 0 by simp] at hc0
  exact (MvPolynomial.mem_support_iff.mp hα) hc0

end BlockLinearTransfer

/-! ### 3. Penultimate-minimum & Hodge–star dual-normal bridges for `m ≥ 3` -/

section PenultimateHodgeBridge

/-- **Orthogonal hyperplane basis from small penultimate minimum**:
For `m ≥ 2`, `M.det ≠ 0`, `A_i > 0`, if
`m * succMin M A ⟨m - 2, _⟩ * succMin (dualMatrix M) A⁻¹ ⟨0, _⟩ < 1`,
then there exist a **primitive** nonzero dual normal `w : Fin m → ℤ` attaining `λ_0^*`
and `m - 1` linearly independent integer vectors `u : Fin (m - 1) → Fin m → ℤ`
orthogonal to `w` with `|(M *ᵥ u k) i| ≤ succMin M A ⟨m - 2, _⟩ * A i`. -/
theorem exists_orth_basis_of_small_penultimate_min {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    (hsmall : (m : ℝ) * succMin M A ⟨m - 2, by omega⟩ *
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ < 1) :
    ∃ (w : Fin m → ℤ) (u : Fin (m - 1) → Fin m → ℤ),
      w ≠ 0 ∧
      (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j)) ∧
      (∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
        succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ * (A i)⁻¹) ∧
      LinearIndependent ℚ (fun k j => (u k j : ℚ)) ∧
      (∀ k : Fin (m - 1), dotProduct (u k) w = 0) ∧
      (∀ k : Fin (m - 1), ∀ i : Fin m,
        |(M.mulVec (intVecToReal (u k))) i| ≤ succMin M A ⟨m - 2, by omega⟩ * A i) := by
  have hdual_det : (dualMatrix M).det ≠ 0 := by
    rw [dualMatrix_det]; exact inv_ne_zero hdet
  have hAinv : ∀ i : Fin m, 0 < (A i)⁻¹ := fun i => inv_pos.mpr (hA i)
  obtain ⟨w_vec, hw_li, hw_bd⟩ := succMin_attained hdual_det hAinv ⟨0, by omega⟩
  have hw0_ne : w_vec 0 ≠ 0 := by
    intro h0
    apply hw_li.ne_zero 0
    ext j; simp [intVecToReal, h0]
  obtain ⟨g, w, hg_ge1, hw_ne, hmul, hprim, horth⟩ := exists_primitive_int_vec hw0_ne
  have hw_bd' : ∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ * (A i)⁻¹ := by
    intro i
    have hscale : (g : ℝ) * |((dualMatrix M).mulVec (intVecToReal w)) i| =
        |((dualMatrix M).mulVec (intVecToReal (w_vec 0))) i| := by
      have hv : intVecToReal (w_vec 0) = (g : ℝ) • intVecToReal w := by
        ext j; simp [intVecToReal, hmul j]
      rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g)]
    have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge1
    calc |((dualMatrix M).mulVec (intVecToReal w)) i|
        = 1 * |((dualMatrix M).mulVec (intVecToReal w)) i| := (one_mul _).symm
      _ ≤ (g : ℝ) * |((dualMatrix M).mulVec (intVecToReal w)) i| :=
          mul_le_mul_of_nonneg_right hg_r (abs_nonneg _)
      _ = |((dualMatrix M).mulVec (intVecToReal (w_vec 0))) i| := hscale
      _ ≤ succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ * (A i)⁻¹ := hw_bd 0 i
  obtain ⟨u_full, hu_li_r, hu_bd⟩ := exists_succMin_basis hdet hA
  let u : Fin (m - 1) → Fin m → ℤ := fun k => u_full ⟨k.1, by omega⟩
  have hu_li_q : LinearIndependent ℚ (fun k j => (u k j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc_r : ∑ k' : Fin (m - 1), (c k' : ℝ) • intVecToReal (u k') = 0 := by
      ext j
      have := congrFun hc j
      have hq : ((∑ k' : Fin (m - 1), c k' * (u k' j : ℚ) : ℚ) : ℝ) = 0 := by
        have h0 : ∑ k' : Fin (m - 1), c k' * (u k' j : ℚ) = 0 := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        rw [h0, Rat.cast_zero]
      simpa [intVecToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hq
    have hli_sub : LinearIndependent ℝ (fun k' : Fin (m - 1) => intVecToReal (u k')) :=
      hu_li_r.comp (fun k' : Fin (m - 1) => (⟨k'.1, by omega⟩ : Fin m))
        (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
    exact_mod_cast Fintype.linearIndependent_iff.mp hli_sub (fun k' => (c k' : ℝ)) hc_r k
  have hu_bd' : ∀ k : Fin (m - 1), ∀ i : Fin m,
      |(M.mulVec (intVecToReal (u k))) i| ≤ succMin M A ⟨m - 2, by omega⟩ * A i := by
    intro k i
    have hle : succMin M A ⟨k.1, by omega⟩ ≤ succMin M A ⟨m - 2, by omega⟩ :=
      succMin_mono M hA (Fin.mk_le_mk.mpr (by omega))
    exact (hu_bd ⟨k.1, by omega⟩ i).trans (mul_le_mul_of_nonneg_right hle (hA i).le)
  have hu_orth : ∀ k : Fin (m - 1), dotProduct (u k) w = 0 := fun k =>
    orth_of_small_dual_pairing hdet hA (hu_bd' k) hw_bd' hsmall
  exact ⟨w, u, hw_ne, hprim, hw_bd', hu_li_q, hu_orth, hu_bd'⟩

/-- **Compound-body / Hodge–star primitive dual normal from `n` small vectors**:
For `m = n + 1`, if `v : Fin n → Fin (n + 1) → ℤ` are `ℝ`-linearly independent with
`|(M *ᵥ v k) i| ≤ λ * A i`, then their Hodge-dual wedge product yields a **primitive**
nonzero integer vector `w : Fin (n + 1) → ℤ` satisfying:
- `∀ k, dotProduct (v k) w = 0`;
- `∀ i, |(dualMatrix M *ᵥ w) i| ≤ |M.det|⁻¹ * (∏ j, A j) * n! * λ^n * (A i)⁻¹`. -/
theorem compound_hodge_dual_normal_of_small_vectors {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hdet : M.det ≠ 0)
    (A : Fin (n + 1) → ℝ) (hA : ∀ i, 0 < A i)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (v : Fin n → Fin (n + 1) → ℤ)
    (hv_li : LinearIndependent ℝ (fun k => intVecToReal (v k)))
    (hv_bd : ∀ k i, |(M.mulVec (intVecToReal (v k))) i| ≤ lam * A i) :
    ∃ w : Fin (n + 1) → ℤ, w ≠ 0 ∧
      (∀ q : ℕ, q.Prime → ∃ j : Fin (n + 1), ¬ ((q : ℤ) ∣ w j)) ∧
      (∀ k : Fin n, dotProduct (v k) w = 0) ∧
      (∀ i : Fin (n + 1), |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
        |M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * (Nat.factorial n : ℝ) * lam ^ n * (A i)⁻¹) := by
  let x : ComboIdx (n + 1) n → ℤ := wedgeVec v
  have hx_real_ne : wedgeVec (fun k => intVecToReal (v k)) ≠ 0 :=
    (wedgeVec_ne_zero_iff_linearIndependent_real v).mpr hv_li
  have hx_ne : x ≠ 0 := by
    intro h0; apply hx_real_ne; ext I
    have hcast : ((x I : ℤ) : ℝ) = wedgeVec (fun k => intVecToReal (v k)) I := by
      unfold x wedgeVec; rw [Int.cast_det]; congr 1
    rw [← hcast, congrFun h0 I, Pi.zero_apply, Int.cast_zero]; rfl
  let w0 : Fin (n + 1) → ℤ := fun j => (-1 : ℤ) ^ j.1 * x (hodgeEquiv n j)
  have hw0_ne : w0 ≠ 0 := by
    intro h0; apply hx_ne; ext I
    let j := (hodgeEquiv n).symm I
    have hj := congrFun h0 j
    simp only [w0, Pi.zero_apply, mul_eq_zero] at hj
    have hsign : (-1 : ℤ) ^ j.1 ≠ 0 := pow_ne_zero _ (by norm_num)
    simpa [j] using hj.resolve_left hsign
  have hw0_orth : ∀ k : Fin n, dotProduct (v k) w0 = 0 := by
    intro k
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of fun r c => if h : c.1 < n then v ⟨c.1, h⟩ r else v k r
    have hW_det : W.det = 0 := by
      apply Matrix.det_zero_of_column_eq (i := Fin.last n) (j := k.castSucc)
      · intro e; have := congrArg Fin.val e; simp at this; omega
      · intro r; simp [W, k.isLt]
    -- Factor out `(-1)^n` from the Laplace expansion
    rw [Matrix.det_succ_column W (Fin.last n)] at hW_det
    have hsum_eq : ∑ j : Fin (n + 1),
        (-1 : ℤ) ^ (j.1 + (Fin.last n).1) * W j (Fin.last n) *
          (W.submatrix j.succAbove (Fin.last n).succAbove).det =
        (-1 : ℤ) ^ n * dotProduct (v k) w0 := by
      unfold dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      have hent : W j (Fin.last n) = v k j := by simp [W]
      have hsub : (W.submatrix j.succAbove (Fin.last n).succAbove).det = x (hodgeEquiv n j) := by
        unfold x wedgeVec hodgeEquiv; dsimp only; congr 1; ext a b
        have hb : ((Fin.last n).succAbove b) = b.castSucc := by simp [Fin.succAbove]
        simp [W]
      rw [hent, hsub, Fin.val_last, pow_add]
      dsimp [w0]; ring
    rw [hsum_eq, mul_eq_zero] at hW_det
    exact hW_det.resolve_left (pow_ne_zero _ (by norm_num))
  have hw0_bd : ∀ i : Fin (n + 1), |((dualMatrix M).mulVec (intVecToReal w0)) i| ≤
      |M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * (Nat.factorial n : ℝ) * lam ^ n * (A i)⁻¹ := by
    intro i
    have heq_mul : ((compoundMatrix (p := n) M).mulVec (fun J => (x J : ℝ))) (hodgeEquiv n i) =
        (-1 : ℝ) ^ i.1 * M.det * ((dualMatrix M).mulVec (intVecToReal w0)) i := by
      unfold Matrix.mulVec dotProduct
      rw [← Equiv.sum_comp (hodgeEquiv n), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; dsimp only
      rw [compoundMatrix_hodge_eq_dualMatrix M hdet i j]
      simp only [w0, intVecToReal, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [pow_add]; ring
    have heq_x : (fun J => (x J : ℝ)) = wedgeVec (fun k l => (v k l : ℝ)) := by
      ext J; unfold x wedgeVec; rw [Int.cast_det]; congr 1
    have hcomp_bd := compound_wedgeVec_bound M A (fun j => (hA j).le) (fun _ => lam) (fun _ => hlam)
      v hv_bd (hodgeEquiv n i)
    rw [← heq_x, heq_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      compoundBounds_hodgeEquiv A (fun j => (hA j).ne') i] at hcomp_bd
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcomp_bd
    have hdet_pos : 0 < |M.det| := abs_pos.mpr hdet
    have hdiv := (le_div_iff₀' hdet_pos).mpr hcomp_bd
    calc |((dualMatrix M).mulVec (intVecToReal w0)) i|
        ≤ ((Nat.factorial n : ℝ) * lam ^ n * ((∏ j : Fin (n + 1), A j) * (A i)⁻¹)) / |M.det| := hdiv
      _ = |M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * (Nat.factorial n : ℝ) * lam ^ n * (A i)⁻¹ := by ring
  obtain ⟨g, w, hg_ge1, hw_ne, hmul, hprim, horth⟩ := exists_primitive_int_vec hw0_ne
  refine ⟨w, hw_ne, hprim, fun k => (horth (v k)).mpr (hw0_orth k), fun i => ?_⟩
  have hscale : (g : ℝ) * |((dualMatrix M).mulVec (intVecToReal w)) i| =
      |((dualMatrix M).mulVec (intVecToReal w0)) i| := by
    have hv : intVecToReal w0 = (g : ℝ) • intVecToReal w := by
      ext j; simp [intVecToReal, hmul j]
    rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g)]
  have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge1
  calc |((dualMatrix M).mulVec (intVecToReal w)) i|
      = 1 * |((dualMatrix M).mulVec (intVecToReal w)) i| := (one_mul _).symm
    _ ≤ (g : ℝ) * |((dualMatrix M).mulVec (intVecToReal w)) i| :=
        mul_le_mul_of_nonneg_right hg_r (abs_nonneg _)
    _ = |((dualMatrix M).mulVec (intVecToReal w0)) i| := hscale
    _ ≤ |M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * (Nat.factorial n : ℝ) * lam ^ n * (A i)⁻¹ :=
        hw0_bd i

end PenultimateHodgeBridge

end Schmidt

end ExactOrderAlgebraic
