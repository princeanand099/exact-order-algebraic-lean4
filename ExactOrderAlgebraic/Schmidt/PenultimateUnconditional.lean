import ExactOrderAlgebraic.Schmidt.PenultimateFinite

/-!
# Unconditional Penultimate Minimum Finiteness for ALL `m ≥ 3`

Eliminates Bridge A (`((m - 1) * r h : ℝ) ≤ (Qh h) ^ (δ / 2)`) completely from
`PenultimateFinite.lean` via direct tangential-coefficient `ℓ¹`-norm bounding, and proves
`penultimate_min_finite_hyperplanes_nonvanishing` unconditionally for all `m ≥ 3`.

## Main Results
1. `blockTangentialSubstR`, `blockTangentialSubstZ`: tangential coordinate substitution
   homomorphisms over `ℝ` and `ℤ`.
2. `mvRealL1_blockTangentialSubstR_blockHasseDeriv_le`: direct `ℓ¹`-norm bound on
   `blockTangentialSubstR u (blockHasseDeriv I P)` with factor `((m + 1) * (m - 1)) ^ (∑ h, r h)`
   — **completely independent of `r h`**.
3. `eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_uncond`: vanishing of `blockHasseDeriv I P`
   on `∏ h, ker(w h)` whenever the direct tangential bound is `< 1` (no `r_h ≤ Q_h^(δ/2)` needed).
4. `no_well_spaced_hyperplane_scales_uncond`: unconditional version of
   `PenultimateFinite.no_well_spaced_hyperplane_scales` with full `δ` and zero Bridge A assumption.
5. `penultimate_min_finite_hyperplanes_nonvanishing`: unconditional finiteness of primitive
   hyperplane normals in the nonvanishing regime for ALL `m ≥ 3`.
-/

namespace ExactOrderAlgebraic.Schmidt

open Matrix MvPolynomial
open scoped BigOperators

/-! ### 1. Private `mvRealL1` helpers -/

private lemma mvRealL1_nonneg' {σ : Type*} (f : MvPolynomial σ ℝ) : 0 ≤ mvRealL1 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma mvRealL1_zero' {σ : Type*} : mvRealL1 (0 : MvPolynomial σ ℝ) = 0 := by
  simp [mvRealL1]

private lemma mvRealL1_add_le' {σ : Type*} (f g : MvPolynomial σ ℝ) :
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

private lemma mvRealL1_sum_le' {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    mvRealL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvRealL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvRealL1_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvRealL1_add_le' _ _).trans (add_le_add_right ih _)

private lemma mvRealL1_mul_le' {σ : Type*} (f g : MvPolynomial σ ℝ) :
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

private lemma mvRealL1_C_le' {σ : Type*} (c : ℝ) :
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

private lemma mvRealL1_X_le' {σ : Type*} (i : σ) :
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

private lemma abs_coeff_le_mvRealL1 {σ : Type*} (f : MvPolynomial σ ℝ) (γ : σ →₀ ℕ) :
    |f.coeff γ| ≤ mvRealL1 f := by
  classical
  by_cases hγ : γ ∈ f.support
  · exact Finset.single_le_sum (f := fun β => |f.coeff β|) (fun _ _ => abs_nonneg _) hγ
  · rw [MvPolynomial.notMem_support_iff.mp hγ, abs_zero]
    exact mvRealL1_nonneg' f

/-! ### 2. Direct Tangential-Coefficient Bound (NO `r_h` factor!) -/

/-- Block-wise tangential substitution over `ℝ`. -/
noncomputable def blockTangentialSubstR {p m : ℕ}
    (u : Fin p → Fin (m - 1) → Fin m → ℝ) :
    MvPolynomial (Fin p × Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin p × Fin (m - 1)) ℝ :=
  MvPolynomial.aeval fun hj =>
    ∑ k : Fin (m - 1), MvPolynomial.C (u hj.1 k hj.2) * MvPolynomial.X (hj.1, k)

/-- Block-wise tangential substitution over `ℤ`. -/
noncomputable def blockTangentialSubstZ {p m : ℕ}
    (u : Fin p → Fin (m - 1) → Fin m → ℤ) :
    MvPolynomial (Fin p × Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin p × Fin (m - 1)) ℤ :=
  MvPolynomial.aeval fun hj =>
    ∑ k : Fin (m - 1), MvPolynomial.C (u hj.1 k hj.2) * MvPolynomial.X (hj.1, k)

lemma map_blockTangentialSubstZ_eq_R {p m : ℕ}
    (u : Fin p → Fin (m - 1) → Fin m → ℤ)
    (F : MvPolynomial (Fin p × Fin m) ℤ) :
    MvPolynomial.map (Int.castRingHom ℝ) (blockTangentialSubstZ u F) =
      blockTangentialSubstR (fun h k j => (u h k j : ℝ))
        (MvPolynomial.map (Int.castRingHom ℝ) F) := by
  have hcomm : (MvPolynomial.map (Int.castRingHom ℝ)).comp (blockTangentialSubstZ u).toRingHom =
      (blockTangentialSubstR (fun h k j => (u h k j : ℝ))).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℝ)) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [blockTangentialSubstZ, blockTangentialSubstR]
    · rintro ⟨h, j⟩; simp [blockTangentialSubstZ, blockTangentialSubstR]
  exact congrArg (fun f => f F) hcomm

lemma map_blockTangentialSubstZ_eq_Q {p m : ℕ}
    (u : Fin p → Fin (m - 1) → Fin m → ℤ)
    (F : MvPolynomial (Fin p × Fin m) ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (blockTangentialSubstZ u F) =
      blockTangentialSubst (fun h k j => (u h k j : ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) F) := by
  have hcomm : (MvPolynomial.map (Int.castRingHom ℚ)).comp (blockTangentialSubstZ u).toRingHom =
      (blockTangentialSubst (fun h k j => (u h k j : ℚ))).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [blockTangentialSubstZ, blockTangentialSubst]
    · rintro ⟨h, j⟩; simp [blockTangentialSubstZ, blockTangentialSubst]
  exact congrArg (fun f => f F) hcomm

/-- **Direct tangential-coefficient `ℓ¹`-norm bound** (completely independent of `r h`!):
Multiplies the `eval_blockHasseDeriv_balanced_abs_le` bound by only `(m - 1) ^ (∑ h, r h)`. -/
theorem mvRealL1_blockTangentialSubstR_blockHasseDeriv_le {p m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (P : MvPolynomial (Fin p × Fin m) ℤ)
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h)
    {ε δ T₀ T₁ : ℝ} (_hε : 0 ≤ ε) (hδ : 0 < δ)
    (c : Fin m → ℝ) (hc : ∑ i : Fin m, c i = 0)
    (hQ_hom : isBlockHomog r (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)))
    (hQ_bal : ∀ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
      ∀ i : Fin m, |∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))| ≤ ε * (p : ℝ))
    (I : (Fin p × Fin m) →₀ ℕ)
    (u : Fin p → Fin (m - 1) → Fin m → ℤ)
    (Qh : Fin p → ℝ) (hQh_pos : ∀ h, 1 ≤ Qh h)
    (hT_lo : ∀ h, T₀ ≤ (r h : ℝ) * Real.log (Qh h))
    (hT_hi : ∀ h, (r h : ℝ) * Real.log (Qh h) ≤ T₁)
    (hu_bd : ∀ h k i, |(M.mulVec (intVecToReal (u h k))) i| ≤ (Qh h) ^ (c i - δ))
    {C_M c_max : ℝ} (hCM1 : 1 ≤ C_M) (hCM : ∀ i j : Fin m, |M i j| ≤ C_M)
    (hc_max : ∀ i : Fin m, |c i| ≤ c_max) :
    let Q := blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)
    mvRealL1 (blockTangentialSubstR (fun h k j => (u h k j : ℝ))
      (MvPolynomial.map (Int.castRingHom ℝ) (blockHasseDeriv I P))) ≤
      (∑ β ∈ Q.support, |Q.coeff β|) *
        ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
          C_M ^ (∑ h : Fin p, blockDeg I h)) *
        Real.exp (-δ * (p : ℝ) * T₀ +
          (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
          (c_max + δ) * blockWeight r I * T₁) := by
  intro Q
  let uR : Fin p → Fin (m - 1) → Fin m → ℝ := fun h k j => (u h k j : ℝ)
  let Φ := blockTangentialSubstR uR
  have hpos_Qh : ∀ h, 0 < Qh h := fun h => by linarith [hQh_pos h]
  have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
  let G : Fin p × Fin m → ℝ := fun hi => (Qh hi.1) ^ (c hi.2 - δ)
  let W : Fin p → ℝ := fun h => C_M * (Qh h) ^ (c_max + δ)
  have hG_pos : ∀ hi, 0 < G hi := fun hi => Real.rpow_pos_of_pos (hpos_Qh hi.1) _
  have hW_nn : ∀ h, 0 ≤ W h := fun h =>
    mul_nonneg (by linarith) (Real.rpow_pos_of_pos (hpos_Qh h) _).le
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
  -- Single linear factor bound in tangential `ℓ¹`-norm
  have hL_bd : ∀ (hi : Fin p × Fin m) (I' : (Fin p × Fin m) →₀ ℕ),
      mvRealL1 (Φ (blockHasseDeriv I' (blockLinearChange M (MvPolynomial.X hi)))) ≤
        if I' = 0 ∨ ∃ j : Fin m, I' = Finsupp.single (hi.1, j) 1 then
          ((m - 1 : ℕ) : ℝ) * G hi * ∏ h : Fin p, W h ^ (blockDeg I' h)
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
      have hΦ_eq : Φ (∑ j : Fin m, MvPolynomial.C (M hi.2 j) * MvPolynomial.X (hi.1, j)) =
          ∑ k : Fin (m - 1), MvPolynomial.C ((M.mulVec (intVecToReal (u hi.1 k))) hi.2) *
            MvPolynomial.X (hi.1, k) := by
        simp only [Φ, blockTangentialSubstR, map_sum, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
        rfl
      rw [hΦ_eq]
      refine (mvRealL1_sum_le' Finset.univ _).trans ?_
      calc ∑ k : Fin (m - 1),
              mvRealL1 (MvPolynomial.C ((M.mulVec (intVecToReal (u hi.1 k))) hi.2) *
                MvPolynomial.X (hi.1, k))
          ≤ ∑ k : Fin (m - 1), |(M.mulVec (intVecToReal (u hi.1 k))) hi.2| * 1 := by
            apply Finset.sum_le_sum; intro k _
            exact (mvRealL1_mul_le' _ _).trans (mul_le_mul (mvRealL1_C_le' _) (mvRealL1_X_le' _)
              (mvRealL1_nonneg' _) (abs_nonneg _))
        _ ≤ ∑ _k : Fin (m - 1), G hi := by
            apply Finset.sum_le_sum; intro k _
            rw [mul_one]; exact hu_bd hi.1 k hi.2
        _ = ((m - 1 : ℕ) : ℝ) * G hi := by simp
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
        rw [hder, show Φ (MvPolynomial.C (M hi.2 j₀)) = MvPolynomial.C (M hi.2 j₀) by
          simp [Φ, blockTangentialSubstR]]
        have hW_eq : ∏ h : Fin p, W h ^ (blockDeg (Finsupp.single (hi.1, j₀) 1) h) = W hi.1 := by
          rw [Finset.prod_eq_single hi.1]
          · have hbd1 : blockDeg (Finsupp.single (hi.1, j₀) 1) hi.1 = 1 := by
              unfold blockDeg; rw [Finset.sum_eq_single j₀]
              · simp
              · intro j _ hj; exact Finsupp.single_eq_of_ne fun e => hj (Prod.mk.inj e).2
              · intro hm'; exact absurd (Finset.mem_univ j₀) hm'
            rw [hbd1, pow_one]
          · intro h _ hh
            have hbd0 : blockDeg (Finsupp.single (hi.1, j₀) 1) h = 0 := by
              unfold blockDeg; apply Finset.sum_eq_zero; intro j _
              exact Finsupp.single_eq_of_ne fun e => hh (Prod.mk.inj e).1
            rw [hbd0, pow_zero]
          · intro hm'; exact absurd (Finset.mem_univ hi.1) hm'
        rw [hW_eq]
        calc mvRealL1 (MvPolynomial.C (M hi.2 j₀) : MvPolynomial (Fin p × Fin (m - 1)) ℝ)
            ≤ |M hi.2 j₀| := mvRealL1_C_le' _
          _ ≤ C_M := hCM hi.2 j₀
          _ ≤ G hi * W hi.1 := hC_le_GW hi
          _ = 1 * (G hi * W hi.1) := (one_mul _).symm
          _ ≤ ((m - 1 : ℕ) : ℝ) * (G hi * W hi.1) :=
              mul_le_mul_of_nonneg_right hm1_ge1 (mul_nonneg (hG_pos hi).le (hW_nn hi.1))
          _ = ((m - 1 : ℕ) : ℝ) * G hi * W hi.1 := by ring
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
        rw [hder0, map_zero, mvRealL1_zero']
  -- Induction on a list of linear factors
  have hlist_bd : ∀ (L : List (Fin p × Fin m)) (I' : (Fin p × Fin m) →₀ ℕ),
      mvRealL1 (Φ (blockHasseDeriv I' ((L.map fun hi => blockLinearChange M (MvPolynomial.X hi)).prod))) ≤
        (((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ L.length * (L.map G).prod *
          ∏ h : Fin p, W h ^ (blockDeg I' h) := by
    intro L
    induction L with
    | nil =>
      intro I'
      simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul]
      by_cases hI0 : I' = 0
      · subst hI0
        have h0 : blockHasseDeriv 0 (1 : MvPolynomial (Fin p × Fin m) ℝ) = 1 := by
          ext α; rw [blockHasseDeriv_coeff]; simp
        rw [h0, map_one]
        simp only [blockDeg, Finsupp.zero_apply, Finset.sum_const_zero, pow_zero,
          Finset.prod_const_one]
        exact (mvRealL1_C_le' 1).trans_eq abs_one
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
        rw [h0, map_zero, mvRealL1_zero']
        exact Finset.prod_nonneg fun h _ => pow_nonneg (hW_nn h) _
    | cons hd tl ih =>
      intro I'
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [blockHasseDeriv_mul, map_sum]
      refine (mvRealL1_sum_le' _ _).trans ?_
      let allowed : Finset ((Fin p × Fin m) →₀ ℕ) :=
        insert 0 (Finset.univ.image fun j : Fin m => Finsupp.single (hd.1, j) 1)
      have hall_card : allowed.card ≤ m + 1 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
          (f := fun j : Fin m => Finsupp.single (hd.1, j) 1)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      let rhs : ℝ := ((m - 1 : ℕ) : ℝ) * (((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ tl.length *
        (G hd * (tl.map G).prod) * ∏ h : Fin p, W h ^ (blockDeg I' h)
      have hterm : ∀ y ∈ Finset.antidiagonal I',
          mvRealL1 (Φ (blockHasseDeriv y.1 (blockLinearChange M (MvPolynomial.X hd)) *
            blockHasseDeriv y.2 ((tl.map fun hi => blockLinearChange M (MvPolynomial.X hi)).prod))) ≤
          if y.1 ∈ allowed then rhs else 0 := by
        intro y hy
        rw [map_mul]
        refine (mvRealL1_mul_le' _ _).trans ?_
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
            rw [← pow_add]; congr 1
            have hy_sum := Finset.mem_antidiagonal.mp hy
            unfold blockDeg; rw [← Finset.sum_add_distrib, ← hy_sum]
            apply Finset.sum_congr rfl; intro j _; rfl
          calc mvRealL1 (Φ (blockHasseDeriv y.1 _)) * mvRealL1 (Φ (blockHasseDeriv y.2 _))
              ≤ (((m - 1 : ℕ) : ℝ) * G hd * ∏ h : Fin p, W h ^ (blockDeg y.1 h)) *
                  ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ tl.length * (tl.map G).prod *
                    ∏ h : Fin p, W h ^ (blockDeg y.2 h)) :=
                mul_le_mul hl (ih y.2) (mvRealL1_nonneg' _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG_pos hd).le)
                    (Finset.prod_nonneg fun h _ => pow_nonneg (hW_nn h) _))
            _ = rhs := by dsimp [rhs]; rw [← hW_split]; ring
        · rw [ite_eq_right ha]
          rw [ite_eq_right (fun h => ha (hmem_iff.mpr h))] at hl
          rw [le_antisymm hl (mvRealL1_nonneg' _), zero_mul]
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
        _ = (((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (tl.length + 1) * (G hd * (tl.map G).prod) *
              ∏ h : Fin p, W h ^ (blockDeg I' h) := by
            dsimp [rhs]; rw [pow_succ, Nat.cast_mul]; ring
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
    have hsum_le : ∑ h : Fin p, (blockDeg I h : ℝ) * Real.log (Qh h) ≤ blockWeight r I * T₁ := by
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
  refine (mvRealL1_sum_le' _ _).trans ?_
  calc ∑ β ∈ Q.support,
          mvRealL1 (Φ (blockHasseDeriv I (MvPolynomial.C (Q.coeff β) *
            blockLinearChange M (MvPolynomial.monomial β 1))))
      ≤ ∑ β ∈ Q.support, |Q.coeff β| *
          ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
            C_M ^ (∑ h : Fin p, blockDeg I h) *
            Real.exp (-δ * (p : ℝ) * T₀ +
              (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
              (c_max + δ) * blockWeight r I * T₁)) := by
        apply Finset.sum_le_sum; intro β hβ
        have hC_pull : blockHasseDeriv I (MvPolynomial.C (Q.coeff β) *
            blockLinearChange M (MvPolynomial.monomial β 1)) =
            MvPolynomial.C (Q.coeff β) *
              blockHasseDeriv I (blockLinearChange M (MvPolynomial.monomial β 1)) := by
          rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]
        rw [hC_pull, map_mul, show Φ (MvPolynomial.C (Q.coeff β)) = MvPolynomial.C (Q.coeff β) by
          simp [Φ, blockTangentialSubstR]]
        refine (mvRealL1_mul_le' _ _).trans ?_
        apply mul_le_mul (mvRealL1_C_le' _) ?_ (mvRealL1_nonneg' _) (abs_nonneg _)
        -- Convert `monomial β 1` into a list of length `∑ h, r h`
        let L : List (Fin p × Fin m) :=
          β.support.toList.flatMap fun hj => List.replicate (β hj) hj
        have hlen : L.length = ∑ h : Fin p, r h := by
          rw [List.length_flatMap]; simp only [List.length_replicate]
          have h1 : (β.support.toList.map fun hj => β hj).sum = ∑ hj ∈ β.support, β hj := by simp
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
          by_cases hp0 : p = 0
          · subst hp0; simp
          have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp0⟩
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
                    have hr_eq : (∑ i : Fin m, (β (h, i) : ℝ)) = (r h : ℝ) := by
                      exact_mod_cast hQ_hom β hβ h
                    rw [hr_eq]
                  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
                    rw [Finset.mul_sum]
          rw [hlog_eq]
          apply Real.exp_le_exp.mpr
          have hT0_sum : (p : ℝ) * T₀ ≤ ∑ h : Fin p, (r h : ℝ) * Real.log (Qh h) := by
            calc (p : ℝ) * T₀ = ∑ _h : Fin p, T₀ := by simp
              _ ≤ ∑ h : Fin p, (r h : ℝ) * Real.log (Qh h) :=
                  Finset.sum_le_sum fun h _ => hT_lo h
          have hT0_le_T1 : T₀ ≤ T₁ := (hT_lo h0).trans (hT_hi h0)
          have hT1_nn : 0 ≤ T₁ :=
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hQh_pos h0))).trans (hT_hi h0)
          have hbal_term : ∀ i : Fin m,
              |∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
                (1 / (m : ℝ)) * (p : ℝ) * T₁| ≤ ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀) := by
            intro i
            have hdiff_split : ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
                (1 / (m : ℝ)) * (p : ℝ) * T₁ =
                (∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ) - 1 / (m : ℝ))) * T₁ +
                  ∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                    ((r h : ℝ) * Real.log (Qh h) - T₁) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              have hconst : (1 / (m : ℝ)) * (p : ℝ) * T₁ =
                  ∑ _h : Fin p, (1 / (m : ℝ)) * T₁ := by simp; ring
              rw [hconst, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro h _
              have hr_ne : (r h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hr h; omega)
              field_simp [hr_ne]; ring
            rw [hdiff_split]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg hT1_nn]
              exact mul_le_mul_of_nonneg_right (hQ_bal β hβ i) hT1_nn
            · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ h : Fin p, |((β (h, i) : ℝ) / (r h : ℝ)) *
                      ((r h : ℝ) * Real.log (Qh h) - T₁)|
                  = ∑ h : Fin p, ((β (h, i) : ℝ) / (r h : ℝ)) *
                      (T₁ - (r h : ℝ) * Real.log (Qh h)) := by
                    apply Finset.sum_congr rfl; intro h _
                    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
                      abs_sub_comm, abs_of_nonneg (by linarith [hT_hi h])]
                _ ≤ ∑ _h : Fin p, 1 * (T₁ - T₀) := by
                    apply Finset.sum_le_sum; intro h _
                    have hfrac_le1 : (β (h, i) : ℝ) / (r h : ℝ) ≤ 1 := by
                      have hr_pos : 0 < (r h : ℝ) := Nat.cast_pos.mpr (by have := hr h; omega)
                      rw [div_le_one hr_pos]
                      have hsum_eq : ∑ j : Fin m, β (h, j) = r h := hQ_hom β hβ h
                      exact_mod_cast (Finset.single_le_sum (f := fun j : Fin m => β (h, j))
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum_eq.le
                    exact mul_le_mul hfrac_le1 (by linarith [hT_lo h]) (by linarith [hT_hi h]) zero_le_one
                _ = (p : ℝ) * (T₁ - T₀) := by simp; ring
          have hcsum_eq : ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) =
              ∑ i : Fin m, c i * (∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) -
                (1 / (m : ℝ)) * (p : ℝ) * T₁) := by
            have h0 : ∑ i : Fin m, c i * ((1 / (m : ℝ)) * (p : ℝ) * T₁) = 0 := by
              rw [← Finset.sum_mul, hc, zero_mul]
            have := Finset.sum_sub_distrib (s := Finset.univ)
              (f := fun i : Fin m => c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h))
              (g := fun i : Fin m => c i * ((1 / (m : ℝ)) * (p : ℝ) * T₁))
            simp_rw [← mul_sub] at this
            rw [this, h0, sub_zero]
          have hc_bd : ∑ i : Fin m, c i * ∑ h : Fin p, (β (h, i) : ℝ) * Real.log (Qh h) ≤
              (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) := by
            rw [hcsum_eq]
            refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            rw [Finset.sum_mul]
            apply Finset.sum_le_sum; intro i _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hbal_term i) (abs_nonneg _)
          linarith [mul_le_mul_of_nonpos_left hT0_sum (show -δ ≤ 0 by linarith)]
        calc mvRealL1 (Φ (blockHasseDeriv I (blockLinearChange M (MvPolynomial.monomial β 1))))
            = mvRealL1 (Φ (blockHasseDeriv I ((L.map fun hi => blockLinearChange M (MvPolynomial.X hi)).prod))) := by
              rw [hprod_L]
          _ ≤ (((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ L.length * (L.map G).prod *
                ∏ h : Fin p, W h ^ (blockDeg I h) := hlist_bd L I
          _ ≤ (((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
                Real.exp (-δ * (p : ℝ) * T₀ +
                  (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀))) *
                (C_M ^ (∑ h : Fin p, blockDeg I h) * Real.exp ((c_max + δ) * blockWeight r I * T₁)) := by
              rw [hlen]
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hG_exp (by positivity)
              · exact hW_tot
              · exact Finset.prod_nonneg fun h _ => pow_nonneg (hW_nn h) _
              · positivity
          _ = (((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
                C_M ^ (∑ h : Fin p, blockDeg I h) *
                Real.exp (-δ * (p : ℝ) * T₀ +
                  (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
                  (c_max + δ) * blockWeight r I * T₁) := by
              rw [mul_assoc, mul_left_comm (Real.exp _), ← mul_assoc, ← Real.exp_add]
    _ = (∑ β ∈ Q.support, |Q.coeff β|) *
          ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
            C_M ^ (∑ h : Fin p, blockDeg I h)) *
          Real.exp (-δ * (p : ℝ) * T₀ +
            (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
            (c_max + δ) * blockWeight r I * T₁) := by
        rw [← Finset.sum_mul]; ring

/-- **Unconditional hyperplane-product vanishing** (NO `((m - 1) * r h) ≤ Q_h^(δ/2)` hypothesis!):
If the direct tangential `ℓ¹`-norm bound is `< 1`, then `blockTangentialSubstZ u (blockHasseDeriv I P) = 0`,
hence `MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv I P)` vanishes identically on
`∏ h, ker(w h)`. -/
theorem eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_uncond {p m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (P : MvPolynomial (Fin p × Fin m) ℤ)
    (r : Fin p → ℕ) (hr : ∀ h, 1 ≤ r h)
    {ε δ T₀ T₁ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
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
    {C_M c_max : ℝ} (hCM1 : 1 ≤ C_M) (hCM : ∀ i j : Fin m, |M i j| ≤ C_M)
    (hc_max : ∀ i : Fin m, |c i| ≤ c_max)
    (hlt1 : (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
          |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
        ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
          C_M ^ (∑ h : Fin p, blockDeg I h)) *
        Real.exp (-δ * (p : ℝ) * T₀ +
          (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
          (c_max + δ) * blockWeight r I * T₁) < 1) :
    ∀ y : Fin p → Fin m → ℚ,
      (∀ h, ∑ j : Fin m, (w h j : ℚ) * y h j = 0) →
      MvPolynomial.eval (fun hj => y hj.1 hj.2)
        (MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv I P)) = 0 := by
  let Fz : MvPolynomial (Fin p × Fin (m - 1)) ℤ :=
    blockTangentialSubstZ u (blockHasseDeriv I P)
  have hL1_lt1 : mvRealL1 (MvPolynomial.map (Int.castRingHom ℝ) Fz) < 1 := by
    rw [map_blockTangentialSubstZ_eq_R]
    exact lt_of_le_of_lt
      (mvRealL1_blockTangentialSubstR_blockHasseDeriv_le hm M hdet P r hr hε hδ c hc
        hQ_hom hQ_bal I u Qh hQh_pos hT_lo hT_hi hu_bd hCM1 hCM hc_max)
      hlt1
  have hFz_zero : Fz = 0 := by
    ext γ
    have hcoeff : |(Fz.coeff γ : ℝ)| < 1 := by
      have h1 := abs_coeff_le_mvRealL1 (MvPolynomial.map (Int.castRingHom ℝ) Fz) γ
      rw [MvPolynomial.coeff_map, Int.coe_castRingHom] at h1
      exact lt_of_le_of_lt h1 hL1_lt1
    have habs_lt : |Fz.coeff γ| < 1 := by exact_mod_cast hcoeff
    have h0 : Fz.coeff γ = 0 := by
      have := abs_lt.mp habs_lt
      omega
    simpa using h0
  let uq : Fin p → Fin (m - 1) → Fin m → ℚ := fun h k j => (u h k j : ℚ)
  have hFq_zero : blockTangentialSubst uq (MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv I P)) = 0 := by
    rw [← map_blockTangentialSubstZ_eq_Q, show blockTangentialSubstZ u (blockHasseDeriv I P) = Fz from rfl,
      hFz_zero, map_zero]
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
    exact span_eq_ker_of_linearIndependent_orth (by omega) hwq_ne (hu_li h) huq_orth (hy h)
  choose t ht using hrep
  have hy_eq : (fun hj : Fin p × Fin m => y hj.1 hj.2) =
      (fun hj => ∑ k : Fin (m - 1), t hj.1 k * uq hj.1 k hj.2) :=
    funext fun hj => ht hj.1 hj.2
  rw [hy_eq, ← eval_blockTangentialSubst uq (fun hk => t hk.1 hk.2)
    (MvPolynomial.map (Int.castRingHom ℚ) (blockHasseDeriv I P)),
    hFq_zero, map_zero]

/-! ### 3. Unconditional Synthesis: No well-spaced hyperplane scales (NO Bridge A!) -/

set_option maxHeartbeats 800000 in
/-- **Unconditional Synthesis** (Bridge A completely eliminated):
Identical to `PenultimateFinite.no_well_spaced_hyperplane_scales` except with **NO**
`((m - 1) * r h : ℝ) ≤ (Qh h) ^ (δ / 2)` assumption and with full `δ`! -/
theorem no_well_spaced_hyperplane_scales_uncond {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : ℕ) (hp : 1 ≤ p) (ω η σ ε₀ Q_min q_min : ℝ),
      0 < ω ∧ ω ≤ 1 ∧ 0 < η ∧ 0 < σ ∧ 0 < ε₀ ∧ 2 ≤ Q_min ∧ 2 ≤ q_min ∧
      ∀ (Qh : Fin p → ℝ) (uh : Fin p → Fin (m - 1) → Fin m → ℤ)
        (wh : Fin p → Fin m → ℤ) (r : Fin p → ℕ) (T₀ T₁ : ℝ),
        (∀ h, Q_min ≤ Qh h) →
        (∀ h, 1 ≤ r h) →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
        (∀ h, T₀ ≤ (r h : ℝ) * Real.log (Qh h) ∧ (r h : ℝ) * Real.log (Qh h) ≤ T₁) →
        T₁ ≤ (1 + ε₀) * T₀ →
        (∀ h, LinearIndependent ℚ (fun k j => (uh h k j : ℚ))) →
        (∀ h k i, |(M.mulVec (intVecToReal (uh h k))) i| ≤ (Qh h) ^ (c i - δ)) →
        (∀ h, wh h ≠ 0) →
        (∀ (h : Fin p) (q : ℕ), q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ wh h j)) →
        (∀ h k, dotProduct (uh h k) (wh h) = 0) →
        (∀ h, q_min ≤ (vecHeight (wh h) : ℝ)) →
        (∀ h, (vecHeight (wh ⟨0, hp⟩) : ℝ) ^ (r ⟨0, hp⟩) ≤
          (vecHeight (wh h) : ℝ) ^ (r h)) →
        False := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  obtain ⟨C_H, C_Q, hCH1, hCQ1, haux⟩ :=
    exists_balanced_multi_block_aux_poly_with_height hm1 M hdet hM_alg
  have hpair_ne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hm_pos⟩, ⟨0, hm_pos⟩), Finset.mem_univ _⟩
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let C_M : ℝ := max 1 ((Finset.univ : Finset (Fin m × Fin m)).sup' hpair_ne
    fun ij => |M ij.1 ij.2|)
  have hCM1 : 1 ≤ C_M := le_max_left _ _
  have hCM : ∀ i j : Fin m, |M i j| ≤ C_M := fun i j =>
    (Finset.le_sup' (f := fun ij : Fin m × Fin m => |M ij.1 ij.2|)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  let c_max : ℝ := (Finset.univ : Finset (Fin m)).sup' hfin_ne fun i => |c i|
  have hc_max : ∀ i : Fin m, |c i| ≤ c_max := fun i =>
    Finset.le_sup' (f := fun i : Fin m => |c i|) (Finset.mem_univ i)
  have hc_max_nn : 0 ≤ c_max := (abs_nonneg (c ⟨0, hm_pos⟩)).trans (hc_max ⟨0, hm_pos⟩)
  let S_c : ℝ := ∑ i : Fin m, |c i|
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun i _ => abs_nonneg _
  let ε : ℝ := δ / (8 * (S_c + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_bd : S_c * ε ≤ δ / 8 := by
    calc S_c * ε = (S_c / (S_c + 1)) * (δ / 8) := by
          dsimp [ε]; field_simp [show S_c + 1 ≠ 0 by linarith]
      _ ≤ 1 * (δ / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = δ / 8 := one_mul _
  let σ : ℝ := δ / (8 * (c_max + δ + 1))
  have hσ_pos : 0 < σ := by positivity
  have hσ_bd : (c_max + δ) * σ ≤ δ / 8 := by
    calc (c_max + δ) * σ = ((c_max + δ) / (c_max + δ + 1)) * (δ / 8) := by
          dsimp [σ]; field_simp [show c_max + δ + 1 ≠ 0 by linarith]
      _ ≤ 1 * (δ / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = δ / 8 := one_mul _
  let d_alg : ℕ := Module.finrank ℚ
    (Algebra.adjoin ℚ (Set.range fun ij : Fin m × Fin m => M⁻¹ ij.1 ij.2))
  let p : ℕ := Nat.floor ((m : ℝ) * (2 * (d_alg : ℝ)) / ε ^ 2) + 1
  have hp : 1 ≤ p := Nat.succ_pos _
  have hp_cond : (m : ℝ) * ((2 : ℝ) * (d_alg : ℝ)) < ε ^ 2 * (p : ℝ) := by
    have hlt : (m : ℝ) * (2 * (d_alg : ℝ)) / ε ^ 2 < (p : ℝ) := by
      dsimp [p]; push_cast; exact Nat.lt_floor_add_one _
    have := (div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp hlt
    linarith
  obtain ⟨ω, η, hω_pos, hη_pos, hroth⟩ := hyperplane_roths_lemma m p hp σ hσ_pos
  let ε₀ : ℝ := min 1 (δ / (16 * (S_c + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_Sc : S_c * ε₀ ≤ δ / 16 := by
    have hle : ε₀ ≤ δ / (16 * (S_c + 1)) := min_le_right _ _
    calc S_c * ε₀ ≤ S_c * (δ / (16 * (S_c + 1))) := mul_le_mul_of_nonneg_left hle hSc_nn
      _ = (S_c / (S_c + 1)) * (δ / 16) := by
          field_simp [show S_c + 1 ≠ 0 by linarith]
      _ ≤ 1 * (δ / 16) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = δ / 16 := one_mul _
  let B_const : ℝ := C_Q * (((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) * C_M
  let Q_min : ℝ := max 2 (Real.exp ((8 / δ) * Real.log B_const + 1))
  let q_min : ℝ := max (max 2 ((2 : ℝ) ^ (1 / η))) (C_H ^ ((p : ℝ) / η))
  refine ⟨p, hp, min ω 1, η, σ, ε₀, Q_min, q_min, lt_min hω_pos zero_lt_one, min_le_right ω 1,
    hη_pos, hσ_pos, hε₀_pos, le_max_left _ _, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro Qh uh wh r T₀ T₁ hQh_min hr hr_gap_min hT_bd hT_ratio hu_li hu_bd
    hw_ne hw_prim hu_orth hq_min hq_mono
  have hr_gap : ∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ) :=
    fun h hh => (hr_gap_min h hh).trans (mul_le_mul_of_nonneg_right (min_le_left ω 1) (Nat.cast_nonneg _))
  have hr_dec : ∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ (r h : ℝ) :=
    fun h hh => by
      have := (hr_gap_min h hh).trans (mul_le_mul_of_nonneg_right (min_le_right ω 1) (Nat.cast_nonneg _))
      linarith
  obtain ⟨P, hP_ne, hP_hom, hQ_hom, hQ_bal, hP_ht, hQ_l1⟩ :=
    haux (p := p) (K_mult := 2) (by omega) r hr hε_pos (by simpa using hp_cond)
  choose j0 hj0 using fun h : Fin p => exists_coord_eq_vecHeight hm_pos (wh h)
  have hq_ge2 : ∀ h, 2 ≤ (wh h (j0 h)).natAbs := fun h => by
    rw [hj0 h]
    have h1 : (2 : ℝ) ≤ (vecHeight (wh h) : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (hq_min h)
    exact_mod_cast h1
  have hq0_ge_2pow : (2 : ℝ) ^ (1 / η) ≤ ((wh ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) := by
    rw [hj0 ⟨0, hp⟩]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (hq_min ⟨0, hp⟩)
  have hq0_ge_CH : C_H ^ ((p : ℝ) / η) ≤ ((wh ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) := by
    rw [hj0 ⟨0, hp⟩]
    exact (le_max_right _ _).trans (hq_min ⟨0, hp⟩)
  have hq_pow_mono : ∀ h,
      ((wh ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) ^ (r ⟨0, hp⟩) ≤
      ((wh h (j0 h)).natAbs : ℝ) ^ (r h) := fun h => by
    rw [hj0 ⟨0, hp⟩, hj0 h]; exact hq_mono h
  have hQ_ge2 : ∀ h, (2 : ℝ) ≤ Qh h := fun h =>
    (le_max_left (2 : ℝ) _).trans (hQh_min h)
  have hQ_ge1 : ∀ h, 1 ≤ Qh h := fun h => by linarith [hQ_ge2 h]
  have hT₀_pos : 0 < T₀ := by
    by_contra hle; push Not at hle
    have hT₁_le0 : T₁ ≤ 0 := hT_ratio.trans (by nlinarith)
    have hlog_pos : 0 < Real.log (Qh ⟨0, hp⟩) :=
      Real.log_pos (by linarith [hQ_ge2 ⟨0, hp⟩])
    have hr_pos : 0 < (r ⟨0, hp⟩ : ℝ) := Nat.cast_pos.mpr (by have := hr ⟨0, hp⟩; omega)
    linarith [(hT_bd ⟨0, hp⟩).2, mul_pos hr_pos hlog_pos]
  have hdeg_le : ∀ α ∈ P.support, ∀ h : Fin p, blockDeg α h ≤ r h :=
    fun α hα h => (hP_hom α hα h).le
  have hnot_idx := hroth P hP_ne r hr hdeg_le hr_gap wh j0 hw_prim hq_ge2 hq_pow_mono
  have hlogQ_lb : (8 / δ) * Real.log B_const + 1 ≤ Real.log (Qh ⟨0, hp⟩) := by
    have h1 := (le_max_right _ _).trans (hQh_min ⟨0, hp⟩)
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hT₀_lb : ((8 / δ) * Real.log B_const + 1) * (r ⟨0, hp⟩ : ℝ) ≤ T₁ := by
    calc ((8 / δ) * Real.log B_const + 1) * (r ⟨0, hp⟩ : ℝ)
        ≤ Real.log (Qh ⟨0, hp⟩) * (r ⟨0, hp⟩ : ℝ) :=
            mul_le_mul_of_nonneg_right hlogQ_lb (Nat.cast_nonneg _)
      _ = (r ⟨0, hp⟩ : ℝ) * Real.log (Qh ⟨0, hp⟩) := mul_comm _ _
      _ ≤ T₁ := (hT_bd ⟨0, hp⟩).2
  have hsum_r_le : ∑ h : Fin p, (r h : ℝ) ≤ (p : ℝ) * (r ⟨0, hp⟩ : ℝ) := by
    have hr_le0 : ∀ h : Fin p, (r h : ℝ) ≤ (r ⟨0, hp⟩ : ℝ) := fun h => by
      induction h using Fin.induction with
      | zero => exact le_rfl
      | succ k ih =>
        have hk_lt : k.val + 1 < p := k.succ.isLt
        exact (hr_dec k.castSucc hk_lt).trans ih
    calc ∑ h : Fin p, (r h : ℝ)
        ≤ ∑ _h : Fin p, (r ⟨0, hp⟩ : ℝ) := Finset.sum_le_sum fun h _ => hr_le0 h
      _ = (p : ℝ) * (r ⟨0, hp⟩ : ℝ) := by simp
  have hht : ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ) ≤
      ((wh ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) := by
    calc ((P.support.sup (fun a => (P.coeff a).natAbs) : ℕ) : ℝ)
        ≤ C_H ^ ((∑ h : Fin p, r h : ℝ) / ((2 - 1 : ℕ) : ℝ)) := hP_ht
      _ = C_H ^ (∑ h : Fin p, (r h : ℝ)) := by simp
      _ ≤ C_H ^ ((p : ℝ) * (r ⟨0, hp⟩ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hCH1 hsum_r_le
      _ = (C_H ^ ((p : ℝ) / η)) ^ (η * (r ⟨0, hp⟩ : ℝ)) := by
            rw [← Real.rpow_mul (by linarith : 0 ≤ C_H)]
            congr 1; field_simp [hη_pos.ne']
      _ ≤ ((wh ⟨0, hp⟩ (j0 ⟨0, hp⟩)).natAbs : ℝ) ^ (η * (r ⟨0, hp⟩ : ℝ)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hq0_ge_CH (by positivity)
  apply hnot_idx hht hq0_ge_2pow
  intro I hI_lt x hx_orth
  have hlt1 : (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
        |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
      ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
        C_M ^ (∑ h : Fin p, blockDeg I h)) *
      Real.exp (-δ * (p : ℝ) * T₀ +
        (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
        (c_max + δ) * blockWeight r I * T₁) < 1 := by
    have hI_deg_le : ∑ h : Fin p, blockDeg I h ≤ ∑ h : Fin p, r h := by
      have : ∀ h : Fin p, (blockDeg I h : ℝ) ≤ (r h : ℝ) := fun h => by
        have h1 : (blockDeg I h : ℝ) / (r h : ℝ) ≤ blockWeight r I := by
          unfold blockWeight
          exact Finset.single_le_sum
            (f := fun k : Fin p => (blockDeg I k : ℝ) / (r k : ℝ))
            (fun k _ => by positivity) (Finset.mem_univ h)
        have h2 : (blockDeg I h : ℝ) / (r h : ℝ) ≤ σ := h1.trans hI_lt.le
        have hσ_le1 : σ ≤ 1 := by dsimp [σ]; rw [div_le_one (by positivity)]; linarith
        have := (div_le_iff₀ (Nat.cast_pos.mpr (by have := hr h; omega))).mp (h2.trans hσ_le1)
        linarith
      have hcast : ((∑ h : Fin p, blockDeg I h : ℕ) : ℝ) ≤ ((∑ h : Fin p, r h : ℕ) : ℝ) := by
        push_cast; exact Finset.sum_le_sum fun h _ => this h
      exact_mod_cast hcast
    have hB_ge1 : 1 ≤ B_const := by
      have hm_prod : (1 : ℝ) ≤ (((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos m) (show 0 < m - 1 by omega)
      nlinarith [mul_le_mul hCQ1 hm_prod zero_le_one (by linarith)]
    have hpref : (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
          |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
        ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
          C_M ^ (∑ h : Fin p, blockDeg I h)) ≤
        B_const ^ ((p : ℝ) * (r ⟨0, hp⟩ : ℝ)) := by
      have h1 : C_Q ^ (∑ h : Fin p, r h) *
          ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
            C_M ^ (∑ h : Fin p, r h)) = B_const ^ (∑ h : Fin p, r h) := by
        dsimp [B_const]; rw [mul_pow, mul_pow]; ring
      calc _ ≤ C_Q ^ (∑ h : Fin p, r h) *
              ((((m + 1 : ℕ) * (m - 1 : ℕ) : ℕ) : ℝ) ^ (∑ h : Fin p, r h) *
                C_M ^ (∑ h : Fin p, r h)) := by
              apply mul_le_mul hQ_l1
              · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hCM1 hI_deg_le) (by positivity)
              · positivity
              · positivity
        _ = B_const ^ (∑ h : Fin p, r h) := h1
        _ = B_const ^ ((∑ h : Fin p, r h : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ B_const ^ ((p : ℝ) * (r ⟨0, hp⟩ : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hB_ge1
              push_cast; exact hsum_r_le
    have hlogB_bd : (p : ℝ) * (r ⟨0, hp⟩ : ℝ) * Real.log B_const ≤ (δ / 4) * (p : ℝ) * T₀ := by
      have hT1_le2 : T₁ ≤ 2 * T₀ := hT_ratio.trans (by nlinarith)
      have h1 : (8 / δ) * Real.log B_const * (r ⟨0, hp⟩ : ℝ) ≤ 2 * T₀ := by linarith
      have h2 : Real.log B_const * (r ⟨0, hp⟩ : ℝ) ≤ (δ / 4) * T₀ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ / 8 by positivity)
        have hcancel : (δ / 8) * (8 / δ) = 1 := by field_simp [hδ.ne']
        have hsimp : (δ / 8) * ((8 / δ) * Real.log B_const * (r ⟨0, hp⟩ : ℝ)) =
            Real.log B_const * (r ⟨0, hp⟩ : ℝ) := by
          rw [show (δ / 8) * ((8 / δ) * Real.log B_const * (r ⟨0, hp⟩ : ℝ)) =
            ((δ / 8) * (8 / δ)) * (Real.log B_const * (r ⟨0, hp⟩ : ℝ)) by ring, hcancel, one_mul]
        linarith
      nlinarith [show (0 : ℝ) ≤ (p : ℝ) by positivity]
    have hexp_neg : -δ * (p : ℝ) * T₀ +
        S_c * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
        (c_max + δ) * blockWeight r I * T₁ +
        (p : ℝ) * (r ⟨0, hp⟩ : ℝ) * Real.log B_const < 0 := by
      have hT₁_nn : 0 ≤ T₁ := by linarith [(hT_bd ⟨0, hp⟩).1, (hT_bd ⟨0, hp⟩).2, hT₀_pos]
      have hT1_le2 : T₁ ≤ 2 * T₀ := hT_ratio.trans (by nlinarith)
      have hT1_sub : T₁ - T₀ ≤ ε₀ * T₀ := by linarith
      have ht1 : S_c * (ε * (p : ℝ) * T₁) ≤ (δ / 4) * (p : ℝ) * T₀ := by
        calc S_c * (ε * (p : ℝ) * T₁) = (S_c * ε) * (p : ℝ) * T₁ := by ring
          _ ≤ (δ / 8) * (p : ℝ) * (2 * T₀) := mul_le_mul
              (mul_le_mul_of_nonneg_right hε_bd (by positivity)) hT1_le2 hT₁_nn (by positivity)
          _ = (δ / 4) * (p : ℝ) * T₀ := by ring
      have ht2 : S_c * ((p : ℝ) * (T₁ - T₀)) ≤ (δ / 16) * (p : ℝ) * T₀ := by
        calc S_c * ((p : ℝ) * (T₁ - T₀)) ≤ S_c * ((p : ℝ) * (ε₀ * T₀)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hT1_sub (by positivity)) hSc_nn
          _ = (S_c * ε₀) * (p : ℝ) * T₀ := by ring
          _ ≤ (δ / 16) * (p : ℝ) * T₀ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hε₀_Sc (by positivity)) hT₀_pos.le
      have ht3 : (c_max + δ) * blockWeight r I * T₁ ≤ (δ / 4) * (p : ℝ) * T₀ := by
        have hbw : blockWeight r I ≤ σ := hI_lt.le
        have h1_le_p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        calc (c_max + δ) * blockWeight r I * T₁
            ≤ (c_max + δ) * σ * (2 * T₀) := mul_le_mul
                (mul_le_mul_of_nonneg_left hbw (by linarith)) hT1_le2 hT₁_nn (by positivity)
          _ ≤ (δ / 8) * (2 * T₀) := mul_le_mul_of_nonneg_right hσ_bd (by linarith)
          _ = (δ / 4) * 1 * T₀ := by ring
          _ ≤ (δ / 4) * (p : ℝ) * T₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_p (by positivity)) hT₀_pos.le
      have hpos_term : 0 < δ * (p : ℝ) * T₀ := by positivity
      linarith
    calc _ ≤ B_const ^ ((p : ℝ) * (r ⟨0, hp⟩ : ℝ)) *
            Real.exp (-δ * (p : ℝ) * T₀ +
              S_c * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
              (c_max + δ) * blockWeight r I * T₁) :=
            mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
      _ = Real.exp (-δ * (p : ℝ) * T₀ +
              S_c * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
              (c_max + δ) * blockWeight r I * T₁ +
              (p : ℝ) * (r ⟨0, hp⟩ : ℝ) * Real.log B_const) := by
            rw [Real.rpow_def_of_pos (by linarith : 0 < B_const), ← Real.exp_add]
            congr 1; ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hvan := eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_uncond
    hm2 M hdet P r hr hε_pos.le hδ c hc hQ_hom hQ_bal I wh hw_ne
    uh hu_li hu_orth Qh hQ_ge1 (fun h => (hT_bd h).1) (fun h => (hT_bd h).2)
    hu_bd hCM1 hCM hc_max hlt1
  have := hvan (fun h j => x (h, j)) hx_orth
  simpa [blockHasseDeriv_map] using this

/-! ### 4. Unconditional `penultimate_min_finite_hyperplanes_nonvanishing` for ALL `m ≥ 3` -/

/-- **Unconditional Finiteness of Hyperplanes in Schmidt's Penultimate Minimum Theorem (`m ≥ 3`)**:
For any `m ≥ 3`, any algebraic matrix `M : Matrix (Fin m) (Fin m) ℝ` with `|M.det| = 1`,
any weights `c : Fin m → ℝ` with `∑ i, c i = 0`, and any `δ > 0`, there exist a finite set `W`
of nonzero integer vectors and a threshold `Q₁` such that every primitive nonzero `w` orthogonal
to `m - 1` linearly independent `u k` satisfying `|(M *ᵥ u k) i| ≤ Q ^ (c i - δ)` (for some
`Q ≥ Q₁`) and having some nonvanishing dual form with `c i ≥ 0` belongs to `W`. -/
theorem penultimate_min_finite_hyperplanes_nonvanishing {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (W : Finset (Fin m → ℤ)) (Q₁ : ℝ),
      (∀ w ∈ W, w ≠ 0) ∧
      ∀ (Q : ℝ), Q₁ ≤ Q →
        ∀ (u : Fin (m - 1) → Fin m → ℤ),
          LinearIndependent ℚ (fun k => fun j => (u k j : ℚ)) →
          (∀ k : Fin (m - 1), ∀ i : Fin m,
            |(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (c i - δ)) →
          ∀ (w : Fin m → ℤ), w ≠ 0 →
            (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j)) →
            (∀ k : Fin (m - 1), dotProduct (u k) w = 0) →
            (∃ i : Fin m, 0 ≤ c i ∧ ((dualMatrix M).mulVec (intVecToReal w)) i ≠ 0) →
            w ∈ W := by
  classical
  have hm_pos : 0 < m := by omega
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  obtain ⟨p, hp, ω, η, σ, ε₀, Q_min, q_min, hω_pos, hω_le1, _hη_pos, _hσ_pos, hε₀_pos,
    hQmin2, hqmin2, hno_scales⟩ :=
    no_well_spaced_hyperplane_scales_uncond hm habs hM_alg hc hδ
  obtain ⟨α, c_low, hα_pos, hc_low_pos, hH_lo⟩ :=
    vecHeight_ge_rpow_of_dual_ne_zero (by omega : 2 ≤ m) habs hM_alg hc hδ
  have hpair_ne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hm_pos⟩, ⟨0, hm_pos⟩), Finset.mem_univ _⟩
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let C_M : ℝ := max 1 ((Finset.univ : Finset (Fin m × Fin m)).sup' hpair_ne
    fun ij => |M ij.1 ij.2|)
  have hCM1 : 1 ≤ C_M := le_max_left _ _
  have hCM_nn : 0 ≤ C_M := by linarith
  have hCM : ∀ i j : Fin m, |M i j| ≤ C_M := fun i j =>
    (Finset.le_sup' (f := fun ij : Fin m × Fin m => |M ij.1 ij.2|)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  let c_max : ℝ := (Finset.univ : Finset (Fin m)).sup' hfin_ne fun i => |c i|
  have hc_max : ∀ i : Fin m, |c i| ≤ c_max := fun i =>
    Finset.le_sup' (f := fun i : Fin m => |c i|) (Finset.mem_univ i)
  let C_hi : ℝ := max 1 ((m : ℝ) * C_M * (Nat.factorial (m - 1) : ℝ))
  have hChi_ge1 : 1 ≤ C_hi := le_max_left _ _
  -- By contradiction, extract an infinite well-spaced sequence `(Q_n, u_n, w_n)`.
  by_contra hfail
  push Not at hfail
  have hex_step : ∀ (B : ℕ) (Q_lo : ℝ),
      ∃ (Q : ℝ) (u : Fin (m - 1) → Fin m → ℤ) (w : Fin m → ℤ),
        Q_lo ≤ Q ∧
        LinearIndependent ℚ (fun k j => (u k j : ℚ)) ∧
        (∀ k i, |(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (c i - δ)) ∧
        w ≠ 0 ∧
        (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j)) ∧
        (∀ k, dotProduct (u k) w = 0) ∧
        (∃ i : Fin m, 0 ≤ c i ∧ ((dualMatrix M).mulVec (intVecToReal w)) i ≠ 0) ∧
        B < vecHeight w := by
    intro B Q_lo
    obtain ⟨Q, hQ, u, hu_li, hu_bd, w, hw_ne, hw_prim, hu_orth, hnv, hnot⟩ :=
      hfail (finsetOfVecHeightLe m B) Q_lo (fun w hw => (mem_finsetOfVecHeightLe_iff.mp hw).1)
    have hgt : B < vecHeight w := by
      by_contra hle; push Not at hle
      exact hnot (mem_finsetOfVecHeightLe_iff.mpr ⟨hw_ne, hle⟩)
    exact ⟨Q, u, w, hQ, hu_li, hu_bd, hw_ne, hw_prim, hu_orth, hnv, hgt⟩
  let Q_start : ℝ := max (max Q_min C_hi) (c_low ^ (-2 / α))
  let B_start : ℕ := Nat.ceil q_min
  let state : ℕ → ℝ × (Fin (m - 1) → Fin m → ℤ) × (Fin m → ℤ) :=
    Nat.rec
      (let h := hex_step B_start Q_start
       (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose))
      (fun _ prev =>
       let h := hex_step B_start (max Q_start (prev.1 ^ (2 / ω)))
       (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose))
  let Qs : ℕ → ℝ := fun n => (state n).1
  let us : ℕ → Fin (m - 1) → Fin m → ℤ := fun n => (state n).2.1
  let ws : ℕ → Fin m → ℤ := fun n => (state n).2.2
  have hspec : ∀ n : ℕ,
      Q_start ≤ Qs n ∧
      (∀ n' : ℕ, n = n' + 1 → (Qs n') ^ (2 / ω) ≤ Qs n) ∧
      LinearIndependent ℚ (fun k j => (us n k j : ℚ)) ∧
      (∀ k i, |(M.mulVec (intVecToReal (us n k))) i| ≤ (Qs n) ^ (c i - δ)) ∧
      ws n ≠ 0 ∧
      (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ ws n j)) ∧
      (∀ k, dotProduct (us n k) (ws n) = 0) ∧
      (∃ i : Fin m, 0 ≤ c i ∧ ((dualMatrix M).mulVec (intVecToReal (ws n))) i ≠ 0) ∧
      B_start < vecHeight (ws n) := by
    intro n
    cases n with
    | zero =>
      have hs := (hex_step B_start Q_start).choose_spec.choose_spec.choose_spec
      refine ⟨hs.1, fun _ h => absurd h (Nat.zero_ne_add_one _),
        hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
    | succ n' =>
      have hs := (hex_step B_start (max Q_start ((state n').1 ^ (2 / ω)))).choose_spec.choose_spec.choose_spec
      refine ⟨(le_max_left _ _).trans hs.1,
        fun k hk => by cases hk; exact (le_max_right _ _).trans hs.1,
        hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  have hQ_min_n : ∀ n, Q_min ≤ Qs n := fun n =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hspec n).1
  have hQ_ge2_n : ∀ n, 2 ≤ Qs n := fun n => hQmin2.trans (hQ_min_n n)
  have hQ_pos_n : ∀ n, 0 < Qs n := fun n => by linarith [hQ_ge2_n n]
  have hlogQ_pos_n : ∀ n, 0 < Real.log (Qs n) := fun n =>
    Real.log_pos (by linarith [hQ_ge2_n n])
  have hq_min_n : ∀ n, q_min ≤ (vecHeight (ws n) : ℝ) := fun n => by
    have h1 : q_min ≤ (B_start : ℝ) := Nat.le_ceil q_min
    have h2 : (B_start : ℝ) < (vecHeight (ws n) : ℝ) := Nat.cast_lt.mpr (hspec n).2.2.2.2.2.2.2.2
    linarith
  have hQ_step : ∀ n, (2 / ω) * Real.log (Qs n) ≤ Real.log (Qs (n + 1)) := fun n => by
    have hpow := (hspec (n + 1)).2.1 n rfl
    have := Real.log_le_log (Real.rpow_pos_of_pos (hQ_pos_n n) _) hpow
    rwa [Real.log_rpow (hQ_pos_n n)] at this
  have hlogQ_mono : ∀ {a b : ℕ}, a ≤ b → Real.log (Qs a) ≤ Real.log (Qs b) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine ih.trans ?_
      have h2_ge : (1 : ℝ) ≤ 2 / ω := by
        rw [le_div_iff₀ hω_pos]; linarith
      calc Real.log (Qs k) = 1 * Real.log (Qs k) := (one_mul _).symm
        _ ≤ (2 / ω) * Real.log (Qs k) :=
            mul_le_mul_of_nonneg_right h2_ge (hlogQ_pos_n k).le
        _ ≤ Real.log (Qs (k + 1)) := hQ_step k
  -- Bound the log-ratio `a n = log (vecHeight (ws n)) / log (Qs n)` in `[α / 2, c_max + 1]`.
  let a : ℕ → ℝ := fun n => Real.log (vecHeight (ws n) : ℝ) / Real.log (Qs n)
  have ha_bd : ∀ n, α / 2 ≤ a n ∧ a n ≤ c_max + 1 := by
    intro n
    have hQ_ge_Chi : C_hi ≤ Qs n :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (hspec n).1
    have hQ_ge_clow : c_low ^ (-2 / α) ≤ Qs n := (le_max_right _ _).trans (hspec n).1
    have hH_pos : 0 < (vecHeight (ws n) : ℝ) := by
      linarith [hqmin2, hq_min_n n]
    constructor
    · have hlo := hH_lo (Qs n) (by linarith [hQ_ge2_n n]) (us n)
        (hspec n).2.2.1 (hspec n).2.2.2.1 (ws n) (hspec n).2.2.2.2.1
        (hspec n).2.2.2.2.2.1 (hspec n).2.2.2.2.2.2.1 (hspec n).2.2.2.2.2.2.2.1
      have hclow_ge : (Qs n) ^ (-(α / 2)) ≤ c_low := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hc_low_pos.le _) hQ_ge_clow
          (show -(α / 2) ≤ 0 by linarith |> fun _ => by linarith) |> fun _ =>
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hc_low_pos _) hQ_ge_clow
            (show -(α / 2) ≤ 0 by linarith)
        rw [← Real.rpow_mul hc_low_pos.le] at h1
        have hcancel : (-2 / α) * (-(α / 2)) = 1 := by field_simp [hα_pos.ne']
        rwa [hcancel, Real.rpow_one] at h1
      have hpow_lo : (Qs n) ^ (α / 2) ≤ (vecHeight (ws n) : ℝ) := by
        calc (Qs n) ^ (α / 2)
            = (Qs n) ^ (-(α / 2)) * (Qs n) ^ α := by
              rw [← Real.rpow_add (hQ_pos_n n)]; congr 1; ring
          _ ≤ c_low * (Qs n) ^ α :=
              mul_le_mul_of_nonneg_right hclow_ge (Real.rpow_pos_of_pos (hQ_pos_n n) _).le
          _ ≤ (vecHeight (ws n) : ℝ) := hlo
      have hlog_lo := Real.log_le_log (Real.rpow_pos_of_pos (hQ_pos_n n) _) hpow_lo
      rw [Real.log_rpow (hQ_pos_n n)] at hlog_lo
      exact (le_div_iff₀ (hlogQ_pos_n n)).mpr hlog_lo
    · have hdual := dualMatrix_mulVec_abs_le_of_small_vectors (by omega : 1 ≤ m) habs hc
        (hQ_pos_n n) (hspec n).2.2.1 (hspec n).2.2.2.1
        (hspec n).2.2.2.2.1 (hspec n).2.2.2.2.2.1 (hspec n).2.2.2.2.2.2.1
      have hdual' : ∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal (ws n))) i| ≤
          (Nat.factorial (m - 1) : ℝ) * (Qs n) ^ c_max := fun i => by
        refine (hdual i).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        apply Real.rpow_le_rpow_of_exponent_le (by linarith [hQ_ge2_n n])
        have h1 : -c i ≤ c_max := by linarith [(abs_le.mp (hc_max i)).1]
        have h2 : 0 ≤ ((m - 1 : ℕ) : ℝ) * δ := by positivity
        linarith
      have hup := vecHeight_le_of_dualMatrix_bound hdet hCM hCM_nn hdual'
      have hup' : (vecHeight (ws n) : ℝ) ≤ (Qs n) ^ (c_max + 1) := by
        calc (vecHeight (ws n) : ℝ)
            ≤ (m : ℝ) * C_M * ((Nat.factorial (m - 1) : ℝ) * (Qs n) ^ c_max) := hup
          _ = ((m : ℝ) * C_M * (Nat.factorial (m - 1) : ℝ)) * (Qs n) ^ c_max := by ring
          _ ≤ C_hi * (Qs n) ^ c_max :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos (hQ_pos_n n) _).le
          _ ≤ (Qs n) ^ (1 : ℝ) * (Qs n) ^ c_max := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right hQ_ge_Chi (Real.rpow_pos_of_pos (hQ_pos_n n) _).le
          _ = (Qs n) ^ (c_max + 1) := by rw [← Real.rpow_add (hQ_pos_n n)]; congr 1; ring
      have hlog_up := Real.log_le_log hH_pos hup'
      rw [Real.log_rpow (hQ_pos_n n)] at hlog_up
      exact (div_le_iff₀ (hlogQ_pos_n n)).mpr hlog_up
  have hαβ : α / 2 ≤ c_max + 1 := (ha_bd 0).1.trans (ha_bd 0).2
  -- Extract a tight ratio subsequence.
  let ε₀' : ℝ := min ε₀ 1
  have hε₀'_pos : 0 < ε₀' := lt_min hε₀_pos zero_lt_one
  have hε₀'_le1 : ε₀' ≤ 1 := min_le_right _ _
  have hε₀'_le : ε₀' ≤ ε₀ := min_le_left _ _
  let ε_s : ℝ := ε₀' / 8
  have hε_s_pos : 0 < ε_s := by positivity
  obtain ⟨β₀, φ, hβ₀_lo, _hβ₀_hi, hφ_mono, hφ_band⟩ :=
    exists_subseq_tight_ratio (show 0 < α / 2 by positivity) hαβ hε_s_pos ha_bd
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by positivity) hβ₀_lo
  -- Select the `p`-tuple of scales from `φ`.
  let Qh : Fin p → ℝ := fun h => Qs (φ h.val)
  let uh : Fin p → Fin (m - 1) → Fin m → ℤ := fun h => us (φ h.val)
  let wh : Fin p → Fin m → ℤ := fun h => ws (φ h.val)
  let hlast : Fin p := ⟨p - 1, by omega⟩
  let K : ℕ := Nat.ceil (1 / ε_s) + 1
  have hK_inv : 1 / (K : ℝ) ≤ ε_s := by
    have hK_ge : 1 / ε_s ≤ (K : ℝ) := by
      calc 1 / ε_s ≤ (Nat.ceil (1 / ε_s) : ℝ) := Nat.le_ceil _
        _ ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [div_le_iff₀ hK_pos]
    have := (div_le_iff₀ hε_s_pos).mp hK_ge
    linarith
  let T_lo : ℝ := (K : ℝ) * Real.log (Qh hlast)
  have hTlo_pos : 0 < T_lo := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hlogQ_pos_n (φ hlast.val))
  let r : Fin p → ℕ := fun h =>
    if h.val = 0 then Nat.floor (T_lo / Real.log (Qh h))
    else Nat.ceil ((1 + ε_s) * T_lo / Real.log (Qh h))
  let T₀ : ℝ := (1 - ε_s) * T_lo
  let T₁ : ℝ := (1 + 2 * ε_s) * T_lo
  have hQh_le_last : ∀ h : Fin p, Real.log (Qh h) ≤ Real.log (Qh hlast) := fun h =>
    hlogQ_mono (hφ_mono.monotone (by dsimp [hlast]; omega))
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by
    have : (1 : ℝ) / ε_s ≥ 8 := by
      have : ε_s ≤ 1 / 8 := by dsimp [ε_s]; linarith
      rw [ge_iff_le, le_div_iff₀ hε_s_pos]; linarith
    have : (8 : ℝ) ≤ (K : ℝ) := by
      calc (8 : ℝ) ≤ 1 / ε_s := this
        _ ≤ (Nat.ceil (1 / ε_s) : ℝ) := Nat.le_ceil _
        _ ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    linarith
  have hr_ge1 : ∀ h : Fin p, 1 ≤ r h := fun h => by
    have hratio_ge : (K : ℝ) ≤ T_lo / Real.log (Qh h) := by
      rw [le_div_iff₀ (hlogQ_pos_n (φ h.val))]
      exact mul_le_mul_of_nonneg_left (hQh_le_last h) (Nat.cast_nonneg K)
    by_cases h0 : h.val = 0
    · dsimp [r]; rw [ite_eq_left h0]
      exact Nat.floor_pos.mpr (by linarith)
    · dsimp [r]; rw [ite_eq_right h0]
      exact Nat.ceil_pos.mpr (by
        have hnum_pos : 0 < (1 + ε_s) * T_lo := by positivity
        exact div_pos hnum_pos (hlogQ_pos_n (φ h.val)))
  have hT_bd : ∀ h : Fin p,
      T₀ ≤ (r h : ℝ) * Real.log (Qh h) ∧ (r h : ℝ) * Real.log (Qh h) ≤ T₁ := by
    intro h
    have hlog_pos : 0 < Real.log (Qh h) := hlogQ_pos_n (φ h.val)
    have hlog_le_eps : Real.log (Qh h) ≤ ε_s * T_lo := by
      calc Real.log (Qh h) ≤ Real.log (Qh hlast) := hQh_le_last h
        _ = (1 / (K : ℝ)) * T_lo := by
            dsimp [T_lo]; field_simp [show (K : ℝ) ≠ 0 by linarith]
        _ ≤ ε_s * T_lo := mul_le_mul_of_nonneg_right hK_inv hTlo_pos.le
    by_cases h0 : h.val = 0
    · dsimp [r]; rw [ite_eq_left h0]
      constructor
      · have hfl := Nat.lt_floor_add_one (T_lo / Real.log (Qh h))
        have hmul := mul_le_mul_of_nonneg_right hfl.le hlog_pos.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ hlog_pos.ne'] at hmul
        dsimp [T₀]; linarith
      · have hfl := Nat.floor_le (div_nonneg hTlo_pos.le hlog_pos.le)
        have hmul := mul_le_mul_of_nonneg_right hfl hlog_pos.le
        rw [div_mul_cancel₀ _ hlog_pos.ne'] at hmul
        dsimp [T₁]; nlinarith
    · dsimp [r]; rw [ite_eq_right h0]
      constructor
      · have hce := Nat.le_ceil ((1 + ε_s) * T_lo / Real.log (Qh h))
        have hmul := mul_le_mul_of_nonneg_right hce hlog_pos.le
        rw [div_mul_cancel₀ _ hlog_pos.ne'] at hmul
        dsimp [T₀]; nlinarith
      · have hdiv_nn : 0 ≤ (1 + ε_s) * T_lo / Real.log (Qh h) :=
          div_nonneg (mul_nonneg (by linarith) hTlo_pos.le) hlog_pos.le
        have hce := Nat.ceil_lt_add_one hdiv_nn
        calc ((Nat.ceil ((1 + ε_s) * T_lo / Real.log (Qh h)) : ℕ) : ℝ) * Real.log (Qh h)
            ≤ ((1 + ε_s) * T_lo / Real.log (Qh h) + 1) * Real.log (Qh h) :=
              mul_le_mul_of_nonneg_right hce.le hlog_pos.le
          _ = (1 + ε_s) * T_lo + Real.log (Qh h) := by field_simp [hlog_pos.ne']
          _ ≤ (1 + ε_s) * T_lo + ε_s * T_lo := by linarith [hlog_le_eps]
          _ = T₁ := by dsimp [T₁]; ring
  have hT_ratio : T₁ ≤ (1 + ε₀) * T₀ := by
    have h1 : T₁ ≤ (1 + ε₀') * T₀ := by
      have hquad : 0 ≤ ε₀' * (1 - ε₀') := mul_nonneg hε₀'_pos.le (by linarith)
      dsimp [T₀, T₁, ε_s]
      nlinarith
    have hT0_nn : 0 ≤ T₀ := by
      have : ε_s ≤ 1 / 8 := by dsimp [ε_s]; linarith
      dsimp [T₀]; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hT0_nn)
  have hT_ratio2 : T₁ ≤ 2 * T₀ := by
    have hT0_nn : 0 ≤ T₀ := by
      have : ε_s ≤ 1 / 8 := by dsimp [ε_s]; linarith
      dsimp [T₀]; nlinarith
    dsimp [T₀, T₁, ε_s] at *; nlinarith
  have hr_gap : ∀ (h : Fin p) (hh : h.val + 1 < p),
      (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ) := by
    intro h hh
    have hφ_lt : φ h.val + 1 ≤ φ (h.val + 1) := hφ_mono (Nat.lt_succ_self h.val)
    have hlog_gap : (2 / ω) * Real.log (Qh h) ≤ Real.log (Qh ⟨h.val + 1, hh⟩) :=
      (hQ_step (φ h.val)).trans (hlogQ_mono hφ_lt)
    have hlog_next_pos : 0 < Real.log (Qh ⟨h.val + 1, hh⟩) := hlogQ_pos_n (φ (h.val + 1))
    have hmul : (r ⟨h.val + 1, hh⟩ : ℝ) * Real.log (Qh ⟨h.val + 1, hh⟩) ≤
        ω * (r h : ℝ) * Real.log (Qh ⟨h.val + 1, hh⟩) := by
      calc (r ⟨h.val + 1, hh⟩ : ℝ) * Real.log (Qh ⟨h.val + 1, hh⟩)
          ≤ T₁ := (hT_bd ⟨h.val + 1, hh⟩).2
        _ ≤ 2 * T₀ := hT_ratio2
        _ ≤ 2 * ((r h : ℝ) * Real.log (Qh h)) := mul_le_mul_of_nonneg_left (hT_bd h).1 (by norm_num)
        _ = ω * (r h : ℝ) * ((2 / ω) * Real.log (Qh h)) := by field_simp [hω_pos.ne']
        _ ≤ ω * (r h : ℝ) * Real.log (Qh ⟨h.val + 1, hh⟩) :=
            mul_le_mul_of_nonneg_left hlog_gap (by positivity)
    exact le_of_mul_le_mul_right hmul hlog_next_pos
  have hq_mono : ∀ h : Fin p,
      (vecHeight (wh ⟨0, hp⟩) : ℝ) ^ (r ⟨0, hp⟩) ≤
      (vecHeight (wh h) : ℝ) ^ (r h) := by
    intro h
    by_cases h0 : h.val = 0
    · have : h = ⟨0, hp⟩ := Fin.ext h0
      rw [this]
    · have hH0_pos : 0 < (vecHeight (wh ⟨0, hp⟩) : ℝ) := by linarith [hqmin2, hq_min_n (φ 0)]
      have hHh_pos : 0 < (vecHeight (wh h) : ℝ) := by linarith [hqmin2, hq_min_n (φ h.val)]
      suffices hlog : (r ⟨0, hp⟩ : ℝ) * Real.log (vecHeight (wh ⟨0, hp⟩) : ℝ) ≤
          (r h : ℝ) * Real.log (vecHeight (wh h) : ℝ) by
        rw [← Real.log_pow, ← Real.log_pow] at hlog
        exact (Real.log_le_log_iff (pow_pos hH0_pos _) (pow_pos hHh_pos _)).mp hlog
      have h0_up : Real.log (vecHeight (wh ⟨0, hp⟩) : ℝ) ≤ (1 + ε_s) * β₀ * Real.log (Qh ⟨0, hp⟩) := by
        have := (div_le_iff₀ (hlogQ_pos_n (φ 0))).mp (hφ_band 0).2
        exact this
      have hh_lo : β₀ * Real.log (Qh h) ≤ Real.log (vecHeight (wh h) : ℝ) := by
        have := (le_div_iff₀ (hlogQ_pos_n (φ h.val))).mp (hφ_band h.val).1
        exact this
      have hr0_le : (r ⟨0, hp⟩ : ℝ) * Real.log (Qh ⟨0, hp⟩) ≤ T_lo := by
        dsimp [r]
        have hfl := Nat.floor_le (div_nonneg hTlo_pos.le (hlogQ_pos_n (φ 0)).le)
        have hmul := mul_le_mul_of_nonneg_right hfl (hlogQ_pos_n (φ 0)).le
        rwa [div_mul_cancel₀ _ (hlogQ_pos_n (φ 0)).ne'] at hmul
      have hrh_ge : (1 + ε_s) * T_lo ≤ (r h : ℝ) * Real.log (Qh h) := by
        dsimp [r]; rw [ite_eq_right h0]
        have hce := Nat.le_ceil ((1 + ε_s) * T_lo / Real.log (Qh h))
        have hmul := mul_le_mul_of_nonneg_right hce (hlogQ_pos_n (φ h.val)).le
        rwa [div_mul_cancel₀ _ (hlogQ_pos_n (φ h.val)).ne'] at hmul
      calc (r ⟨0, hp⟩ : ℝ) * Real.log (vecHeight (wh ⟨0, hp⟩) : ℝ)
          ≤ (r ⟨0, hp⟩ : ℝ) * ((1 + ε_s) * β₀ * Real.log (Qh ⟨0, hp⟩)) :=
            mul_le_mul_of_nonneg_left h0_up (Nat.cast_nonneg _)
        _ = (1 + ε_s) * β₀ * ((r ⟨0, hp⟩ : ℝ) * Real.log (Qh ⟨0, hp⟩)) := by ring
        _ ≤ (1 + ε_s) * β₀ * T_lo := mul_le_mul_of_nonneg_left hr0_le (by positivity)
        _ = β₀ * ((1 + ε_s) * T_lo) := by ring
        _ ≤ β₀ * ((r h : ℝ) * Real.log (Qh h)) := mul_le_mul_of_nonneg_left hrh_ge hβ₀_pos.le
        _ = (r h : ℝ) * (β₀ * Real.log (Qh h)) := by ring
        _ ≤ (r h : ℝ) * Real.log (vecHeight (wh h) : ℝ) :=
            mul_le_mul_of_nonneg_left hh_lo (Nat.cast_nonneg _)
  exact hno_scales Qh uh wh r T₀ T₁
    (fun h => hQ_min_n (φ h.val))
    hr_ge1 hr_gap hT_bd hT_ratio
    (fun h => (hspec (φ h.val)).2.2.1)
    (fun h => (hspec (φ h.val)).2.2.2.1)
    (fun h => (hspec (φ h.val)).2.2.2.2.1)
    (fun h => (hspec (φ h.val)).2.2.2.2.2.1)
    (fun h => (hspec (φ h.val)).2.2.2.2.2.2.1)
    (fun h => hq_min_n (φ h.val))
    hq_mono

end ExactOrderAlgebraic.Schmidt
