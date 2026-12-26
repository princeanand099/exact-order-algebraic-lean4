import ExactOrderAlgebraic.Schmidt.PenultimateTheorem
import ExactOrderAlgebraic.Schmidt.HyperplaneRothsLemmaAllM

/-!
# Finiteness of Hyperplanes in Schmidt's Penultimate Minimum Theorem (m ≥ 3)

Connects the three main ingredients already proved in this library:
- `SchmidtHasseIndex.exists_balanced_multi_block_aux_poly_with_height`
- `PenultimateTheorem.eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_small_vectors`
- `HyperplaneRothsLemmaAllM.hyperplane_roths_lemma`

to prove the finiteness of primitive normal vectors `w : Fin m → ℤ` orthogonal to
`m - 1` linearly independent small vectors `u k` satisfying
`|(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (c i - δ)` whenever `M` has algebraic
entries with `|M.det| = 1`, `∑ i, c i = 0`, `δ > 0`, and `w` satisfies the
nonvanishing condition `∃ i, -(m - 1 : ℝ) * δ < c i ∧ ((dualMatrix M).mulVec (intVecToReal w)) i ≠ 0`
(which in particular covers all `w` with `∃ i, 0 ≤ c i ∧ ((dualMatrix M).mulVec (intVecToReal w)) i ≠ 0`).

## Main Results
1. `vecHeight` and `finset_of_vecHeight_le`: sup-norm height of integer vectors and finiteness
   of nonzero vectors of bounded height.
2. `dualMatrix_mulVec_abs_le_of_small_vectors` and `vecHeight_le_of_dualMatrix_bound`:
   upper bound `vecHeight w ≤ C_inv * (m - 1)! * Q ^ c_max` via `compound_hodge_dual_normal_of_small_vectors`.
3. `liouville_linear_form_lower_bound`: self-contained Liouville lower bound for a nonzero
   linear form with `ℚ`-algebraic coefficients.
4. `vecHeight_ge_rpow_of_dual_ne_zero`: lower bound `c_L * Q ^ α ≤ vecHeight w` when some
   dual linear form with `c i > -(m - 1) * δ` does not vanish at `w`.
5. `extract_tight_ratio_scales`: infinite pigeonhole principle extracting `p` well-spaced scales
   with `log (vecHeight w_h) / log Q_h` trapped in a narrow interval `[β, (1 + ε₀) * β]`.
6. `penultimate_min_finite_hyperplanes_nonvanishing`: unconditional finiteness of primitive
   hyperplane normals in the nonvanishing regime for all `m ≥ 3`.
-/

namespace ExactOrderAlgebraic.Schmidt

open scoped BigOperators Matrix

/-! ### 1. Integer vector height and finiteness -/

lemma exists_coord_eq_vecHeight {m : ℕ} (hm : 0 < m) (w : Fin m → ℤ) :
    ∃ j0 : Fin m, (w j0).natAbs = vecHeight w := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup _ hne (fun j : Fin m => (w j).natAbs)
  exact ⟨j0, hj0.symm⟩

lemma vecHeight_neg {m : ℕ} (w : Fin m → ℤ) :
    vecHeight (-w) = vecHeight w := by
  unfold vecHeight
  congr 1; ext j; simp

/-- Explicit finite set of all nonzero integer vectors `w : Fin m → ℤ` with `vecHeight w ≤ B`. -/
noncomputable def finsetOfVecHeightLe (m B : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun w => w ≠ 0

lemma mem_finsetOfVecHeightLe_iff {m B : ℕ} {w : Fin m → ℤ} :
    w ∈ finsetOfVecHeightLe m B ↔ w ≠ 0 ∧ vecHeight w ≤ B := by
  unfold finsetOfVecHeightLe
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hmem, hne⟩
    refine ⟨hne, Finset.sup_le fun j _ => ?_⟩
    have := hmem j
    omega
  · rintro ⟨hne, hle⟩
    refine ⟨fun j => ?_, hne⟩
    have := (natAbs_le_vecHeight w j).trans hle
    omega

/-! ### 2. Primitive uniqueness and dual-matrix bounds -/

/-- Two primitive nonzero integer vectors orthogonal to the same `m - 1` linearly independent
vectors in `ℚ^m` are equal up to sign. -/
lemma prim_orth_eq_pm {m : ℕ} (hm : 1 ≤ m)
    {u : Fin (m - 1) → Fin m → ℤ}
    (hu_li : LinearIndependent ℚ (fun k j => (u k j : ℚ)))
    {w w' : Fin m → ℤ} (hw_ne : w ≠ 0) (hw'_ne : w' ≠ 0)
    (hw_prim : ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j))
    (hw'_prim : ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w' j))
    (hw_orth : ∀ k : Fin (m - 1), dotProduct (u k) w = 0)
    (hw'_orth : ∀ k : Fin (m - 1), dotProduct (u k) w' = 0) :
    w = w' ∨ w = -w' := by
  classical
  -- Show `w` and `w'` are linearly dependent over `ℚ` by dimension counting.
  let U : Submodule ℚ (Fin m → ℚ) :=
    Submodule.span ℚ (Set.range fun k : Fin (m - 1) => fun j : Fin m => (u k j : ℚ))
  let W_ker : Submodule ℚ (Fin m → ℚ) :=
    { carrier := {x | ∀ k : Fin (m - 1), ∑ j : Fin m, (u k j : ℚ) * x j = 0}
      zero_mem' := fun k => by simp
      add_mem' := fun ha hb k => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha k, hb k, add_zero]
      smul_mem' := fun r a ha k => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin m, (u k j : ℚ) * (r * a j)
            = r * ∑ j : Fin m, (u k j : ℚ) * a j := by
                rw [Finset.mul_sum]; congr 1; ext j; ring
          _ = 0 := by rw [ha k, mul_zero] }
  let L : (Fin m → ℚ) →ₗ[ℚ] (Fin (m - 1) → ℚ) :=
    { toFun := fun x k => ∑ j : Fin m, (u k j : ℚ) * x j
      map_add' := fun x y => by ext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1; ext j; ring }
  have hL_surj : Function.Surjective L := by
    let M_u : Matrix (Fin (m - 1)) (Fin m) ℚ := fun k j => (u k j : ℚ)
    have hdet_pos : (M_u * M_uᵀ).det ≠ 0 := by
      intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hdot : dotProduct (M_uᵀ.mulVec v) (M_uᵀ.mulVec v) = 0 := by
        calc dotProduct (M_uᵀ.mulVec v) (M_uᵀ.mulVec v)
            = ∑ j : Fin m, (M_uᵀ.mulVec v j) * (∑ k : Fin (m - 1), M_u k j * v k) := by
                rfl
          _ = ∑ k : Fin (m - 1), v k * ∑ j : Fin m, M_u k j * (M_uᵀ.mulVec v j) := by
                have h1 : ∀ j : Fin m, (M_uᵀ.mulVec v j) * (∑ k : Fin (m - 1), M_u k j * v k) =
                    ∑ k : Fin (m - 1), v k * (M_u k j * (M_uᵀ.mulVec v j)) := fun j => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
                simp_rw [h1]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
          _ = dotProduct v ((M_u * M_uᵀ).mulVec v) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 1
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hv0, dotProduct_zero]
      have hzero : M_uᵀ.mulVec v = 0 := by
        ext j
        have hsum : ∑ k : Fin m, (M_uᵀ.mulVec v k) ^ 2 = 0 := by
          simpa [dotProduct, sq] using hdot
        have hle : (M_uᵀ.mulVec v j) ^ 2 ≤ 0 := by
          rw [← hsum]
          exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      have hv_rel : ∑ k : Fin (m - 1), v k • (fun j => (u k j : ℚ)) = 0 := by
        ext j
        have hj := congrFun hzero j
        simp only [Matrix.mulVec, dotProduct, M_u, Pi.zero_apply] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hj]; refine Finset.sum_congr rfl fun k _ => ?_
        change v k * (u k j : ℚ) = (u k j : ℚ) * v k; ring
      exact hv_ne (funext (Fintype.linearIndependent_iff.mp hu_li v hv_rel))
    intro y
    refine ⟨M_uᵀ.mulVec ((M_u * M_uᵀ)⁻¹.mulVec y), ?_⟩
    have hmul : (M_u * M_uᵀ) * (M_u * M_uᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (M_u * M_uᵀ) (isUnit_iff_ne_zero.mpr hdet_pos)
    ext k
    have hk : M_u.mulVec ((M_uᵀ * (M_u * M_uᵀ)⁻¹).mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul, Matrix.one_mulVec]
    simpa [L, Matrix.mulVec, dotProduct, M_u] using congrFun hk k
  have hfin_ker : Module.finrank ℚ (LinearMap.ker L) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have htop : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL_surj
    rw [htop, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at hrn
    omega
  have hw_mem : (fun j : Fin m => (w j : ℚ)) ∈ LinearMap.ker L := by
    ext k
    change ∑ j : Fin m, (u k j : ℚ) * (w j : ℚ) = 0
    have := congrArg (Int.cast (R := ℚ)) (hw_orth k)
    simpa [dotProduct] using this
  have hw'_mem : (fun j : Fin m => (w' j : ℚ)) ∈ LinearMap.ker L := by
    ext k
    change ∑ j : Fin m, (u k j : ℚ) * (w' j : ℚ) = 0
    have := congrArg (Int.cast (R := ℚ)) (hw'_orth k)
    simpa [dotProduct] using this
  have hwq_ne : (⟨fun j => (w j : ℚ), hw_mem⟩ : LinearMap.ker L) ≠ 0 := by
    intro h0; apply hw_ne; ext j
    have hj : (w j : ℚ) = 0 := congrFun (congrArg Subtype.val h0) j
    exact_mod_cast hj
  have hspan_top : Submodule.span ℚ ({⟨fun j => (w j : ℚ), hw_mem⟩} : Set (LinearMap.ker L)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hwq_ne, hfin_ker]
  have hmem_span : (⟨fun j => (w' j : ℚ), hw'_mem⟩ : LinearMap.ker L) ∈
      Submodule.span ℚ ({⟨fun j => (w j : ℚ), hw_mem⟩} : Set (LinearMap.ker L)) :=
    hspan_top ▸ Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem_span
  have hcoord : ∀ j : Fin m, (w' j : ℚ) = r * (w j : ℚ) := fun j => by
    have := congrFun (congrArg Subtype.val hr) j
    simpa [smul_eq_mul] using this.symm
  -- Write `r = a / b` with `b = r.den > 0` and `gcd(|a|, b) = 1`, so `b * w' = a * w`.
  have hlin : ∀ j : Fin m, (r.den : ℤ) * w' j = r.num * w j := fun j => by
    have hmul_r : (r.den : ℚ) * r = (r.num : ℚ) := by
      have hb_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
      have h := (Rat.num_div_den r).symm
      calc (r.den : ℚ) * r = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by rw [← h]
        _ = (r.num : ℚ) := mul_div_cancel₀ _ hb_ne
    have hq : (((r.den : ℤ) * w' j : ℤ) : ℚ) = ((r.num * w j : ℤ) : ℚ) := by
      push_cast
      rw [hcoord j, ← mul_assoc, hmul_r]
    exact_mod_cast hq
  -- Any prime dividing `r.den` divides `r.num * w j` for all `j`, contradicting `gcd = 1` and `hw_prim`.
  have hden_one : r.den = 1 := by
    by_contra hne1
    obtain ⟨q, hq_prime, hq_dvd_den⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨j, hj⟩ := hw_prim q hq_prime
    have hq_dvd_prod : (q : ℤ) ∣ r.num * w j := by
      rw [← hlin j]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq_dvd_den) (w' j)
    rcases (Nat.prime_iff_prime_int.mp hq_prime).dvd_or_dvd hq_dvd_prod with
      hq_num | hq_wj
    · have hq_nat_num : q ∣ r.num.natAbs := Int.natCast_dvd.mp hq_num
      have hgcd : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hq_nat_num hq_dvd_den
      rw [r.reduced] at hgcd
      exact hq_prime.not_dvd_one hgcd
    · exact hj hq_wj
  -- Any prime dividing `r.num.natAbs` divides `w' j` for all `j`, contradicting `hw'_prim`.
  have hnum_one : r.num.natAbs = 1 := by
    by_contra hne1
    have hnum_ne : r.num.natAbs ≠ 0 := by
      intro h0
      have hrnum0 : r.num = 0 := Int.natAbs_eq_zero.mp h0
      apply hw'_ne; ext j
      have := hlin j; rw [hden_one, hrnum0] at this; simpa using this
    obtain ⟨q, hq_prime, hq_dvd_num⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨j, hj⟩ := hw'_prim q hq_prime
    have hq_dvd_wj : (q : ℤ) ∣ w' j := by
      have := hlin j; rw [hden_one] at this; simp at this
      rw [this]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hq_dvd_num) (w j)
    exact hj hq_dvd_wj
  have hnum_pm : r.num = 1 ∨ r.num = -1 := Int.natAbs_eq_iff.mp hnum_one
  rcases hnum_pm with h1 | hm1
  · left; ext j
    have := hlin j; rw [hden_one, h1] at this; simpa using this.symm
  · right; ext j
    have := hlin j; rw [hden_one, hm1] at this; simp at this; simp [this]

/-- If `|M.det| = 1`, `∑ c i = 0`, and `u : Fin (m - 1) → Fin m → ℤ` are `ℚ`-linearly independent
vectors orthogonal to a primitive nonzero `w : Fin m → ℤ` with
`|(M *ᵥ u k) i| ≤ Q ^ (c i - δ)`, then
`|(dualMatrix M *ᵥ w) i| ≤ (m - 1)! * Q ^ (-(m - 1) * δ - c i)`. -/
lemma dualMatrix_mulVec_abs_le_of_small_vectors {m : ℕ} (hm : 1 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {Q δ : ℝ} (hQ : 0 < Q)
    {u : Fin (m - 1) → Fin m → ℤ}
    (hu_li : LinearIndependent ℚ (fun k j => (u k j : ℚ)))
    (hu_bd : ∀ k i, |(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (c i - δ))
    {w : Fin m → ℤ} (hw_ne : w ≠ 0)
    (hw_prim : ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j))
    (hu_orth : ∀ k : Fin (m - 1), dotProduct (u k) w = 0) :
    ∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
      (Nat.factorial (m - 1) : ℝ) * Q ^ (-((m - 1 : ℕ) : ℝ) * δ - c i) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hu_li_real : LinearIndependent ℝ (fun k => intVecToReal (u k)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let M_u : Matrix (Fin n) (Fin (n + 1)) ℚ := fun k j => (u k j : ℚ)
    let M_uR : Matrix (Fin n) (Fin (n + 1)) ℝ := M_u.map (Rat.castHom ℝ)
    have hdet_pos : (M_u * M_uᵀ).det ≠ 0 := by
      intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hdot : dotProduct (M_uᵀ.mulVec v) (M_uᵀ.mulVec v) = 0 := by
        calc dotProduct (M_uᵀ.mulVec v) (M_uᵀ.mulVec v)
            = ∑ j : Fin (n + 1), (M_uᵀ.mulVec v j) * (∑ k : Fin n, M_u k j * v k) := rfl
          _ = ∑ k : Fin n, v k * ∑ j : Fin (n + 1), M_u k j * (M_uᵀ.mulVec v j) := by
                have h1 : ∀ j : Fin (n + 1), (M_uᵀ.mulVec v j) * (∑ k : Fin n, M_u k j * v k) =
                    ∑ k : Fin n, v k * (M_u k j * (M_uᵀ.mulVec v j)) := fun j => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
                simp_rw [h1]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
          _ = dotProduct v ((M_u * M_uᵀ).mulVec v) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 1
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hv0, dotProduct_zero]
      have hzero : M_uᵀ.mulVec v = 0 := by
        ext j
        have hsum : ∑ k : Fin (n + 1), (M_uᵀ.mulVec v k) ^ 2 = 0 := by
          simpa [dotProduct, sq] using hdot
        have hle : (M_uᵀ.mulVec v j) ^ 2 ≤ 0 := by
          rw [← hsum]
          exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      have hv_rel : ∑ k : Fin n, v k • (fun j => (u k j : ℚ)) = 0 := by
        ext j
        have hj := congrFun hzero j
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hj]
        refine Finset.sum_congr rfl fun k _ => ?_
        change v k * (u k j : ℚ) = (u k j : ℚ) * v k
        ring
      exact hv_ne (funext (Fintype.linearIndependent_iff.mp hu_li v hv_rel))
    have hdet_r : (M_uR * M_uRᵀ).det ≠ 0 := by
      have hcast : (M_uR * M_uRᵀ).det = ((M_u * M_uᵀ).det : ℝ) := by
        rw [Rat.cast_det]
        congr 1; ext i j
        simp [M_uR, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hcast]
      exact Rat.cast_ne_zero.mpr hdet_pos
    have hgv : (M_uR * M_uRᵀ).mulVec g = 0 := by
      have hvm : M_uRᵀ.mulVec g = 0 := by
        ext j
        have hj := congrFun hg j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, intVecToReal] at hj
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← hj]
        refine Finset.sum_congr rfl fun k _ => ?_
        change ((u k j : ℚ) : ℝ) * g k = g k * (u k j : ℝ)
        rw [Rat.cast_intCast, mul_comm]
      rw [← Matrix.mulVec_mulVec, hvm, Matrix.mulVec_zero]
    have hg_zero : g = 0 := by
      have hmul : (M_uR * M_uRᵀ)⁻¹ * (M_uR * M_uRᵀ) = 1 :=
        Matrix.nonsing_inv_mul (M_uR * M_uRᵀ) (isUnit_iff_ne_zero.mpr hdet_r)
      calc g = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec g := (Matrix.one_mulVec g).symm
        _ = ((M_uR * M_uRᵀ)⁻¹ * (M_uR * M_uRᵀ)).mulVec g := by rw [hmul]
        _ = (M_uR * M_uRᵀ)⁻¹.mulVec ((M_uR * M_uRᵀ).mulVec g) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hgv, Matrix.mulVec_zero]
    intro k; exact congrFun hg_zero k
  have hu_bd' : ∀ k i, |(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (-δ) * Q ^ (c i) := by
    intro k i
    calc |(M.mulVec (intVecToReal (u k))) i|
        ≤ Q ^ (c i - δ) := hu_bd k i
      _ = Q ^ (-δ) * Q ^ (c i) := by
          rw [← Real.rpow_add hQ]; congr 1; ring
  obtain ⟨w', hw'_ne, hw'_prim, hw'_orth, hw'_bd⟩ :=
    compound_hodge_dual_normal_of_small_vectors M hdet (fun i => Q ^ (c i))
      (fun i => Real.rpow_pos_of_pos hQ _) (Real.rpow_pos_of_pos hQ _).le
      u hu_li_real hu_bd'
  have hpm : w = w' ∨ w = -w' :=
    prim_orth_eq_pm (by omega) hu_li hw_ne hw'_ne hw_prim hw'_prim hu_orth hw'_orth
  intro i
  have hprod : ∏ j : Fin (n + 1), Q ^ (c j) = 1 := by
    rw [← Real.rpow_sum_of_pos hQ, hc, Real.rpow_zero]
  have heq_abs : |((dualMatrix M).mulVec (intVecToReal w)) i| =
      |((dualMatrix M).mulVec (intVecToReal w')) i| := by
    rcases hpm with rfl | rfl
    · rfl
    · have : intVecToReal (-w') = -intVecToReal w' := by ext j; simp [intVecToReal]
      rw [this, Matrix.mulVec_neg, Pi.neg_apply, abs_neg]
  rw [heq_abs]
  calc |((dualMatrix M).mulVec (intVecToReal w')) i|
      ≤ |M.det|⁻¹ * (∏ j : Fin (n + 1), Q ^ (c j)) * (Nat.factorial n : ℝ) *
          (Q ^ (-δ)) ^ n * (Q ^ (c i))⁻¹ := hw'_bd i
    _ = (Nat.factorial n : ℝ) * Q ^ (-(n : ℝ) * δ - c i) := by
        rw [habs, inv_one, one_mul, hprod, one_mul, ← Real.rpow_natCast,
          ← Real.rpow_mul hQ.le, ← Real.rpow_neg hQ.le, mul_assoc, ← Real.rpow_add hQ]
        congr 2; ring

/-- From a bound on `|(dualMatrix M *ᵥ w) i|`, recover an upper bound on `vecHeight w`. -/
lemma vecHeight_le_of_dualMatrix_bound {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hdet : M.det ≠ 0)
    {C_M B : ℝ} (hCM : ∀ i j : Fin m, |M i j| ≤ C_M) (hCM_nn : 0 ≤ C_M)
    {w : Fin m → ℤ} (hw_bd : ∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤ B) :
    (vecHeight w : ℝ) ≤ (m : ℝ) * C_M * B := by
  have hinv : Mᵀ * dualMatrix M = 1 := by
    unfold dualMatrix
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.transpose_one]
  suffices hcoord : ∀ j : Fin m, |(w j : ℝ)| ≤ (m : ℝ) * C_M * B by
    by_cases hm : m = 0
    · subst hm
      have h0 : vecHeight w = 0 := by simp [vecHeight]
      rw [h0]; simp
    · obtain ⟨j0, hj0⟩ := exists_coord_eq_vecHeight (Nat.pos_of_ne_zero hm) w
      rw [← hj0]
      simpa [Int.cast_abs] using hcoord j0
  intro j
  have hw_eq : (w j : ℝ) = (Mᵀ.mulVec ((dualMatrix M).mulVec (intVecToReal w))) j := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]; rfl
  rw [hw_eq]
  change |∑ i : Fin m, M i j * ((dualMatrix M).mulVec (intVecToReal w)) i| ≤ _
  calc |∑ i : Fin m, M i j * ((dualMatrix M).mulVec (intVecToReal w)) i|
      ≤ ∑ i : Fin m, |M i j * ((dualMatrix M).mulVec (intVecToReal w)) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |M i j| * |((dualMatrix M).mulVec (intVecToReal w)) i| := by
          congr 1; ext i; rw [abs_mul]
    _ ≤ ∑ _i : Fin m, C_M * B := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul (hCM i j) (hw_bd i) (abs_nonneg _) hCM_nn
    _ = (m : ℝ) * C_M * B := by simp [mul_assoc]

/-! ### 3. Self-contained Liouville lower bound for algebraic linear forms -/

/-- **Liouville's inequality** for a linear form `∑ j, α j * w j` with `ℚ`-algebraic
coefficients `α : Fin m → ℝ`: there exist `D ≥ 1` and `c_L > 0` (depending only on `α`)
such that for every `w : Fin m → ℤ` with `∑ j, α j * (w j : ℝ) ≠ 0`,
`c_L * (vecHeight w : ℝ) ^ (-(D - 1 : ℕ) : ℝ) ≤ |∑ j, α j * (w j : ℝ)|`. -/
lemma liouville_linear_form_lower_bound {m : ℕ} (hm : 1 ≤ m)
    (α : Fin m → ℝ) (hα : ∀ j : Fin m, IsAlgebraic ℚ (α j)) :
    ∃ (D : ℕ) (c_L : ℝ), 1 ≤ D ∧ 0 < c_L ∧
      ∀ w : Fin m → ℤ,
        ∑ j : Fin m, α j * (w j : ℝ) ≠ 0 →
        c_L * (vecHeight w : ℝ) ^ (-((D - 1 : ℕ) : ℝ)) ≤
          |∑ j : Fin m, α j * (w j : ℝ)| := by
  classical
  let K : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range α)
  obtain ⟨D, hD_pos, b₀, _⟩ := exists_finite_rat_basis_of_algebraic_entries α hα
  obtain ⟨_den_mul, b, _hden_mul_pos, hstruct⟩ := isIntCoord_basis_mul b₀
  let α_K : Fin m → K := fun j => ⟨α j, Algebra.subset_adjoin (Set.mem_range_self j)⟩
  let den_α : ℕ := Finset.univ.lcm fun p : Fin m × Fin D => (b.repr (α_K p.1) p.2).den
  have hden_α_pos : 0 < den_α := by
    apply Nat.pos_of_ne_zero; intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, _, hp⟩ := h0
    exact (b.repr (α_K p.1) p.2).den_nz hp
  -- Each `(den_α : K) * α_K j` has integer coordinates in `b`.
  have hα_int : ∀ j : Fin m, isIntCoord b ((den_α : ℚ) • α_K j) := fun j d => by
    have hdvd : (b.repr (α_K j) d).den ∣ den_α :=
      Finset.dvd_lcm (Finset.mem_univ (j, d))
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(b.repr (α_K j) d).num * (q : ℤ), ?_⟩
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq]
    have hmul_q : ((b.repr (α_K j) d).den : ℚ) * b.repr (α_K j) d =
        ((b.repr (α_K j) d).num : ℚ) := by
      set r := b.repr (α_K j) d
      have hden_nz : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
      have h := Rat.num_div_den r
      calc (r.den : ℚ) * r
          = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
              conv_lhs => arg 2; rw [← h]
        _ = (r.num : ℚ) := mul_div_cancel₀ _ hden_nz
    push_cast
    calc ((b.repr (α_K j) d).den : ℚ) * (q : ℚ) * b.repr (α_K j) d
        = (q : ℚ) * (((b.repr (α_K j) d).den : ℚ) * b.repr (α_K j) d) := by ring
      _ = (q : ℚ) * ((b.repr (α_K j) d).num : ℚ) := by rw [hmul_q]
      _ = ((b.repr (α_K j) d).num : ℚ) * (q : ℚ) := by ring
  choose c_α hc_α using hα_int
  -- Structure constants of `b` are integers.
  choose c_str hc_str using hstruct
  let C_α : ℝ := (m : ℝ) * (Finset.univ.sup fun p : Fin m × Fin D => (c_α p.1 p.2).natAbs : ℕ)
  let C_str : ℝ := (D : ℝ) * (Finset.univ.sup fun p : Fin D × Fin D × Fin D =>
    (c_str p.1 p.2.1 p.2.2).natAbs : ℕ)
  let C_0 : ℝ := max 1 (C_α * C_str)
  have hC0_pos : 0 < C_0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u : Fin D → ℝ := fun r => (b r : ℝ)
  have hu_ne : ∃ r : Fin D, u r ≠ 0 := by
    by_contra hall
    push Not at hall
    have hb0 : b ⟨0, hD_pos⟩ = 0 := Subtype.ext (hall ⟨0, hD_pos⟩)
    exact b.ne_zero ⟨0, hD_pos⟩ hb0
  have hD_ne : (Finset.univ : Finset (Fin D)).Nonempty :=
    ⟨⟨0, hD_pos⟩, Finset.mem_univ _⟩
  obtain ⟨r0, _, hr0_max⟩ :=
    Finset.exists_mem_eq_sup' hD_ne (fun r : Fin D => |u r|)
  have hu_le : ∀ r : Fin D, |u r| ≤ |u r0| := fun r => by
    have := Finset.le_sup' (f := fun r : Fin D => |u r|) (Finset.mem_univ r)
    rwa [hr0_max] at this
  have hur0_pos : 0 < |u r0| := by
    obtain ⟨r, hr⟩ := hu_ne
    exact lt_of_lt_of_le (abs_pos.mpr hr) (hu_le r)
  let c_L : ℝ := ((den_α : ℝ) * (Nat.factorial D : ℝ) * C_0 ^ (D - 1))⁻¹
  have hcL_pos : 0 < c_L := by
    have : 0 < (den_α : ℝ) := Nat.cast_pos.mpr hden_α_pos
    positivity
  refine ⟨D, c_L, hD_pos, hcL_pos, fun w hw_ne => ?_⟩
  have hH_pos : 0 < (vecHeight w : ℝ) := by
    refine Nat.cast_pos.mpr (vecHeight_pos_of_ne_zero ?_)
    intro h0; apply hw_ne; simp [h0]
  -- Define `x := (den_α : K) * ∑ j, w j * α_K j` and its multiplication matrix `A` in basis `b`.
  let x : K := (den_α : ℚ) • ∑ j : Fin m, (w j : ℚ) • α_K j
  have hx_val : (x : ℝ) = (den_α : ℝ) * ∑ j : Fin m, α j * (w j : ℝ) := by
    simp only [x, Algebra.smul_def, α_K, map_natCast, map_intCast, mul_comm,
      Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
    rfl
  have hx_ne : x ≠ 0 := by
    intro h0; apply hw_ne
    have : (den_α : ℝ) * ∑ j : Fin m, α j * (w j : ℝ) = 0 := by
      rw [← hx_val, h0]; rfl
    exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hden_α_pos.ne')
  let x_coord : Fin D → ℤ := fun v => ∑ j : Fin m, w j * c_α j v
  have hx_repr : ∀ v : Fin D, b.repr x v = (x_coord v : ℚ) := fun v => by
    have hx_eq : x = ∑ j : Fin m, (w j : ℚ) • ((den_α : ℚ) • α_K j) := by
      dsimp only [x]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [hx_eq, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, x_coord]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by
      have hj := hc_α j v
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hj
      exact congrArg ((w j : ℚ) * ·) hj
  let A_int : Matrix (Fin D) (Fin D) ℤ :=
    fun r s => ∑ v : Fin D, x_coord v * c_str v s r
  have hA_repr : ∀ r s : Fin D, b.repr (x * b s) r = (A_int r s : ℚ) := fun r s => by
    have hx_exp : x = ∑ v : Fin D, (x_coord v : ℚ) • b v := by
      conv_lhs => rw [← b.sum_repr x]
      congr 1; ext v; rw [hx_repr v]
    rw [hx_exp, Finset.sum_mul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [smul_mul_assoc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hc_str, A_int]
    push_cast; rfl
  -- `det A_int ≠ 0` because multiplication by `x ≠ 0` in `K ⊂ ℝ` is injective.
  have hA_det_ne : A_int.det ≠ 0 := by
    intro h0
    let A_q : Matrix (Fin D) (Fin D) ℚ := A_int.map (Int.castRingHom ℚ)
    have hAq_det : A_q.det = 0 := by
      have : A_q.det = (A_int.det : ℚ) := by simp [A_q, Int.cast_det]
      rw [this, h0, Int.cast_zero]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAq_det
    let z : K := ∑ s : Fin D, v s • b s
    have hxz : x * z = 0 := by
      have hrepr0 : ∀ r : Fin D, b.repr (x * z) r = 0 := fun r => by
        rw [show z = ∑ s : Fin D, v s • b s from rfl, Finset.mul_sum, map_sum,
          Finsupp.coe_finsetSum, Finset.sum_apply]
        simp only [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          hA_repr]
        have hr := congrFun hv0 r
        simpa [Matrix.mulVec, dotProduct, A_q, mul_comm] using hr
      exact b.repr.injective (by ext r; simp [hrepr0 r])
    have hz0 : z = 0 := by
      have : (x : ℝ) * (z : ℝ) = 0 := congrArg Subtype.val hxz
      have hxr : (x : ℝ) ≠ 0 := fun h => hx_ne (Subtype.ext h)
      exact Subtype.ext ((mul_eq_zero.mp this).resolve_left hxr)
    apply hv_ne; ext s
    have := congrArg (fun y : K => b.repr y s) hz0
    simp only [z, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact this
  have hdet_ge_one : (1 : ℝ) ≤ |(A_int.det : ℝ)| := by
    have : (1 : ℤ) ≤ |A_int.det| := Int.one_le_abs hA_det_ne
    exact_mod_cast this
  -- Entry bound `|A_int r s| ≤ C_0 * vecHeight w`.
  have hA_bd : ∀ r s : Fin D, |(A_int r s : ℝ)| ≤ C_0 * (vecHeight w : ℝ) := by
    intro r s
    have hx_bd : ∀ v : Fin D, |(x_coord v : ℝ)| ≤ C_α * (vecHeight w : ℝ) := fun v => by
      calc |(x_coord v : ℝ)|
          = |∑ j : Fin m, (w j : ℝ) * (c_α j v : ℝ)| := by simp [x_coord]
        _ ≤ ∑ j : Fin m, |(w j : ℝ) * (c_α j v : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin m, |(w j : ℝ)| * |(c_α j v : ℝ)| := by
            congr 1; ext j; rw [abs_mul]
        _ ≤ ∑ _j : Fin m, (vecHeight w : ℝ) *
              (Finset.univ.sup fun p : Fin m × Fin D => (c_α p.1 p.2).natAbs : ℕ) := by
            apply Finset.sum_le_sum; intro j _
            apply mul_le_mul
            · rw [← Int.cast_abs, ← Int.natCast_natAbs]
              exact_mod_cast natAbs_le_vecHeight w j
            · rw [← Int.cast_abs, ← Int.natCast_natAbs]
              exact_mod_cast Finset.le_sup
                (f := fun p : Fin m × Fin D => (c_α p.1 p.2).natAbs) (Finset.mem_univ (j, v))
            · exact abs_nonneg _
            · exact Nat.cast_nonneg _
        _ = C_α * (vecHeight w : ℝ) := by simp [C_α]; ring
    calc |(A_int r s : ℝ)|
        = |∑ v : Fin D, (x_coord v : ℝ) * (c_str v s r : ℝ)| := by simp [A_int]
      _ ≤ ∑ v : Fin D, |(x_coord v : ℝ) * (c_str v s r : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : Fin D, |(x_coord v : ℝ)| * |(c_str v s r : ℝ)| := by
          congr 1; ext v; rw [abs_mul]
      _ ≤ ∑ _v : Fin D, (C_α * (vecHeight w : ℝ)) *
            (Finset.univ.sup fun p : Fin D × Fin D × Fin D =>
              (c_str p.1 p.2.1 p.2.2).natAbs : ℕ) := by
          apply Finset.sum_le_sum; intro v _
          apply mul_le_mul (hx_bd v)
          · rw [← Int.cast_abs, ← Int.natCast_natAbs]
            exact_mod_cast Finset.le_sup
              (f := fun p : Fin D × Fin D × Fin D => (c_str p.1 p.2.1 p.2.2).natAbs)
              (Finset.mem_univ (v, s, r))
          · exact abs_nonneg _
          · positivity
      _ = (C_α * C_str) * (vecHeight w : ℝ) := by simp [C_str]; ring
      _ ≤ C_0 * (vecHeight w : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  -- Row-replacement trick on `A_int` over `ℝ` to factor out `(x : ℝ)`.
  let A_r : Matrix (Fin D) (Fin D) ℝ := A_int.map (Int.castRingHom ℝ)
  have hAr_mul : ∀ s : Fin D, ∑ r : Fin D, u r * A_r r s = (x : ℝ) * u s := fun s => by
    have hxb : x * b s = ∑ r : Fin D, (A_int r s : ℚ) • b r := by
      conv_lhs => rw [← b.sum_repr (x * b s)]
      congr 1; ext r; rw [hA_repr r s]
    have hval := congrArg Subtype.val hxb
    simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum,
      Algebra.smul_def, map_intCast] at hval
    change (x : ℝ) * u s = ∑ r : Fin D, (A_int r s : ℝ) * u r at hval
    rw [hval]; exact Finset.sum_congr rfl fun r _ => by simp [A_r, mul_comm]
  let B : Matrix (Fin D) (Fin D) ℝ :=
    fun r s => if r = r0 then u s else A_r r s
  have hdet_B : (x : ℝ) * B.det = u r0 * A_r.det := by
    let B' : Matrix (Fin D) (Fin D) ℝ :=
      fun r s => if r = r0 then (x : ℝ) * u s else A_r r s
    have hB'_left : B'.det = (x : ℝ) * B.det := by
      rw [show B' = Matrix.updateRow B r0 (fun s => (x : ℝ) * u s) by
            ext r s; by_cases h : r = r0
            · subst h; rw [Matrix.updateRow_self]; simp [B']
            · rw [Matrix.updateRow_ne h]; simp [B', B, h]]
      rw [show (fun s => (x : ℝ) * u s) = (x : ℝ) • B r0 by
            ext s; simp [B]]
      rw [Matrix.det_updateRow_smul]
      congr 1
      have hupd : Matrix.updateRow B r0 (B r0) = B := by
        ext r s; by_cases h : r = r0
        · subst h; simp
        · simp [h]
      rw [hupd]
    have hB'_right : B'.det = u r0 * A_r.det := by
      let L_mat : Matrix (Fin D) (Fin D) ℝ :=
        fun r t => if r = r0 then u t else if r = t then 1 else 0
      have hmul : L_mat * A_r = B' := by
        ext r s
        by_cases h : r = r0
        · subst h
          rw [Matrix.mul_apply]
          simp only [L_mat, B', ↓reduceIte]
          exact hAr_mul s
        · rw [Matrix.mul_apply]
          simp only [L_mat, B', h, ↓reduceIte]
          exact Finset.sum_eq_single r
            (fun t _ ht => by simp [Ne.symm ht])
            (fun hr => absurd (Finset.mem_univ r) hr)
          |>.trans (by simp)
      have hdet_L : L_mat.det = u r0 := by
        obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
        rw [Matrix.det_succ_row L_mat r0]
        have hsum : ∑ c : Fin (D' + 1), (-1 : ℝ) ^ (r0.val + c.val) * L_mat r0 c *
            (L_mat.submatrix r0.succAbove c.succAbove).det =
            (-1 : ℝ) ^ (r0.val + r0.val) * L_mat r0 r0 *
            (L_mat.submatrix r0.succAbove r0.succAbove).det := by
          apply Finset.sum_eq_single r0
          · intro c _ hc
            have : (L_mat.submatrix r0.succAbove c.succAbove).det = 0 := by
              obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hc)
              apply Matrix.det_eq_zero_of_column_eq_zero j
              intro i
              change L_mat (r0.succAbove i) (c.succAbove j) = 0
              dsimp only [L_mat]
              rw [hj, ite_eq_right (Fin.succAbove_ne r0 i), ite_eq_right (Fin.succAbove_ne r0 i)]
            rw [this, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]
        have hsign : (-1 : ℝ) ^ (r0.val + r0.val) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        have hsub_id : L_mat.submatrix r0.succAbove r0.succAbove = 1 := by
          ext i j
          change L_mat (r0.succAbove i) (r0.succAbove j) = (1 : Matrix (Fin D') (Fin D') ℝ) i j
          dsimp only [L_mat]
          rw [ite_eq_right (Fin.succAbove_ne r0 i), Matrix.one_apply]
          simp
        rw [hsign, one_mul, hsub_id, Matrix.det_one, mul_one]
        simp [L_mat]
      rw [← hmul, Matrix.det_mul, hdet_L]
    rw [← hB'_left, hB'_right]
  have hAr_det : A_r.det = (A_int.det : ℝ) := by simp [A_r, Int.cast_det]
  -- Leibniz bound on `|B.det|`.
  have hB_det_bd : |B.det| ≤ (Nat.factorial D : ℝ) * |u r0| * (C_0 * (vecHeight w : ℝ)) ^ (D - 1) := by
    rw [Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin D), Equiv.Perm.sign σ • ∏ r : Fin D, B (σ r) r|
        ≤ ∑ σ : Equiv.Perm (Fin D), |Equiv.Perm.sign σ • ∏ r : Fin D, B (σ r) r| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (Fin D), ∏ r : Fin D, |B (σ r) r| := by
            congr 1; ext σ
            rw [Units.smul_def, zsmul_eq_mul, abs_mul,
              show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
              one_mul, Finset.abs_prod]
      _ ≤ ∑ _σ : Equiv.Perm (Fin D), |u r0| * (C_0 * (vecHeight w : ℝ)) ^ (D - 1) := by
            apply Finset.sum_le_sum; intro σ _
            let s0 : Fin D := σ⁻¹ r0
            have hs0 : σ s0 = r0 := σ.apply_symm_apply r0
            rw [← Finset.mul_prod_erase Finset.univ (fun r => |B (σ r) r|) (Finset.mem_univ s0)]
            apply mul_le_mul
            · simp [B, hs0, hu_le]
            · calc ∏ r ∈ Finset.univ.erase s0, |B (σ r) r|
                  ≤ ∏ _r ∈ Finset.univ.erase s0, (C_0 * (vecHeight w : ℝ)) := by
                      gcongr with r hr
                      have hne : σ r ≠ r0 := by
                        intro heq
                        have : r = s0 := by
                          simpa [s0] using congrArg σ.symm heq
                        exact (Finset.mem_erase.mp hr).1 this
                      simp [B, hne, A_r, hA_bd]
                _ = (C_0 * (vecHeight w : ℝ)) ^ (D - 1) := by
                      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s0),
                        Finset.card_univ, Fintype.card_fin]
            · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
            · exact hur0_pos.le
      _ = (Nat.factorial D : ℝ) * |u r0| * (C_0 * (vecHeight w : ℝ)) ^ (D - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
  -- Combine `|u r0| ≤ |u r0| * |A_r.det| = |x| * |B.det|` and cancel `|u r0| > 0`.
  have hmain : (1 : ℝ) ≤ (den_α : ℝ) * |∑ j : Fin m, α j * (w j : ℝ)| *
      (Nat.factorial D : ℝ) * C_0 ^ (D - 1) * (vecHeight w : ℝ) ^ (D - 1) := by
    have hmul_le : |u r0| * 1 ≤ |u r0| *
        ((den_α : ℝ) * |∑ j : Fin m, α j * (w j : ℝ)| *
          (Nat.factorial D : ℝ) * C_0 ^ (D - 1) * (vecHeight w : ℝ) ^ (D - 1)) := by
      calc |u r0| * 1
          ≤ |u r0| * |A_r.det| := by
              rw [hAr_det]
              exact mul_le_mul_of_nonneg_left hdet_ge_one hur0_pos.le
        _ = |u r0 * A_r.det| := (abs_mul _ _).symm
        _ = |(x : ℝ) * B.det| := by rw [← hdet_B]
        _ = |(x : ℝ)| * |B.det| := abs_mul _ _
        _ ≤ |(x : ℝ)| *
              ((Nat.factorial D : ℝ) * |u r0| * (C_0 * (vecHeight w : ℝ)) ^ (D - 1)) :=
              mul_le_mul_of_nonneg_left hB_det_bd (abs_nonneg _)
        _ = |u r0| * ((den_α : ℝ) * |∑ j : Fin m, α j * (w j : ℝ)| *
              (Nat.factorial D : ℝ) * C_0 ^ (D - 1) * (vecHeight w : ℝ) ^ (D - 1)) := by
              rw [hx_val, abs_mul, abs_of_nonneg (Nat.cast_nonneg den_α), mul_pow]
              ring
    exact le_of_mul_le_mul_left hmul_le hur0_pos
  have hden_pos_r : 0 < (den_α : ℝ) := Nat.cast_pos.mpr hden_α_pos
  have hfac_pos_r : 0 < (Nat.factorial D : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
  have hpow_pos : 0 < (vecHeight w : ℝ) ^ (D - 1) := pow_pos hH_pos _
  have hdenom_pos : 0 < (den_α : ℝ) * (Nat.factorial D : ℝ) * C_0 ^ (D - 1) := by positivity
  calc c_L * (vecHeight w : ℝ) ^ (-((D - 1 : ℕ) : ℝ))
      = ((den_α : ℝ) * (Nat.factorial D : ℝ) * C_0 ^ (D - 1) * (vecHeight w : ℝ) ^ (D - 1))⁻¹ := by
          rw [Real.rpow_neg hH_pos.le, Real.rpow_natCast, mul_inv]
    _ ≤ |∑ j : Fin m, α j * (w j : ℝ)| := by
          rw [inv_le_iff_one_le_mul₀ (mul_pos hdenom_pos hpow_pos)]
          linarith

/-! ### 4. Lower bound on `vecHeight w` in terms of `Q` -/

/-- If `∃ i, -(m - 1) * δ < c i ∧ (dualMatrix M *ᵥ w) i ≠ 0`, then Liouville's inequality
combined with `dualMatrix_mulVec_abs_le_of_small_vectors` gives a power lower bound
`c_low * Q ^ α ≤ vecHeight w` (for `Q` sufficiently large, or directly with a constant). -/
lemma vecHeight_ge_rpow_of_dual_ne_zero {m : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (α : ℝ) (c_low : ℝ), 0 < α ∧ 0 < c_low ∧
      ∀ (Q : ℝ), 1 ≤ Q →
        ∀ (u : Fin (m - 1) → Fin m → ℤ),
          LinearIndependent ℚ (fun k j => (u k j : ℚ)) →
          (∀ k i, |(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (c i - δ)) →
          ∀ (w : Fin m → ℤ), w ≠ 0 →
            (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j)) →
            (∀ k : Fin (m - 1), dotProduct (u k) w = 0) →
            (∃ i : Fin m, 0 ≤ c i ∧ ((dualMatrix M).mulVec (intVecToReal w)) i ≠ 0) →
            c_low * Q ^ α ≤ (vecHeight w : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hdual_alg : ∀ i j : Fin m, IsAlgebraic ℚ (dualMatrix M i j) := fun i j => by
    unfold dualMatrix
    exact isAlgebraic_inv_matrix hdet hM_alg j i
  choose D_i cL_i hDi_pos hcLi_pos hliouv_i using
    fun i : Fin m => liouville_linear_form_lower_bound hm1 (dualMatrix M i) (hdual_alg i)
  let D_max : ℕ := max 1 (Finset.univ.sup D_i)
  have hDmax_pos : 1 ≤ D_max := le_max_left _ _
  let cL_min : ℝ := (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ cL_i
  have hcL_min_pos : 0 < cL_min := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty) cL_i
    dsimp [cL_min]; rw [hi0]; exact hcLi_pos i0
  let α : ℝ := ((m - 1 : ℕ) : ℝ) * δ / (D_max : ℝ)
  have hα_pos : 0 < α := by
    have hDmax_pos' : 0 < (D_max : ℝ) := Nat.cast_pos.mpr hDmax_pos
    have : 0 < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  -- Need `D_max` in exponent; since `0 < vecHeight w`, `(vecHeight w)^(-D_max) ≤ (vecHeight w)^(-(D_i - 1))`.
  let c_low : ℝ := (cL_min / (Nat.factorial (m - 1) : ℝ)) ^ (1 / (D_max : ℝ))
  have hc_low_pos : 0 < c_low := by
    have : 0 < (Nat.factorial (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  refine ⟨α, c_low, hα_pos, hc_low_pos, ?_⟩
  intro Q hQ u hu_li hu_bd w hw_ne hw_prim hu_orth ⟨i, hci, hwi_ne⟩
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hH_ge1 : (1 : ℝ) ≤ (vecHeight w : ℝ) := by
    exact_mod_cast vecHeight_pos_of_ne_zero hw_ne
  have hH_pos : 0 < (vecHeight w : ℝ) := lt_of_lt_of_le zero_lt_one hH_ge1
  have hup := dualMatrix_mulVec_abs_le_of_small_vectors (by omega : 1 ≤ m) habs hc hQ_pos hu_li hu_bd
    hw_ne hw_prim hu_orth i
  have hup' : |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
      (Nat.factorial (m - 1) : ℝ) * Q ^ (-((m - 1 : ℕ) : ℝ) * δ) := by
    refine hup.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hlow : cL_min * (vecHeight w : ℝ) ^ (-(D_max : ℝ)) ≤
      |((dualMatrix M).mulVec (intVecToReal w)) i| := by
    have hDi_le : D_i i - 1 ≤ D_max := by
      have := Finset.le_sup (f := D_i) (Finset.mem_univ i)
      omega
    have hpow_le : (vecHeight w : ℝ) ^ (-(D_max : ℝ)) ≤
        (vecHeight w : ℝ) ^ (-((D_i i - 1 : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hH_ge1
      have : ((D_i i - 1 : ℕ) : ℝ) ≤ (D_max : ℝ) := Nat.cast_le.mpr hDi_le
      linarith
    have hcL_le : cL_min ≤ cL_i i := Finset.inf'_le cL_i (Finset.mem_univ i)
    calc cL_min * (vecHeight w : ℝ) ^ (-(D_max : ℝ))
        ≤ cL_i i * (vecHeight w : ℝ) ^ (-((D_i i - 1 : ℕ) : ℝ)) :=
            mul_le_mul hcL_le hpow_le (Real.rpow_pos_of_pos hH_pos _).le (hcLi_pos i).le
      _ ≤ |((dualMatrix M).mulVec (intVecToReal w)) i| := by
            have hsum_ne : ∑ j : Fin m, dualMatrix M i j * (w j : ℝ) ≠ 0 := by
              simpa [Matrix.mulVec, dotProduct, intVecToReal] using hwi_ne
            have hliouv := hliouv_i i w hsum_ne
            simpa [Matrix.mulVec, dotProduct, intVecToReal] using hliouv
  have hcomb : cL_min * (vecHeight w : ℝ) ^ (-(D_max : ℝ)) ≤
      (Nat.factorial (m - 1) : ℝ) * Q ^ (-((m - 1 : ℕ) : ℝ) * δ) := hlow.trans hup'
  have hfac_pos : 0 < (Nat.factorial (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hDmax_r_pos : 0 < (D_max : ℝ) := Nat.cast_pos.mpr hDmax_pos
  have hpow_H : (cL_min / (Nat.factorial (m - 1) : ℝ)) * Q ^ (((m - 1 : ℕ) : ℝ) * δ) ≤
      (vecHeight w : ℝ) ^ (D_max : ℝ) := by
    rw [show -((m - 1 : ℕ) : ℝ) * δ = -(((m - 1 : ℕ) : ℝ) * δ) by ring,
      Real.rpow_neg hH_pos.le, Real.rpow_neg hQ_pos.le] at hcomb
    have hQd_pos : 0 < Q ^ (((m - 1 : ℕ) : ℝ) * δ) := Real.rpow_pos_of_pos hQ_pos _
    have hHd_pos : 0 < (vecHeight w : ℝ) ^ (D_max : ℝ) := Real.rpow_pos_of_pos hH_pos _
    have h2 := mul_le_mul_of_nonneg_right hcomb hHd_pos.le
    have h3 := mul_le_mul_of_nonneg_right h2 hQd_pos.le
    field_simp [hHd_pos.ne', hQd_pos.ne'] at h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hfac_pos]
    linarith
  have hfinal := Real.rpow_le_rpow (by positivity) hpow_H (inv_pos.mpr hDmax_r_pos).le
  rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hQ_pos _).le,
    ← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hH_pos.le] at hfinal
  have hcancel : (D_max : ℝ) * (D_max : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hDmax_r_pos.ne'
  rw [hcancel, Real.rpow_one] at hfinal
  simpa [c_low, α, one_div, div_eq_mul_inv] using hfinal

/-! ### 5. Infinite pigeonhole principle for tight log-ratio bands -/

/-- Given a sequence `a : ℕ → ℝ` lying in a compact interval `[α, β]` (`0 < α ≤ β`) and any
`ε₀ > 0`, there exist `β₀ ∈ [α, β]` and a strictly increasing subsequence `φ : ℕ → ℕ` such that
`β₀ ≤ a (φ n) ≤ (1 + ε₀) * β₀` for all `n`. -/
lemma exists_subseq_tight_ratio {a : ℕ → ℝ} {α β ε₀ : ℝ}
    (hα : 0 < α) (_hαβ : α ≤ β) (hε₀ : 0 < ε₀)
    (ha : ∀ n, α ≤ a n ∧ a n ≤ β) :
    ∃ (β₀ : ℝ) (φ : ℕ → ℕ),
      α ≤ β₀ ∧ β₀ ≤ β ∧ StrictMono φ ∧
      ∀ n, β₀ ≤ a (φ n) ∧ a (φ n) ≤ (1 + ε₀) * β₀ := by
  let step : ℝ := ε₀ * α
  have hstep_pos : 0 < step := by positivity
  let K : ℕ := Nat.ceil ((β - α) / step) + 1
  let bucket : ℕ → Fin K := fun n =>
    let k := Nat.floor ((a n - α) / step)
    ⟨min k (K - 1), by omega⟩
  obtain ⟨k₀, hinf⟩ := Finite.exists_infinite_fiber bucket
  have hinf_set : (bucket ⁻¹' {k₀}).Infinite := Set.infinite_coe_iff.mp hinf
  let β₀ : ℝ := α + (k₀.val : ℝ) * step
  have hmem_band : ∀ n, bucket n = k₀ → β₀ ≤ a n ∧ a n ≤ (1 + ε₀) * β₀ := by
    intro n hn
    have hfl_lt : (a n - α) / step < (Nat.floor ((a n - α) / step) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfl_le : (Nat.floor ((a n - α) / step) : ℝ) ≤ (a n - α) / step :=
      Nat.floor_le (div_nonneg (by linarith [(ha n).1]) hstep_pos.le)
    have hk_eq : Nat.floor ((a n - α) / step) = k₀.val := by
      have hmin_eq : min (Nat.floor ((a n - α) / step)) (K - 1) = k₀.val :=
        congrArg Fin.val hn
      have hfl_bound : Nat.floor ((a n - α) / step) ≤ K - 1 := by
        have hle_ceil : (a n - α) / step ≤ (Nat.ceil ((β - α) / step) : ℝ) :=
          (div_le_div_of_nonneg_right (by linarith [(ha n).2]) hstep_pos.le).trans
            (Nat.le_ceil _)
        have : Nat.floor ((a n - α) / step) ≤ Nat.ceil ((β - α) / step) :=
          Nat.floor_le_of_le hle_ceil
        omega
      rwa [min_eq_left hfl_bound] at hmin_eq
    rw [hk_eq] at hfl_lt hfl_le
    constructor
    · have := (le_div_iff₀ hstep_pos).mp hfl_le
      dsimp [β₀]; linarith
    · have := (div_lt_iff₀ hstep_pos).mp hfl_lt
      have hstep_le : step ≤ ε₀ * β₀ := by
        dsimp [step, β₀]
        apply mul_le_mul_of_nonneg_left _ hε₀.le
        have : 0 ≤ (k₀.val : ℝ) * step := by positivity
        linarith
      dsimp [β₀] at *; linarith
  have hβ₀_ge : α ≤ β₀ := by
    dsimp [β₀]; linarith [show 0 ≤ (k₀.val : ℝ) * step by positivity]
  have hβ₀_le : β₀ ≤ β := by
    obtain ⟨n, hn⟩ := hinf_set.nonempty
    exact (hmem_band n hn).1.trans (ha n).2
  -- Extract a strictly increasing sequence from the infinite fiber.
  have hnext : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ bucket n = k₀ := fun N => by
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf_set.exists_gt N
    exact ⟨n, hn_gt, hn_mem⟩
  let φ : ℕ → ℕ := Nat.rec
    (hnext 0).choose
    (fun _ prev => (hnext prev).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => (hnext (φ n)).choose_spec.1
  have hφ_mem : ∀ n, bucket (φ n) = k₀ := by
    intro n; cases n with
    | zero => exact (hnext 0).choose_spec.2
    | succ n => exact (hnext (φ n)).choose_spec.2
  exact ⟨β₀, φ, hβ₀_ge, hβ₀_le, hφ_mono, fun n => hmem_band (φ n) (hφ_mem n)⟩

/-! ### 6. Synthesis: No well-spaced hyperplane scales exist (for ALL `m ≥ 3`) -/

set_option maxHeartbeats 800000 in
/-- **Complete Synthesis of Auxiliary Polynomial + Hyperplane Grid-Vanishing + Product-of-Hyperplanes Roth's Lemma**:
For any `m ≥ 3`, any algebraic matrix `M : Matrix (Fin m) (Fin m) ℝ` with `|M.det| = 1`,
any weights `c : Fin m → ℝ` with `∑ i, c i = 0`, and any `δ > 0`, there exist explicit
positive parameters `p ≥ 1`, `ω > 0`, `η > 0`, `σ > 0`, `δ' = δ / 2`, `ε₀ > 0`,
`Q_min ≥ 2`, and `q_min ≥ 2` (depending only on `m, M, c, δ`) such that **no** `p`-tuple of
scales `(Qh, uh, wh, r)` can simultaneously satisfy:
- `Q_min ≤ Qh h`, `q_min ≤ vecHeight (wh h)`, `1 ≤ r h`,
- `r_{h+1} ≤ ω * r_h`,
- `(vecHeight (wh 0)) ^ (r 0) ≤ (vecHeight (wh h)) ^ (r h)`,
- `T₀ ≤ r h * log (Qh h) ≤ T₁` with `T₁ ≤ (1 + ε₀) * T₀`,
- `(m - 1) * r h ≤ (Qh h) ^ (δ - δ')`,
- `uh h` are `ℚ`-linearly independent, orthogonal to primitive nonzero `wh h`, and satisfy
  `|(M *ᵥ uh h k) i| ≤ (Qh h) ^ (c i - δ)`. -/
theorem no_well_spaced_hyperplane_scales {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : ℕ) (hp : 1 ≤ p) (ω η σ ε₀ Q_min q_min : ℝ),
      0 < ω ∧ 0 < η ∧ 0 < σ ∧ 0 < ε₀ ∧ 2 ≤ Q_min ∧ 2 ≤ q_min ∧
      ∀ (Qh : Fin p → ℝ) (uh : Fin p → Fin (m - 1) → Fin m → ℤ)
        (wh : Fin p → Fin m → ℤ) (r : Fin p → ℕ) (T₀ T₁ : ℝ),
        (∀ h, Q_min ≤ Qh h) →
        (∀ h, 1 ≤ r h) →
        (∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ)) →
        (∀ h, T₀ ≤ (r h : ℝ) * Real.log (Qh h) ∧ (r h : ℝ) * Real.log (Qh h) ≤ T₁) →
        T₁ ≤ (1 + ε₀) * T₀ →
        (∀ h, (((m - 1 : ℕ) * r h : ℕ) : ℝ) ≤ (Qh h) ^ (δ / 2)) →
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
  have hm_pos : 0 < m := by omega
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  -- Step 1: Auxiliary polynomial constants from `SchmidtHasseIndex`.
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
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := by positivity
  -- Choose `ε > 0` and `σ > 0` so balanced-index error terms are each `≤ δ' / 8`.
  let ε : ℝ := δ' / (8 * (S_c + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_bd : S_c * ε ≤ δ' / 8 := by
    calc S_c * ε = (S_c / (S_c + 1)) * (δ' / 8) := by
          dsimp [ε]; field_simp [show S_c + 1 ≠ 0 by linarith]
      _ ≤ 1 * (δ' / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = δ' / 8 := one_mul _
  let σ : ℝ := δ' / (8 * (c_max + δ' + 1))
  have hσ_pos : 0 < σ := by positivity
  have hσ_bd : (c_max + δ') * σ ≤ δ' / 8 := by
    calc (c_max + δ') * σ = ((c_max + δ') / (c_max + δ' + 1)) * (δ' / 8) := by
          dsimp [σ]; field_simp [show c_max + δ' + 1 ≠ 0 by linarith]
      _ ≤ 1 * (δ' / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = δ' / 8 := one_mul _
  -- Step 2: Fix `K_mult = 2` and pick `p ≥ 1` large enough for the auxiliary polynomial.
  let d_alg : ℕ := Module.finrank ℚ
    (Algebra.adjoin ℚ (Set.range fun ij : Fin m × Fin m => M⁻¹ ij.1 ij.2))
  let p : ℕ := Nat.floor ((m : ℝ) * (2 * (d_alg : ℝ)) / ε ^ 2) + 1
  have hp : 1 ≤ p := Nat.succ_pos _
  have hp_cond : (m : ℝ) * ((2 : ℝ) * (d_alg : ℝ)) < ε ^ 2 * (p : ℝ) := by
    have hlt : (m : ℝ) * (2 * (d_alg : ℝ)) / ε ^ 2 < (p : ℝ) := by
      dsimp [p]; push_cast; exact Nat.lt_floor_add_one _
    have := (div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp hlt
    linarith
  -- Step 3: Invoke `hyperplane_roths_lemma` to get `ω, η > 0`.
  obtain ⟨ω, η, hω_pos, hη_pos, hroth⟩ := hyperplane_roths_lemma m p hp σ hσ_pos
  -- Step 4: Tight ratio tolerance `ε₀ > 0` and thresholds `Q_min ≥ 2`, `q_min ≥ 2`.
  let ε₀ : ℝ := min 1 (δ' / (16 * (S_c + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_Sc : S_c * ε₀ ≤ δ' / 16 := by
    have hle : ε₀ ≤ δ' / (16 * (S_c + 1)) := min_le_right _ _
    calc S_c * ε₀ ≤ S_c * (δ' / (16 * (S_c + 1))) := mul_le_mul_of_nonneg_left hle hSc_nn
      _ = (S_c / (S_c + 1)) * (δ' / 16) := by
          field_simp [show S_c + 1 ≠ 0 by linarith]
      _ ≤ 1 * (δ' / 16) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = δ' / 16 := one_mul _
  let Q_min : ℝ := max 2 (Real.exp ((8 / δ') * Real.log (C_Q * ((m + 1 : ℕ) : ℝ) * C_M) + 1))
  let q_min : ℝ := max (max 2 ((2 : ℝ) ^ (1 / η))) (C_H ^ ((p : ℝ) / η))
  refine ⟨p, hp, min ω 1, η, σ, ε₀, Q_min, q_min, lt_min hω_pos zero_lt_one, hη_pos, hσ_pos, hε₀_pos,
    le_max_left _ _, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro Qh uh wh r T₀ T₁ hQh_min hr hr_gap_min hT_bd hT_ratio habs_r hu_li hu_bd
    hw_ne hw_prim hu_orth hq_min hq_mono
  have hr_gap : ∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω * (r h : ℝ) :=
    fun h hh => (hr_gap_min h hh).trans (mul_le_mul_of_nonneg_right (min_le_left ω 1) (Nat.cast_nonneg _))
  have hr_dec : ∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ (r h : ℝ) :=
    fun h hh => by
      have := (hr_gap_min h hh).trans (mul_le_mul_of_nonneg_right (min_le_right ω 1) (Nat.cast_nonneg _))
      linarith
  -- Step 5: Construct the balanced multi-block auxiliary polynomial `P`.
  obtain ⟨P, hP_ne, hP_hom, hQ_hom, hQ_bal, hP_ht, hQ_l1⟩ :=
    haux (p := p) (K_mult := 2) (by omega) r hr hε_pos (by simpa using hp_cond)
  -- Step 6: Pick `j0 h` achieving `vecHeight (wh h)` for each block `h`.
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
    by_contra hle
    push Not at hle
    have hT₁_le0 : T₁ ≤ 0 := hT_ratio.trans (by nlinarith)
    have hlog_pos : 0 < Real.log (Qh ⟨0, hp⟩) :=
      Real.log_pos (by linarith [hQ_ge2 ⟨0, hp⟩])
    have hr_pos : 0 < (r ⟨0, hp⟩ : ℝ) := Nat.cast_pos.mpr (by have := hr ⟨0, hp⟩; omega)
    linarith [(hT_bd ⟨0, hp⟩).2, mul_pos hr_pos hlog_pos]
  -- Step 7: Show `hasHyperplaneIndexGe (map P) (fun h j => (wh h j : ℚ)) r σ`.
  have hdeg_le : ∀ α ∈ P.support, ∀ h : Fin p, blockDeg α h ≤ r h :=
    fun α hα h => (hP_hom α hα h).le
  have hnot_idx := hroth P hP_ne r hr hdeg_le hr_gap wh j0 hw_prim hq_ge2 hq_pow_mono
  -- Verify `hasHyperplaneIndexGe` from `eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_small_vectors`.
  have hlogQ_lb : (8 / δ') * Real.log (C_Q * ((m + 1 : ℕ) : ℝ) * C_M) + 1 ≤
      Real.log (Qh ⟨0, hp⟩) := by
    have h1 := (le_max_right _ _).trans (hQh_min ⟨0, hp⟩)
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hT₀_lb : ((8 / δ') * Real.log (C_Q * ((m + 1 : ℕ) : ℝ) * C_M) + 1) * (r ⟨0, hp⟩ : ℝ) ≤ T₁ := by
    calc ((8 / δ') * Real.log (C_Q * ((m + 1 : ℕ) : ℝ) * C_M) + 1) * (r ⟨0, hp⟩ : ℝ)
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
      (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) *
      Real.exp (-δ' * (p : ℝ) * T₀ +
        (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
        (c_max + δ') * blockWeight r I * T₁) < 1 := by
    have hI_deg_le : ∑ h : Fin p, blockDeg I h ≤ ∑ h : Fin p, r h := by
      have : ∀ h : Fin p, (blockDeg I h : ℝ) ≤ (r h : ℝ) := fun h => by
        have h1 : (blockDeg I h : ℝ) / (r h : ℝ) ≤ blockWeight r I := by
          unfold blockWeight
          exact Finset.single_le_sum
            (f := fun k : Fin p => (blockDeg I k : ℝ) / (r k : ℝ))
            (fun k _ => by positivity) (Finset.mem_univ h)
        have h2 : (blockDeg I h : ℝ) / (r h : ℝ) ≤ σ := h1.trans hI_lt.le
        have hσ_le1 : σ ≤ 1 := by
          dsimp [σ]
          rw [div_le_one (by positivity)]; linarith
        have := (div_le_iff₀ (Nat.cast_pos.mpr (by have := hr h; omega))).mp (h2.trans hσ_le1)
        linarith
      have hcast : ((∑ h : Fin p, blockDeg I h : ℕ) : ℝ) ≤ ((∑ h : Fin p, r h : ℕ) : ℝ) := by
        push_cast; exact Finset.sum_le_sum fun h _ => this h
      exact_mod_cast hcast
    let B_const : ℝ := C_Q * ((m + 1 : ℕ) : ℝ) * C_M
    have hB_ge1 : 1 ≤ B_const := by
      have hmp1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith [mul_le_mul hCQ1 hmp1 zero_le_one (by linarith)]
    have hpref : (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
          |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
        (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) ≤
        B_const ^ ((p : ℝ) * (r ⟨0, hp⟩ : ℝ)) := by
      have h1 : C_Q ^ (∑ h : Fin p, r h) *
          (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, r h)) =
          B_const ^ (∑ h : Fin p, r h) := by
        dsimp [B_const]; rw [mul_pow, mul_pow]; ring
      calc (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
              |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
            (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h))
          ≤ C_Q ^ (∑ h : Fin p, r h) *
              (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, r h)) := by
              apply mul_le_mul hQ_l1
              · apply mul_le_mul_of_nonneg_left
                · exact pow_le_pow_right₀ hCM1 hI_deg_le
                · positivity
              · positivity
              · positivity
        _ = B_const ^ (∑ h : Fin p, r h) := h1
        _ = B_const ^ ((∑ h : Fin p, r h : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ B_const ^ ((p : ℝ) * (r ⟨0, hp⟩ : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hB_ge1
              push_cast; exact hsum_r_le
    have hlogB_bd : (p : ℝ) * (r ⟨0, hp⟩ : ℝ) * Real.log B_const ≤ (δ' / 4) * (p : ℝ) * T₀ := by
      have hT1_le2 : T₁ ≤ 2 * T₀ := hT_ratio.trans (by nlinarith)
      have hlogB_nn : 0 ≤ Real.log B_const := Real.log_nonneg hB_ge1
      have h1 : (8 / δ') * Real.log B_const * (r ⟨0, hp⟩ : ℝ) ≤ 2 * T₀ := by linarith
      have h2 : Real.log B_const * (r ⟨0, hp⟩ : ℝ) ≤ (δ' / 4) * T₀ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ' / 8 by positivity)
        have hcancel : (δ' / 8) * (8 / δ') = 1 := by field_simp [hδ'_pos.ne']
        have hsimp : (δ' / 8) * ((8 / δ') * Real.log B_const * (r ⟨0, hp⟩ : ℝ)) =
            Real.log B_const * (r ⟨0, hp⟩ : ℝ) := by
          rw [show (δ' / 8) * ((8 / δ') * Real.log B_const * (r ⟨0, hp⟩ : ℝ)) =
            ((δ' / 8) * (8 / δ')) * (Real.log B_const * (r ⟨0, hp⟩ : ℝ)) by ring, hcancel, one_mul]
        linarith
      nlinarith [show (0 : ℝ) ≤ (p : ℝ) by positivity]
    have hexp_neg : -δ' * (p : ℝ) * T₀ +
        S_c * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
        (c_max + δ') * blockWeight r I * T₁ +
        (p : ℝ) * (r ⟨0, hp⟩ : ℝ) * Real.log B_const < 0 := by
      have hT₁_nn : 0 ≤ T₁ := by
        linarith [(hT_bd ⟨0, hp⟩).1, (hT_bd ⟨0, hp⟩).2, hT₀_pos]
      have hT1_le2 : T₁ ≤ 2 * T₀ := hT_ratio.trans (by nlinarith)
      have hT1_sub : T₁ - T₀ ≤ ε₀ * T₀ := by linarith
      have ht1 : S_c * (ε * (p : ℝ) * T₁) ≤ (δ' / 4) * (p : ℝ) * T₀ := by
        calc S_c * (ε * (p : ℝ) * T₁) = (S_c * ε) * (p : ℝ) * T₁ := by ring
          _ ≤ (δ' / 8) * (p : ℝ) * (2 * T₀) := mul_le_mul
              (mul_le_mul_of_nonneg_right hε_bd (by positivity)) hT1_le2
              hT₁_nn (by positivity)
          _ = (δ' / 4) * (p : ℝ) * T₀ := by ring
      have ht2 : S_c * ((p : ℝ) * (T₁ - T₀)) ≤ (δ' / 16) * (p : ℝ) * T₀ := by
        calc S_c * ((p : ℝ) * (T₁ - T₀)) ≤ S_c * ((p : ℝ) * (ε₀ * T₀)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hT1_sub (by positivity)) hSc_nn
          _ = (S_c * ε₀) * (p : ℝ) * T₀ := by ring
          _ ≤ (δ' / 16) * (p : ℝ) * T₀ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hε₀_Sc (by positivity)) hT₀_pos.le
      have ht3 : (c_max + δ') * blockWeight r I * T₁ ≤ (δ' / 4) * (p : ℝ) * T₀ := by
        have hbw : blockWeight r I ≤ σ := hI_lt.le
        have h1_le_p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        calc (c_max + δ') * blockWeight r I * T₁
            ≤ (c_max + δ') * σ * (2 * T₀) := mul_le_mul
                (mul_le_mul_of_nonneg_left hbw (by linarith)) hT1_le2
                hT₁_nn (by positivity)
          _ ≤ (δ' / 8) * (2 * T₀) := mul_le_mul_of_nonneg_right hσ_bd (by linarith)
          _ = (δ' / 4) * 1 * T₀ := by ring
          _ ≤ (δ' / 4) * (p : ℝ) * T₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_p (by positivity)) hT₀_pos.le
      have hpos_term : 0 < δ' * (p : ℝ) * T₀ := by positivity
      linarith
    calc (∑ β ∈ (blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).support,
            |(blockLinearChange M⁻¹ (MvPolynomial.map (Int.castRingHom ℝ) P)).coeff β|) *
          (((m + 1 : ℕ) : ℝ) ^ (∑ h : Fin p, r h) * C_M ^ (∑ h : Fin p, blockDeg I h)) *
          Real.exp (-δ' * (p : ℝ) * T₀ +
            (∑ i : Fin m, |c i|) * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
            (c_max + δ') * blockWeight r I * T₁)
        ≤ B_const ^ ((p : ℝ) * (r ⟨0, hp⟩ : ℝ)) *
            Real.exp (-δ' * (p : ℝ) * T₀ +
              S_c * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
              (c_max + δ') * blockWeight r I * T₁) :=
            mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
      _ = Real.exp (-δ' * (p : ℝ) * T₀ +
              S_c * (ε * (p : ℝ) * T₁ + (p : ℝ) * (T₁ - T₀)) +
              (c_max + δ') * blockWeight r I * T₁ +
              (p : ℝ) * (r ⟨0, hp⟩ : ℝ) * Real.log B_const) := by
            rw [Real.rpow_def_of_pos (by linarith : 0 < B_const), ← Real.exp_add]
            congr 1; ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hvan := eval_blockHasseDeriv_eq_zero_on_hyperplane_prod_of_small_vectors
    hm1 M hdet P r hr hP_hom hε_pos.le hδ'_pos c hc hQ_hom hQ_bal I wh hw_ne
    uh hu_li hu_orth Qh hQ_ge1 (fun h => (hT_bd h).1) (fun h => (hT_bd h).2)
    hu_bd (fun h => by simpa [show δ - δ' = δ / 2 by dsimp [δ']; ring] using habs_r h)
    hCM1 hCM hc_max hlt1
  have := hvan (fun h j => x (h, j)) hx_orth
  simpa [blockHasseDeriv_map] using this

end ExactOrderAlgebraic.Schmidt
