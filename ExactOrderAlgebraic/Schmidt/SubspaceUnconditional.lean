import ExactOrderAlgebraic.Schmidt.DavenportAndDescent

/-!
# Unconditional Penultimate-Gap Finiteness & Reduction of `h_norm_dual_ge3`

Builds on `DavenportAndDescent`, `PenultimateUnconditional`, `PenultimateLowerBound`,
`CompoundDescent`, and `SubspaceComplete` to eliminate the nonvanishing hypothesis from
`penultimate_min_finite_hyperplanes_nonvanishing` and prove the Davenport balanced-rescaling
+ compact simplex-cover reduction for the penultimate gap `λ_{m-2} / λ_{m-1} ≤ Q^(-η)`.

## Main Results
1. `penultimate_min_finite_hyperplanes_uncond`: eliminates the nonvanishing hypothesis
   `(∃ i, 0 ≤ c i ∧ (M* *ᵥ w) i ≠ 0)` unconditionally for all `m ≥ 3`.
2. `exists_finite_zero_sum_cover`: finite `ε`-cover of the compact zero-sum box
   `{c : Fin m → ℝ | ∑ i, c i = 0 ∧ ∀ i, |c i| ≤ C₀}`.
3. `exists_succMin_gap`: by Minkowski's Second Theorem, `λ_0 ≤ Q^(-δ)` forces a gap
   `λ_k ≤ C_m * Q^(-δ / (m - 1)) * λ_{k+1}` for some `k ∈ {0, ..., m - 2}`.
4. `finite_normals_of_penultimate_gap`: for any `m ≥ 3`, `|M.det| = 1` with `ℚ`-algebraic
   entries, `∑ c i = 0`, and `η > 0`, there exist a finite set `W` of nonzero integer vectors
   and a threshold `Q₁` such that whenever `Q ≥ Q₁` and
   `succMin M (Q^c) ⟨m - 2, _⟩ ≤ Q^(-η) * succMin M (Q^c) ⟨m - 1, _⟩`, every nonzero integer
   vector `x` with `|(M *ᵥ x) i| ≤ succMin M (Q^c) 0 * Q^(c i)` is orthogonal to some `w ∈ W`.
-/

namespace ExactOrderAlgebraic.Schmidt

open Real Matrix

/-! ### 1. Eliminating the Nonvanishing Hypothesis in `penultimate_min_finite_hyperplanes` -/

/-- If `w₀ : Fin m → ℤ` satisfies `∀ i, 0 ≤ c i → (dualMatrix M *ᵥ w₀) i = 0`, then for all
sufficiently large `Q`, every `x : Fin m → ℤ` with `|(M *ᵥ x) i| ≤ Q ^ (c i - δ)` satisfies
`dotProduct x w₀ = 0`. -/
lemma dotProduct_eq_zero_of_vanishing_dual {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    {c : Fin m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {w₀ : Fin m → ℤ}
    (hvan : ∀ i : Fin m, 0 ≤ c i → ((dualMatrix M).mulVec (intVecToReal w₀)) i = 0) :
    ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧
      ∀ (Q : ℝ), Q₀ ≤ Q →
        ∀ (x : Fin m → ℤ),
          (∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ Q ^ (c i - δ)) →
          dotProduct x w₀ = 0 := by
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let S : ℝ := ∑ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w₀)) i|
  let Q₀ : ℝ := (S + 1) ^ (1 / δ)
  have hQ₀_ge1 : 1 ≤ Q₀ := by
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact Real.one_le_rpow (by linarith) (by positivity)
  refine ⟨Q₀, hQ₀_ge1, fun Q hQ x hx => ?_⟩
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (hQ₀_ge1.trans hQ)
  have hQ_ge1 : 1 ≤ Q := hQ₀_ge1.trans hQ
  have hcast : dotProduct (intVecToReal x) (intVecToReal w₀) = ((dotProduct x w₀ : ℤ) : ℝ) := by
    simp [dotProduct, intVecToReal]
  have hlt1 : |((dotProduct x w₀ : ℤ) : ℝ)| < 1 := by
    have hsum_le : |dotProduct (intVecToReal x) (intVecToReal w₀)| ≤ S * Q ^ (-δ) := by
      rw [← dotProduct_mulVec_dualMatrix hM]
      calc |∑ i : Fin m, (M.mulVec (intVecToReal x)) i *
              ((dualMatrix M).mulVec (intVecToReal w₀)) i|
          ≤ ∑ i : Fin m, |(M.mulVec (intVecToReal x)) i| *
              |((dualMatrix M).mulVec (intVecToReal w₀)) i| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i : Fin m, Q ^ (-δ) * |((dualMatrix M).mulVec (intVecToReal w₀)) i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hci : 0 ≤ c i
            · simp [hvan i hci]
            · push Not at hci
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact (hx i).trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith))
        _ = Q ^ (-δ) * S := by rw [← Finset.mul_sum]
        _ = S * Q ^ (-δ) := mul_comm _ _
    have hS_lt : S * Q ^ (-δ) < 1 := by
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hQδ_ge : S + 1 ≤ Q ^ δ := by
        have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hQ hδ.le
        rw [← Real.rpow_mul (by linarith : 0 ≤ S + 1),
          show (1 / δ) * δ = 1 by field_simp [hδ.ne'], Real.rpow_one] at h2
        exact h2
      rw [Real.rpow_neg hQ_pos.le δ]
      have hQδ_pos : 0 < Q ^ δ := Real.rpow_pos_of_pos hQ_pos δ
      rw [mul_inv_lt_iff₀ hQδ_pos, one_mul]
      linarith
    rw [← hcast]
    linarith
  have habs_int : |dotProduct x w₀| < 1 := by
    have : ((|dotProduct x w₀| : ℤ) : ℝ) < (1 : ℤ) := by
      simpa [Int.cast_abs] using hlt1
    exact_mod_cast this
  exact Int.abs_lt_one_iff.mp habs_int

/-- Two primitive nonzero integer vectors orthogonal to the same `m - 1` `ℚ`-linearly independent
vectors `u : Fin (m - 1) → Fin m → ℤ` agree up to sign. -/
lemma eq_or_eq_neg_of_primitive_common_orth {m : ℕ} (hm : 1 ≤ m)
    {u : Fin (m - 1) → Fin m → ℤ}
    (hu_li : LinearIndependent ℚ (fun k j => (u k j : ℚ)))
    {w₁ w₂ : Fin m → ℤ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hp₁ : ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w₁ j))
    (hp₂ : ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w₂ j))
    (h₁ : ∀ k : Fin (m - 1), dotProduct (u k) w₁ = 0)
    (h₂ : ∀ k : Fin (m - 1), dotProduct (u k) w₂ = 0) :
    w₁ = w₂ ∨ w₁ = -w₂ := by
  have hcol : ∃ (r : ℚ), r ≠ 0 ∧ ∀ j : Fin m, (w₁ j : ℚ) = r * (w₂ j : ℚ) := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    subst hn
    let S : Submodule ℚ (Fin (n + 1) → ℚ) :=
      Submodule.span ℚ (Set.range fun k : Fin n => fun j : Fin (n + 1) => (u k j : ℚ))
    have hdimS : Module.finrank ℚ S = n := by
      change Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun k : Fin n => fun j : Fin (n + 1) => (u k j : ℚ))) = n
      have h := finrank_span_eq_card (R := ℚ) hu_li
      simp only [Fintype.card_fin] at h
      exact h
    have hS_le : ∀ {z : Fin (n + 1) → ℤ}, (∀ k : Fin n, dotProduct (u k) z = 0) →
        S ≤ hyperplaneOf z := by
      intro z hz
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      change ∑ j : Fin (n + 1), (z j : ℚ) * (u k j : ℚ) = 0
      have hcast : ((dotProduct (u k) z : ℤ) : ℚ) = 0 := by exact_mod_cast hz k
      simpa [dotProduct, mul_comm] using hcast
    have hhyp_eq : ∀ {z : Fin (n + 1) → ℤ}, z ≠ 0 →
        (∀ k : Fin n, dotProduct (u k) z = 0) → S = hyperplaneOf z := by
      intro z hz horth
      have hle := hS_le horth
      have hlt : hyperplaneOf z < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hz; ext j
        have hmem : (Pi.single j (1 : ℚ) : Fin (n + 1) → ℚ) ∈ hyperplaneOf z := by
          rw [htop]; trivial
        change ∑ i : Fin (n + 1), (z i : ℚ) * (Pi.single j (1 : ℚ) : Fin (n + 1) → ℚ) i = 0 at hmem
        simp [Pi.single_apply] at hmem
        exact hmem
      have hdim_lt : Module.finrank ℚ (hyperplaneOf z) < n + 1 := by
        calc Module.finrank ℚ (hyperplaneOf z)
            < Module.finrank ℚ (⊤ : Submodule ℚ (Fin (n + 1) → ℚ)) :=
              Submodule.finrank_lt_finrank_of_lt hlt
          _ = Module.finrank ℚ (Fin (n + 1) → ℚ) := finrank_top ℚ _
          _ = n + 1 := by simp
      have hdim_ge : n ≤ Module.finrank ℚ (hyperplaneOf z) := by
        have := Submodule.finrank_mono hle
        omega
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hhyp : hyperplaneOf w₁ = hyperplaneOf w₂ := by
      rw [← hhyp_eq hw₁ h₁, hhyp_eq hw₂ h₂]
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), w₂ j0 ≠ 0 := by
      by_contra h; push Not at h; exact hw₂ (funext h)
    have hj0_Q : (w₂ j0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj0
    let r : ℚ := (w₁ j0 : ℚ) / (w₂ j0 : ℚ)
    have hr : ∀ j : Fin (n + 1), (w₁ j : ℚ) = r * (w₂ j : ℚ) := fun j => by
      let v : Fin (n + 1) → ℚ :=
        (w₂ j0 : ℚ) • Pi.single j 1 - (w₂ j : ℚ) • Pi.single j0 1
      have hv_mem : v ∈ hyperplaneOf w₂ := by
        change ∑ i : Fin (n + 1), (w₂ i : ℚ) * v i = 0
        simp [v, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
      rw [← hhyp] at hv_mem
      change ∑ i : Fin (n + 1), (w₁ i : ℚ) * v i = 0 at hv_mem
      simp [v, Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at hv_mem
      change (w₁ j : ℚ) = (w₁ j0 : ℚ) / (w₂ j0 : ℚ) * (w₂ j : ℚ)
      field_simp [hj0_Q]
      linarith
    refine ⟨r, ?_, hr⟩
    intro hr0
    apply hw₁; ext j
    have := hr j; rw [hr0, zero_mul] at this
    exact Int.cast_eq_zero.mp this
  obtain ⟨r, hr_ne, hr⟩ := hcol
  have ha : ∀ j : Fin m, (r.den : ℤ) * w₁ j = r.num * w₂ j := fun j => by
    have hj := hr j
    rw [← Rat.num_div_den r] at hj
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hq : (r.den : ℚ) * (w₁ j : ℚ) = (r.num : ℚ) * (w₂ j : ℚ) := by
      field_simp [hden_ne] at hj; linarith
    exact_mod_cast hq
  have hden_dvd_num : (r.den : ℤ) ∣ r.num := by
    by_contra hndvd
    have hden_gt1 : 1 < r.den := by
      by_contra hle; push Not at hle
      have hdeq : r.den = 1 := by have := r.pos; omega
      rw [hdeq, Nat.cast_one] at hndvd
      exact hndvd (one_dvd _)
    obtain ⟨q, hq_prime, hq_dvd_den⟩ := Nat.exists_prime_and_dvd hden_gt1.ne'
    obtain ⟨j, hj⟩ := hp₂ q hq_prime
    have hq_dvd_prod : (q : ℤ) ∣ r.num * w₂ j := by
      rw [← ha j]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq_dvd_den) _
    have hq_dvd_nat : q ∣ r.num.natAbs * (w₂ j).natAbs := by
      have h1 := Int.natCast_dvd.mp hq_dvd_prod
      rwa [Int.natAbs_mul] at h1
    rcases hq_prime.dvd_mul.mp hq_dvd_nat with h1 | h2
    · have : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 hq_dvd_den
      rw [r.reduced] at this
      exact hq_prime.not_dvd_one this
    · exact hj (Int.natCast_dvd.mpr h2)
  have hden_eq1 : r.den = 1 := by
    have h1 : r.den ∣ r.num.natAbs := Int.natCast_dvd.mp hden_dvd_num
    have : r.den ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 dvd_rfl
    rw [r.reduced] at this
    exact Nat.eq_one_of_dvd_one this
  have hw_eq_num : ∀ j : Fin m, w₁ j = r.num * w₂ j := fun j => by
    simpa [hden_eq1] using ha j
  have hnum_abs1 : r.num.natAbs = 1 := by
    by_contra hne1
    have hnum_ne0 : r.num.natAbs ≠ 0 := by
      intro h0
      exact hr_ne (by rw [← Rat.num_div_den r, Int.natAbs_eq_zero.mp h0]; simp)
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨j, hj⟩ := hp₁ q hq_prime
    exact hj (by rw [hw_eq_num j]; exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hq_dvd) _)
  rcases Int.natAbs_eq_iff.mp hnum_abs1 with h1 | hm1
  · left; ext j; simp [hw_eq_num j, h1]
  · right; ext j; simp [hw_eq_num j, hm1]

/-- **Unconditional Penultimate Minimum Finiteness (`m ≥ 3`)**:
Removes the nonvanishing hypothesis `(∃ i, 0 ≤ c i ∧ (M* *ᵥ w) i ≠ 0)` completely from
`penultimate_min_finite_hyperplanes_nonvanishing`. -/
theorem penultimate_min_finite_hyperplanes_uncond {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (W : Finset (Fin m → ℤ)) (Q₁ : ℝ),
      (∀ w ∈ W, w ≠ 0) ∧
      ∀ (Q : ℝ), Q₁ ≤ Q →
        ∀ (u : Fin (m - 1) → Fin m → ℤ),
          LinearIndependent ℚ (fun k j => (u k j : ℚ)) →
          (∀ k i, |(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (c i - δ)) →
          ∀ (w : Fin m → ℤ), w ≠ 0 →
            (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j)) →
            (∀ k, dotProduct (u k) w = 0) →
            w ∈ W := by
  classical
  by_cases hvan_ex : ∃ w₀ : Fin m → ℤ, w₀ ≠ 0 ∧
      ∀ i : Fin m, 0 ≤ c i → ((dualMatrix M).mulVec (intVecToReal w₀)) i = 0
  · obtain ⟨w₀, hw₀_ne, hvan⟩ := hvan_ex
    obtain ⟨g, w₀', hg_pos, hw₀'_ne, hw₀_eq, hw₀'_prim, _⟩ := exists_primitive_int_vec hw₀_ne
    have hvan' : ∀ i : Fin m, 0 ≤ c i → ((dualMatrix M).mulVec (intVecToReal w₀')) i = 0 := by
      intro i hci
      have h0 := hvan i hci
      have hsmul : intVecToReal w₀ = (g : ℝ) • intVecToReal w₀' := by
        ext j; simp [intVecToReal, hw₀_eq j]
      rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h0
      have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp h0).resolve_left hg_ne
    obtain ⟨Q₀, _hQ₀, hQ₀_orth⟩ := dotProduct_eq_zero_of_vanishing_dual habs hδ hvan'
    refine ⟨{w₀', -w₀'}, Q₀, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hw₀'_ne
      · exact neg_ne_zero.mpr hw₀'_ne
    · intro Q hQ u hu_li hu_bd w hw_ne hw_prim hu_orth
      have h_u_w₀' : ∀ k : Fin (m - 1), dotProduct (u k) w₀' = 0 := fun k =>
        hQ₀_orth Q hQ (u k) (hu_bd k)
      have hpm := eq_or_eq_neg_of_primitive_common_orth (by omega : 1 ≤ m)
        hu_li hw_ne hw₀'_ne hw_prim hw₀'_prim hu_orth h_u_w₀'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hpm
  · push Not at hvan_ex
    obtain ⟨W, Q₁, hW_ne, hfin⟩ :=
      penultimate_min_finite_hyperplanes_nonvanishing hm habs hM_alg hc hδ
    exact ⟨W, Q₁, hW_ne, fun Q hQ u hu_li hu_bd w hw_ne hw_prim hu_orth =>
      hfin Q hQ u hu_li hu_bd w hw_ne hw_prim hu_orth (hvan_ex w hw_ne)⟩

/-! ### 2. Compact Zero-Sum Cover & Pigeonhole Gap Between Successive Minima -/

/-- Any compact zero-sum box `{c : Fin m → ℝ | ∑ i, c i = 0 ∧ ∀ i, |c i| ≤ C₀}` admits a
finite `ε`-cover (in the sup norm) consisting of points inside the box. -/
lemma exists_finite_zero_sum_cover {m : ℕ} {C₀ ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Fin m → ℝ),
      (∀ t ∈ T, ∑ i : Fin m, t i = 0) ∧
      ∀ c' : Fin m → ℝ, (∑ i : Fin m, c' i = 0) → (∀ i : Fin m, |c' i| ≤ C₀) →
        ∃ t ∈ T, ∀ i : Fin m, |c' i - t i| ≤ ε := by
  classical
  let K : Set (Fin m → ℝ) := {c' | ∑ i : Fin m, c' i = 0 ∧ ∀ i : Fin m, |c' i| ≤ C₀}
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.Icc (-C₀) C₀) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hK_sub : K ⊆ Set.pi Set.univ fun _ : Fin m => Set.Icc (-C₀) C₀ := by
    intro c' hc' i _
    exact abs_le.mp (hc'.2 i)
  have hK_closed : IsClosed K := by
    have hK_eq : K = {c' : Fin m → ℝ | ∑ i : Fin m, c' i = 0} ∩
        ⋂ i : Fin m, {c' : Fin m → ℝ | |c' i| ≤ C₀} := by
      ext c'; simp [K]
    rw [hK_eq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    · exact isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const
  have hK_compact : IsCompact K := hbox.of_isClosed_subset hK_closed hK_sub
  obtain ⟨T, hT_sub, hT_fin, hT_cover⟩ :=
    hK_compact.elim_finite_subcover_image
      (c := fun t : Fin m → ℝ => Metric.ball t ε)
      (fun _ _ => Metric.isOpen_ball)
      (fun c' hc' => Set.mem_biUnion hc' (Metric.mem_ball_self hε))
  refine ⟨hT_fin.toFinset, fun t ht => (hT_sub (hT_fin.mem_toFinset.mp ht)).1, fun c' hsum hbd => ?_⟩
  have hmem := hT_cover ⟨hsum, hbd⟩
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨t, ht_mem, hball⟩ := hmem
  refine ⟨t, hT_fin.mem_toFinset.mpr ht_mem, fun i => ?_⟩
  have hdist : dist c' t < ε := Metric.mem_ball.mp hball
  exact (dist_le_pi_dist c' t i).trans hdist.le

/-- By Minkowski's Second Theorem, if `m ≥ 2`, `|M.det| = 1`, `∏ A i = 1`, and
`succMin M A 0 ≤ Q ^ (-δ)` (`1 ≤ Q`, `0 < δ`), then there exists `k : Fin (m - 1)` with a gap
`succMin M A ⟨k.1, _⟩ ≤ (m! : ℝ) ^ (1 / (m - 1)^2) * Q ^ (-δ / (m - 1)^2) * succMin M A ⟨k.1 + 1, _⟩`. -/
theorem exists_succMin_gap {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (habs : |M.det| = 1)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) (hAprod : ∏ i : Fin m, A i = 1)
    {Q δ : ℝ} (hQ : 1 ≤ Q) (hδ : 0 < δ)
    (h0 : succMin M A ⟨0, by omega⟩ ≤ Q ^ (-δ)) :
    ∃ k : Fin (m - 1),
      succMin M A ⟨k.1, by omega⟩ ≤
        (Nat.factorial m : ℝ) ^ (1 / (((m - 1 : ℕ) : ℝ) ^ 2)) *
          Q ^ (-((m : ℝ) * δ) / (((m - 1 : ℕ) : ℝ) ^ 2)) *
          succMin M A ⟨k.1 + 1, by omega⟩ := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hdet : M.det ≠ 0 := by intro h0'; rw [h0', abs_zero] at habs; norm_num at habs
  have hlam_pos : ∀ k : Fin m, 0 < succMin M A k := succMin_pos hdet hA
  have hlast := succMin_last_ge_of_first_le hm M habs A hA hAprod hQ_pos h0
  set R : ℝ := (Nat.factorial m : ℝ) ^ (1 / (((m - 1 : ℕ) : ℝ) ^ 2)) *
    Q ^ (-((m : ℝ) * δ) / (((m - 1 : ℕ) : ℝ) ^ 2))
  have hR_pos : 0 < R := by positivity
  by_contra hall
  push Not at hall
  have hchain : ∀ t : ℕ, (ht : t < m) →
      R ^ t * succMin M A ⟨t, ht⟩ ≤ succMin M A ⟨0, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hstep : R * succMin M A ⟨t + 1, ht⟩ < succMin M A ⟨t, by omega⟩ :=
        hall ⟨t, by omega⟩
      calc R ^ (t + 1) * succMin M A ⟨t + 1, ht⟩
          = R ^ t * (R * succMin M A ⟨t + 1, ht⟩) := by ring
        _ ≤ R ^ t * succMin M A ⟨t, by omega⟩ :=
            mul_le_mul_of_nonneg_left hstep.le (pow_nonneg hR_pos.le t)
        _ ≤ succMin M A ⟨0, by omega⟩ := ih (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hR_pow : R ^ (m - 1) =
      (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
        Q ^ (-((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) := by
    change ((Nat.factorial m : ℝ) ^ (1 / (((m - 1 : ℕ) : ℝ) ^ 2)) *
      Q ^ (-((m : ℝ) * δ) / (((m - 1 : ℕ) : ℝ) ^ 2))) ^ (m - 1) = _
    rw [mul_pow, ← Real.rpow_natCast ((Nat.factorial m : ℝ) ^ _), ← Real.rpow_mul hfact_pos.le,
      ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ_pos.le]
    congr 2 <;> field_simp [hm1_pos.ne']
  have hstrict : R ^ (m - 1) * succMin M A ⟨m - 1, by omega⟩ < succMin M A ⟨0, by omega⟩ := by
    have hstep : R * succMin M A ⟨m - 1, by omega⟩ < succMin M A ⟨m - 2, by omega⟩ := by
      have h := hall ⟨m - 2, by omega⟩
      have heq : (m - 2) + 1 = m - 1 := by omega
      simpa [heq] using h
    have hpow_eq : R ^ (m - 1) = R ^ (m - 2) * R := by
      rw [← pow_succ]; congr 1; omega
    calc R ^ (m - 1) * succMin M A ⟨m - 1, by omega⟩
        = R ^ (m - 2) * (R * succMin M A ⟨m - 1, by omega⟩) := by rw [hpow_eq]; ring
      _ < R ^ (m - 2) * succMin M A ⟨m - 2, by omega⟩ :=
          mul_lt_mul_of_pos_left hstep (pow_pos hR_pos _)
      _ ≤ succMin M A ⟨0, by omega⟩ := hchain (m - 2) (by omega)
  have hlt_q : (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
      Q ^ (-((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) * succMin M A ⟨m - 1, by omega⟩ < Q ^ (-δ) := by
    rw [← hR_pow]; exact hstrict.trans_le h0
  have hmul := mul_lt_mul_of_pos_right hlt_q
    (Real.rpow_pos_of_pos hQ_pos (((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)))
  have hcancel : Q ^ (-((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) *
      Q ^ (((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) = 1 := by
    rw [← Real.rpow_add hQ_pos,
      show -((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ) + ((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ) = 0 by ring,
      Real.rpow_zero]
  have hlhs : (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
      Q ^ (-((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) * succMin M A ⟨m - 1, by omega⟩ *
      Q ^ (((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) =
      (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * succMin M A ⟨m - 1, by omega⟩ := by
    calc _ = (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
          succMin M A ⟨m - 1, by omega⟩ *
          (Q ^ (-((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) *
            Q ^ (((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hrhs : Q ^ (-δ) * Q ^ (((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) =
      Q ^ (δ / ((m - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hQ_pos]
    congr 1
    have hmeq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    field_simp [hm1_pos.ne']
    rw [hmeq]
    ring
  rw [hlhs, hrhs] at hmul
  linarith

/-! ### 3. Step A: Davenport Balanced Rescaling & Compact Cover for Penultimate Gap -/

/-- Lower bound on the first successive minimum of `(M, Q^c)` when `|M.det| = 1` and `Q ≥ 1`. -/
lemma succMin_zero_lower_bound {m : ℕ} (hm : 1 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    {c : Fin m → ℝ} {c_max : ℝ} (hc_max : ∀ i : Fin m, |c i| ≤ c_max) :
    ∃ c_M : ℝ, 0 < c_M ∧
      ∀ (Q : ℝ), 1 ≤ Q →
        c_M * Q ^ (-c_max) ≤ succMin M (fun i => Q ^ (c i)) ⟨0, by omega⟩ := by
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hpair_ne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let C_inv : ℝ := max 1 ((Finset.univ : Finset (Fin m × Fin m)).sup' hpair_ne
    fun ij => |M⁻¹ ij.1 ij.2|)
  have hCinv_ge1 : 1 ≤ C_inv := le_max_left _ _
  have hCinv : ∀ i j : Fin m, |M⁻¹ i j| ≤ C_inv := fun i j =>
    (Finset.le_sup' (f := fun ij : Fin m × Fin m => |M⁻¹ ij.1 ij.2|)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  let c_M : ℝ := ((m : ℝ) * C_inv)⁻¹
  have hcM_pos : 0 < c_M := by positivity
  refine ⟨c_M, hcM_pos, fun Q hQ => ?_⟩
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hA_pos : ∀ i : Fin m, 0 < Q ^ (c i) := fun i => Real.rpow_pos_of_pos hQ_pos _
  refine le_csInf (succMin_set_nonempty M hA_pos ⟨0, by omega⟩) ?_
  rintro lam ⟨hlam_pos, v, hv_li, hv_bd⟩
  have hv0_ne : v 0 ≠ 0 := by
    intro h0
    have := hv_li.ne_zero (0 : Fin 1)
    exact this (by rw [h0]; ext j; simp [intVecToReal])
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, v 0 j0 ≠ 0 := by
    by_contra h; push Not at h; exact hv0_ne (funext h)
  have hv_ge1 : (1 : ℝ) ≤ |intVecToReal (v 0) j0| := by
    change (1 : ℝ) ≤ |(v 0 j0 : ℝ)|
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hj0
  have hmul_eq : intVecToReal (v 0) = M⁻¹.mulVec (M.mulVec (intVecToReal (v 0))) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
  have h1_le : (1 : ℝ) ≤ (m : ℝ) * C_inv * (lam * Q ^ c_max) := by
    calc (1 : ℝ) ≤ |intVecToReal (v 0) j0| := hv_ge1
      _ = |(M⁻¹.mulVec (M.mulVec (intVecToReal (v 0)))) j0| := by rw [← hmul_eq]
      _ = |∑ i : Fin m, M⁻¹ j0 i * (M.mulVec (intVecToReal (v 0))) i| := rfl
      _ ≤ ∑ i : Fin m, |M⁻¹ j0 i| * |(M.mulVec (intVecToReal (v 0))) i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ _i : Fin m, C_inv * (lam * Q ^ c_max) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul (hCinv j0 i) ?_ (abs_nonneg _) (by positivity)
          refine (hv_bd 0 i).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
          exact Real.rpow_le_rpow_of_exponent_le hQ (le_trans (le_abs_self _) (hc_max i))
      _ = (m : ℝ) * C_inv * (lam * Q ^ c_max) := by simp [mul_assoc]
  have hdiv : c_M ≤ lam * Q ^ c_max := by
    have hmC_pos : 0 < (m : ℝ) * C_inv := by positivity
    rw [show c_M = ((m : ℝ) * C_inv)⁻¹ from rfl, inv_le_iff_one_le_mul₀ hmC_pos]
    linarith
  have hcancel : Q ^ c_max * Q ^ (-c_max) = 1 := by
    rw [← Real.rpow_add hQ_pos, add_neg_cancel, Real.rpow_zero]
  calc c_M * Q ^ (-c_max)
      ≤ (lam * Q ^ c_max) * Q ^ (-c_max) :=
        mul_le_mul_of_nonneg_right hdiv (Real.rpow_pos_of_pos hQ_pos _).le
    _ = lam * (Q ^ c_max * Q ^ (-c_max)) := by ring
    _ = lam := by rw [hcancel, mul_one]

/-- Helper: if `u : Fin (m - 1) → Fin m → ℤ` are `m - 1` `ℝ`-linearly independent vectors inside
`B • Π(M, A')`, and `x : Fin m → ℤ` satisfies `|(M *ᵥ x) i| ≤ B * A' i` with
`B < succMin M A' ⟨m - 1, _⟩`, then `x` lies in the `ℚ`-span of `u`. -/
lemma mem_span_of_lt_last_succMin {m : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (_hdet : M.det ≠ 0)
    {A' : Fin m → ℝ} (_hA' : ∀ i : Fin m, 0 < A' i)
    {B : ℝ} (hB_pos : 0 < B) (hB_lt : B < succMin M A' ⟨m - 1, by omega⟩)
    {u : Fin (m - 1) → Fin m → ℤ}
    (hu_li : LinearIndependent ℝ (fun k => intVecToReal (u k)))
    (hu_bd : ∀ k : Fin (m - 1), ∀ i : Fin m, |(M.mulVec (intVecToReal (u k))) i| ≤ B * A' i)
    {x : Fin m → ℤ}
    (hx_bd : ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ B * A' i)
    {w : Fin m → ℤ} (hw_orth : ∀ k : Fin (m - 1), dotProduct (u k) w = 0) :
    dotProduct x w = 0 := by
  let S : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range fun k => intVecToReal (u k))
  have hx_mem : intVecToReal x ∈ S := by
    by_contra hnot
    let v : Fin ((m - 1) + 1) → (Fin m → ℤ) := Fin.snoc u x
    have hv_li : LinearIndependent ℝ (fun j => intVecToReal (v j)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      have hlast_zero : g (Fin.last (m - 1)) = 0 := by
        by_contra hne
        have hsnoc : intVecToReal (v (Fin.last (m - 1))) = intVecToReal x := by
          simp [v]
        rw [hsnoc] at hg
        have hx_eq : intVecToReal x =
            -(g (Fin.last (m - 1)))⁻¹ •
              ∑ i : Fin (m - 1), g (Fin.castSucc i) • intVecToReal (u i) := by
          have h1 : g (Fin.last (m - 1)) • intVecToReal x =
              -∑ i : Fin (m - 1), g (Fin.castSucc i) • intVecToReal (u i) := by
            have hcast : ∀ i : Fin (m - 1), v (Fin.castSucc i) = u i := fun i => by simp [v]
            simp_rw [hcast] at hg
            exact eq_neg_of_add_eq_zero_right hg
          have h2 := congrArg (fun y => (g (Fin.last (m - 1)))⁻¹ • y) h1
          simp [smul_smul, hne] at h2
          simpa [neg_smul] using h2
        apply hnot
        rw [hx_eq]
        exact Submodule.smul_mem S _ (Submodule.sum_mem S fun i _ =>
          Submodule.smul_mem S _ (Submodule.subset_span ⟨i, rfl⟩))
      rw [hlast_zero, zero_smul, add_zero] at hg
      have hcast : ∀ i : Fin (m - 1), v (Fin.castSucc i) = u i := fun i => by simp [v]
      simp_rw [hcast] at hg
      have hinit := Fintype.linearIndependent_iff.mp hu_li (fun i => g (Fin.castSucc i)) hg
      intro j
      refine Fin.lastCases hlast_zero (fun i => hinit i) j
    have heq_m : (m - 1) + 1 = m := by omega
    let v' : Fin m → (Fin m → ℤ) := fun j => v ⟨j.1, by omega⟩
    have hv'_li : LinearIndependent ℝ (fun j : Fin m => intVecToReal (v' j)) :=
      hv_li.comp (fun j : Fin m => (⟨j.1, by omega⟩ : Fin ((m - 1) + 1)))
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    have hv'_bd : ∀ j i : Fin m, |(M.mulVec (intVecToReal (v' j))) i| ≤ B * A' i := by
      intro j i
      change |(M.mulVec (intVecToReal (v ⟨j.1, by omega⟩))) i| ≤ B * A' i
      refine Fin.lastCases ?_ (fun k => ?_) (⟨j.1, by omega⟩ : Fin ((m - 1) + 1))
      · simpa [v] using hx_bd i
      · simpa [v] using hu_bd k i
    have hle : succMin M A' ⟨m - 1, by omega⟩ ≤ B := by
      refine csInf_le ⟨0, fun lam hlam => hlam.1.le⟩ ⟨hB_pos, ?_⟩
      exact ⟨fun j => v' ⟨j.1, by omega⟩,
        hv'_li.comp (fun j : Fin ((m - 1) + 1) => (⟨j.1, by omega⟩ : Fin m))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)),
        fun j i => hv'_bd ⟨j.1, by omega⟩ i⟩
    linarith
  -- `x ∈ span ℝ u`, and `w` is orthogonal to every `u k`, so `dotProduct x w = 0`.
  have hreal0 : dotProduct (intVecToReal x) (intVecToReal w) = 0 := by
    let f : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => dotProduct y (intVecToReal w)
        map_add' := fun a b => by simp [dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r a => by simp [dotProduct, mul_assoc, Finset.mul_sum] }
    have hle_ker : S ≤ LinearMap.ker f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      change dotProduct (intVecToReal (u k)) (intVecToReal w) = 0
      have : ((dotProduct (u k) w : ℤ) : ℝ) = 0 := by exact_mod_cast hw_orth k
      simpa [dotProduct, intVecToReal] using this
    exact hle_ker hx_mem
  have hcast : ((dotProduct x w : ℤ) : ℝ) = 0 := by
    simpa [dotProduct, intVecToReal] using hreal0
  exact Int.cast_eq_zero.mp hcast

set_option maxHeartbeats 400000 in
/-- **Step A — Finite Dual Normals for a Penultimate Gap (`m ≥ 3`)**:
Combines `davenport_balanced_parallelepiped`, `exists_finite_zero_sum_cover`,
`penultimate_min_finite_hyperplanes_uncond`, and `mem_span_of_lt_last_succMin` to show that
whenever `succMin M (Q^c) ⟨m - 2, _⟩ ≤ C_gap * Q ^ (-η) * succMin M (Q^c) ⟨m - 1, _⟩`,
every integer vector `x` with `|(M *ᵥ x) i| ≤ succMin M (Q^c) 0 * Q ^ (c i)` is orthogonal
to some `w` in a FIXED finite set `W ⊆ ℤ^m \ {0}` (independent of `Q` and `x`). -/
theorem finite_normals_of_penultimate_gap {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {C_gap η : ℝ} (hCgap : 1 ≤ C_gap) (hη : 0 < η) :
    ∃ (W : Finset (Fin m → ℤ)) (Q₁ : ℝ),
      2 ≤ Q₁ ∧
      (∀ w ∈ W, w ≠ 0) ∧
      ∀ (Q : ℝ), Q₁ ≤ Q →
        succMin M (fun i => Q ^ (c i)) ⟨m - 2, by omega⟩ ≤
          C_gap * Q ^ (-η) * succMin M (fun i => Q ^ (c i)) ⟨m - 1, by omega⟩ →
        ∃ w ∈ W,
          ∀ (x : Fin m → ℤ),
            (∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤
              succMin M (fun i => Q ^ (c i)) ⟨0, by omega⟩ * Q ^ (c i)) →
            dotProduct x w = 0 := by
  classical
  have hm_pos : 0 < m := by omega
  have hm_R : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let c_max : ℝ := (Finset.univ : Finset (Fin m)).sup' hfin_ne fun i => |c i|
  have hc_max : ∀ i : Fin m, |c i| ≤ c_max := fun i =>
    Finset.le_sup' (f := fun i : Fin m => |c i|) (Finset.mem_univ i)
  have hc_max_nn : 0 ≤ c_max := (abs_nonneg _).trans (hc_max ⟨0, hm_pos⟩)
  obtain ⟨c_M, hcM_pos, hlam0_lo⟩ := succMin_zero_lower_bound (by omega : 1 ≤ m) habs hc_max
  let C₀ : ℝ := c_max + 2 * ((m : ℝ) * c_max + 1)
  let ε : ℝ := η / (4 * (m : ℝ))
  let δ₁ : ℝ := η / (2 * (m : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨T, hT_sum, hT_cov⟩ := exists_finite_zero_sum_cover (m := m) (C₀ := C₀) hε_pos
  -- Apply `penultimate_min_finite_hyperplanes_uncond` to every center `t ∈ T`.
  have hper_t : ∀ t : Fin m → ℝ, t ∈ T →
      ∃ (Wt : Finset (Fin m → ℤ)) (Qt : ℝ),
        (∀ w ∈ Wt, w ≠ 0) ∧
        ∀ (Q : ℝ), Qt ≤ Q →
          ∀ (u : Fin (m - 1) → Fin m → ℤ),
            LinearIndependent ℚ (fun k j => (u k j : ℚ)) →
            (∀ k i, |(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (t i - δ₁)) →
            ∀ (w : Fin m → ℤ), w ≠ 0 →
              (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j)) →
              (∀ k, dotProduct (u k) w = 0) →
              w ∈ Wt := fun t ht =>
    penultimate_min_finite_hyperplanes_uncond hm habs hM_alg (hT_sum t ht) hδ₁_pos
  let W_of : ∀ t : Fin m → ℝ, t ∈ T → Finset (Fin m → ℤ) :=
    fun t ht => (hper_t t ht).choose
  let Q_of : ∀ t : Fin m → ℝ, t ∈ T → ℝ :=
    fun t ht => (hper_t t ht).choose_spec.choose
  let W : Finset (Fin m → ℤ) := T.attach.biUnion fun ⟨t, ht⟩ => W_of t ht
  let Q_T : ℝ := T.attach.sup' (by
    by_cases hne : T.Nonempty
    · obtain ⟨t, ht⟩ := hne; exact ⟨⟨t, ht⟩, Finset.mem_attach _ _⟩
    · exfalso
      obtain ⟨t, ht, _⟩ := hT_cov 0 (by simp) (fun _ => by simp; change 0 ≤ c_max + 2 * ((m : ℝ) * c_max + 1); nlinarith)
      exact hne ⟨t, ht⟩) fun ⟨t, ht⟩ => Q_of t ht
  let C_dav : ℝ := davenportConst m
  have hCdav_ge1 : 1 ≤ C_dav := davenportConst_ge_one m
  let C_lo_dav : ℝ := (Nat.factorial m : ℝ) * C_dav ^ (m - 1)
  have hClodav_ge1 : 1 ≤ C_lo_dav := by
    have hf : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hd : (1 : ℝ) ≤ C_dav ^ (m - 1) := one_le_pow₀ hCdav_ge1
    nlinarith
  let K_up : ℝ := C_dav * C_gap ^ (1 / (m : ℝ))
  let K_sep : ℝ := 2 * C_dav * C_lo_dav * C_gap
  have hKup_ge1 : 1 ≤ K_up := by
    have : 1 ≤ C_gap ^ (1 / (m : ℝ)) := Real.one_le_rpow hCgap (by positivity)
    nlinarith
  have hKsep_ge1 : 1 ≤ K_sep := by
    have h1 : 1 ≤ C_dav * C_lo_dav := by nlinarith
    have h2 : 1 ≤ C_dav * C_lo_dav * C_gap := by nlinarith
    linarith
  let Q₁ : ℝ := max (max (max 2 Q_T) (c_M ^ (-(m : ℝ))))
    (max (K_up ^ (4 * (m : ℝ) / η)) (K_sep ^ (1 / η)))
  refine ⟨W, Q₁, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨⟨t, ht⟩, _, hwt⟩ := hw
    exact (hper_t t ht).choose_spec.choose_spec.1 w hwt
  · intro Q hQ hgap
    have hQ_ge2 : 2 ≤ Q :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQ
    have hQ_ge1 : 1 ≤ Q := by linarith
    have hQ_pos : 0 < Q := by linarith
    have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
    have hQ_ge_QT : Q_T ≤ Q :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQ
    have hQ_ge_cM : c_M ^ (-(m : ℝ)) ≤ Q :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
    have hQ_ge_up : K_up ^ (4 * (m : ℝ) / η) ≤ Q :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
    have hQ_ge_sep : K_sep ^ (1 / η) ≤ Q :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
    let A : Fin m → ℝ := fun i => Q ^ (c i)
    have hA_pos : ∀ i : Fin m, 0 < A i := fun i => Real.rpow_pos_of_pos hQ_pos _
    have hA_prod : ∏ i : Fin m, A i = 1 := by
      change ∏ i : Fin m, Q ^ (c i) = 1
      rw [← Real.rpow_sum_of_pos hQ_pos, hc, Real.rpow_zero]
    let lam : Fin m → ℝ := succMin M A
    have hlam_pos : ∀ k : Fin m, 0 < lam k := succMin_pos hdet hA_pos
    have hlam_mono : ∀ {a b : Fin m}, a ≤ b → lam a ≤ lam b :=
      fun h => succMin_mono M hA_pos h
    have hprod_le1 : ∏ k : Fin m, lam k ≤ 1 := by
      have h := minkowski_second_theorem_parallelepiped hm_pos M hdet A hA_pos
      rw [habs, hA_prod, mul_one] at h; exact h
    have hprod_ge : (1 : ℝ) ≤ (Nat.factorial m : ℝ) * ∏ k : Fin m, lam k := by
      have h := minkowski_second_lower_bound M hdet A hA_pos
      rw [habs, hA_prod, mul_one] at h; exact h
    -- Bounds on every `lam k`
    let lam_lo : ℝ := c_M * Q ^ (-c_max)
    let lam_hi : ℝ := lam_lo ^ (-(m - 1 : ℕ) : ℝ)
    have hlam_lo_pos : 0 < lam_lo := by positivity
    have hlam_lo_le : ∀ k : Fin m, lam_lo ≤ lam k := fun k =>
      (hlam0_lo Q hQ_ge1).trans (hlam_mono (show (⟨0, hm_pos⟩ : Fin m) ≤ k by
        change 0 ≤ k.1; omega))
    have hlam_le_hi : ∀ k : Fin m, lam k ≤ lam_hi := by
      intro k
      have herase_ge : lam_lo ^ (m - 1) ≤ ∏ j ∈ Finset.univ.erase k, lam j := by
        calc lam_lo ^ (m - 1)
            = ∏ _j ∈ Finset.univ.erase k, lam_lo := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ j ∈ Finset.univ.erase k, lam j := by
              have haux : ∀ s : Finset (Fin m), (∀ j ∈ s, lam_lo ≤ lam j) →
                  ∏ _j ∈ s, lam_lo ≤ ∏ j ∈ s, lam j := by
                intro s
                induction s using Finset.cons_induction with
                | empty => intro _; simp
                | cons a s ha ih =>
                  intro h
                  rw [Finset.prod_cons, Finset.prod_cons]
                  exact mul_le_mul (h a (Finset.mem_cons_self a s))
                    (ih fun j hj => h j (Finset.mem_cons_of_mem hj))
                    (Finset.prod_nonneg fun _ _ => hlam_lo_pos.le)
                    ((hlam_lo_pos.le).trans (h a (Finset.mem_cons_self a s)))
              exact haux _ (fun j _ => hlam_lo_le j)
      have hmul_le1 : lam k * lam_lo ^ (m - 1) ≤ 1 := by
        calc lam k * lam_lo ^ (m - 1)
            ≤ lam k * ∏ j ∈ Finset.univ.erase k, lam j :=
              mul_le_mul_of_nonneg_left herase_ge (hlam_pos k).le
          _ = ∏ j : Fin m, lam j := Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ k)
          _ ≤ 1 := hprod_le1
      have hpow_pos : 0 < lam_lo ^ (m - 1) := pow_pos hlam_lo_pos _
      calc lam k ≤ (lam_lo ^ (m - 1))⁻¹ := by
            rw [le_inv_comm₀ (hlam_pos k) hpow_pos, inv_eq_one_div, le_div_iff₀ (hlam_pos k)]
            linarith [mul_comm (lam k) (lam_lo ^ (m - 1))]
        _ = lam_lo ^ (-(m - 1 : ℕ) : ℝ) := by
            rw [Real.rpow_neg hlam_lo_pos.le, Real.rpow_natCast]
    -- Ratio bound `lam_hi / lam_lo ≤ Q ^ (m * c_max + 1)`
    have hratio_le : lam_hi / lam_lo ≤ Q ^ ((m : ℝ) * c_max + 1) := by
      have hratio_eq : lam_hi / lam_lo = lam_lo ^ (-(m : ℝ)) := by
        change lam_lo ^ (-(m - 1 : ℕ) : ℝ) / lam_lo = _
        rw [div_eq_mul_inv, ← Real.rpow_neg_one lam_lo, ← Real.rpow_add hlam_lo_pos]
        congr 1
        rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
        ring
      rw [hratio_eq]
      change (c_M * Q ^ (-c_max)) ^ (-(m : ℝ)) ≤ _
      rw [Real.mul_rpow hcM_pos.le (Real.rpow_pos_of_pos hQ_pos _).le,
        ← Real.rpow_mul hQ_pos.le,
        show (-c_max) * -(m : ℝ) = (m : ℝ) * c_max by ring,
        Real.rpow_add hQ_pos, Real.rpow_one, mul_comm (Q ^ ((m : ℝ) * c_max)) Q]
      exact mul_le_mul_of_nonneg_right hQ_ge_cM (Real.rpow_pos_of_pos hQ_pos _).le
    have hratio_ge1 : 1 ≤ lam_hi / lam_lo := by
      rw [one_le_div hlam_lo_pos]
      exact (hlam_lo_le ⟨0, hm_pos⟩).trans (hlam_le_hi ⟨0, hm_pos⟩)
    -- Construct the Davenport scaling weights `ρ` equalizing `ρ_0 λ_0 = ... = ρ_{m-2} λ_{m-2}`
    let P_init : ℝ := ∏ k : Fin (m - 1), lam ⟨k.1, by omega⟩
    have hP_pos : 0 < P_init := Finset.prod_pos fun k _ => hlam_pos _
    let pen : Fin m := ⟨m - 2, by omega⟩
    let last : Fin m := ⟨m - 1, by omega⟩
    let ρ_last : ℝ := (P_init / (lam pen) ^ (m - 1)) ^ (1 / (m : ℝ))
    have hρlast_pos : 0 < ρ_last := by
      apply Real.rpow_pos_of_pos
      exact div_pos hP_pos (pow_pos (hlam_pos pen) _)
    have hρlast_pow : ρ_last ^ m = P_init / (lam pen) ^ (m - 1) := by
      change ((P_init / (lam pen) ^ (m - 1)) ^ (1 / (m : ℝ))) ^ m = _
      rw [← Real.rpow_natCast ((P_init / (lam pen) ^ (m - 1)) ^ _),
        ← Real.rpow_mul (div_pos hP_pos (pow_pos (hlam_pos pen) _)).le,
        show (1 / (m : ℝ)) * (m : ℝ) = 1 by field_simp [hm_R.ne'], Real.rpow_one]
    let ρ : Fin m → ℝ := fun k =>
      if k.1 ≤ m - 2 then ρ_last * (lam pen / lam k) else ρ_last
    have hρ_pos : ∀ k : Fin m, 0 < ρ k := fun k => by
      dsimp only [ρ]
      split_ifs
      · exact mul_pos hρlast_pos (div_pos (hlam_pos pen) (hlam_pos k))
      · exact hρlast_pos
    have hρ_prod : ∏ k : Fin m, ρ k = 1 := by
      have hsplit : ∏ k : Fin m, ρ k =
          (∏ k : Fin (m - 1), ρ ⟨k.1, by omega⟩) * ρ last := by
        have := Fin.prod_univ_castSucc (fun j : Fin ((m - 1) + 1) => ρ ⟨j.1, by omega⟩)
        have hperm : ∏ k : Fin m, ρ k = ∏ j : Fin ((m - 1) + 1), ρ ⟨j.1, by omega⟩ :=
          Fintype.prod_equiv (finCongr (show m = (m - 1) + 1 by omega)) _ _ fun _ => rfl
        rw [hperm, this]; rfl
      rw [hsplit]
      have hinit_eq : ∏ k : Fin (m - 1), ρ ⟨k.1, by omega⟩ =
          ρ_last ^ (m - 1) * (lam pen) ^ (m - 1) / P_init := by
        have hterm : ∀ k : Fin (m - 1), ρ ⟨k.1, by omega⟩ =
            (ρ_last * lam pen) / lam ⟨k.1, by omega⟩ := fun k => by
          simp only [ρ, show k.1 ≤ m - 2 by omega, ↓reduceIte, mul_div_assoc]
        simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_pow]
        rfl
      have hlast_eq : ρ last = ρ_last := by
        simp only [ρ, last, show ¬ (m - 1 ≤ m - 2) by omega, ↓reduceIte]
      rw [hinit_eq, hlast_eq]
      have hρ_pow_eq : ρ_last ^ (m - 1) * ρ_last = ρ_last ^ m := by
        rw [← pow_succ]; congr 1; omega
      calc ρ_last ^ (m - 1) * (lam pen) ^ (m - 1) / P_init * ρ_last
          = (ρ_last ^ (m - 1) * ρ_last) * (lam pen) ^ (m - 1) / P_init := by ring
        _ = ρ_last ^ m * (lam pen) ^ (m - 1) / P_init := by rw [hρ_pow_eq]
        _ = (P_init / (lam pen) ^ (m - 1)) * (lam pen) ^ (m - 1) / P_init := by rw [hρlast_pow]
        _ = 1 := by field_simp [hP_pos.ne', (pow_pos (hlam_pos pen) (m - 1)).ne']
    have hρ_anti : Antitone ρ := by
      intro a b hab
      change ρ b ≤ ρ a
      dsimp only [ρ]
      split_ifs with hb ha ha
      · refine mul_le_mul_of_nonneg_left ?_ hρlast_pos.le
        exact div_le_div_of_nonneg_left (hlam_pos pen).le (hlam_pos a) (hlam_mono hab)
      · exfalso; have : a.1 ≤ b.1 := hab; omega
      · have : 1 ≤ lam pen / lam a := (one_le_div (hlam_pos a)).mpr (hlam_mono (show a ≤ pen by
          change a.1 ≤ m - 2; omega))
        nlinarith
      · exact le_rfl
    have hρlam_mono : Monotone fun k : Fin m => ρ k * lam k := by
      intro a b hab
      dsimp only [ρ]
      split_ifs with ha hb hb
      · have h1 : ρ_last * (lam pen / lam a) * lam a = ρ_last * lam pen := by
          field_simp [(hlam_pos a).ne']
        have h2 : ρ_last * (lam pen / lam b) * lam b = ρ_last * lam pen := by
          field_simp [(hlam_pos b).ne']
        linarith
      · have h1 : ρ_last * (lam pen / lam a) * lam a = ρ_last * lam pen := by
          field_simp [(hlam_pos a).ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hlam_mono (show pen ≤ b by
          change m - 2 ≤ b.1; omega)) hρlast_pos.le
      · exfalso; have : a.1 ≤ b.1 := hab; omega
      · exact mul_le_mul_of_nonneg_left (hlam_mono hab) hρlast_pos.le
    -- Apply `davenport_balanced_parallelepiped`
    obtain ⟨perm, hA'_pos, hA'_prod, hup, hlo⟩ :=
      davenport_balanced_parallelepiped (by omega : 2 ≤ m) M habs A hA_pos hA_prod
        hρ_pos hρ_prod hρ_anti hρlam_mono
    let A' : Fin m → ℝ := fun i => A i / ρ (perm.symm i)
    -- Bound on `ρ k` to bound `c' i = c i - log (ρ (perm.symm i)) / log Q`
    have hρ_bounds : ∀ k : Fin m, (lam_hi / lam_lo)⁻¹ ≤ ρ k ∧ ρ k ≤ (lam_hi / lam_lo) ^ 2 := by
      have hlam_hi_pos : 0 < lam_hi := Real.rpow_pos_of_pos hlam_lo_pos _
      have hrat_pos : 0 < lam_hi / lam_lo := div_pos hlam_hi_pos hlam_lo_pos
      have hP_lo : lam_lo ^ (m - 1) ≤ P_init := by
        have haux : ∀ s : Finset (Fin (m - 1)), (∀ k ∈ s, lam_lo ≤ lam ⟨k.1, by omega⟩) →
            ∏ _k ∈ s, lam_lo ≤ ∏ k ∈ s, lam ⟨k.1, by omega⟩ := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro _; simp
          | cons a s _ ih =>
            intro h
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul (h a (Finset.mem_cons_self a s))
              (ih fun k hk => h k (Finset.mem_cons_of_mem hk))
              (Finset.prod_nonneg fun _ _ => hlam_lo_pos.le)
              ((hlam_lo_pos.le).trans (h a (Finset.mem_cons_self a s)))
        calc lam_lo ^ (m - 1)
            = ∏ _k : Fin (m - 1), lam_lo := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ k : Fin (m - 1), lam ⟨k.1, by omega⟩ := haux _ (fun _ _ => hlam_lo_le _)
      have hP_hi : P_init ≤ lam_hi ^ (m - 1) := by
        have haux : ∀ s : Finset (Fin (m - 1)), (∀ k ∈ s, lam ⟨k.1, by omega⟩ ≤ lam_hi) →
            ∏ k ∈ s, lam ⟨k.1, by omega⟩ ≤ ∏ _k ∈ s, lam_hi := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro _; simp
          | cons a s _ ih =>
            intro h
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul (h a (Finset.mem_cons_self a s))
              (ih fun k hk => h k (Finset.mem_cons_of_mem hk))
              (Finset.prod_nonneg fun _ _ => (hlam_pos _).le)
              hlam_hi_pos.le
        calc P_init
            ≤ ∏ _k : Fin (m - 1), lam_hi := haux _ (fun _ _ => hlam_le_hi _)
          _ = lam_hi ^ (m - 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hbase_lo : ((lam_hi / lam_lo)⁻¹) ^ m ≤ P_init / (lam pen) ^ (m - 1) := by
        have h1 : (lam_lo / lam_hi) ^ (m - 1) ≤ P_init / (lam pen) ^ (m - 1) := by
          rw [div_pow]
          exact div_le_div₀ hP_pos.le hP_lo (pow_pos (hlam_pos pen) _)
            (pow_le_pow_left₀ (hlam_pos pen).le (hlam_le_hi pen) _)
        have h2 : (lam_hi / lam_lo)⁻¹ = lam_lo / lam_hi := by rw [inv_div]
        rw [h2]
        have hle1 : lam_lo / lam_hi ≤ 1 := (div_le_one hlam_hi_pos).mpr
          ((hlam_lo_le pen).trans (hlam_le_hi pen))
        exact (pow_le_pow_of_le_one (div_pos hlam_lo_pos hlam_hi_pos).le hle1
          (show m - 1 ≤ m by omega)).trans h1
      have hbase_hi : P_init / (lam pen) ^ (m - 1) ≤ (lam_hi / lam_lo) ^ m := by
        have h1 : P_init / (lam pen) ^ (m - 1) ≤ (lam_hi / lam_lo) ^ (m - 1) := by
          rw [div_pow]
          exact div_le_div₀ (by positivity) hP_hi (pow_pos hlam_lo_pos _)
            (pow_le_pow_left₀ hlam_lo_pos.le (hlam_lo_le pen) _)
        exact h1.trans (pow_le_pow_right₀ hratio_ge1 (show m - 1 ≤ m by omega))
      have hρlast_lo : (lam_hi / lam_lo)⁻¹ ≤ ρ_last := by
        have h := Real.rpow_le_rpow (pow_nonneg (inv_pos.mpr hrat_pos).le m) hbase_lo
          (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
        rw [← Real.rpow_natCast (lam_hi / lam_lo)⁻¹,
          ← Real.rpow_mul (inv_pos.mpr hrat_pos).le,
          show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp [hm_R.ne'], Real.rpow_one] at h
        exact h
      have hρlast_hi : ρ_last ≤ lam_hi / lam_lo := by
        have h := Real.rpow_le_rpow (div_pos hP_pos (pow_pos (hlam_pos pen) _)).le hbase_hi
          (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
        rw [← Real.rpow_natCast (lam_hi / lam_lo),
          ← Real.rpow_mul hrat_pos.le,
          show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp [hm_R.ne'], Real.rpow_one] at h
        exact h
      intro k
      dsimp only [ρ]
      split_ifs with hk
      · constructor
        · have hge1 : 1 ≤ lam pen / lam k :=
            (one_le_div (hlam_pos k)).mpr (hlam_mono (show k ≤ pen by change k.1 ≤ m - 2; omega))
          exact hρlast_lo.trans (le_mul_of_one_le_right hρlast_pos.le hge1)
        · have hle_r : lam pen / lam k ≤ lam_hi / lam_lo :=
            div_le_div₀ hlam_hi_pos.le (hlam_le_hi pen) hlam_lo_pos (hlam_lo_le k)
          calc ρ_last * (lam pen / lam k)
              ≤ (lam_hi / lam_lo) * (lam_hi / lam_lo) :=
                mul_le_mul hρlast_hi hle_r (div_pos (hlam_pos pen) (hlam_pos k)).le hrat_pos.le
            _ = (lam_hi / lam_lo) ^ 2 := by ring
      · exact ⟨hρlast_lo, hρlast_hi.trans (le_self_pow₀ hratio_ge1 (by norm_num))⟩
    -- Define `c' : Fin m → ℝ` so that `A' i = Q ^ (c' i)`
    let c' : Fin m → ℝ := fun i => c i - Real.log (ρ (perm.symm i)) / Real.log Q
    have hA'_eq : ∀ i : Fin m, A' i = Q ^ (c' i) := fun i => by
      change Q ^ (c i) / ρ (perm.symm i) = Q ^ (c i - Real.log (ρ (perm.symm i)) / Real.log Q)
      rw [Real.rpow_sub hQ_pos]
      congr 1
      rw [Real.rpow_def_of_pos hQ_pos, mul_div_cancel₀ _ hlogQ_pos.ne',
        Real.exp_log (hρ_pos _)]
    have hc'_sum : ∑ i : Fin m, c' i = 0 := by
      have hlog_prod : ∑ i : Fin m, Real.log (ρ (perm.symm i)) = 0 := by
        have hre : ∑ i : Fin m, Real.log (ρ (perm.symm i)) = ∑ k : Fin m, Real.log (ρ k) :=
          Equiv.sum_comp perm.symm (fun k => Real.log (ρ k))
        rw [hre, ← Real.log_prod (fun k _ => (hρ_pos k).ne'), hρ_prod, Real.log_one]
      simp only [c', Finset.sum_sub_distrib, ← Finset.sum_div, hc, hlog_prod, zero_div, sub_zero]
    have hc'_bd : ∀ i : Fin m, |c' i| ≤ C₀ := by
      intro i
      have ⟨hlo_r, hhi_r⟩ := hρ_bounds (perm.symm i)
      have hlog_hi : Real.log (ρ (perm.symm i)) ≤ 2 * ((m : ℝ) * c_max + 1) * Real.log Q := by
        calc Real.log (ρ (perm.symm i))
            ≤ Real.log ((lam_hi / lam_lo) ^ 2) := Real.log_le_log (hρ_pos _) hhi_r
          _ = 2 * Real.log (lam_hi / lam_lo) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * Real.log (Q ^ ((m : ℝ) * c_max + 1)) := by gcongr
          _ = 2 * ((m : ℝ) * c_max + 1) * Real.log Q := by
              rw [Real.log_rpow hQ_pos]; ring
      have hlog_lo : -2 * ((m : ℝ) * c_max + 1) * Real.log Q ≤ Real.log (ρ (perm.symm i)) := by
        have h1 : -Real.log (lam_hi / lam_lo) ≤ Real.log (ρ (perm.symm i)) := by
          rw [← Real.log_inv]
          exact Real.log_le_log (inv_pos.mpr (by positivity)) hlo_r
        have h2 : Real.log (lam_hi / lam_lo) ≤ ((m : ℝ) * c_max + 1) * Real.log Q := by
          calc Real.log (lam_hi / lam_lo)
              ≤ Real.log (Q ^ ((m : ℝ) * c_max + 1)) := Real.log_le_log (by positivity) hratio_le
            _ = ((m : ℝ) * c_max + 1) * Real.log Q := Real.log_rpow hQ_pos _
        nlinarith
      have habs_div : |Real.log (ρ (perm.symm i)) / Real.log Q| ≤ 2 * ((m : ℝ) * c_max + 1) := by
        rw [abs_div, abs_of_pos hlogQ_pos, div_le_iff₀ hlogQ_pos]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc |c' i| = |c i - Real.log (ρ (perm.symm i)) / Real.log Q| := rfl
        _ ≤ |c i| + |Real.log (ρ (perm.symm i)) / Real.log Q| := abs_sub _ _
        _ ≤ c_max + 2 * ((m : ℝ) * c_max + 1) := add_le_add (hc_max i) habs_div
    -- Cover `c'` by a center `t ∈ T` with `|c' i - t i| ≤ ε`
    obtain ⟨t, ht_mem, ht_close⟩ := hT_cov c' hc'_sum hc'_bd
    -- Upper bound on `ρ pen * lam pen`
    have hρpen_eq : ρ pen = ρ_last := by
      simp only [ρ, pen, le_rfl, ↓reduceIte, div_self (hlam_pos pen).ne', mul_one]
    have hprod_split : (∏ k : Fin (m - 1), lam ⟨k.1, by omega⟩) * lam last =
        ∏ k : Fin m, lam k := by
      have := Fin.prod_univ_castSucc (fun j : Fin ((m - 1) + 1) => lam ⟨j.1, by omega⟩)
      have hperm : ∏ k : Fin m, lam k = ∏ j : Fin ((m - 1) + 1), lam ⟨j.1, by omega⟩ :=
        Fintype.prod_equiv (finCongr (show m = (m - 1) + 1 by omega)) _ _ fun _ => rfl
      rw [hperm, this]; rfl
    have hμ_pow : (ρ pen * lam pen) ^ m = (lam pen / lam last) * ∏ k : Fin m, lam k := by
      rw [hρpen_eq, mul_pow, hρlast_pow]
      have h1 : (lam pen) ^ m = (lam pen) ^ (m - 1) * lam pen := by
        rw [← pow_succ]; congr 1; omega
      rw [h1, ← hprod_split]
      change P_init / (lam pen) ^ (m - 1) * ((lam pen) ^ (m - 1) * lam pen) =
        lam pen / lam last * (P_init * lam last)
      field_simp [(pow_pos (hlam_pos pen) (m - 1)).ne', (hlam_pos last).ne']
    have hμ_le : ρ pen * lam pen ≤ C_gap ^ (1 / (m : ℝ)) * Q ^ (-η / (m : ℝ)) := by
      have hpow_le : (ρ pen * lam pen) ^ m ≤ C_gap * Q ^ (-η) := by
        rw [hμ_pow]
        have hrat : lam pen / lam last ≤ C_gap * Q ^ (-η) := by
          rw [div_le_iff₀ (hlam_pos last)]; exact hgap
        calc (lam pen / lam last) * ∏ k : Fin m, lam k
            ≤ (C_gap * Q ^ (-η)) * 1 :=
              mul_le_mul hrat hprod_le1 (Finset.prod_nonneg fun k _ => (hlam_pos k).le)
                (by positivity)
          _ = C_gap * Q ^ (-η) := mul_one _
      have hr := Real.rpow_le_rpow (pow_nonneg (mul_nonneg (hρ_pos pen).le (hlam_pos pen).le) m)
        hpow_le (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hρ_pos pen).le (hlam_pos pen).le),
        show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp [hm_R.ne'], Real.rpow_one,
        Real.mul_rpow (by linarith) (Real.rpow_pos_of_pos hQ_pos _).le,
        ← Real.rpow_mul hQ_pos.le,
        show (-η) * (1 / (m : ℝ)) = -η / (m : ℝ) by ring] at hr
      exact hr
    have hKup_le : K_up ≤ Q ^ (η / (4 * (m : ℝ))) := by
      have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hQ_ge_up
        (show (0 : ℝ) ≤ η / (4 * (m : ℝ)) by positivity)
      rw [← Real.rpow_mul (by linarith),
        show (4 * (m : ℝ) / η) * (η / (4 * (m : ℝ))) = 1 by field_simp [hη.ne', hm_R.ne'],
        Real.rpow_one] at hr
      exact hr
    have hpen_A'_le : succMin M A' pen ≤ Q ^ (-3 * η / (4 * (m : ℝ))) := by
      calc succMin M A' pen
          ≤ C_dav * (ρ pen * lam pen) := hup pen
        _ ≤ C_dav * (C_gap ^ (1 / (m : ℝ)) * Q ^ (-η / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hμ_le (by linarith)
        _ = K_up * Q ^ (-η / (m : ℝ)) := by ring
        _ ≤ Q ^ (η / (4 * (m : ℝ))) * Q ^ (-η / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hKup_le (Real.rpow_pos_of_pos hQ_pos _).le
        _ = Q ^ (-3 * η / (4 * (m : ℝ))) := by
            rw [← Real.rpow_add hQ_pos]; congr 1; ring
    -- Extract the first `m - 1` basis vectors of `(M, A')`
    obtain ⟨v, hv_li_R, hv_bd⟩ := exists_succMin_basis hdet hA'_pos
    let u : Fin (m - 1) → Fin m → ℤ := fun k => v ⟨k.1, by omega⟩
    have hu_li_R : LinearIndependent ℝ (fun k : Fin (m - 1) => intVecToReal (u k)) :=
      hv_li_R.comp (fun k : Fin (m - 1) => (⟨k.1, by omega⟩ : Fin m))
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    have hu_li_Q : LinearIndependent ℚ (fun k : Fin (m - 1) => fun j : Fin m => (u k j : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have hgR : ∑ a : Fin (m - 1), (g a : ℝ) • intVecToReal (u a) = 0 := by
        ext j
        have hgj := congrFun hg j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgj ⊢
        simpa [intVecToReal, Rat.smul_def] using congrArg (Rat.cast (K := ℝ)) hgj
      exact Rat.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hu_li_R (fun a => (g a : ℝ)) hgR k)
    have hu_bd_t : ∀ k : Fin (m - 1), ∀ i : Fin m,
        |(M.mulVec (intVecToReal (u k))) i| ≤ Q ^ (t i - δ₁) := by
      intro k i
      have h1 : succMin M A' ⟨k.1, by omega⟩ ≤ succMin M A' pen :=
        succMin_mono M hA'_pos (show (⟨k.1, by omega⟩ : Fin m) ≤ pen by change k.1 ≤ m - 2; omega)
      calc |(M.mulVec (intVecToReal (u k))) i|
          ≤ succMin M A' ⟨k.1, by omega⟩ * A' i := hv_bd ⟨k.1, by omega⟩ i
        _ ≤ Q ^ (-3 * η / (4 * (m : ℝ))) * Q ^ (c' i) := by
            rw [← hA'_eq i]
            exact mul_le_mul_of_nonneg_right (h1.trans hpen_A'_le) (hA'_pos i).le
        _ = Q ^ (-3 * η / (4 * (m : ℝ)) + c' i) := (Real.rpow_add hQ_pos _ _).symm
        _ ≤ Q ^ (t i - δ₁) := by
            refine Real.rpow_le_rpow_of_exponent_le hQ_ge1 ?_
            have hci_le : c' i ≤ t i + η / (4 * (m : ℝ)) := by linarith [(abs_le.mp (ht_close i)).2]
            change -3 * η / (4 * (m : ℝ)) + c' i ≤ t i - η / (2 * (m : ℝ))
            have harith : -3 * η / (4 * (m : ℝ)) + η / (4 * (m : ℝ)) = -(η / (2 * (m : ℝ))) := by
              ring
            linarith
    -- Extract a nonzero integer normal `w₀` orthogonal to `u_0, ..., u_{m-2}` via rank-nullity over `ℚ`
    obtain ⟨w₀, hw₀_ne, hw₀_orth⟩ : ∃ w₀ : Fin m → ℤ, w₀ ≠ 0 ∧
        ∀ k : Fin (m - 1), dotProduct (u k) w₀ = 0 := by
      let U : Matrix (Fin (m - 1)) (Fin m) ℚ := fun k j => (u k j : ℚ)
      have hker_ne : LinearMap.ker (Matrix.mulVecLin U) ≠ ⊥ := by
        intro hbot
        have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin U)
        rw [hbot, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at h
        have hle : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin U)) ≤ m - 1 := by
          calc Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin U))
              ≤ Module.finrank ℚ (Fin (m - 1) → ℚ) := Submodule.finrank_le _
            _ = m - 1 := by simp
        omega
      obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let D : ℕ := ∏ j : Fin m, (y j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => (y j).pos
      let w₀ : Fin m → ℤ := fun j =>
        (y j).num * ((D / (y j).den : ℕ) : ℤ)
      have hw₀_cast : ∀ j : Fin m, (w₀ j : ℚ) = (D : ℚ) * y j := fun j => by
        have hdvd : (y j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hden_ne : ((y j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y j).pos.ne'
        have hDeq : ((D / (y j).den : ℕ) : ℚ) * ((y j).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        simp only [w₀, Int.cast_mul, Int.cast_natCast]
        have hy_eq : (y j : ℚ) = ((y j).num : ℚ) / ((y j).den : ℚ) := (Rat.num_div_den (y j)).symm
        calc ((y j).num : ℚ) * ((D / (y j).den : ℕ) : ℚ)
            = ((y j).num : ℚ) * (((D / (y j).den : ℕ) : ℚ) * ((y j).den : ℚ)) / ((y j).den : ℚ) := by
              field_simp [hden_ne]
          _ = ((y j).num : ℚ) * (D : ℚ) / ((y j).den : ℚ) := by rw [hDeq]
          _ = (D : ℚ) * (((y j).num : ℚ) / ((y j).den : ℚ)) := by ring
          _ = (D : ℚ) * y j := by rw [← hy_eq]
      refine ⟨w₀, ?_, fun k => ?_⟩
      · intro h0; apply hy_ne; ext j
        have hcast := hw₀_cast j
        rw [h0, Pi.zero_apply, Int.cast_zero] at hcast
        exact (mul_eq_zero.mp hcast.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
      · have hUk : U.mulVec y k = 0 := congrFun (LinearMap.mem_ker.mp hy_mem) k
        have hq : ((dotProduct (u k) w₀ : ℤ) : ℚ) = 0 := by
          have : ∑ j : Fin m, (u k j : ℚ) * (w₀ j : ℚ) = (D : ℚ) * U.mulVec y k := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [hw₀_cast j]; ring
          simpa [dotProduct, hUk] using this
        exact Int.cast_eq_zero.mp hq
    -- Apply `penultimate_min_finite_hyperplanes_uncond` for center `t`
    obtain ⟨_g, w, _hg_pos, hw_ne, _hw₀_eq, hw_prim, hw_iff⟩ := exists_primitive_int_vec hw₀_ne
    have hu_orth_w : ∀ k : Fin (m - 1), dotProduct (u k) w = 0 := fun k =>
      (hw_iff (u k)).mpr (hw₀_orth k)
    have hQt_le : Q_of t ht_mem ≤ Q := by
      have : Q_of t ht_mem ≤ Q_T :=
        Finset.le_sup' (f := fun p : {x // x ∈ T} => Q_of p.1 p.2) (Finset.mem_attach _ ⟨t, ht_mem⟩)
      exact this.trans hQ_ge_QT
    have hw_in_Wt : w ∈ W_of t ht_mem :=
      (hper_t t ht_mem).choose_spec.choose_spec.2 Q hQt_le u hu_li_Q hu_bd_t w hw_ne hw_prim hu_orth_w
    have hw_in_W : w ∈ W := by
      rw [Finset.mem_biUnion]
      exact ⟨⟨t, ht_mem⟩, Finset.mem_attach _ _, hw_in_Wt⟩
    refine ⟨w, hw_in_W, fun x hx => ?_⟩
    -- Show `C_dav * (ρ pen * lam pen) < succMin M A' last`
    have hsep_lt : C_dav * (ρ pen * lam pen) < succMin M A' last := by
      have hKsep_le : K_sep ≤ Q ^ η := by
        have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hQ_ge_sep hη.le
        rw [← Real.rpow_mul (by linarith),
          show (1 / η) * η = 1 by field_simp [hη.ne'], Real.rpow_one] at hr
        exact hr
      have hQη_le : lam pen * Q ^ η ≤ C_gap * lam last := by
        have h1 := mul_le_mul_of_nonneg_right hgap (Real.rpow_pos_of_pos hQ_pos η).le
        have hcancel : Q ^ (-η) * Q ^ η = 1 := by
          rw [← Real.rpow_add hQ_pos, neg_add_cancel, Real.rpow_zero]
        have hrhs : C_gap * Q ^ (-η) * lam last * Q ^ η = C_gap * lam last := by
          calc _ = C_gap * lam last * (Q ^ (-η) * Q ^ η) := by ring
            _ = _ := by rw [hcancel, mul_one]
        rw [hrhs] at h1; exact h1
      have hrat_gt : C_dav * C_lo_dav < lam last / lam pen := by
        have hlt_Q : C_dav * C_lo_dav * C_gap < Q ^ η := by
          calc C_dav * C_lo_dav * C_gap
              < 2 * C_dav * C_lo_dav * C_gap := by linarith [mul_pos (mul_pos (by linarith : 0 < C_dav) (by linarith : 0 < C_lo_dav)) (by linarith : 0 < C_gap)]
            _ = K_sep := rfl
            _ ≤ Q ^ η := hKsep_le
        rw [lt_div_iff₀ (hlam_pos pen)]
        have hmul_lt : C_gap * (C_dav * C_lo_dav * lam pen) < C_gap * lam last := by
          calc C_gap * (C_dav * C_lo_dav * lam pen)
              = (C_dav * C_lo_dav * C_gap) * lam pen := by ring
            _ < Q ^ η * lam pen := mul_lt_mul_of_pos_right hlt_Q (hlam_pos pen)
            _ = lam pen * Q ^ η := mul_comm _ _
            _ ≤ C_gap * lam last := hQη_le
        exact lt_of_mul_lt_mul_left hmul_lt (by linarith : 0 ≤ C_gap)
      have hrel : ρ last * lam last = (ρ pen * lam pen) * (lam last / lam pen) := by
        have hlast_eq : ρ last = ρ_last := by
          dsimp only [ρ, last]
          exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
        rw [hlast_eq, hρpen_eq]; field_simp [(hlam_pos pen).ne']
      have hlo_last : ρ last * lam last ≤ C_lo_dav * succMin M A' last := hlo last
      have hmul_lt : C_lo_dav * (C_dav * (ρ pen * lam pen)) < C_lo_dav * succMin M A' last := by
        calc C_lo_dav * (C_dav * (ρ pen * lam pen))
            = (C_dav * C_lo_dav) * (ρ pen * lam pen) := by ring
          _ < (lam last / lam pen) * (ρ pen * lam pen) :=
              mul_lt_mul_of_pos_right hrat_gt (mul_pos (hρ_pos pen) (hlam_pos pen))
          _ = (ρ pen * lam pen) * (lam last / lam pen) := mul_comm _ _
          _ = ρ last * lam last := hrel.symm
          _ ≤ C_lo_dav * succMin M A' last := hlo_last
      exact lt_of_mul_lt_mul_left hmul_lt (by linarith : 0 ≤ C_lo_dav)
    -- Every `x` with `|(M *ᵥ x) i| ≤ lam 0 * A i` satisfies `|(M *ᵥ x) i| ≤ (ρ pen * lam pen) * A' i`
    have hx_A' : ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ (ρ pen * lam pen) * A' i := by
      intro i
      have hA_eq : A i = ρ (perm.symm i) * A' i := by
        change A i = ρ (perm.symm i) * (A i / ρ (perm.symm i))
        field_simp [(hρ_pos (perm.symm i)).ne']
      have hρ_le0 : ρ (perm.symm i) ≤ ρ ⟨0, hm_pos⟩ :=
        hρ_anti (show (⟨0, hm_pos⟩ : Fin m) ≤ perm.symm i by change 0 ≤ (perm.symm i).1; omega)
      have h0_eq : ρ ⟨0, hm_pos⟩ * lam ⟨0, hm_pos⟩ = ρ pen * lam pen := by
        simp only [ρ, pen, show (0 : ℕ) ≤ m - 2 by omega, le_rfl, ↓reduceIte,
          div_self (hlam_pos pen).ne', mul_one]
        field_simp [(hlam_pos ⟨0, hm_pos⟩).ne']
      calc |(M.mulVec (intVecToReal x)) i|
          ≤ lam ⟨0, hm_pos⟩ * A i := hx i
        _ = (ρ (perm.symm i) * lam ⟨0, hm_pos⟩) * A' i := by rw [hA_eq]; ring
        _ ≤ (ρ ⟨0, hm_pos⟩ * lam ⟨0, hm_pos⟩) * A' i :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hρ_le0 (hlam_pos ⟨0, hm_pos⟩).le) (hA'_pos i).le
        _ = (ρ pen * lam pen) * A' i := by rw [h0_eq]
    have hu_A' : ∀ k : Fin (m - 1), ∀ i : Fin m,
        |(M.mulVec (intVecToReal (u k))) i| ≤ (C_dav * (ρ pen * lam pen)) * A' i := by
      intro k i
      have h1 : succMin M A' ⟨k.1, by omega⟩ ≤ succMin M A' pen :=
        succMin_mono M hA'_pos (show (⟨k.1, by omega⟩ : Fin m) ≤ pen by change k.1 ≤ m - 2; omega)
      exact (hv_bd ⟨k.1, by omega⟩ i).trans
        (mul_le_mul_of_nonneg_right (h1.trans (hup pen)) (hA'_pos i).le)
    have hx_A'_C : ∀ i : Fin m,
        |(M.mulVec (intVecToReal x)) i| ≤ (C_dav * (ρ pen * lam pen)) * A' i := fun i =>
      (hx_A' i).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (mul_pos (hρ_pos pen) (hlam_pos pen)).le hCdav_ge1)
        (hA'_pos i).le)
    exact mem_span_of_lt_last_succMin (by omega : 2 ≤ m) hdet hA'_pos
      (mul_pos (by linarith) (mul_pos (hρ_pos pen) (hlam_pos pen)))
      hsep_lt hu_li_R hu_A' hx_A'_C hu_orth_w

end ExactOrderAlgebraic.Schmidt
