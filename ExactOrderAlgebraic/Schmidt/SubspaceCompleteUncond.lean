import ExactOrderAlgebraic.Schmidt.SubspaceUnconditional

/-!
# Unconditional Schmidt Subspace Theorem (All `m ≥ 2`)

This module closes Step B (`k < m - 2`) via compound-body descent on
`M_p^* = dualMatrix (compoundMatrix (p := p) M) = compoundMatrix (p := p) (dualMatrix M)`,
proves `h_norm_dual_ge3_unconditional`, and yields the completely unconditional:
1. `schmidt_subspace_theorem_unconditional` (for all `m ≥ 2`)
2. `schmidt_linear_form_unconditional` (for all `m ≥ 1`)
3. `schmidt_algebraic_approx_unconditional` (for all `n ≥ 1`, exact `CantorAssembly` shape)
-/

open Matrix Equiv
open scoped BigOperators

namespace ExactOrderAlgebraic.Schmidt

/-! ### 1. General Penultimate-Gap Normal Finiteness (`m ≥ 3`) -/

set_option maxHeartbeats 400000 in
/-- **Penultimate-Gap Primitive-Normal Finiteness (`m ≥ 3`)**:
Whenever `succMin M (Q^c) ⟨m - 2, _⟩ ≤ C_gap * Q ^ (-η) * succMin M (Q^c) ⟨m - 1, _⟩`
and `Q ≥ Q₁`, any primitive nonzero integer vector `v₀ ∈ ℤ^m` that is orthogonal to every
integer vector `y` inside `(davenportConst m * succMin M (Q^c) ⟨m - 2, _⟩) • Π(M, Q^c)`
must belong to a fixed finite set `W ⊆ ℤ^m \ {0}` (independent of `Q` and `v₀`). -/
theorem finite_penultimate_normal_of_gap {m : ℕ} (hm : 3 ≤ m)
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
        ∀ (v₀ : Fin m → ℤ), v₀ ≠ 0 →
          (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ v₀ j)) →
          (∀ y : Fin m → ℤ,
            (∀ i : Fin m, |(M.mulVec (intVecToReal y)) i| ≤
              davenportConst m * succMin M (fun i => Q ^ (c i)) ⟨m - 2, by omega⟩ * Q ^ (c i)) →
            dotProduct y v₀ = 0) →
          v₀ ∈ W := by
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
      obtain ⟨t, ht, _⟩ := hT_cov 0 (by simp)
        (fun _ => by simp; change 0 ≤ c_max + 2 * ((m : ℝ) * c_max + 1); nlinarith)
      exact hne ⟨t, ht⟩) fun ⟨t, ht⟩ => Q_of t ht
  let C_dav : ℝ := davenportConst m
  have hCdav_ge1 : 1 ≤ C_dav := davenportConst_ge_one m
  let K_up : ℝ := C_dav * C_gap ^ (1 / (m : ℝ))
  have hKup_ge1 : 1 ≤ K_up := by
    have : 1 ≤ C_gap ^ (1 / (m : ℝ)) := Real.one_le_rpow hCgap (by positivity)
    nlinarith
  let Q₁ : ℝ := max (max 2 Q_T) (max (c_M ^ (-(m : ℝ))) (K_up ^ (4 * (m : ℝ) / η)))
  refine ⟨W, Q₁, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨⟨t, ht⟩, _, hwt⟩ := hw
    exact (hper_t t ht).choose_spec.choose_spec.1 w hwt
  · intro Q hQ hgap v₀ hv₀_ne hv₀_prim hv₀_orth
    have hQ_ge2 : 2 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
    have hQ_ge1 : 1 ≤ Q := by linarith
    have hQ_pos : 0 < Q := by linarith
    have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
    have hQ_ge_QT : Q_T ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
    have hQ_ge_cM : c_M ^ (-(m : ℝ)) ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
    have hQ_ge_up : K_up ^ (4 * (m : ℝ) / η) ≤ Q :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
    let A : Fin m → ℝ := fun i => Q ^ (c i)
    have hA_pos : ∀ i : Fin m, 0 < A i := fun i => Real.rpow_pos_of_pos hQ_pos _
    have hA_prod : ∏ i : Fin m, A i = 1 := by
      change ∏ i : Fin m, Q ^ (c i) = 1
      rw [← Real.rpow_sum_of_pos hQ_pos, hc, Real.rpow_zero]
    let lam : Fin m → ℝ := succMin M A
    have hlam_pos : ∀ k : Fin m, 0 < lam k := succMin_pos hdet hA_pos
    have hlam_mono : ∀ {a b : Fin m}, a ≤ b → lam a ≤ lam b := fun h => succMin_mono M hA_pos h
    have hprod_le1 : ∏ k : Fin m, lam k ≤ 1 := by
      have h := minkowski_second_theorem_parallelepiped hm_pos M hdet A hA_pos
      rw [habs, hA_prod, mul_one] at h; exact h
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
                | cons a s _ ih =>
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
    let P_init : ℝ := ∏ k : Fin (m - 1), lam ⟨k.1, by omega⟩
    have hP_pos : 0 < P_init := Finset.prod_pos fun k _ => hlam_pos _
    let pen : Fin m := ⟨m - 2, by omega⟩
    let last : Fin m := ⟨m - 1, by omega⟩
    let ρ_last : ℝ := (P_init / (lam pen) ^ (m - 1)) ^ (1 / (m : ℝ))
    have hρlast_pos : 0 < ρ_last :=
      Real.rpow_pos_of_pos (div_pos hP_pos (pow_pos (hlam_pos pen) _)) _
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
    have hρ_ge_last : ∀ k : Fin m, ρ_last ≤ ρ k := fun k => by
      dsimp only [ρ]
      split_ifs with hk
      · have hge1 : 1 ≤ lam pen / lam k :=
          (one_le_div (hlam_pos k)).mpr (hlam_mono (show k ≤ pen by change k.1 ≤ m - 2; omega))
        exact le_mul_of_one_le_right hρlast_pos.le hge1
      · exact le_rfl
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
    obtain ⟨perm, hA'_pos, _, hup, _⟩ :=
      davenport_balanced_parallelepiped (by omega : 2 ≤ m) M habs A hA_pos hA_prod
        hρ_pos hρ_prod hρ_anti hρlam_mono
    let A' : Fin m → ℝ := fun i => A i / ρ (perm.symm i)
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
        rw [inv_div]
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
      split_ifs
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
    obtain ⟨t, ht_mem, ht_close⟩ := hT_cov c' hc'_sum hc'_bd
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
    have hu_orth_v0 : ∀ k : Fin (m - 1), dotProduct (u k) v₀ = 0 := by
      intro k
      apply hv₀_orth (u k)
      intro i
      have h1 : succMin M A' ⟨k.1, by omega⟩ ≤ succMin M A' pen :=
        succMin_mono M hA'_pos (show (⟨k.1, by omega⟩ : Fin m) ≤ pen by change k.1 ≤ m - 2; omega)
      have h2 : ρ_last * A' i ≤ A i := by
        have hA_eq : A i = ρ (perm.symm i) * A' i := by
          change A i = ρ (perm.symm i) * (A i / ρ (perm.symm i))
          field_simp [(hρ_pos (perm.symm i)).ne']
        rw [hA_eq]
        exact mul_le_mul_of_nonneg_right (hρ_ge_last (perm.symm i)) (hA'_pos i).le
      calc |(M.mulVec (intVecToReal (u k))) i|
          ≤ succMin M A' ⟨k.1, by omega⟩ * A' i := hv_bd ⟨k.1, by omega⟩ i
        _ ≤ succMin M A' pen * A' i := mul_le_mul_of_nonneg_right h1 (hA'_pos i).le
        _ ≤ (C_dav * (ρ pen * lam pen)) * A' i :=
            mul_le_mul_of_nonneg_right (hup pen) (hA'_pos i).le
        _ = C_dav * lam pen * (ρ_last * A' i) := by rw [hρpen_eq]; ring
        _ ≤ C_dav * lam pen * A i :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith : 0 ≤ C_dav) (hlam_pos pen).le)
    have hQt_le : Q_of t ht_mem ≤ Q := by
      have : Q_of t ht_mem ≤ Q_T :=
        Finset.le_sup' (f := fun p : {x // x ∈ T} => Q_of p.1 p.2) (Finset.mem_attach _ ⟨t, ht_mem⟩)
      exact this.trans hQ_ge_QT
    have hv₀_in_Wt : v₀ ∈ W_of t ht_mem :=
      (hper_t t ht_mem).choose_spec.choose_spec.2 Q hQt_le u hu_li_Q hu_bd_t v₀ hv₀_ne hv₀_prim hu_orth_v0
    rw [Finset.mem_biUnion]
    exact ⟨⟨t, ht_mem⟩, Finset.mem_attach _ _, hv₀_in_Wt⟩

/-! ### 2. Explicit Normal Vector from a Nonzero Wedge Product (Laplace Expansion) -/

/-- Given a nonzero integer `p`-vector `V : ComboIdx m p → ℤ` with `p < m`, there exists an
explicit nonzero integer vector `w : Fin m → ℤ` such that whenever `z : Fin p → Fin m → ℤ`
has `wedgeVec z` a nonzero scalar multiple of `V` and `x ∈ span_ℝ {z_0, ..., z_{p-1}}`,
we have `dotProduct x w = 0`. -/
lemma exists_normal_of_wedge_vec {m p : ℕ} (hpm : p < m)
    {V : ComboIdx m p → ℤ} (hV_ne : V ≠ 0) :
    ∃ w : Fin m → ℤ, w ≠ 0 ∧
      ∀ (z : Fin p → Fin m → ℤ) (g : ℕ), 1 ≤ g →
        (∀ I : ComboIdx m p, wedgeVec z I = (g : ℤ) * V I) →
        ∀ (x : Fin m → ℤ),
          intVecToReal x ∈ Submodule.span ℝ (Set.range fun l : Fin p => intVecToReal (z l)) →
          dotProduct x w = 0 := by
  classical
  have hex_I : ∃ I : ComboIdx m p, V I ≠ 0 := by
    by_contra h; push Not at h; exact hV_ne (funext h)
  obtain ⟨I, hI_ne⟩ := hex_I
  have hcard_sdiff : (Finset.univ \ Finset.univ.image I.1).card = m - p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ I.2.injective,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hsdiff_ne : (Finset.univ \ Finset.univ.image I.1).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀_mem⟩ := hsdiff_ne
  have hi₀_not : i₀ ∉ Finset.univ.image I.1 := (Finset.mem_sdiff.mp hi₀_mem).2
  let s : Finset (Fin m) := insert i₀ (Finset.univ.image I.1)
  have hs_card : s.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hi₀_not, Finset.card_image_of_injective _ I.2.injective,
      Finset.card_univ, Fintype.card_fin]
  let e : Fin (p + 1) ≃o s := s.orderIsoOfFin hs_card
  let K : ComboIdx m (p + 1) := ⟨fun r => (e r).1, fun _ _ h => e.strictMono h⟩
  let r₀ : Fin (p + 1) := e.symm ⟨i₀, Finset.mem_insert_self i₀ _⟩
  have hK_r₀ : K.1 r₀ = i₀ := by simp [K, r₀]
  have hK_succAbove_r₀ : K.1 ∘ r₀.succAbove = I.1 := by
    have himg : Finset.univ.image (K.1 ∘ r₀.succAbove) = Finset.univ.image I.1 := by
      ext y
      constructor
      · intro hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        have hmem_s : K.1 (r₀.succAbove k) ∈ s := (e (r₀.succAbove k)).2
        have hne_i₀ : K.1 (r₀.succAbove k) ≠ i₀ := by
          intro h
          have : r₀.succAbove k = r₀ := K.2.injective (h.trans hK_r₀.symm)
          exact Fin.succAbove_ne r₀ k this
        exact (Finset.mem_insert.mp hmem_s).resolve_left hne_i₀
      · intro hy
        have hmem_s : y ∈ s := Finset.mem_insert_of_mem hy
        have hne_i₀ : y ≠ i₀ := fun h => hi₀_not (h ▸ hy)
        let r : Fin (p + 1) := e.symm ⟨y, hmem_s⟩
        have hr_ne : r ≠ r₀ := fun h => hne_i₀ (by
          have := congrArg (fun a => (e a).1) h
          simpa [r, r₀] using this)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hr_ne
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by simp [K, hk, r]⟩
    have hcard_img : (Finset.univ.image I.1).card = p := by
      rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_univ, Fintype.card_fin]
    have h1 := Finset.orderEmbOfFin_unique hcard_img (s := Finset.univ.image I.1)
      (f := K.1 ∘ r₀.succAbove)
      (fun k => himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      (K.2.comp (Fin.strictMono_succAbove r₀))
    have h2 := Finset.orderEmbOfFin_unique hcard_img (s := Finset.univ.image I.1)
      (f := I.1) (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) I.2
    exact h1.trans h2.symm
  let w : Fin m → ℤ := fun j =>
    if h : ∃ r : Fin (p + 1), K.1 r = j then
      let r := Classical.choose h
      (-1 : ℤ) ^ r.1 * V ⟨K.1 ∘ r.succAbove, K.2.comp (Fin.strictMono_succAbove r)⟩
    else 0
  have hw_i₀ : w i₀ = (-1 : ℤ) ^ r₀.1 * V I := by
    have hex : ∃ r : Fin (p + 1), K.1 r = i₀ := ⟨r₀, hK_r₀⟩
    have hch : Classical.choose hex = r₀ := K.2.injective (Classical.choose_spec hex |>.trans hK_r₀.symm)
    simp only [w, dite_eq_left hex, hch]
    congr 2
    exact Subtype.ext hK_succAbove_r₀
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i₀
    rw [hw_i₀, Pi.zero_apply, mul_eq_zero] at h1
    exact (h1.resolve_left (pow_ne_zero _ (by norm_num)) |> hI_ne)
  refine ⟨w, hw_ne, fun z g hg hz x hx_mem => ?_⟩
  let Az : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ :=
    Matrix.of fun r c => Fin.cases (x (K.1 r)) (fun l => z l (K.1 r)) c
  have hdot_eq : (g : ℤ) * dotProduct x w = Az.det := by
    rw [Matrix.det_succ_column_zero]
    rw [show dotProduct x w = ∑ j : Fin m, x j * w j from rfl, Finset.mul_sum]
    have hsum_eq : ∑ r : Fin (p + 1), (-1 : ℤ) ^ r.1 * Az r 0 *
        (Az.submatrix r.succAbove Fin.succ).det =
      ∑ r : Fin (p + 1), (g : ℤ) * (x (K.1 r) * w (K.1 r)) := by
      apply Finset.sum_congr rfl; intro r _
      have hex_r : ∃ r' : Fin (p + 1), K.1 r' = K.1 r := ⟨r, rfl⟩
      have hch_r : Classical.choose hex_r = r := K.2.injective (Classical.choose_spec hex_r)
      have hw_r : w (K.1 r) = (-1 : ℤ) ^ r.1 *
          V ⟨K.1 ∘ r.succAbove, K.2.comp (Fin.strictMono_succAbove r)⟩ := by
        simp only [w, dite_eq_left hex_r, hch_r]
      have hsub_eq : Az.submatrix r.succAbove Fin.succ =
          Matrix.of fun k l : Fin p => z l (K.1 (r.succAbove k)) := by
        ext k l; simp [Az]
      rw [hsub_eq]
      change (-1 : ℤ) ^ r.1 * x (K.1 r) *
        wedgeVec z ⟨K.1 ∘ r.succAbove, K.2.comp (Fin.strictMono_succAbove r)⟩ = _
      rw [hz, hw_r]; ring
    rw [hsum_eq]
    rw [show ∑ j : Fin m, (g : ℤ) * (x j * w j) =
        ∑ j ∈ Finset.univ.image K.1, (g : ℤ) * (x j * w j) by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hno : ¬ ∃ r : Fin (p + 1), K.1 r = j := fun ⟨r, hr⟩ =>
        hj (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      simp [w, dite_eq_right hno]]
    rw [Finset.sum_image (fun a _ b _ h => K.2.injective h)]
  -- The `(p + 1) × (p + 1)` matrix has its first column in the `ℝ`-span of the remaining `p` columns, so det = 0
  have hdet0 : (Az.det : ℝ) = 0 := by
    let Ar : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun r c => Fin.cases (intVecToReal x (K.1 r)) (fun l => intVecToReal (z l) (K.1 r)) c
    have hcast : (Az.det : ℝ) = Ar.det := by
      have hmap : Ar = (Int.castRingHom ℝ).mapMatrix Az := by
        ext r c; refine Fin.cases ?_ (fun l => ?_) c <;> simp [Ar, Az, intVecToReal]
      rw [hmap, ← RingHom.map_det]; rfl
    rw [hcast]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
    obtain ⟨α, hα⟩ := hx_mem
    by_contra hdet_ne
    let coef : Fin (p + 1) → ℝ := Fin.cases (-1) α
    have hcoef_ne : coef ≠ 0 := by
      intro h0; have := congrFun h0 0; simp [coef] at this
    have hmul0 : Ar.mulVec coef = 0 := by
      ext r
      change ∑ c : Fin (p + 1), Ar r c * coef c = 0
      rw [Fin.sum_univ_succ]
      simp only [Ar, coef, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_neg, mul_one]
      have hxr := congrFun hα (K.1 r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxr
      rw [← hxr]
      have hcomm : ∑ l : Fin p, intVecToReal (z l) (K.1 r) * α l =
          ∑ l : Fin p, α l * intVecToReal (z l) (K.1 r) :=
        Finset.sum_congr rfl fun l _ => mul_comm _ _
      linarith
    exact hcoef_ne (by
      have hinv : Ar⁻¹ * Ar = 1 := Matrix.nonsing_inv_mul Ar (isUnit_iff_ne_zero.mpr hdet_ne)
      calc coef = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ).mulVec coef := (Matrix.one_mulVec coef).symm
        _ = (Ar⁻¹ * Ar).mulVec coef := by rw [hinv]
        _ = Ar⁻¹.mulVec (Ar.mulVec coef) := (Matrix.mulVec_mulVec coef Ar⁻¹ Ar).symm
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero])
  have hdet0_Z : Az.det = 0 := Int.cast_eq_zero.mp hdet0
  rw [hdet0_Z, mul_eq_zero] at hdot_eq
  exact hdot_eq.resolve_left (by omega)

/-! ### 3. Compound Dual Matrix, Dual Basis, and Penultimate-Gap Transfer (`1 ≤ p ≤ m - 2`) -/

/-- `(compoundMatrix M)⁻¹ᵀ = compoundMatrix (dualMatrix M)` for invertible `M`. -/
theorem dualMatrix_compoundMatrix {m p : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hdet : M.det ≠ 0) :
    ((compoundMatrix (p := p) M)⁻¹)ᵀ = compoundMatrix (p := p) (dualMatrix M) := by
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hCp : IsUnit (compoundMatrix (p := p) M).det := compoundMatrix_isUnit_det hM
  have hinv_eq : (compoundMatrix (p := p) M)⁻¹ = compoundMatrix (p := p) M⁻¹ := by
    have hmul : compoundMatrix (p := p) M * compoundMatrix (p := p) M⁻¹ = 1 := by
      rw [← compoundMatrix_mul, Matrix.mul_nonsing_inv M hM, compoundMatrix_one]
    calc (compoundMatrix (p := p) M)⁻¹
        = (compoundMatrix (p := p) M)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (compoundMatrix (p := p) M)⁻¹ * (compoundMatrix (p := p) M * compoundMatrix (p := p) M⁻¹) := by
          rw [hmul]
      _ = ((compoundMatrix (p := p) M)⁻¹ * compoundMatrix (p := p) M) * compoundMatrix (p := p) M⁻¹ :=
          (Matrix.mul_assoc _ _ _).symm
      _ = compoundMatrix (p := p) M⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hCp, Matrix.one_mul]
  rw [hinv_eq, ← compoundMatrix_transpose]
  rfl

/-- Cardinality of `ComboIdx m p` is `Nat.choose m p`. -/
lemma card_comboIdx (m p : ℕ) : Fintype.card (ComboIdx m p) = Nat.choose m p := by
  classical
  have h := Fintype.card_congr (show ComboIdx m p ≃ (Finset.univ.powersetCard p : Finset (Finset (Fin m))) from
    { toFun := fun I => ⟨Finset.univ.image I.1, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_univ, Fintype.card_fin]⟩⟩
      invFun := fun s =>
        have hcard : s.1.card = p := (Finset.mem_powersetCard.mp s.2).2
        let e := s.1.orderIsoOfFin hcard
        ⟨fun k => (e k).1, fun _ _ hab => e.strictMono hab⟩
      left_inv := fun I => by
        apply Subtype.ext
        have hcard : (Finset.univ.image I.1).card = p := by
          rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_univ, Fintype.card_fin]
        have h1 := Finset.orderEmbOfFin_unique hcard (s := Finset.univ.image I.1)
          (f := fun k => ((Finset.univ.image I.1).orderIsoOfFin hcard k).1)
          (fun k => ((Finset.univ.image I.1).orderIsoOfFin hcard k).2)
          (fun _ _ hab => ((Finset.univ.image I.1).orderIsoOfFin hcard).strictMono hab)
        have h2 := Finset.orderEmbOfFin_unique hcard (s := Finset.univ.image I.1)
          (f := I.1) (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) I.2
        exact h1.trans h2.symm
      right_inv := fun s => by
        apply Subtype.ext
        have hcard : s.1.card = p := (Finset.mem_powersetCard.mp s.2).2
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩; exact (s.1.orderIsoOfFin hcard k).2
        · intro hx; exact ⟨(s.1.orderIsoOfFin hcard).symm ⟨x, hx⟩, by simp⟩ })
  rw [h, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ p ≤ m - 1`, `m ≤ Nat.choose m p`. -/
lemma le_choose_of_pos_lt {m p : ℕ} (hp : 1 ≤ p) (hpm : p < m) : m ≤ Nat.choose m p := by
  induction m generalizing p with
  | zero => omega
  | succ n ih =>
    by_cases hp1 : p = 1
    · subst hp1; simp
    · by_cases hpn : p = n
      · subst hpn; simp [Nat.choose_succ_self_right]
      · have h1 : n ≤ Nat.choose n (p - 1) := ih (by omega) (by omega)
        have h2 : n ≤ Nat.choose n p := ih (by omega) (by omega)
        have hrec : Nat.choose (n + 1) p = Nat.choose n (p - 1) + Nat.choose n p := by
          cases p with
          | zero => omega
          | succ k => exact Nat.choose_succ_succ n k
        omega

/-- Sum of dual compound exponents vanishes when `∑ c i = 0` and `1 ≤ p`. -/
lemma sum_dual_compound_exponents {m p : ℕ} (hp : 1 ≤ p)
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0) :
    ∑ I : ComboIdx m p, -(∑ k : Fin p, c (I.1 k)) = 0 := by
  classical
  have hsum : ∑ I : ComboIdx m p, ∑ k : Fin p, c (I.1 k) = 0 := by
    calc ∑ I : ComboIdx m p, ∑ k : Fin p, c (I.1 k)
        = ∑ I : ComboIdx m p, ∑ i : Fin m, (if i ∈ Set.range I.1 then c i else 0) := by
          apply Finset.sum_congr rfl; intro I _
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have heq : (Finset.univ.filter fun i : Fin m => i ∈ Set.range I.1) =
              Finset.univ.image I.1 := by ext i; simp
          rw [heq, Finset.sum_image (fun a _ b _ h => I.2.injective h)]
      _ = ∑ i : Fin m, ∑ I : ComboIdx m p, (if i ∈ Set.range I.1 then c i else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin m, (Nat.choose (m - 1) (p - 1) : ℝ) * c i := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            card_comboIdx_containing hp i, nsmul_eq_mul]
      _ = (Nat.choose (m - 1) (p - 1) : ℝ) * ∑ i : Fin m, c i := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hc, mul_zero]
  rw [Finset.sum_neg_distrib, hsum, neg_zero]

/-- Dual adjugate-row basis of a successive-minimum basis `z` of `(M, A)`. -/
private lemma dual_adjugate_basis {m : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    {A : Fin m → ℝ} (hA : ∀ i : Fin m, 0 < A i) (hAprod : ∏ i : Fin m, A i = 1)
    {z : Fin m → Fin m → ℤ}
    (hz_li : LinearIndependent ℝ (fun r => intVecToReal (z r)))
    (hz_bd : ∀ r i : Fin m, |(M.mulVec (intVecToReal (z r))) i| ≤ succMin M A r * A i) :
    ∃ w : Fin m → Fin m → ℤ,
      LinearIndependent ℝ (fun s => intVecToReal (w s)) ∧
      (∃ d : ℤ, d ≠ 0 ∧ ∀ r s : Fin m, dotProduct (z r) (w s) = if r = s then d else 0) ∧
      ∀ s i : Fin m,
        |((dualMatrix M).mulVec (intVecToReal (w s))) i| ≤
          (Nat.factorial (m - 1) : ℝ) * (succMin M A s)⁻¹ * (A i)⁻¹ := by
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let Z : Matrix (Fin m) (Fin m) ℤ := fun i r => z r i
  let Zr : Matrix (Fin m) (Fin m) ℝ := fun i r => intVecToReal (z r) i
  have hZr_det_ne : Zr.det ≠ 0 := by
    intro h0
    obtain ⟨g, hg_ne, hZg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ r : Fin m, g r • intVecToReal (z r) = 0 := by
      ext i
      have := congrFun hZg i
      simpa [Zr, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using this
    exact hg_ne (funext (Fintype.linearIndependent_iff.mp hz_li g hsum))
  have hZ_det_ne : Z.det ≠ 0 := by
    intro h0
    apply hZr_det_ne
    have hmap : Zr = (Int.castRingHom ℝ).mapMatrix Z := by
      ext i r; rfl
    rw [hmap, ← RingHom.map_det, h0, map_zero]
  let w : Fin m → Fin m → ℤ := fun s i => Z.adjugate s i
  let Wr : Matrix (Fin m) (Fin m) ℝ := fun i s => intVecToReal (w s) i
  have hWr_eq : Wr = Zr.adjugateᵀ := by
    have hmap : Zr = (Int.castRingHom ℝ).mapMatrix Z := by
      ext i r; rfl
    ext i s
    change (Z.adjugate s i : ℝ) = Zr.adjugate s i
    rw [hmap]
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_adjugate (Int.castRingHom ℝ) Z |> fun h => congrFun (congrFun h s) i)
  have hdot : ∀ r s : Fin m, dotProduct (z r) (w s) = if r = s then Z.det else 0 := by
    intro r s
    have h := congrFun (congrFun (Matrix.adjugate_mul Z) s) r
    simp only [Matrix.mul_apply] at h
    have hsym : dotProduct (z r) (w s) = ∑ i : Fin m, Z.adjugate s i * Z i r := by
      simp only [dotProduct, w, Z]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsym, h]
    by_cases hrs : r = s <;> simp [hrs, eq_comm]
  have hw_li : LinearIndependent ℝ (fun s => intVecToReal (w s)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have hsum : ∑ t : Fin m, g t * dotProduct (intVecToReal (z s)) (intVecToReal (w t)) = 0 := by
      have : dotProduct (intVecToReal (z s)) (∑ t : Fin m, g t • intVecToReal (w t)) = 0 := by
        rw [hg, dotProduct_zero]
      have hlin : dotProduct (intVecToReal (z s)) (∑ t : Fin m, g t • intVecToReal (w t)) =
          ∑ t : Fin m, g t * dotProduct (intVecToReal (z s)) (intVecToReal (w t)) := by
        rw [dotProduct_sum]
        apply Finset.sum_congr rfl; intro t _
        rw [dotProduct_smul, smul_eq_mul]
      linarith
    have hcast : ∀ t : Fin m,
        dotProduct (intVecToReal (z s)) (intVecToReal (w t)) = ((if s = t then Z.det else 0 : ℤ) : ℝ) := by
      intro t
      have := hdot s t
      have hc : dotProduct (intVecToReal (z s)) (intVecToReal (w t)) = ((dotProduct (z s) (w t) : ℤ) : ℝ) := by
        simp [dotProduct, intVecToReal]
      rw [hc, this]
    simp_rw [hcast] at hsum
    rw [Finset.sum_eq_single s] at hsum
    · simp only [↓reduceIte, mul_eq_zero] at hsum
      exact hsum.resolve_right (Int.cast_ne_zero.mpr hZ_det_ne)
    · intro t _ ht; simp [ht.symm]
    · simp
  refine ⟨w, hw_li, ⟨Z.det, hZ_det_ne, hdot⟩, fun s i => ?_⟩
  let B : Matrix (Fin m) (Fin m) ℝ := M * Zr
  have hB_det : B.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hdet hZr_det_ne
  have hB_inv_eq : (dualMatrix M) * Wr = M.det⁻¹ • B.adjugateᵀ := by
    have hdual_Z : (dualMatrix M) * (Zr⁻¹)ᵀ = (B⁻¹)ᵀ := by
      unfold dualMatrix
      rw [← Matrix.transpose_mul, show Zr⁻¹ * M⁻¹ = (M * Zr)⁻¹ by
        have hZr_u : IsUnit Zr.det := isUnit_iff_ne_zero.mpr hZr_det_ne
        have hB_u : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
        have hmul : B * (Zr⁻¹ * M⁻¹) = 1 := by
          calc (M * Zr) * (Zr⁻¹ * M⁻¹) = M * ((Zr * Zr⁻¹) * M⁻¹) := by simp [Matrix.mul_assoc]
            _ = M * M⁻¹ := by rw [Matrix.mul_nonsing_inv Zr hZr_u, Matrix.one_mul]
            _ = 1 := Matrix.mul_nonsing_inv M hM
        calc Zr⁻¹ * M⁻¹ = 1 * (Zr⁻¹ * M⁻¹) := (Matrix.one_mul _).symm
          _ = (B⁻¹ * B) * (Zr⁻¹ * M⁻¹) := by rw [Matrix.nonsing_inv_mul B hB_u]
          _ = B⁻¹ * (B * (Zr⁻¹ * M⁻¹)) := Matrix.mul_assoc _ _ _
          _ = B⁻¹ := by rw [hmul, Matrix.mul_one]]
    have hZr_inv : Zr⁻¹ = Zr.det⁻¹ • Zr.adjugate := by
      have hZr_u : IsUnit Zr.det := isUnit_iff_ne_zero.mpr hZr_det_ne
      calc Zr⁻¹ = Zr⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = Zr⁻¹ * (Zr * (Zr.det⁻¹ • Zr.adjugate)) := by
            rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hZr_det_ne, one_smul]
        _ = (Zr⁻¹ * Zr) * (Zr.det⁻¹ • Zr.adjugate) := (Matrix.mul_assoc _ _ _).symm
        _ = Zr.det⁻¹ • Zr.adjugate := by rw [Matrix.nonsing_inv_mul Zr hZr_u, Matrix.one_mul]
    have hB_inv : B⁻¹ = B.det⁻¹ • B.adjugate := by
      have hB_u : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
      calc B⁻¹ = B⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = B⁻¹ * (B * (B.det⁻¹ • B.adjugate)) := by
            rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hB_det, one_smul]
        _ = (B⁻¹ * B) * (B.det⁻¹ • B.adjugate) := (Matrix.mul_assoc _ _ _).symm
        _ = B.det⁻¹ • B.adjugate := by rw [Matrix.nonsing_inv_mul B hB_u, Matrix.one_mul]
    rw [hZr_inv, hB_inv, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.mul_smul] at hdual_Z
    have hscale := congrArg (fun X => Zr.det • X) hdual_Z
    simp only [smul_smul, mul_inv_cancel₀ hZr_det_ne, one_smul] at hscale
    rw [hWr_eq, hscale]
    congr 1
    change Zr.det * B.det⁻¹ = M.det⁻¹
    rw [show B.det = M.det * Zr.det from Matrix.det_mul M Zr]
    field_simp [hdet, hZr_det_ne]
  have hval : ((dualMatrix M).mulVec (intVecToReal (w s))) i = M.det⁻¹ * B.adjugate s i := by
    have h := congrFun (congrFun hB_inv_eq i) s
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at h
    exact h
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  rw [hval, abs_mul, abs_inv, habs, inv_one, one_mul, adjugate_apply_eq_cofactor,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Matrix.det_apply]
  have hB_entry : ∀ a b : Fin (n + 1), |B a b| ≤ succMin M A b * A a := fun a b => hz_bd b a
  have hprod_le1 : ∏ r : Fin (n + 1), succMin M A r ≤ 1 := by
    have h := minkowski_second_theorem_parallelepiped (Nat.succ_pos n) M hdet A hA
    rw [habs, hAprod, mul_one] at h; exact h
  have hlam_pos : ∀ r : Fin (n + 1), 0 < succMin M A r := succMin_pos hdet hA
  have hlam_erase : ∏ k : Fin n, succMin M A (s.succAbove k) ≤ (succMin M A s)⁻¹ := by
    have hmul : succMin M A s * ∏ k : Fin n, succMin M A (s.succAbove k) ≤ 1 := by
      have hsp := Fin.prod_univ_succAbove (succMin M A) s
      linarith
    exact (le_inv_comm₀ (Finset.prod_pos fun k _ => hlam_pos _) (hlam_pos s)).mpr
      (by
        rw [inv_eq_one_div, le_div_iff₀ (Finset.prod_pos fun k _ => hlam_pos _)]
        linarith [mul_comm (succMin M A s) (∏ k : Fin n, succMin M A (s.succAbove k))])
  have hA_erase : ∏ k : Fin n, A (i.succAbove k) = (A i)⁻¹ := by
    have hmul : A i * ∏ k : Fin n, A (i.succAbove k) = 1 := by
      have hsp := Fin.prod_univ_succAbove A i
      linarith
    field_simp [(hA i).ne'] at hmul ⊢
    linarith
  calc |∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ∏ k : Fin n, (B.submatrix i.succAbove s.succAbove) (σ k) k|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |Equiv.Perm.sign σ • ∏ k : Fin n, (B.submatrix i.succAbove s.succAbove) (σ k) k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n),
          ∏ k : Fin n, |B (i.succAbove (σ k)) (s.succAbove k)| := by
        apply Finset.sum_congr rfl; intro σ _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
          · simp [h1]
          · simp [hm1]
        rw [hsign, one_mul]; rfl
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
          ∏ k : Fin n, (succMin M A (s.succAbove k) * A (i.succAbove (σ k))) := by
        apply Finset.sum_le_sum; intro σ _
        have haux : ∀ t : Finset (Fin n),
            ∏ k ∈ t, |B (i.succAbove (σ k)) (s.succAbove k)| ≤
            ∏ k ∈ t, (succMin M A (s.succAbove k) * A (i.succAbove (σ k))) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hB_entry _ _) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
              (mul_nonneg (hlam_pos _).le (hA _).le)
        exact haux Finset.univ
    _ = ∑ _σ : Equiv.Perm (Fin n),
          (∏ k : Fin n, succMin M A (s.succAbove k)) * (∏ k : Fin n, A (i.succAbove k)) := by
        apply Finset.sum_congr rfl; intro σ _
        rw [Finset.prod_mul_distrib]
        congr 1
        exact Equiv.prod_comp σ (fun k => A (i.succAbove k))
    _ = (Nat.factorial n : ℝ) *
          ((∏ k : Fin n, succMin M A (s.succAbove k)) * (∏ k : Fin n, A (i.succAbove k))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = (Nat.factorial n : ℝ) * (∏ k : Fin n, succMin M A (s.succAbove k)) * (A i)⁻¹ := by
        rw [hA_erase]; ring
    _ ≤ (Nat.factorial n : ℝ) * (succMin M A s)⁻¹ * (A i)⁻¹ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlam_erase (Nat.cast_nonneg _))
          (inv_pos.mpr (hA i)).le

set_option maxHeartbeats 400000 in
/-- **Step B — Finite Dual Normals for Any Intermediate Gap `k < m - 2` (`p = k + 1`)**:
For fixed `1 ≤ p ≤ m - 2`, there exist a finite set `W_p ⊆ ℤ^m \ {0}` and threshold `Q_p ≥ 2`
such that whenever `Q ≥ Q_p` and `succMin M (Q^c) ⟨p - 1, _⟩ ≤ C_gap * Q ^ (-η) * succMin M (Q^c) ⟨p, _⟩`,
every integer vector `x` lying in the span of the first `p` successive-minimum vectors of `(M, Q^c)`
is orthogonal to some `w ∈ W_p`. -/
theorem finite_normals_of_intermediate_gap {m p : ℕ} (hm : 3 ≤ m)
    (hp : 1 ≤ p) (hpm : p ≤ m - 2)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {C_gap η : ℝ} (hCgap : 1 ≤ C_gap) (hη : 0 < η) :
    ∃ (W : Finset (Fin m → ℤ)) (Q₁ : ℝ),
      2 ≤ Q₁ ∧
      (∀ w ∈ W, w ≠ 0) ∧
      ∀ (Q : ℝ), Q₁ ≤ Q →
        succMin M (fun i => Q ^ (c i)) ⟨p - 1, by omega⟩ ≤
          C_gap * Q ^ (-η) * succMin M (fun i => Q ^ (c i)) ⟨p, by omega⟩ →
        ∃ w ∈ W,
          ∀ (x : Fin m → ℤ),
            (∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| <
              succMin M (fun i => Q ^ (c i)) ⟨p, by omega⟩ * Q ^ (c i)) →
            dotProduct x w = 0 := by
  classical
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let N : ℕ := Nat.choose m p
  have hN_ge_m : m ≤ N := le_choose_of_pos_lt hp (by omega)
  have hN_ge3 : 3 ≤ N := by omega
  let eIdx : ComboIdx m p ≃ Fin N := Fintype.equivFinOfCardEq (card_comboIdx m p)
  let Mp : Matrix (ComboIdx m p) (ComboIdx m p) ℝ := compoundMatrix (p := p) M
  let Mp_star : Matrix (ComboIdx m p) (ComboIdx m p) ℝ := compoundMatrix (p := p) (dualMatrix M)
  have hMp_dual : (Mp⁻¹)ᵀ = Mp_star := dualMatrix_compoundMatrix hdet
  let Mstar : Matrix (Fin N) (Fin N) ℝ := Matrix.reindex eIdx eIdx Mp_star
  have hMp_abs : |Mp.det| = 1 := abs_det_compoundMatrix_eq_one hp M habs
  have hMstar_abs : |Mstar.det| = 1 := by
    have h1 : Mstar.det = Mp_star.det := Matrix.det_reindex_self eIdx Mp_star
    have hmul : (Mp * Mp⁻¹).det = 1 := by
      rw [Matrix.mul_nonsing_inv Mp (compoundMatrix_isUnit_det hM), Matrix.det_one]
    rw [Matrix.det_mul] at hmul
    have habs_inv : |Mp⁻¹.det| = 1 := by
      have : |Mp.det| * |Mp⁻¹.det| = 1 := by rw [← abs_mul, hmul, abs_one]
      rw [hMp_abs, one_mul] at this; exact this
    rw [h1, ← hMp_dual, Matrix.det_transpose, habs_inv]
  have hdual_alg : ∀ i j : Fin m, IsAlgebraic ℚ (dualMatrix M i j) := fun i j =>
    isAlgebraic_inv_matrix hdet hM_alg j i
  have hMstar_alg : ∀ a b : Fin N, IsAlgebraic ℚ (Mstar a b) := fun a b =>
    compoundMatrix_preserves_algebraic hdual_alg (eIdx.symm a) (eIdx.symm b)
  let cstar : Fin N → ℝ := fun a => -(∑ k : Fin p, c ((eIdx.symm a).1 k))
  have hcstar_sum : ∑ a : Fin N, cstar a = 0 := by
    change ∑ a : Fin N, -(∑ k : Fin p, c ((eIdx.symm a).1 k)) = 0
    rw [Equiv.sum_comp eIdx.symm (fun I : ComboIdx m p => -(∑ k : Fin p, c (I.1 k)))]
    exact sum_dual_compound_exponents hp hc
  let Cp : ℝ := (Nat.factorial p : ℝ) * (Nat.factorial (m - 1) : ℝ) ^ p
  let C_gap' : ℝ := (N : ℝ) * (Nat.factorial p : ℝ) * Cp * C_gap
  have hCp_ge1 : 1 ≤ Cp := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
    have h2 : (1 : ℝ) ≤ (Nat.factorial (m - 1) : ℝ) ^ p :=
      one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (m - 1))
    nlinarith
  have hCgap'_ge1 : 1 ≤ C_gap' := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hfp1 : (1 : ℝ) ≤ (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
    have : 1 ≤ (N : ℝ) * (Nat.factorial p : ℝ) := by nlinarith
    have : 1 ≤ (N : ℝ) * (Nat.factorial p : ℝ) * Cp := by nlinarith
    nlinarith
  obtain ⟨F_p, Q_F, hQF_ge2, hF_ne, hF_mem⟩ :=
    finite_penultimate_normal_of_gap hN_ge3 hMstar_abs hMstar_alg hcstar_sum hCgap'_ge1 hη
  -- For each `V ∈ F_p`, extract an explicit nonzero normal `w_V ∈ ℤ^m \ {0}` via Laplace expansion.
  have hnorm_of_V : ∀ V : Fin N → ℤ, V ∈ F_p →
      ∃ w : Fin m → ℤ, w ≠ 0 ∧
        ∀ (z : Fin p → Fin m → ℤ) (g : ℕ), 1 ≤ g →
          (∀ I : ComboIdx m p, wedgeVec z I = (g : ℤ) * V (eIdx I)) →
          ∀ (x : Fin m → ℤ),
            intVecToReal x ∈ Submodule.span ℝ (Set.range fun l : Fin p => intVecToReal (z l)) →
            dotProduct x w = 0 := by
    intro V hV
    have hV_comp_ne : (fun I : ComboIdx m p => V (eIdx I)) ≠ 0 := by
      intro h0
      apply hF_ne V hV
      ext a
      have := congrFun h0 (eIdx.symm a)
      simpa using this
    exact exists_normal_of_wedge_vec (by omega : p < m) hV_comp_ne
  let w_of : ∀ V : Fin N → ℤ, V ∈ F_p → Fin m → ℤ := fun V hV => (hnorm_of_V V hV).choose
  let W : Finset (Fin m → ℤ) := F_p.attach.image fun ⟨V, hV⟩ => w_of V hV
  let K_orth : ℝ := davenportConst N * C_gap' + 1
  have hKorth_ge1 : 1 ≤ K_orth := by
    have : 1 ≤ davenportConst N := davenportConst_ge_one N
    linarith [mul_nonneg (show 0 ≤ davenportConst N by linarith) (show 0 ≤ C_gap' by linarith)]
  let Q₁ : ℝ := max Q_F (K_orth ^ (1 / η))
  refine ⟨W, Q₁, le_trans hQF_ge2 (le_max_left _ _), ?_, ?_⟩
  · intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨⟨V, hV⟩, _, rfl⟩ := hw
    exact (hnorm_of_V V hV).choose_spec.1
  · intro Q hQ hgap
    have hQ_ge_QF : Q_F ≤ Q := (le_max_left _ _).trans hQ
    have hQ_ge_K : K_orth ^ (1 / η) ≤ Q := (le_max_right _ _).trans hQ
    have hQ_ge2 : 2 ≤ Q := hQF_ge2.trans hQ_ge_QF
    have hQ_pos : 0 < Q := by linarith
    let A : Fin m → ℝ := fun i => Q ^ (c i)
    have hA_pos : ∀ i : Fin m, 0 < A i := fun i => Real.rpow_pos_of_pos hQ_pos _
    have hA_prod : ∏ i : Fin m, A i = 1 := by
      change ∏ i : Fin m, Q ^ (c i) = 1
      rw [← Real.rpow_sum_of_pos hQ_pos, hc, Real.rpow_zero]
    let Astar : Fin N → ℝ := fun a => Q ^ (cstar a)
    have hAstar_eq : ∀ I : ComboIdx m p, Astar (eIdx I) = (compoundBounds A I)⁻¹ := fun I => by
      change Q ^ (-(∑ k : Fin p, c ((eIdx.symm (eIdx I)).1 k))) = (∏ k : Fin p, Q ^ (c (I.1 k)))⁻¹
      rw [Equiv.symm_apply_apply, Real.rpow_neg hQ_pos.le, Real.rpow_sum_of_pos hQ_pos]
    have hAstar_pos : ∀ a : Fin N, 0 < Astar a := fun a => Real.rpow_pos_of_pos hQ_pos _
    let lam : Fin m → ℝ := succMin M A
    have hlam_pos : ∀ r : Fin m, 0 < lam r := succMin_pos hdet hA_pos
    have hlam_mono : ∀ {a b : Fin m}, a ≤ b → lam a ≤ lam b := fun h => succMin_mono M hA_pos h
    -- Extract successive-minimum basis `z` of `(M, A)` and its dual adjugate basis `w_dual`
    obtain ⟨z, hz_li, hz_bd⟩ := exists_succMin_basis hdet hA_pos
    obtain ⟨w_dual, hw_li, ⟨d_Z, hdZ_ne, hdot_zw⟩, hw_bd⟩ :=
      dual_adjugate_basis (by omega : 2 ≤ m) habs hA_pos hA_prod hz_li hz_bd
    -- First `p` vectors `z_0, ..., z_{p-1}` and their wedge product `v₀_comp`
    let ι₀ : Fin p → Fin m := fun k => ⟨k.1, by omega⟩
    let z₀ : Fin p → Fin m → ℤ := fun k => z (ι₀ k)
    let I₀ : ComboIdx m p := ⟨ι₀, fun _ _ h => h⟩
    let v₀_comp : ComboIdx m p → ℤ := wedgeVec z₀
    have hz₀_li : LinearIndependent ℝ (fun k : Fin p => intVecToReal (z₀ k)) :=
      hz_li.comp ι₀ (fun _ _ h => Fin.ext (by simpa [ι₀] using congrArg Fin.val h))
    have hv₀_comp_ne : v₀_comp ≠ 0 := by
      intro h0
      apply (wedgeVec_ne_zero_iff_linearIndependent_real z₀).mpr hz₀_li
      ext I
      have hcast : ((v₀_comp I : ℤ) : ℝ) = wedgeVec (fun k => intVecToReal (z₀ k)) I := by
        unfold v₀_comp wedgeVec; rw [Int.cast_det]; congr 1
      rw [← hcast, congrFun h0 I, Pi.zero_apply, Int.cast_zero]; rfl
    let v₀_N : Fin N → ℤ := fun a => v₀_comp (eIdx.symm a)
    have hv₀_N_ne : v₀_N ≠ 0 := by
      intro h0; apply hv₀_comp_ne; ext I; simpa [v₀_N] using congrFun h0 (eIdx I)
    -- Upper bound on `M_p *ᵥ v₀_comp`
    let P_p : ℝ := ∏ k : Fin p, lam (ι₀ k)
    have hPp_pos : 0 < P_p := Finset.prod_pos fun k _ => hlam_pos _
    have hv₀_Mp_bd : ∀ I : ComboIdx m p,
        |(Mp.mulVec (fun J => (v₀_comp J : ℝ))) I| ≤
          (Nat.factorial p : ℝ) * P_p * compoundBounds A I := by
      intro I
      have heq_x : (fun J => (v₀_comp J : ℝ)) = wedgeVec (fun k j => (z₀ k j : ℝ)) := by
        ext J; unfold v₀_comp wedgeVec; rw [Int.cast_det]; congr 1
      rw [heq_x]
      exact compound_wedgeVec_bound M A (fun i => (hA_pos i).le)
        (fun k => lam (ι₀ k)) (fun k => (hlam_pos _).le) z₀ (fun k i => hz_bd (ι₀ k) i) I
    -- Lower bound on any `y : Fin N → ℤ` with `dotProduct y v₀_N ≠ 0`
    have hdot_lower : ∀ y : Fin N → ℤ, dotProduct y v₀_N ≠ 0 →
        ∃ a : Fin N, ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ ≤
          |(Mstar.mulVec (intVecToReal y)) a| / Astar a := by
      intro y hy_ne
      by_contra hall
      push Not at hall
      let yr : ComboIdx m p → ℝ := fun J => (y (eIdx J) : ℝ)
      have hdot_eq : dotProduct (fun J => (v₀_comp J : ℝ)) yr = ((dotProduct y v₀_N : ℤ) : ℝ) := by
        simp only [dotProduct, yr, v₀_N, Int.cast_sum, Int.cast_mul]
        rw [← Equiv.sum_comp eIdx]
        exact Finset.sum_congr rfl fun J _ => by simp [mul_comm]
      have hdot_pair : dotProduct (Mp.mulVec (fun J => (v₀_comp J : ℝ))) (Mp_star.mulVec yr) =
          dotProduct (fun J => (v₀_comp J : ℝ)) yr := by
        let v : ComboIdx m p → ℝ := fun J => (v₀_comp J : ℝ)
        rw [← hMp_dual]
        calc dotProduct (Mp.mulVec v) ((Mp⁻¹)ᵀ.mulVec yr)
            = dotProduct (Mpᵀ.mulVec ((Mp⁻¹)ᵀ.mulVec yr)) v := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = dotProduct ((Mp⁻¹ * Mp)ᵀ.mulVec yr) v := by
                rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
          _ = dotProduct v yr := by
                rw [Matrix.nonsing_inv_mul Mp (compoundMatrix_isUnit_det hM),
                  Matrix.transpose_one, Matrix.one_mulVec, dotProduct_comm]
      have hlt1 : |((dotProduct y v₀_N : ℤ) : ℝ)| < 1 := by
        rw [← hdot_eq, ← hdot_pair]
        calc |∑ I : ComboIdx m p,
                (Mp.mulVec (fun J => (v₀_comp J : ℝ))) I * (Mp_star.mulVec yr) I|
            ≤ ∑ I : ComboIdx m p,
                |(Mp.mulVec (fun J => (v₀_comp J : ℝ))) I| * |(Mp_star.mulVec yr) I| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun I _ => abs_mul _ _
          _ < ∑ _I : ComboIdx m p, (N : ℝ)⁻¹ := by
              refine Finset.sum_lt_sum_of_nonempty ?_ fun I _ => ?_
              · exact ⟨I₀, Finset.mem_univ _⟩
              · have hMy : (Mp_star.mulVec yr) I = (Mstar.mulVec (intVecToReal y)) (eIdx I) := by
                  unfold Matrix.mulVec dotProduct Mstar yr intVecToReal
                  rw [← Equiv.sum_comp eIdx]
                  exact Finset.sum_congr rfl fun J _ => by simp [Matrix.reindex_apply]
                have hltI := hall (eIdx I)
                rw [hAstar_eq I, div_inv_eq_mul] at hltI
                have hmul_lt : |(Mstar.mulVec (intVecToReal y)) (eIdx I)| * compoundBounds A I <
                    ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ := hltI
                have hbdI := hv₀_Mp_bd I
                calc |(Mp.mulVec (fun J => (v₀_comp J : ℝ))) I| * |(Mp_star.mulVec yr) I|
                    ≤ ((Nat.factorial p : ℝ) * P_p * compoundBounds A I) *
                        |(Mstar.mulVec (intVecToReal y)) (eIdx I)| := by
                      rw [hMy]
                      exact mul_le_mul_of_nonneg_right hbdI (abs_nonneg _)
                  _ = ((Nat.factorial p : ℝ) * P_p) *
                        (|(Mstar.mulVec (intVecToReal y)) (eIdx I)| * compoundBounds A I) := by ring
                  _ < ((Nat.factorial p : ℝ) * P_p) *
                        ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ :=
                      mul_lt_mul_of_pos_left hmul_lt (by positivity)
                  _ = (N : ℝ)⁻¹ := by
                      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                      have hfp_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos p).ne'
                      field_simp [hN_ne, hfp_ne, hPp_pos.ne']
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, card_comboIdx, nsmul_eq_mul]
              exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
      have hge1 : (1 : ℝ) ≤ |((dotProduct y v₀_N : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hy_ne
      linarith
    -- Construct the `N` linearly independent dual wedge vectors `u_J = wedgeVec (w_dual ∘ J.1)`
    let u_comp : ComboIdx m p → ComboIdx m p → ℤ := fun J => wedgeVec (fun k => w_dual (J.1 k))
    let u_N : ComboIdx m p → Fin N → ℤ := fun J a => u_comp J (eIdx.symm a)
    have hu_li_all : LinearIndependent ℝ (fun J : ComboIdx m p => fun a : Fin N => (u_N J a : ℝ)) := by
      let Wmat : Matrix (Fin m) (Fin m) ℝ := fun i s => intVecToReal (w_dual s) i
      have hW_det_ne : Wmat.det ≠ 0 := by
        intro h0
        obtain ⟨g, hg_ne, hWg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hsum : ∑ s : Fin m, g s • intVecToReal (w_dual s) = 0 := by
          ext i
          have := congrFun hWg i
          simpa [Wmat, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            mul_comm] using this
        exact hg_ne (funext (Fintype.linearIndependent_iff.mp hw_li g hsum))
      have hCW_det_ne : (compoundMatrix (p := p) Wmat).det ≠ 0 := by
        rw [det_compoundMatrix_eq_det_pow hp Wmat hW_det_ne]
        exact pow_ne_zero _ hW_det_ne
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul0 : (compoundMatrix (p := p) Wmat).mulVec g = 0 := by
        ext I
        have hI := congrFun hg (eIdx I)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hI ⊢
        calc ∑ J : ComboIdx m p, compoundMatrix (p := p) Wmat I J * g J
            = ∑ J : ComboIdx m p, g J * (u_comp J I : ℝ) := by
              apply Finset.sum_congr rfl; intro J _
              have hentry : (u_comp J I : ℝ) = compoundMatrix (p := p) Wmat I J := by
                unfold u_comp wedgeVec compoundMatrix
                rw [Int.cast_det]; congr 1
              rw [hentry, mul_comm]
          _ = 0 := by simpa [u_N] using hI
      have hg0 : g = 0 := by
        have hinv : (compoundMatrix (p := p) Wmat)⁻¹ * (compoundMatrix (p := p) Wmat) = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCW_det_ne)
        calc g = (1 : Matrix (ComboIdx m p) (ComboIdx m p) ℝ).mulVec g := (Matrix.one_mulVec g).symm
          _ = ((compoundMatrix (p := p) Wmat)⁻¹ * (compoundMatrix (p := p) Wmat)).mulVec g := by
              rw [hinv]
          _ = (compoundMatrix (p := p) Wmat)⁻¹.mulVec ((compoundMatrix (p := p) Wmat).mulVec g) :=
              (Matrix.mulVec_mulVec g _ _).symm
          _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
      intro J; exact congrFun hg0 J
    -- Upper bound on `Mstar *ᵥ u_N J` for every `J ≠ I₀`
    let B_pen : ℝ := Cp * (lam ⟨p - 1, by omega⟩ / lam ⟨p, by omega⟩) * P_p⁻¹
    have hBpen_pos : 0 < B_pen := by
      have : 0 < Cp := by linarith
      exact mul_pos (mul_pos this (div_pos (hlam_pos _) (hlam_pos _))) (inv_pos.mpr hPp_pos)
    have hu_bd : ∀ J : ComboIdx m p, J ≠ I₀ →
        ∀ a : Fin N, |(Mstar.mulVec (intVecToReal (u_N J))) a| ≤ B_pen * Astar a := by
      intro J hJ_ne a
      let I := eIdx.symm a
      have hMy_eq : (Mstar.mulVec (intVecToReal (u_N J))) a =
          (Mp_star.mulVec (wedgeVec (fun k j => (w_dual (J.1 k) j : ℝ)))) I := by
        unfold Matrix.mulVec dotProduct Mstar intVecToReal u_N u_comp
        rw [← Equiv.sum_comp eIdx.symm]
        exact Finset.sum_congr rfl fun K _ => by
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, I]
          congr 1; unfold wedgeVec; rw [Int.cast_det]; congr 1
      rw [hMy_eq, show Astar a = (compoundBounds A I)⁻¹ by
        have := hAstar_eq I; simpa [I] using this]
      have hbd_raw := compound_wedgeVec_bound (dualMatrix M) (fun i => (A i)⁻¹)
        (fun i => (inv_pos.mpr (hA_pos i)).le)
        (fun k => (Nat.factorial (m - 1) : ℝ) * (lam (J.1 k))⁻¹)
        (fun k => mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr (hlam_pos _)).le)
        (fun k => w_dual (J.1 k)) (fun k i => hw_bd (J.1 k) i) I
      have hcb_inv : compoundBounds (fun i => (A i)⁻¹) I = (compoundBounds A I)⁻¹ := by
        unfold compoundBounds; rw [Finset.prod_inv_distrib]
      rw [hcb_inv] at hbd_raw
      -- Show `∏ k, (lam (J.1 k))⁻¹ ≤ (lam (p-1) / lam p) * P_p⁻¹` for `J ≠ I₀`
      have hprod_J : ∏ k : Fin p, (lam (J.1 k))⁻¹ ≤
          (lam ⟨p - 1, by omega⟩ / lam ⟨p, by omega⟩) * P_p⁻¹ := by
        have hex_ge : ∃ k : Fin p, p ≤ (J.1 k).1 := by
          by_contra hall; push Not at hall
          have hsub : Finset.univ.image J.1 ⊆ Finset.univ.image I₀.1 := by
            intro x hx
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_image.mpr ⟨⟨(J.1 k).1, hall k⟩, Finset.mem_univ _, rfl⟩
          have hcard_eq : (Finset.univ.image J.1).card = (Finset.univ.image I₀.1).card := by
            rw [Finset.card_image_of_injective _ J.2.injective,
              Finset.card_image_of_injective _ I₀.2.injective]
          have himg := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
          have hcard_p : (Finset.univ.image I₀.1).card = p := by
            rw [Finset.card_image_of_injective _ I₀.2.injective, Finset.card_univ, Fintype.card_fin]
          have h1 := Finset.orderEmbOfFin_unique hcard_p (s := Finset.univ.image I₀.1)
            (f := J.1) (fun k => himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) J.2
          have h2 := Finset.orderEmbOfFin_unique hcard_p (s := Finset.univ.image I₀.1)
            (f := I₀.1) (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) I₀.2
          exact hJ_ne (Subtype.ext (h1.trans h2.symm))
        obtain ⟨k_hi, hk_hi⟩ := hex_ge
        have hstep : ∀ k : Fin p, lam (ι₀ k) ≤ lam (J.1 k) := fun k => by
          have hk_le : k.1 ≤ (J.1 k).1 := by
            have hnat : ∀ t : ℕ, (ht : t < p) → t ≤ (J.1 ⟨t, ht⟩).1 := fun t => by
              induction t with
              | zero => intro _; exact Nat.zero_le _
              | succ t ih =>
                intro ht
                have hlt : (J.1 ⟨t, by omega⟩).1 < (J.1 ⟨t + 1, ht⟩).1 :=
                  J.2 (show (⟨t, by omega⟩ : Fin p) < ⟨t + 1, ht⟩ by change t < t + 1; omega)
                have := ih (by omega); omega
            exact hnat k.1 k.2
          exact hlam_mono (show ι₀ k ≤ J.1 k from hk_le)
        have hlast_J : lam ⟨p, by omega⟩ ≤ lam (J.1 ⟨p - 1, by omega⟩) := by
          have hle : J.1 k_hi ≤ J.1 ⟨p - 1, by omega⟩ := J.2.monotone (show k_hi ≤ ⟨p - 1, by omega⟩ by
            change k_hi.1 ≤ p - 1; omega)
          exact (hlam_mono (show (⟨p, by omega⟩ : Fin m) ≤ J.1 k_hi from hk_hi)).trans (hlam_mono hle)
        have hprod_ge : (lam ⟨p, by omega⟩ / lam ⟨p - 1, by omega⟩) * P_p ≤
            ∏ k : Fin p, lam (J.1 k) := by
          let lastp : Fin p := ⟨p - 1, by omega⟩
          have hPp_split : P_p = lam ⟨p - 1, by omega⟩ * ∏ k ∈ Finset.univ.erase lastp, lam (ι₀ k) :=
            (Finset.mul_prod_erase Finset.univ (fun k => lam (ι₀ k)) (Finset.mem_univ lastp)).symm
          have hJ_split : ∏ k : Fin p, lam (J.1 k) =
              lam (J.1 lastp) * ∏ k ∈ Finset.univ.erase lastp, lam (J.1 k) :=
            (Finset.mul_prod_erase Finset.univ (fun k => lam (J.1 k)) (Finset.mem_univ lastp)).symm
          rw [hPp_split, hJ_split]
          have hcancel : lam ⟨p, by omega⟩ / lam ⟨p - 1, by omega⟩ *
              (lam ⟨p - 1, by omega⟩ * ∏ k ∈ Finset.univ.erase lastp, lam (ι₀ k)) =
            lam ⟨p, by omega⟩ * ∏ k ∈ Finset.univ.erase lastp, lam (ι₀ k) := by
            field_simp [(hlam_pos ⟨p - 1, by omega⟩).ne']
          rw [hcancel]
          refine mul_le_mul hlast_J ?_ (Finset.prod_nonneg fun k _ => (hlam_pos _).le)
            (hlam_pos _).le
          have haux : ∀ s : Finset (Fin p),
              ∏ k ∈ s, lam (ι₀ k) ≤ ∏ k ∈ s, lam (J.1 k) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hstep a) ih (Finset.prod_nonneg fun _ _ => (hlam_pos _).le)
                (hlam_pos _).le
          exact haux _
        rw [Finset.prod_inv_distrib]
        have hpos_rhs : 0 < (lam ⟨p, by omega⟩ / lam ⟨p - 1, by omega⟩) * P_p :=
          mul_pos (div_pos (hlam_pos _) (hlam_pos _)) hPp_pos
        calc (∏ k : Fin p, lam (J.1 k))⁻¹
            ≤ ((lam ⟨p, by omega⟩ / lam ⟨p - 1, by omega⟩) * P_p)⁻¹ :=
              inv_anti₀ hpos_rhs hprod_ge
          _ = (lam ⟨p - 1, by omega⟩ / lam ⟨p, by omega⟩) * P_p⁻¹ := by
              field_simp [(hlam_pos ⟨p - 1, by omega⟩).ne', (hlam_pos ⟨p, by omega⟩).ne', hPp_pos.ne']
      refine hbd_raw.trans (mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr (compoundBounds_pos hA_pos I)).le)
      have hprod_fact : ∏ k : Fin p, (Nat.factorial (m - 1) : ℝ) * (lam (J.1 k))⁻¹ =
          (Nat.factorial (m - 1) : ℝ) ^ p * ∏ k : Fin p, (lam (J.1 k))⁻¹ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_fact]
      calc (Nat.factorial p : ℝ) * ((Nat.factorial (m - 1) : ℝ) ^ p * ∏ k : Fin p, (lam (J.1 k))⁻¹)
          = Cp * ∏ k : Fin p, (lam (J.1 k))⁻¹ := by ring
        _ ≤ Cp * ((lam ⟨p - 1, by omega⟩ / lam ⟨p, by omega⟩) * P_p⁻¹) :=
            mul_le_mul_of_nonneg_left hprod_J (by linarith)
        _ = B_pen := by ring
    -- Deduce `succMin Mstar Astar ⟨N - 2, _⟩ ≤ B_pen`
    have hμ_pen_le : succMin Mstar Astar ⟨N - 2, by omega⟩ ≤ B_pen := by
      let S_erase : Finset (ComboIdx m p) := Finset.univ.erase I₀
      have hcard_er : S_erase.card = (N - 2) + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ I₀), Finset.card_univ, card_comboIdx]; omega
      let eEr : Fin ((N - 2) + 1) ≃ S_erase := (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, hcard_er])).symm
      refine csInf_le ⟨0, fun l hl => hl.1.le⟩ ⟨hBpen_pos, ?_⟩
      refine ⟨fun k => u_N (eEr k).1, ?_, fun k a => ?_⟩
      · exact hu_li_all.comp (fun k : Fin ((N - 2) + 1) => (eEr k).1)
          (fun a b h => eEr.injective (Subtype.ext h))
      · have hne : (eEr k).1 ≠ I₀ := (Finset.mem_erase.mp (eEr k).2).1
        exact hu_bd (eEr k).1 hne a
    -- Deduce `succMin Mstar Astar ⟨N - 1, _⟩ ≥ (N * p! * P_p)⁻¹`
    have hμ_last_ge : ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ ≤
        succMin Mstar Astar ⟨N - 1, by omega⟩ := by
      have hMstar_det : Mstar.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hMstar_abs; norm_num at hMstar_abs
      refine le_csInf (succMin_set_nonempty Mstar hAstar_pos ⟨N - 1, by omega⟩) ?_
      rintro l ⟨_, y, hy_li, hy_bd⟩
      have hex_y : ∃ j : Fin ((N - 1) + 1), dotProduct (y j) v₀_N ≠ 0 := by
        by_contra hall; push Not at hall
        have hspan_le : Submodule.span ℝ (Set.range fun j => intVecToReal (y j)) ≤
            LinearMap.ker (
              { toFun := fun z => dotProduct z (intVecToReal v₀_N)
                map_add' := fun a b => by simp [dotProduct, add_mul, Finset.sum_add_distrib]
                map_smul' := fun r a => by simp [dotProduct, mul_assoc, Finset.mul_sum] } :
              (Fin N → ℝ) →ₗ[ℝ] ℝ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨j, rfl⟩
          change dotProduct (intVecToReal (y j)) (intVecToReal v₀_N) = 0
          have : ((dotProduct (y j) v₀_N : ℤ) : ℝ) = 0 := by exact_mod_cast hall j
          simpa [dotProduct, intVecToReal] using this
        have hdim_span : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => intVecToReal (y j))) = N := by
          rw [finrank_span_eq_card (R := ℝ) hy_li, Fintype.card_fin]
          exact Nat.sub_add_cancel (show 1 ≤ N by omega)
        have htop : Submodule.span ℝ (Set.range fun j => intVecToReal (y j)) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [hdim_span, Module.finrank_fin_fun])
        have hzero_v0 : ∀ a : Fin N, v₀_N a = 0 := fun a => by
          have hk := hspan_le (show (Pi.single a (1 : ℝ) : Fin N → ℝ) ∈
              Submodule.span ℝ (Set.range fun j => intVecToReal (y j)) by rw [htop]; trivial)
          change dotProduct (Pi.single a (1 : ℝ)) (intVecToReal v₀_N) = 0 at hk
          simp [dotProduct, Pi.single_apply, intVecToReal] at hk
          exact Int.cast_eq_zero.mp hk
        exact hv₀_N_ne (funext hzero_v0)
      obtain ⟨j0, hj0⟩ := hex_y
      obtain ⟨a0, ha0⟩ := hdot_lower (y j0) hj0
      have hdiv_le : |(Mstar.mulVec (intVecToReal (y j0))) a0| / Astar a0 ≤ l :=
        (div_le_iff₀ (hAstar_pos a0)).mpr (hy_bd j0 a0)
      exact ha0.trans hdiv_le
    -- Deduce the penultimate gap on `Mstar`!
    have hgap_star : succMin Mstar Astar ⟨N - 2, by omega⟩ ≤
        C_gap' * Q ^ (-η) * succMin Mstar Astar ⟨N - 1, by omega⟩ := by
      have hrat : lam ⟨p - 1, by omega⟩ / lam ⟨p, by omega⟩ ≤ C_gap * Q ^ (-η) :=
        (div_le_iff₀ (hlam_pos _)).mpr hgap
      calc succMin Mstar Astar ⟨N - 2, by omega⟩
          ≤ B_pen := hμ_pen_le
        _ ≤ Cp * (C_gap * Q ^ (-η)) * P_p⁻¹ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrat (by linarith)) (inv_pos.mpr hPp_pos).le
        _ = C_gap' * Q ^ (-η) * ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ := by
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hfp_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos p).ne'
            dsimp only [C_gap']
            field_simp [hN_ne, hfp_ne, hPp_pos.ne']
        _ ≤ C_gap' * Q ^ (-η) * succMin Mstar Astar ⟨N - 1, by omega⟩ :=
            mul_le_mul_of_nonneg_left hμ_last_ge (by positivity)
    -- Extract primitive `V₀` proportional to `v₀_N` and prove `V₀ ∈ F_p`
    obtain ⟨g, V₀, hg_ge1, hV₀_ne, hv₀_eq, hV₀_prim, hV₀_iff⟩ := exists_primitive_int_vec hv₀_N_ne
    have hV₀_orth : ∀ y : Fin N → ℤ,
        (∀ a : Fin N, |(Mstar.mulVec (intVecToReal y)) a| ≤
          davenportConst N * succMin Mstar Astar ⟨N - 2, by omega⟩ * Astar a) →
        dotProduct y V₀ = 0 := by
      intro y hy
      rw [hV₀_iff y]
      by_contra hne
      obtain ⟨a0, ha0⟩ := hdot_lower y hne
      have hK_le : K_orth ≤ Q ^ η := by
        have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hQ_ge_K hη.le
        rw [← Real.rpow_mul (by linarith), show (1 / η) * η = 1 by field_simp [hη.ne'],
          Real.rpow_one] at hr
        exact hr
      have hsmall_lt : davenportConst N * succMin Mstar Astar ⟨N - 2, by omega⟩ <
          ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ := by
        have hrat : lam ⟨p - 1, by omega⟩ / lam ⟨p, by omega⟩ ≤ C_gap * Q ^ (-η) :=
          (div_le_iff₀ (hlam_pos _)).mpr hgap
        have h1 : davenportConst N * succMin Mstar Astar ⟨N - 2, by omega⟩ ≤
            (davenportConst N * C_gap' * Q ^ (-η)) * ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ := by
          calc davenportConst N * succMin Mstar Astar ⟨N - 2, by omega⟩
              ≤ davenportConst N * B_pen := mul_le_mul_of_nonneg_left hμ_pen_le (by linarith [davenportConst_ge_one N])
            _ ≤ davenportConst N * (Cp * (C_gap * Q ^ (-η)) * P_p⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by linarith))
                    (inv_pos.mpr hPp_pos).le)
                  (by linarith [davenportConst_ge_one N])
            _ = (davenportConst N * C_gap' * Q ^ (-η)) *
                  ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ := by
                have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hfp_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos p).ne'
                dsimp only [C_gap']
                field_simp [hN_ne, hfp_ne, hPp_pos.ne']
        have hlt_one : davenportConst N * C_gap' * Q ^ (-η) < 1 := by
          rw [Real.rpow_neg hQ_pos.le η, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hQ_pos η), one_mul]
          linarith
        calc davenportConst N * succMin Mstar Astar ⟨N - 2, by omega⟩
            ≤ (davenportConst N * C_gap' * Q ^ (-η)) * ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ := h1
          _ < 1 * ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ :=
              mul_lt_mul_of_pos_right hlt_one (by positivity)
          _ = ((N : ℝ) * (Nat.factorial p : ℝ) * P_p)⁻¹ := one_mul _
      have hdiv_le : |(Mstar.mulVec (intVecToReal y)) a0| / Astar a0 ≤
          davenportConst N * succMin Mstar Astar ⟨N - 2, by omega⟩ :=
        (div_le_iff₀ (hAstar_pos a0)).mpr (hy a0)
      linarith
    have hV₀_in_Fp : V₀ ∈ F_p := hF_mem Q hQ_ge_QF hgap_star V₀ hV₀_ne hV₀_prim hV₀_orth
    have hw_in_W : w_of V₀ hV₀_in_Fp ∈ W := by
      rw [Finset.mem_image]
      exact ⟨⟨V₀, hV₀_in_Fp⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨w_of V₀ hV₀_in_Fp, hw_in_W, fun x hx_lt => ?_⟩
    -- Show `x ∈ span ℝ {z_0, ..., z_{p-1}}` since `|(M *ᵥ x) i| < lam p * A i`
    have hx_mem : intVecToReal x ∈ Submodule.span ℝ (Set.range fun l : Fin p => intVecToReal (z₀ l)) := by
      by_contra hnot
      let v : Fin (p + 1) → (Fin m → ℤ) := Fin.snoc z₀ x
      have hv_li : LinearIndependent ℝ (fun j : Fin (p + 1) => intVecToReal (v j)) := by
        rw [Fintype.linearIndependent_iff]
        intro α hα
        rw [Fin.sum_univ_castSucc] at hα
        have hlast0 : α (Fin.last p) = 0 := by
          by_contra hne
          have hsnoc : intVecToReal (v (Fin.last p)) = intVecToReal x := by simp [v]
          have hcast : ∀ i : Fin p, v (Fin.castSucc i) = z₀ i := fun i => by simp [v]
          rw [hsnoc] at hα; simp_rw [hcast] at hα
          have hx_eq : intVecToReal x =
              -(α (Fin.last p))⁻¹ • ∑ i : Fin p, α (Fin.castSucc i) • intVecToReal (z₀ i) := by
            have h1 : α (Fin.last p) • intVecToReal x =
                -∑ i : Fin p, α (Fin.castSucc i) • intVecToReal (z₀ i) :=
              eq_neg_of_add_eq_zero_right hα
            have h2 := congrArg (fun y => (α (Fin.last p))⁻¹ • y) h1
            simp [smul_smul, hne] at h2
            simpa [neg_smul] using h2
          apply hnot; rw [hx_eq]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        rw [hlast0, zero_smul, add_zero] at hα
        have hcast : ∀ i : Fin p, v (Fin.castSucc i) = z₀ i := fun i => by simp [v]
        simp_rw [hcast] at hα
        have hinit := Fintype.linearIndependent_iff.mp hz₀_li (fun i => α (Fin.castSucc i)) hα
        exact Fin.lastCases hlast0 hinit
      have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let B_x : ℝ := max (lam ⟨p - 1, by omega⟩) (Finset.univ.sup' hm_ne
        fun i : Fin m => |(M.mulVec (intVecToReal x)) i| / A i)
      have hBx_pos : 0 < B_x := lt_of_lt_of_le (hlam_pos _) (le_max_left _ _)
      have hBx_lt : B_x < lam ⟨p, by omega⟩ := by
        apply max_lt
        · have hQ_neg_lt : C_gap * Q ^ (-η) < 1 := by
            have hK_le : K_orth ≤ Q ^ η := by
              have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hQ_ge_K hη.le
              rw [← Real.rpow_mul (by linarith), show (1 / η) * η = 1 by field_simp [hη.ne'],
                Real.rpow_one] at hr
              exact hr
            have hC_lt_K : C_gap < K_orth := by
              have h1 : 1 ≤ davenportConst N := davenportConst_ge_one N
              have h2 : C_gap ≤ C_gap' := by
                have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
                have hfp1 : (1 : ℝ) ≤ (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
                have hmul1 : 1 ≤ (N : ℝ) * (Nat.factorial p : ℝ) * Cp :=
                  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hfp1) hCp_ge1
                calc C_gap = 1 * C_gap := (one_mul _).symm
                  _ ≤ ((N : ℝ) * (Nat.factorial p : ℝ) * Cp) * C_gap :=
                      mul_le_mul_of_nonneg_right hmul1 (by linarith [hCgap])
                  _ = C_gap' := rfl
              dsimp only [K_orth]; nlinarith
            rw [Real.rpow_neg hQ_pos.le η, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hQ_pos η), one_mul]
            exact hC_lt_K.trans_le hK_le
          calc lam ⟨p - 1, by omega⟩
              ≤ (C_gap * Q ^ (-η)) * lam ⟨p, by omega⟩ := hgap
            _ < 1 * lam ⟨p, by omega⟩ := mul_lt_mul_of_pos_right hQ_neg_lt (hlam_pos _)
            _ = lam ⟨p, by omega⟩ := one_mul _
        · rw [Finset.sup'_lt_iff]
          intro i _
          exact (div_lt_iff₀ (hA_pos i)).mpr (hx_lt i)
      have hv_bd : ∀ j : Fin (p + 1), ∀ i : Fin m,
          |(M.mulVec (intVecToReal (v j))) i| ≤ B_x * A i := by
        intro j i
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp only [v, Fin.snoc_last]
          have h1 : |(M.mulVec (intVecToReal x)) i| / A i ≤ B_x :=
            (Finset.le_sup' (f := fun i : Fin m => |(M.mulVec (intVecToReal x)) i| / A i)
              (Finset.mem_univ i)).trans (le_max_right _ _)
          exact (div_le_iff₀ (hA_pos i)).mp h1
        · simp only [v, Fin.snoc_castSucc]
          have h1 : lam (ι₀ k) ≤ lam ⟨p - 1, by omega⟩ :=
            hlam_mono (show ι₀ k ≤ ⟨p - 1, by omega⟩ by change k.1 ≤ p - 1; omega)
          exact (hz_bd (ι₀ k) i).trans
            (mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (hA_pos i).le)
      have hle : lam ⟨p, by omega⟩ ≤ B_x :=
        csInf_le ⟨0, fun l hl => hl.1.le⟩ ⟨hBx_pos, v, hv_li, hv_bd⟩
      linarith
    have hw_spec := (hnorm_of_V V₀ hV₀_in_Fp).choose_spec.2
    exact hw_spec z₀ g hg_ge1 (fun I => by simpa [v₀_N, v₀_comp] using hv₀_eq (eIdx I)) x hx_mem

/-! ### 4. Closing `h_norm_dual_ge3` and All Unconditional Schmidt Theorems -/

/-- **Unconditional Finite Dual Normals for Any Unit-Determinant Algebraic Matrix (`m ≥ 3`)**. -/
theorem finite_dual_normals_matrix_ge3 {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    (hM_alg : ∀ i j : Fin m, IsAlgebraic ℚ (M i j))
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (W : Finset (Fin m → ℤ)) (Q₁ : ℝ),
      2 ≤ Q₁ ∧
      (∀ w ∈ W, w ≠ 0) ∧
      ∀ (Q : ℝ), Q₁ ≤ Q →
        ∀ (x : Fin m → ℤ), x ≠ 0 →
          (∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ Q ^ (c i - δ)) →
          ∃ w ∈ W, dotProduct x w = 0 := by
  classical
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  let C_gap : ℝ := (Nat.factorial m : ℝ) ^ (1 / (((m - 1 : ℕ) : ℝ) ^ 2))
  let η : ℝ := ((m : ℝ) * δ) / (((m - 1 : ℕ) : ℝ) ^ 2)
  have hCgap_ge1 : 1 ≤ C_gap :=
    Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos m) (by positivity)
  have hη_pos : 0 < η :=
    div_pos (mul_pos (by exact_mod_cast (show 0 < m by omega)) hδ)
      (pow_pos (by exact_mod_cast (show 0 < m - 1 by omega)) 2)
  -- Collect finite normal sets for every `k : Fin (m - 1)` (`p = k.1 + 1 ∈ {1, ..., m - 1}`).
  have hper_k : ∀ k : Fin (m - 1),
      ∃ (Wk : Finset (Fin m → ℤ)) (Qk : ℝ),
        2 ≤ Qk ∧
        (∀ w ∈ Wk, w ≠ 0) ∧
        ∀ (Q : ℝ), Qk ≤ Q →
          succMin M (fun i => Q ^ (c i)) ⟨k.1, by omega⟩ ≤
            C_gap * Q ^ (-η) * succMin M (fun i => Q ^ (c i)) ⟨k.1 + 1, by omega⟩ →
          ∃ w ∈ Wk,
            ∀ (x : Fin m → ℤ),
              (∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| <
                succMin M (fun i => Q ^ (c i)) ⟨k.1 + 1, by omega⟩ * Q ^ (c i)) →
              dotProduct x w = 0 := by
    intro k
    by_cases hlast : k.1 = m - 2
    · obtain ⟨W0, Q0, hQ0_ge2, hW0_ne, hW0_mem⟩ :=
        finite_penultimate_normal_of_gap hm habs hM_alg hc hCgap_ge1 hη_pos
      let K0 : ℝ := davenportConst m * C_gap + 1
      have hK0_ge1 : 1 ≤ K0 := by
        have := davenportConst_ge_one m; nlinarith
      let Q0' : ℝ := max Q0 (K0 ^ (1 / η))
      refine ⟨W0, Q0', hQ0_ge2.trans (le_max_left _ _), hW0_ne, fun Q hQ hgap => ?_⟩
      have hQ_ge_Q0 : Q0 ≤ Q := (le_max_left _ _).trans hQ
      have hQ_ge_K0 : K0 ^ (1 / η) ≤ Q := (le_max_right _ _).trans hQ
      have hQ_pos : 0 < Q := lt_of_lt_of_le (by norm_num) (hQ0_ge2.trans hQ_ge_Q0)
      have hdav_gap_lt : davenportConst m * C_gap * Q ^ (-η) < 1 := by
        have hK0_le : K0 ≤ Q ^ η := by
          have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hQ_ge_K0 hη_pos.le
          rw [← Real.rpow_mul (by linarith), show (1 / η) * η = 1 by field_simp [hη_pos.ne'],
            Real.rpow_one] at hr
          exact hr
        rw [Real.rpow_neg hQ_pos.le η, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hQ_pos η), one_mul]
        dsimp only [K0] at hK0_le; linarith
      have hgap' : succMin M (fun i => Q ^ (c i)) ⟨m - 2, by omega⟩ ≤
          C_gap * Q ^ (-η) * succMin M (fun i => Q ^ (c i)) ⟨m - 1, by omega⟩ := by
        have h1 : (⟨k.1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext hlast
        have h2 : (⟨k.1 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          Fin.ext (show k.1 + 1 = m - 1 by omega)
        simpa [h1, h2] using hgap
      let A : Fin m → ℝ := fun i => Q ^ (c i)
      have hA_pos : ∀ i : Fin m, 0 < A i := fun i => Real.rpow_pos_of_pos hQ_pos _
      obtain ⟨z, hz_li, hz_bd⟩ := exists_succMin_basis hdet hA_pos
      let u : Fin (m - 1) → Fin m → ℤ := fun r => z ⟨r.1, by omega⟩
      have hu_li : LinearIndependent ℝ (fun r : Fin (m - 1) => intVecToReal (u r)) :=
        hz_li.comp (fun r : Fin (m - 1) => (⟨r.1, by omega⟩ : Fin m))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      obtain ⟨w₀, hw₀_ne, hw₀_orth⟩ : ∃ w₀ : Fin m → ℤ, w₀ ≠ 0 ∧
          ∀ r : Fin (m - 1), dotProduct (u r) w₀ = 0 := by
        let U : Matrix (Fin (m - 1)) (Fin m) ℚ := fun r j => (u r j : ℚ)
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
        let w₀ : Fin m → ℤ := fun j => (y j).num * ((D / (y j).den : ℕ) : ℤ)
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
        refine ⟨w₀, ?_, fun r => ?_⟩
        · intro h0; apply hy_ne; ext j
          have hcast := hw₀_cast j
          rw [h0, Pi.zero_apply, Int.cast_zero] at hcast
          exact (mul_eq_zero.mp hcast.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
        · have hUr : U.mulVec y r = 0 := congrFun (LinearMap.mem_ker.mp hy_mem) r
          have hq : ((dotProduct (u r) w₀ : ℤ) : ℚ) = 0 := by
            have : ∑ j : Fin m, (u r j : ℚ) * (w₀ j : ℚ) = (D : ℚ) * U.mulVec y r := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by rw [hw₀_cast j]; ring
            simpa [dotProduct, hUr] using this
          exact Int.cast_eq_zero.mp hq
      obtain ⟨_, v₀, _, hv₀_ne, _, hv₀_prim, hv₀_iff⟩ := exists_primitive_int_vec hw₀_ne
      have hu_orth : ∀ r : Fin (m - 1), dotProduct (u r) v₀ = 0 := fun r =>
        (hv₀_iff (u r)).mpr (hw₀_orth r)
      have hv₀_in : v₀ ∈ W0 := by
        refine hW0_mem Q hQ_ge_Q0 hgap' v₀ hv₀_ne hv₀_prim fun y hy => ?_
        have hlt_last : davenportConst m * succMin M A ⟨m - 2, by omega⟩ <
            succMin M A ⟨m - 1, by omega⟩ := by
          calc davenportConst m * succMin M A ⟨m - 2, by omega⟩
              ≤ davenportConst m * (C_gap * Q ^ (-η) * succMin M A ⟨m - 1, by omega⟩) :=
                mul_le_mul_of_nonneg_left hgap' (by linarith [davenportConst_ge_one m])
            _ = (davenportConst m * C_gap * Q ^ (-η)) * succMin M A ⟨m - 1, by omega⟩ := by ring
            _ < 1 * succMin M A ⟨m - 1, by omega⟩ :=
                mul_lt_mul_of_pos_right hdav_gap_lt (succMin_pos hdet hA_pos _)
            _ = succMin M A ⟨m - 1, by omega⟩ := one_mul _
        have hpos_B : 0 < davenportConst m * succMin M A ⟨m - 2, by omega⟩ :=
          mul_pos (by linarith [davenportConst_ge_one m]) (succMin_pos hdet hA_pos _)
        have hu_B : ∀ r : Fin (m - 1), ∀ i : Fin m,
            |(M.mulVec (intVecToReal (u r))) i| ≤
              (davenportConst m * succMin M A ⟨m - 2, by omega⟩) * A i := fun r i =>
          (hz_bd ⟨r.1, by omega⟩ i).trans (mul_le_mul_of_nonneg_right
            ((succMin_mono M hA_pos (show (⟨r.1, by omega⟩ : Fin m) ≤ ⟨m - 2, by omega⟩ by
              change r.1 ≤ m - 2; omega)).trans
              (le_mul_of_one_le_left (succMin_pos hdet hA_pos _).le (davenportConst_ge_one m)))
            (hA_pos i).le)
        exact mem_span_of_lt_last_succMin (by omega : 2 ≤ m) hdet hA_pos hpos_B hlt_last
          hu_li hu_B hy hu_orth
      refine ⟨v₀, hv₀_in, fun x hx_lt => ?_⟩
      have h2 : (⟨k.1 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (show k.1 + 1 = m - 1 by omega)
      rw [h2] at hx_lt
      have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let B_x : ℝ := max (succMin M A ⟨m - 2, by omega⟩)
        (Finset.univ.sup' hm_ne fun i : Fin m => |(M.mulVec (intVecToReal x)) i| / A i)
      have hBx_pos : 0 < B_x := lt_of_lt_of_le (succMin_pos hdet hA_pos _) (le_max_left _ _)
      have hBx_lt : B_x < succMin M A ⟨m - 1, by omega⟩ := by
        apply max_lt
        · have hR_lt1 : C_gap * Q ^ (-η) < 1 := by
            have hdav : 1 ≤ davenportConst m := davenportConst_ge_one m
            have : C_gap * Q ^ (-η) ≤ davenportConst m * C_gap * Q ^ (-η) := by
              nlinarith [mul_pos (by linarith : 0 < C_gap) (Real.rpow_pos_of_pos hQ_pos (-η))]
            linarith
          calc succMin M A ⟨m - 2, by omega⟩
              ≤ C_gap * Q ^ (-η) * succMin M A ⟨m - 1, by omega⟩ := hgap'
            _ < 1 * succMin M A ⟨m - 1, by omega⟩ :=
                mul_lt_mul_of_pos_right hR_lt1 (succMin_pos hdet hA_pos _)
            _ = succMin M A ⟨m - 1, by omega⟩ := one_mul _
        · rw [Finset.sup'_lt_iff]
          intro i _
          exact (div_lt_iff₀ (hA_pos i)).mpr (hx_lt i)
      have hu_Bx : ∀ r : Fin (m - 1), ∀ i : Fin m, |(M.mulVec (intVecToReal (u r))) i| ≤ B_x * A i :=
        fun r i => (hz_bd ⟨r.1, by omega⟩ i).trans (mul_le_mul_of_nonneg_right
          ((succMin_mono M hA_pos (show (⟨r.1, by omega⟩ : Fin m) ≤ ⟨m - 2, by omega⟩ by
            change r.1 ≤ m - 2; omega)).trans (le_max_left _ _)) (hA_pos i).le)
      have hx_Bx : ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ B_x * A i := fun i =>
        (div_le_iff₀ (hA_pos i)).mp
          ((Finset.le_sup' (f := fun i : Fin m => |(M.mulVec (intVecToReal x)) i| / A i)
            (Finset.mem_univ i)).trans (le_max_right _ _))
      exact mem_span_of_lt_last_succMin (by omega : 2 ≤ m) hdet hA_pos hBx_pos hBx_lt
        hu_li hu_Bx hx_Bx hu_orth
    · exact finite_normals_of_intermediate_gap hm (by omega : 1 ≤ k.1 + 1) (by omega : k.1 + 1 ≤ m - 2)
        habs hM_alg hc hCgap_ge1 hη_pos
  -- Union over all `k : Fin (m - 1)`
  let W_of : Fin (m - 1) → Finset (Fin m → ℤ) := fun k => (hper_k k).choose
  let Q_of : Fin (m - 1) → ℝ := fun k => (hper_k k).choose_spec.choose
  let W : Finset (Fin m → ℤ) := Finset.univ.biUnion W_of
  have hfin_k_ne : (Finset.univ : Finset (Fin (m - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Q_K : ℝ := Finset.univ.sup' hfin_k_ne Q_of
  let K_last : ℝ := (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) + 1
  let Q₁ : ℝ := max (max Q_K (K_last ^ (1 / δ))) (C_gap ^ (1 / η))
  refine ⟨W, Q₁, ?_, ?_, ?_⟩
  · have h0 : 2 ≤ Q_of ⟨0, by omega⟩ := (hper_k ⟨0, by omega⟩).choose_spec.choose_spec.1
    exact le_trans h0 (le_trans (Finset.le_sup' Q_of (Finset.mem_univ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  · intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨k, _, hwk⟩ := hw
    exact (hper_k k).choose_spec.choose_spec.2.1 w hwk
  · intro Q hQ x hx_ne hx_bd
    have hQ_ge_K : Q_K ≤ Q := le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hQ
    have hQ_ge_last : K_last ^ (1 / δ) ≤ Q := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hQ
    have hQ_ge_gap : C_gap ^ (1 / η) ≤ Q := (le_max_right _ _).trans hQ
    have hQ_ge2 : 2 ≤ Q :=
      le_trans (hper_k ⟨0, by omega⟩).choose_spec.choose_spec.1
        (le_trans (Finset.le_sup' Q_of (Finset.mem_univ _)) hQ_ge_K)
    have hQ_ge1 : 1 ≤ Q := by linarith
    have hQ_pos : 0 < Q := by linarith
    let A : Fin m → ℝ := fun i => Q ^ (c i)
    have hA_pos : ∀ i : Fin m, 0 < A i := fun i => Real.rpow_pos_of_pos hQ_pos _
    have hA_prod : ∏ i : Fin m, A i = 1 := by
      change ∏ i : Fin m, Q ^ (c i) = 1
      rw [← Real.rpow_sum_of_pos hQ_pos, hc, Real.rpow_zero]
    have hx_bd' : ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ Q ^ (-δ) * A i := fun i => by
      have heq : Q ^ (c i - δ) = Q ^ (-δ) * Q ^ (c i) := by
        rw [← Real.rpow_add hQ_pos]; congr 1; ring
      rw [← heq]; exact hx_bd i
    have h0_le : succMin M A ⟨0, by omega⟩ ≤ Q ^ (-δ) := by
      refine csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨Real.rpow_pos_of_pos hQ_pos _, fun _ => x, ?_, fun _ i => hx_bd' i⟩
      rw [Fintype.linearIndependent_iff]
      intro α hα j; fin_cases j
      have hα0 : α 0 • intVecToReal x = 0 := by simpa using hα
      exact (smul_eq_zero.mp hα0).resolve_right (intVecToReal_ne_zero hx_ne)
    -- Find the largest `s ∈ {0, ..., m - 2}` with `succMin M A s ≤ Q ^ (-δ)` (so `Q ^ (-δ) < succMin M A (s + 1)`).
    have hlast_gt : Q ^ (-δ) < succMin M A ⟨m - 1, by omega⟩ := by
      have hlast := succMin_last_ge_of_first_le (by omega : 2 ≤ m) M habs A hA_pos hA_prod hQ_pos h0_le
      have hfact_pos : 0 < (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) := by positivity
      have hQδ : K_last ≤ Q ^ δ := by
        have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hQ_ge_last hδ.le
        rw [← Real.rpow_mul (by linarith), show (1 / δ) * δ = 1 by field_simp [hδ.ne'],
          Real.rpow_one] at hr
        exact hr
      have hge1 : 1 ≤ Q ^ (δ / ((m - 1 : ℕ) : ℝ)) := Real.one_le_rpow hQ_ge1 (by positivity)
      have hlt_mul : (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * Q ^ (-δ) < 1 := by
        rw [Real.rpow_neg hQ_pos.le δ, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hQ_pos δ), one_mul]
        dsimp only [K_last] at hQδ; linarith
      have hlt_last : Q ^ (-δ) < ((Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)))⁻¹ := by
        rw [lt_inv_comm₀ (Real.rpow_pos_of_pos hQ_pos _) hfact_pos, inv_eq_one_div,
          lt_div_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
        linarith
      calc Q ^ (-δ)
          < ((Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)))⁻¹ := hlt_last
        _ ≤ Q ^ (δ / ((m - 1 : ℕ) : ℝ)) / (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) := by
            rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hge1 hfact_pos.le
        _ ≤ succMin M A ⟨m - 1, by omega⟩ := (div_le_iff₀' hfact_pos).mpr hlast
    -- Find a gap `k : Fin (m - 1)` with `Q ^ (-δ) < succMin M A ⟨k.1 + 1, _⟩`
    have hex_s : ∃ s : Fin (m - 1), Q ^ (-δ) < succMin M A ⟨s.1 + 1, by omega⟩ ∧
        succMin M A ⟨s.1, by omega⟩ ≤ Q ^ (-δ) := by
      let P : ℕ → Prop := fun j => ∃ hj : j < m, Q ^ (-δ) < succMin M A ⟨j, hj⟩
      have hP_ex : ∃ j : ℕ, P j := ⟨m - 1, by omega, hlast_gt⟩
      let j₀ := Nat.find hP_ex
      have hj₀_spec : P j₀ := Nat.find_spec hP_ex
      have hj₀_lt : j₀ < m := hj₀_spec.1
      have hj₀_pos : 0 < j₀ := by
        by_contra h0; push Not at h0
        have heq0 : j₀ = 0 := Nat.eq_zero_of_le_zero h0
        have := hj₀_spec.2
        have hidx : (⟨j₀, hj₀_lt⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext heq0
        rw [hidx] at this; linarith
      refine ⟨⟨j₀ - 1, by omega⟩, ?_, ?_⟩
      · have hidx : (⟨j₀ - 1 + 1, by omega⟩ : Fin m) = ⟨j₀, hj₀_lt⟩ := Fin.ext (show j₀ - 1 + 1 = j₀ by omega)
        rw [hidx]; exact hj₀_spec.2
      · by_contra hgt; push Not at hgt
        exact Nat.find_min hP_ex (show j₀ - 1 < j₀ by omega) ⟨by omega, hgt⟩
    obtain ⟨s, hs_gt, hs_le⟩ := hex_s
    -- Pigeonhole from `s` to `m - 1` gives `k ≥ s` with the gap!
    have hex_gap_ge : ∃ k : Fin (m - 1), s.1 ≤ k.1 ∧
        succMin M A ⟨k.1, by omega⟩ ≤
          C_gap * Q ^ (-η) * succMin M A ⟨k.1 + 1, by omega⟩ := by
      let R : ℝ := C_gap * Q ^ (-η)
      have hR_pos : 0 < R := by positivity
      by_contra hall; push Not at hall
      have hchain : ∀ t : ℕ, (ht : s.1 + t < m) →
          R ^ t * succMin M A ⟨s.1 + t, ht⟩ ≤ succMin M A ⟨s.1, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have hstep : R * succMin M A ⟨s.1 + t + 1, by omega⟩ < succMin M A ⟨s.1 + t, by omega⟩ :=
            hall ⟨s.1 + t, by omega⟩ (show s.1 ≤ s.1 + t by omega)
          have hidx_t : (⟨s.1 + (t + 1), ht⟩ : Fin m) = ⟨s.1 + t + 1, by omega⟩ :=
            Fin.ext (show s.1 + (t + 1) = s.1 + t + 1 by omega)
          calc R ^ (t + 1) * succMin M A ⟨s.1 + (t + 1), ht⟩
              = R ^ t * (R * succMin M A ⟨s.1 + t + 1, by omega⟩) := by
                rw [hidx_t]; ring
            _ ≤ R ^ t * succMin M A ⟨s.1 + t, by omega⟩ :=
                mul_le_mul_of_nonneg_left hstep.le (pow_nonneg hR_pos.le t)
            _ ≤ succMin M A ⟨s.1, by omega⟩ := ih (by omega)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hR_le1 : R ≤ 1 := by
        have hC_le : C_gap ≤ Q ^ η := by
          have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hQ_ge_gap hη_pos.le
          rw [← Real.rpow_mul (by linarith), show (1 / η) * η = 1 by field_simp [hη_pos.ne'],
            Real.rpow_one] at hr
          exact hr
        change C_gap * Q ^ (-η) ≤ 1
        rw [Real.rpow_neg hQ_pos.le η, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hQ_pos η), one_mul]
        exact hC_le
      have hlen : 1 ≤ m - 1 - s.1 := by omega
      have hstrict : R ^ (m - 1 - s.1) * succMin M A ⟨m - 1, by omega⟩ < succMin M A ⟨s.1, by omega⟩ := by
        have hs_le_m2 : s.1 ≤ m - 2 := by have := s.2; omega
        have hstep := hall ⟨m - 2, by omega⟩ hs_le_m2
        have heq_m1 : s.1 + (m - 1 - s.1) = m - 1 := by omega
        have heq_m2 : m - 2 + 1 = m - 1 := by omega
        have hpow_eq : R ^ (m - 1 - s.1) = R ^ (m - 2 - s.1) * R := by
          rw [← pow_succ]; congr 1; omega
        calc R ^ (m - 1 - s.1) * succMin M A ⟨m - 1, by omega⟩
            = R ^ (m - 2 - s.1) * (R * succMin M A ⟨m - 1, by omega⟩) := by rw [hpow_eq]; ring
          _ < R ^ (m - 2 - s.1) * succMin M A ⟨m - 2, by omega⟩ :=
              mul_lt_mul_of_pos_left (by simpa [heq_m2] using hstep) (pow_pos hR_pos _)
          _ ≤ succMin M A ⟨s.1, by omega⟩ := by
              have hch := hchain (m - 2 - s.1) (by omega)
              have heq_s : s.1 + (m - 2 - s.1) = m - 2 := by omega
              simpa [heq_s] using hch
      have hR_pow_ge : R ^ (m - 1) ≤ R ^ (m - 1 - s.1) :=
        pow_le_pow_of_le_one hR_pos.le hR_le1 (by omega)
      have hstrict' : R ^ (m - 1) * succMin M A ⟨m - 1, by omega⟩ < Q ^ (-δ) := by
        calc R ^ (m - 1) * succMin M A ⟨m - 1, by omega⟩
            ≤ R ^ (m - 1 - s.1) * succMin M A ⟨m - 1, by omega⟩ :=
              mul_le_mul_of_nonneg_right hR_pow_ge (succMin_pos hdet hA_pos _).le
          _ < succMin M A ⟨s.1, by omega⟩ := hstrict
          _ ≤ Q ^ (-δ) := hs_le
      have hR_pow : R ^ (m - 1) =
          (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
            Q ^ (-((m : ℝ) * δ) / ((m - 1 : ℕ) : ℝ)) := by
        dsimp only [R, C_gap, η]
        rw [mul_pow, ← Real.rpow_natCast ((Nat.factorial m : ℝ) ^ _), ← Real.rpow_mul hfact_pos.le,
          ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ_pos.le]
        congr 2 <;> field_simp [hm1_pos.ne']
      rw [hR_pow] at hstrict'
      have hmul := mul_lt_mul_of_pos_right hstrict'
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
        rw [← Real.rpow_add hQ_pos]; congr 1
        have hmeq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
        field_simp [hm1_pos.ne']; rw [hmeq]; ring
      rw [hlhs, hrhs] at hmul
      linarith [succMin_last_ge_of_first_le (by omega : 2 ≤ m) M habs A hA_pos hA_prod hQ_pos h0_le]
    obtain ⟨k, hsk, hgap_k⟩ := hex_gap_ge
    have hQk_le : Q_of k ≤ Q := (Finset.le_sup' Q_of (Finset.mem_univ k)).trans hQ_ge_K
    obtain ⟨w, hw_in, hw_orth⟩ := (hper_k k).choose_spec.choose_spec.2.2 Q hQk_le hgap_k
    have hw_in_W : w ∈ W := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hw_in⟩
    refine ⟨w, hw_in_W, hw_orth x fun i => ?_⟩
    have hlt_lam : Q ^ (-δ) < succMin M A ⟨k.1 + 1, by omega⟩ :=
      hs_gt.trans_le (succMin_mono M hA_pos (show (⟨s.1 + 1, by omega⟩ : Fin m) ≤ ⟨k.1 + 1, by omega⟩ by
        change s.1 + 1 ≤ k.1 + 1; omega))
    exact (hx_bd' i).trans_lt (mul_lt_mul_of_pos_right hlt_lam (hA_pos i))

/-- **Unconditional `h_norm_dual_ge3`** (exact predicate required by
`PenultimateLowerBound.schmidt_subspace_theorem_of_dual_normals_ge3`). -/
theorem h_norm_dual_ge3_unconditional :
    ∀ (m : ℕ), 3 ≤ m →
      ∀ (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ),
        LinearIndependent ℝ L →
        (∀ i j : Fin m, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j)) →
        ∀ (c : Fin m → ℝ), (∑ i : Fin m, c i = 0) →
          ∀ (δ : ℝ), 0 < δ →
          ∃ (W : Finset (Fin m → ℤ)) (H1 : ℕ),
            (∀ w ∈ W, w ≠ 0) ∧
            ∀ x : Fin m → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
              (∀ i : Fin m, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
              ∃ w ∈ W, dotProduct x w = 0 := by
  intro m hm L hL_indep hM_alg c hc δ hδ
  let M := normalizedLinearFormMatrix L
  have hM_abs : |M.det| = 1 := abs_det_normalizedLinearFormMatrix (by omega) hL_indep
  obtain ⟨W, Q₁, hQ₁_ge2, hW_ne, hW_mem⟩ :=
    finite_dual_normals_matrix_ge3 hm hM_abs hM_alg hc (show 0 < δ / 2 by linarith)
  set s : ℝ := |(linearFormMatrix L).det| ^ (-(1 : ℝ) / (m : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr (linearFormMatrix_det_ne_zero hL_indep)) _
  have hM_eval : ∀ i x, |M.mulVec (intVecToReal x) i| = s * |L i (intVecToReal x)| := by
    intro i x
    have h1 : M.mulVec (intVecToReal x) i = s * L i (intVecToReal x) := by
      change ∑ j : Fin m, (s * L i (Pi.single j 1)) * (x j : ℝ) = s * L i (intVecToReal x)
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      have hx_eq : intVecToReal x = ∑ j : Fin m, (x j : ℝ) • Pi.single j (1 : ℝ) := by
        ext k; simp [intVecToReal, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [hx_eq, map_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [h1, abs_mul, abs_of_pos hs_pos]
  let H1 : ℕ := max (⌈Q₁⌉₊ + 1) (⌈s ^ (2 / δ)⌉₊ + 1)
  refine ⟨W, H1, hW_ne, fun x hx_ne hH hbd => ?_⟩
  have hQ_ge_Q1 : Q₁ ≤ (vecHeight x : ℝ) := by
    calc Q₁ ≤ (⌈Q₁⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((⌈Q₁⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      _ ≤ (H1 : ℝ) := by exact_mod_cast le_max_left _ _
      _ ≤ (vecHeight x : ℝ) := by exact_mod_cast hH
  have hQ_pos : (0 : ℝ) < (vecHeight x : ℝ) := by linarith
  have hs_le : s ≤ (vecHeight x : ℝ) ^ (δ / 2) := by
    have h1 : s ^ (2 / δ) ≤ (vecHeight x : ℝ) := by
      calc s ^ (2 / δ) ≤ (⌈s ^ (2 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((⌈s ^ (2 / δ)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        _ ≤ (H1 : ℝ) := by exact_mod_cast le_max_right _ _
        _ ≤ (vecHeight x : ℝ) := by exact_mod_cast hH
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ δ / 2 by linarith)
    rw [← Real.rpow_mul hs_pos.le, show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'],
      Real.rpow_one] at h2
    exact h2
  refine hW_mem (vecHeight x : ℝ) hQ_ge_Q1 x hx_ne fun i => ?_
  rw [hM_eval i x]
  calc s * |L i (intVecToReal x)|
      ≤ (vecHeight x : ℝ) ^ (δ / 2) * (vecHeight x : ℝ) ^ (c i - δ) :=
        mul_le_mul hs_le (hbd i) (abs_nonneg _) (Real.rpow_pos_of_pos hQ_pos _).le
    _ = (vecHeight x : ℝ) ^ (c i - δ / 2) := by
        rw [← Real.rpow_add hQ_pos]; congr 1; ring

/-- **Unconditional Schmidt Subspace Theorem (all `m ≥ 2`)**. -/
theorem schmidt_subspace_theorem_unconditional :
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
          ∃ T ∈ S, (fun j => (x j : ℚ)) ∈ T :=
  schmidt_subspace_theorem_of_dual_normals_ge3 h_norm_dual_ge3_unconditional

/-- **Unconditional Schmidt Linear-Form Theorem (all `m ≥ 1`)**. -/
theorem schmidt_linear_form_unconditional :
    ∀ (m : ℕ), 1 ≤ m → ∀ (α : Fin m → ℝ),
      (∀ i, IsAlgebraic ℚ (α i)) → LinearIndependent ℚ α →
      ∀ (ε : ℝ), 0 < ε →
      {x : Fin m → ℤ | x ≠ 0 ∧
        |∑ i, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-((m : ℝ) - 1) - ε)}.Finite :=
  schmidt_linear_form_of_subspace_theorem schmidt_subspace_theorem_unconditional

/-- **Unconditional Schmidt Algebraic-Approximation Theorem (all `n ≥ 1`)**:
exact `hSchmidt` hypothesis shape of `CantorAssembly.theorem_1_2_of_pillars`. -/
theorem schmidt_algebraic_approx_unconditional (n : ℕ) (hn : 1 ≤ n) :
    ∀ (ξ : ℝ), IsAlgebraic ℚ (ξ : ℂ) → n < (minpoly ℚ (ξ : ℂ)).natDegree →
      ∀ ε : ℝ, 0 < ε →
        {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧
          ‖(ξ : ℂ) - α‖ < (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε)}.Finite :=
  fun ξ hξ_alg hξ_deg ε hε =>
    schmidt_algebraic_approx_of_linear_form schmidt_linear_form_unconditional
      n hn ξ hξ_alg hξ_deg ε hε

end ExactOrderAlgebraic.Schmidt
