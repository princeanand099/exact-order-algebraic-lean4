import ChallengeDefs
import ExactOrderAlgebraic.AlgebraicBasics
import ExactOrderAlgebraic.ApproxFunctions
import ExactOrderAlgebraic.InductivePruning
import ExactOrderAlgebraic.UpperBoundAndMDP

/-!
# Recursive Cantor Assembly and Main Theorems (Sections 4.2–4.3 & 5.3)

Formalization of the recursive Cantor tree construction, Proposition 4.1
(`cantor_exists_and_dimH`), Theorem 1.2 (`theorem_1_2_of_pillars`), and Theorem 1.1
(`theorem_1_1_of_theorem_1_2`) from Prince Anand,
*Hausdorff Dimension and Exact Approximation Order by Algebraic Numbers*.
-/

open scoped ENNReal BigOperators
open Filter

namespace ExactOrderAlgebraic

/-! ## Section 1: Auxiliary helpers for the recursive Cantor construction -/

/-- The height parameter `H(T) := 2^n · T^{1/(n+1)}` from Corollary 2.3 / Section 3. -/
private noncomputable def heightOfT (n : ℕ) (T : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))

private lemma heightOfT_tendsto_atTop (n : ℕ) :
    Tendsto (heightOfT n) atTop atTop :=
  ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)

/-- Predicate asserting that `p : List ℕ` is a valid path of length `k` under branching `m`. -/
private def IsValidPath (m : ℕ → ℕ) (k : ℕ) (p : List ℕ) : Prop :=
  ∃ h : p.length = k, ∀ (j : ℕ) (hj : j < k), p[j]'(h.symm ▸ hj) < m j

/-- Finite set of all valid paths of length `k` under branching sequence `m`. -/
private def validPathsFinset (m : ℕ → ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => (validPathsFinset m k).biUnion fun p =>
      (Finset.range (m k)).image fun i => p ++ [i]

private lemma mem_validPathsFinset_iff (m : ℕ → ℕ) (k : ℕ) (p : List ℕ) :
    p ∈ validPathsFinset m k ↔ IsValidPath m k p := by
  induction k generalizing p with
  | zero =>
    simp only [validPathsFinset, Finset.mem_singleton, IsValidPath, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩, fun h => h.1⟩
  | succ k ih =>
    simp only [validPathsFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, ih]
    constructor
    · rintro ⟨q, ⟨hq_len, hq_lt⟩, i, hi_lt, rfl⟩
      refine ⟨by simp [hq_len], ?_⟩
      intro j hj
      by_cases hjk : j < k
      · have : (q ++ [i])[j]'(by simp [hq_len]; omega) = q[j]'(by omega) := by
          rw [List.getElem_append_left (by omega)]
        rw [this]; exact hq_lt j hjk
      · have hj_eq : j = k := by omega
        subst hj_eq
        have : (q ++ [i])[j]'(by simp [hq_len]) = i := by
          rw [List.getElem_append_right (by omega)]
          simp [hq_len]
        rw [this]; exact hi_lt
    · rintro ⟨hp_len, hp_lt⟩
      have hne : p ≠ [] := by intro h; simp [h] at hp_len
      refine ⟨p.dropLast, ⟨by simp [List.length_dropLast, hp_len], ?_⟩,
        p[k]'(by omega), hp_lt k (Nat.lt_succ_self k), ?_⟩
      · intro j hj
        have : p.dropLast[j]'(by simp [List.length_dropLast, hp_len]; omega) =
            p[j]'(by omega) := List.getElem_dropLast _
        rw [this]; exact hp_lt j (Nat.lt_trans hj (Nat.lt_succ_self k))
      · have hlast : p.getLast hne = p[k]'(by omega) := by
          rw [List.getLast_eq_getElem]
          congr 1; omega
        rw [← hlast]
        exact List.dropLast_append_getLast hne

private lemma validPathsFinset_congr {m₁ m₂ : ℕ → ℕ} {k : ℕ}
    (h : ∀ j, j < k → m₁ j = m₂ j) :
    validPathsFinset m₁ k = validPathsFinset m₂ k := by
  ext p
  simp only [mem_validPathsFinset_iff, IsValidPath]
  constructor
  · rintro ⟨hlen, hlt⟩
    exact ⟨hlen, fun j hj => by have := hlt j hj; rwa [h j hj] at this⟩
  · rintro ⟨hlen, hlt⟩
    exact ⟨hlen, fun j hj => by have := hlt j hj; rwa [← h j hj] at this⟩

private lemma isValidPath_snoc {m : ℕ → ℕ} {k : ℕ} {p : List ℕ} {i : ℕ}
    (hp : IsValidPath m k p) (hi : i < m k) :
    IsValidPath m (k + 1) (p ++ [i]) := by
  rw [← mem_validPathsFinset_iff]
  simp only [validPathsFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  exact ⟨p, (mem_validPathsFinset_iff m k p).mpr hp, i, hi, rfl⟩

/-- Finite prefix of a finite Cantor tree built up to level `k`. -/
private structure CantorState (P : PruningParams) (T_seq : ℕ → ℕ) where
  k : ℕ
  m : ℕ → ℕ
  hm : ∀ j, j < k → 2 ≤ m j
  idx : ℕ → ℕ
  hidx_mono : ∀ i j, i < j → j < k → idx i < idx j
  leftPt : ℕ → List ℕ → ℝ
  len : ℕ → ℝ
  hlen_zero : len 0 = 1
  hlen_pos : ∀ r, r ≤ k → 0 < len r
  hlen_eq : ∀ r, 1 ≤ r → r ≤ k →
    len r = P.κ * P.Ψ (heightOfT P.n (T_seq (idx (r - 1))))
  gap : ℕ → ℝ
  hgap_eq : ∀ r, 1 ≤ r → r ≤ k →
    gap r = (P.c2 / 2) * (heightOfT P.n (T_seq (idx (r - 1)))) ^ (-((P.n : ℝ) + 1))
  hgap_lt_len : ∀ r, 1 ≤ r → r ≤ k → gap r < len (r - 1)
  hlen_lt_gap : ∀ r, 1 ≤ r → r ≤ k → len r < gap r
  hm_ge : ∀ r, 1 ≤ r → r ≤ k →
    (1 / 4) * P.c1' * (heightOfT P.n (T_seq (idx (r - 1)))) ^ (P.n + 1) * len (r - 1) ≤
      (m (r - 1) : ℝ)
  hH_growth : ∀ r, 2 ≤ r → r ≤ k →
    (len (r - 1)) ^ (-(r : ℝ)) ≤ heightOfT P.n (T_seq (idx (r - 1)))
  nesting : ∀ r, r < k → ∀ p, IsValidPath m r p → ∀ i, i < m r →
    Set.Icc (leftPt (r + 1) (p ++ [i])) (leftPt (r + 1) (p ++ [i]) + len (r + 1)) ⊆
    Set.Icc (leftPt r p) (leftPt r p + len r)
  gap_sep : ∀ r, r < k → ∀ p, IsValidPath m r p → ∀ i j, i < m r → j < m r → i ≠ j →
    ∀ x ∈ Set.Icc (leftPt (r + 1) (p ++ [i])) (leftPt (r + 1) (p ++ [i]) + len (r + 1)),
    ∀ y ∈ Set.Icc (leftPt (r + 1) (p ++ [j])) (leftPt (r + 1) (p ++ [j]) + len (r + 1)),
    gap (r + 1) ≤ |x - y|
  hcand : ∀ r, r < k → ∀ p, IsValidPath m r p → ∀ i, i < m r →
    ∃ α ∈ RealAlgDeg P.n,
      P.ε0 * heightOfT P.n (T_seq (idx r)) ≤ (naiveHeight (α : ℂ) : ℝ) ∧
      (naiveHeight (α : ℂ) : ℝ) ≤ heightOfT P.n (T_seq (idx r)) ∧
      Set.Icc (leftPt (r + 1) (p ++ [i])) (leftPt (r + 1) (p ++ [i]) + len (r + 1)) ⊆
        candidateInterval P.Ψ P.c α
  hinv : ∀ p, IsValidPath m k p →
    SatisfiesInvariants P.n P.Ψ P.c P.δ0 P.κ (leftPt k p) (leftPt k p + len k)
      (if 1 ≤ k then heightOfT P.n (T_seq (idx (k - 1))) else 0)

/-- The level-0 base state corresponding to the single root interval `[0, 1]`. -/
private noncomputable def baseCantorState (P : PruningParams) (T_seq : ℕ → ℕ) :
    CantorState P T_seq where
  k := 0
  m := fun _ => 2
  hm := fun _ h => (Nat.not_lt_zero _ h).elim
  idx := fun _ => 0
  hidx_mono := fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  leftPt := fun _ _ => 0
  len := fun _ => 1
  hlen_zero := rfl
  hlen_pos := fun _ _ => zero_lt_one
  hlen_eq := fun _ h1 h2 => by omega
  gap := fun _ => 1
  hgap_eq := fun _ h1 h2 => by omega
  hgap_lt_len := fun _ h1 h2 => by omega
  hlen_lt_gap := fun _ h1 h2 => by omega
  hm_ge := fun _ h1 h2 => by omega
  hH_growth := fun _ h1 h2 => by omega
  nesting := fun _ h => (Nat.not_lt_zero _ h).elim
  gap_sep := fun _ h => (Nat.not_lt_zero _ h).elim
  hcand := fun _ h => (Nat.not_lt_zero _ h).elim
  hinv := fun _ _ => by
    simp only [zero_add]
    exact base_case_invariants P

/-- Helper: `x ≥ 4 → 2 ≤ ⌊x⌋₊ ∧ x / 2 ≤ (⌊x⌋₊ : ℝ)`. -/
private lemma floor_ge_two_and_half {x : ℝ} (hx : 4 ≤ x) :
    2 ≤ Nat.floor x ∧ x / 2 ≤ (Nat.floor x : ℝ) := by
  have h1 : 2 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have h2 : x - 1 < (Nat.floor x : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  exact ⟨h1, by linarith⟩

/-- One recursive step extending a `CantorState` from level `k` to level `k + 1`. -/
private theorem exists_nextCantorState (P : PruningParams) (T_seq : ℕ → ℕ)
    (hT_strict : StrictMono T_seq)
    (hCor23_body : ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        let H : ℝ := heightOfT P.n T
        ∃ R : Finset ℝ,
          (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = P.n ∧
            α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
          (∀ α ∈ R, ∀ β ∈ R, α ≠ β →
            (2 : ℝ) ^ (P.n * (P.n + 1)) * H ^ (-((P.n : ℝ) + 1)) ≤ |α - β|) ∧
          (P.C1 * (2 : ℝ) ^ (-(P.n * (P.n + 1) : ℝ))) * H ^ (P.n + 1) * (b - a) ≤ (R.card : ℝ))
    (s : CantorState P T_seq) :
    ∃ s' : CantorState P T_seq,
      s'.k = s.k + 1 ∧
      (∀ j, j < s.k → s'.m j = s.m j) ∧
      (∀ j, j < s.k → s'.idx j = s.idx j) ∧
      (∀ r, r ≤ s.k → s'.len r = s.len r) ∧
      (∀ r, r ≤ s.k → s'.gap r = s.gap r) ∧
      (∀ r, r ≤ s.k → ∀ p, s'.leftPt r p = s.leftPt r p) := by
  classical
  -- Apply Proposition 3.1 to every valid parent interval at level s.k.
  have hstep_p : ∀ p ∈ validPathsFinset s.m s.k,
      ∃ T_star : ℕ, ∀ T : ℕ, T_star ≤ T →
        let H : ℝ := heightOfT P.n T
        let ℓ : ℝ := P.κ * P.Ψ H
        let Δ : ℝ := (P.c2 / 2) * H ^ (-((P.n : ℝ) + 1))
        ∃ (R_star : Finset ℝ) (leftJ : ℝ → ℝ),
          (∀ α ∈ R_star,
            α ∈ RealAlgDeg P.n ∧
            P.ε0 * H ≤ (naiveHeight (α : ℂ) : ℝ) ∧
            (naiveHeight (α : ℂ) : ℝ) ≤ H ∧
            Set.Icc (leftJ α) (leftJ α + ℓ) ⊆ candidateInterval P.Ψ P.c α ∧
            candidateInterval P.Ψ P.c α ⊆ Set.Icc (s.leftPt s.k p) (s.leftPt s.k p + s.len s.k)) ∧
          (∀ α ∈ R_star, ∀ α' ∈ R_star, α ≠ α' →
            ∀ x ∈ Set.Icc (leftJ α) (leftJ α + ℓ),
            ∀ y ∈ Set.Icc (leftJ α') (leftJ α' + ℓ),
            Δ ≤ |x - y|) ∧
          ((1 / 2) * P.c1' * H ^ (P.n + 1) * s.len s.k ≤ (R_star.card : ℝ)) ∧
          (∀ α ∈ R_star,
            SatisfiesInvariants P.n P.Ψ P.c P.δ0 P.κ (leftJ α) (leftJ α + ℓ) H) := by
    intro p hp
    have hvp : IsValidPath s.m s.k p := (mem_validPathsFinset_iff s.m s.k p).mp hp
    have hinv_p := s.hinv p hvp
    have ha0 : 0 ≤ s.leftPt s.k p := hinv_p.1
    have hab : s.leftPt s.k p < s.leftPt s.k p + s.len s.k := hinv_p.2.1
    have hb1 : s.leftPt s.k p + s.len s.k ≤ 1 := hinv_p.2.2.1
    have hreg : ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
        let H : ℝ := (2 : ℝ) ^ P.n * (T : ℝ) ^ ((1 : ℝ) / ((P.n : ℝ) + 1))
        ∃ R : Finset ℝ,
          (∀ α ∈ R, α ∈ RealAlgDeg P.n) ∧
          (∀ α ∈ R, (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
          (∀ α ∈ R, α ∈ Set.Icc (s.leftPt s.k p + (s.leftPt s.k p + s.len s.k - s.leftPt s.k p) / 4)
            (s.leftPt s.k p + s.len s.k - (s.leftPt s.k p + s.len s.k - s.leftPt s.k p) / 4)) ∧
          (∀ α ∈ R, ∀ α' ∈ R, α ≠ α' → P.c2 * H ^ (-((P.n : ℝ) + 1)) ≤ |α - α'|) ∧
          P.c1' * H ^ (P.n + 1) * (s.leftPt s.k p + s.len s.k - s.leftPt s.k p) ≤ (R.card : ℝ) := by
      set a' := s.leftPt s.k p + s.len s.k / 4
      set b' := s.leftPt s.k p + s.len s.k - s.len s.k / 4
      have hlen_p : 0 < s.len s.k := s.hlen_pos s.k le_rfl
      obtain ⟨T0, hT0⟩ := hCor23_body a' b' (by dsimp only [a']; linarith)
        (by dsimp only [a', b']; linarith) (by dsimp only [b']; linarith)
      refine ⟨T0, fun T hT => ?_⟩
      obtain ⟨R, hR1, hR2, hR3⟩ := hT0 T hT
      refine ⟨R, fun α hα => ⟨(hR1 α hα).1, (hR1 α hα).2.1⟩, fun α hα => (hR1 α hα).2.2.2, ?_, ?_, ?_⟩
      · intro α hα
        have h := (hR1 α hα).2.2.1
        dsimp only [a', b'] at h
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · intro α hα α' hα' hne
        exact hR2 α hα α' hα' hne
      · dsimp only [a', b'] at hR3
        have hba : (s.leftPt s.k p + s.len s.k - s.len s.k / 4) -
            (s.leftPt s.k p + s.len s.k / 4) = s.len s.k / 2 := by ring
        rw [hba] at hR3
        dsimp only [heightOfT] at hR3
        unfold PruningParams.c1' PruningParams.c1
        push_cast
        linarith
    have hprop := proposition_3_1_inductive_child_selection P
      (s.leftPt s.k p) (s.leftPt s.k p + s.len s.k)
      (if 1 ≤ s.k then heightOfT P.n (T_seq (s.idx (s.k - 1))) else 0) hinv_p hreg
    simpa only [add_sub_cancel_left, heightOfT] using hprop
  choose T_star hT_star using fun p : {q // q ∈ validPathsFinset s.m s.k} => hstep_p p.1 p.2
  let T_max : ℕ := (validPathsFinset s.m s.k).attach.sup T_star
  -- Choose idx_k large enough to satisfy T_max ≤ T_seq idx_k, monotonicity, and (G1)-(G4).
  have hT_top : Tendsto T_seq atTop atTop := hT_strict.tendsto_atTop
  have hH_top : Tendsto (fun j => heightOfT P.n (T_seq j)) atTop atTop :=
    (heightOfT_tendsto_atTop P.n).comp hT_top
  have hdecay : Tendsto (fun H : ℝ => H ^ (P.n + 1) * P.Ψ H) atTop (nhds 0) :=
    lemma_2_6_i_tendsto_zero P.hΨ ⟨P.A, lt_trans zero_lt_one P.hA_gt, P.hA⟩
  have hlen_k_pos : 0 < s.len s.k := s.hlen_pos s.k le_rfl
  have hev_T : ∀ᶠ j in atTop, T_max ≤ T_seq j := hT_top.eventually (eventually_ge_atTop T_max)
  have hev_idx : ∀ᶠ j in atTop, 1 ≤ s.k → s.idx (s.k - 1) < j := by
    filter_upwards [eventually_ge_atTop (s.idx (s.k - 1) + 1)] with j hj _
    omega
  have hev_H2 : ∀ᶠ j in atTop, 2 ≤ heightOfT P.n (T_seq j) :=
    hH_top.eventually (eventually_ge_atTop 2)
  have hev_G1 : ∀ᶠ j in atTop,
      (P.c2 / 2) * (heightOfT P.n (T_seq j)) ^ (-((P.n : ℝ) + 1)) < s.len s.k := by
    have ht : Tendsto (fun H : ℝ => (P.c2 / 2) * H ^ (-((P.n : ℝ) + 1))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (P.n : ℝ) + 1)).const_mul (P.c2 / 2)
    exact (ht.comp hH_top).eventually (gt_mem_nhds hlen_k_pos)
  have hev_G2 : ∀ᶠ j in atTop,
      (heightOfT P.n (T_seq j)) ^ (P.n + 1) * P.Ψ (heightOfT P.n (T_seq j)) <
        P.c2 / (2 * P.κ) :=
    (hdecay.comp hH_top).eventually (gt_mem_nhds (div_pos P.c2_pos (by linarith [P.κ_pos])))
  have hev_G3 : ∀ᶠ j in atTop,
      4 ≤ (1 / 2) * P.c1' * (heightOfT P.n (T_seq j)) ^ (P.n + 1) * s.len s.k := by
    have ht : Tendsto (fun H : ℝ => (1 / 2) * P.c1' * H ^ (P.n + 1) * s.len s.k) atTop atTop := by
      have h1 : Tendsto (fun H : ℝ => ((1 / 2) * P.c1' * s.len s.k) * H ^ (P.n + 1)) atTop atTop :=
        (tendsto_pow_atTop (Nat.succ_ne_zero P.n)).const_mul_atTop
          (by have := P.c1'_pos; positivity)
      exact h1.congr fun H => by ring
    exact (ht.comp hH_top).eventually (eventually_ge_atTop 4)
  have hev_G4 : ∀ᶠ j in atTop,
      (s.len s.k) ^ (-((s.k + 1 : ℕ) : ℝ)) ≤ heightOfT P.n (T_seq j) :=
    hH_top.eventually (eventually_ge_atTop ((s.len s.k) ^ (-((s.k + 1 : ℕ) : ℝ))))
  obtain ⟨idx_k, hTk_ge, hidx_gt, hHk2, hG1, hG2, hG3, hG4⟩ :=
    (hev_T.and (hev_idx.and (hev_H2.and (hev_G1.and (hev_G2.and (hev_G3.and hev_G4)))))).exists
  set H_k : ℝ := heightOfT P.n (T_seq idx_k)
  set ℓ_k : ℝ := P.κ * P.Ψ H_k
  set Δ_k : ℝ := (P.c2 / 2) * H_k ^ (-((P.n : ℝ) + 1))
  have hHk_pos : 0 < H_k := by linarith
  have hHk_ge1 : 1 ≤ H_k := by linarith
  have hℓk_pos : 0 < ℓ_k := mul_pos P.κ_pos (P.hΨ.1 H_k hHk_ge1)
  have hℓk_lt_Δk : ℓ_k < Δ_k := by
    have h1 : H_k ^ (P.n + 1) * (P.κ * P.Ψ H_k) < P.c2 / 2 := by
      have := mul_lt_mul_of_pos_left hG2 P.κ_pos
      have hs : P.κ * (P.c2 / (2 * P.κ)) = P.c2 / 2 := by field_simp [P.κ_pos.ne']
      linarith
    have h2 : P.κ * P.Ψ H_k < (P.c2 / 2) * (H_k ^ (P.n + 1))⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ (pow_pos hHk_pos (P.n + 1))]; linarith
    have hrpow : H_k ^ (-((P.n : ℝ) + 1)) = (H_k ^ (P.n + 1))⁻¹ := by
      rw [Real.rpow_neg hHk_pos.le]; congr 1
      rw [show (P.n : ℝ) + 1 = ((P.n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    dsimp only [ℓ_k, Δ_k]; rw [hrpow]; exact h2
  set m_k : ℕ := Nat.floor ((1 / 2) * P.c1' * H_k ^ (P.n + 1) * s.len s.k)
  obtain ⟨hm_k_ge2, hm_k_half⟩ := floor_ge_two_and_half hG3
  -- For each valid parent p at level s.k, extract m_k distinct children from R_star.
  have hchildren : ∀ p : List ℕ, IsValidPath s.m s.k p →
      ∃ (childLeft : Fin m_k → ℝ) (childAlpha : Fin m_k → ℝ),
        (∀ i : Fin m_k,
          childAlpha i ∈ RealAlgDeg P.n ∧
          P.ε0 * H_k ≤ (naiveHeight (childAlpha i : ℂ) : ℝ) ∧
          (naiveHeight (childAlpha i : ℂ) : ℝ) ≤ H_k ∧
          Set.Icc (childLeft i) (childLeft i + ℓ_k) ⊆ candidateInterval P.Ψ P.c (childAlpha i) ∧
          Set.Icc (childLeft i) (childLeft i + ℓ_k) ⊆
            Set.Icc (s.leftPt s.k p) (s.leftPt s.k p + s.len s.k)) ∧
        (∀ i j : Fin m_k, i ≠ j →
          ∀ x ∈ Set.Icc (childLeft i) (childLeft i + ℓ_k),
          ∀ y ∈ Set.Icc (childLeft j) (childLeft j + ℓ_k),
          Δ_k ≤ |x - y|) ∧
        (∀ i : Fin m_k,
          SatisfiesInvariants P.n P.Ψ P.c P.δ0 P.κ (childLeft i) (childLeft i + ℓ_k) H_k) := by
    intro p hp
    have hp_mem : p ∈ validPathsFinset s.m s.k := (mem_validPathsFinset_iff s.m s.k p).mpr hp
    have hT_le : T_star ⟨p, hp_mem⟩ ≤ T_seq idx_k :=
      (Finset.le_sup (f := T_star) (Finset.mem_attach _ ⟨p, hp_mem⟩)).trans hTk_ge
    obtain ⟨R_star, leftJ, hR_info, hR_sep, hR_card, hR_inv⟩ := hT_star ⟨p, hp_mem⟩ (T_seq idx_k) hT_le
    have hmk_le_card : m_k ≤ R_star.card := Nat.floor_le_of_le hR_card
    obtain ⟨R', hR'_sub, hR'_card⟩ := Finset.exists_subset_card_eq hmk_le_card
    let e : R' ≃ Fin m_k := Fintype.equivFinOfCardEq (by simp [hR'_card])
    let childAlpha : Fin m_k → ℝ := fun i => (e.symm i).1
    let childLeft : Fin m_k → ℝ := fun i => leftJ (childAlpha i)
    have hmem_Rstar : ∀ i : Fin m_k, childAlpha i ∈ R_star :=
      fun i => hR'_sub (e.symm i).2
    refine ⟨childLeft, childAlpha, ?_, ?_, ?_⟩
    · intro i
      have h := hR_info (childAlpha i) (hmem_Rstar i)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.1.trans h.2.2.2.2⟩
    · intro i j hij
      have hne : childAlpha i ≠ childAlpha j := by
        intro heq
        apply hij
        have hsub : e.symm i = e.symm j := Subtype.ext heq
        exact e.symm.injective hsub
      exact hR_sep (childAlpha i) (hmem_Rstar i) (childAlpha j) (hmem_Rstar j) hne
    · intro i
      exact hR_inv (childAlpha i) (hmem_Rstar i)
  let newLeft : List ℕ → ℝ := fun q =>
    if h : ∃ p, IsValidPath s.m s.k p ∧ ∃ i : Fin m_k, q = p ++ [i.val] then
      (hchildren h.choose h.choose_spec.1).choose h.choose_spec.2.choose
    else 0
  have hnewLeft_eq : ∀ p (hp : IsValidPath s.m s.k p) (i : Fin m_k),
      newLeft (p ++ [i.val]) = (hchildren p hp).choose i := by
    intro p hp i
    have hex : ∃ p', IsValidPath s.m s.k p' ∧ ∃ i' : Fin m_k, p ++ [i.val] = p' ++ [i'.val] :=
      ⟨p, hp, i, rfl⟩
    simp only [newLeft, hex, ↓reduceDIte]
    have hpair := hex.choose_spec.2.choose_spec
    have happ := List.append_inj hpair (by rw [hp.1, hex.choose_spec.1.1])
    have hp_eq : hex.choose = p := happ.1.symm
    have hi_eq : hex.choose_spec.2.choose = i := Fin.ext (by
      have := happ.2
      simp only [List.cons.injEq, and_true] at this
      exact this.symm)
    rw [hi_eq]
    have hcongr : ∀ {p1 p2 : List ℕ} (h1 : IsValidPath s.m s.k p1) (h2 : IsValidPath s.m s.k p2),
        p1 = p2 → (hchildren p1 h1).choose i = (hchildren p2 h2).choose i := by
      rintro _ _ _ _ rfl; rfl
    exact hcongr hex.choose_spec.1 hp hp_eq
  -- Assemble the extended state s'
  let m' : ℕ → ℕ := Function.update s.m s.k m_k
  let idx' : ℕ → ℕ := Function.update s.idx s.k idx_k
  let len' : ℕ → ℝ := Function.update s.len (s.k + 1) ℓ_k
  let gap' : ℕ → ℝ := Function.update s.gap (s.k + 1) Δ_k
  let leftPt' : ℕ → List ℕ → ℝ := fun r q => if r = s.k + 1 then newLeft q else s.leftPt r q
  have hm'_lt : ∀ j, j < s.k → m' j = s.m j := fun j hj => Function.update_of_ne (by omega) _ _
  have hm'_eq : m' s.k = m_k := Function.update_self _ _ _
  have hidx'_lt : ∀ j, j < s.k → idx' j = s.idx j := fun j hj => Function.update_of_ne (by omega) _ _
  have hidx'_eq : idx' s.k = idx_k := Function.update_self _ _ _
  have hlen'_le : ∀ r, r ≤ s.k → len' r = s.len r := fun r hr => Function.update_of_ne (by omega) _ _
  have hlen'_eq : len' (s.k + 1) = ℓ_k := Function.update_self _ _ _
  have hgap'_le : ∀ r, r ≤ s.k → gap' r = s.gap r := fun r hr => Function.update_of_ne (by omega) _ _
  have hgap'_eq : gap' (s.k + 1) = Δ_k := Function.update_self _ _ _
  have hvp_congr : ∀ r, r ≤ s.k → ∀ p, IsValidPath m' r p ↔ IsValidPath s.m r p := by
    intro r hr p
    simp only [IsValidPath]
    constructor <;> rintro ⟨hlen, hlt⟩ <;> refine ⟨hlen, fun j hj => ?_⟩
    · have := hlt j hj; rwa [hm'_lt j (by omega)] at this
    · have := hlt j hj; rwa [hm'_lt j (by omega)]
  refine ⟨{
    k := s.k + 1
    m := m'
    hm := fun j hj => by
      by_cases h : j = s.k
      · subst h; rw [hm'_eq]; exact hm_k_ge2
      · rw [hm'_lt j (by omega)]; exact s.hm j (by omega)
    idx := idx'
    hidx_mono := fun i j hij hjk => by
      by_cases hj : j = s.k
      · subst hj
        rw [hidx'_eq, hidx'_lt i hij]
        by_cases hi : i = s.k - 1
        · subst hi; exact hidx_gt (by omega)
        · exact lt_trans (s.hidx_mono i (s.k - 1) (by omega) (by omega)) (hidx_gt (by omega))
      · rw [hidx'_lt i (by omega), hidx'_lt j (by omega)]
        exact s.hidx_mono i j hij (by omega)
    leftPt := leftPt'
    len := len'
    hlen_zero := by rw [hlen'_le 0 (Nat.zero_le _)]; exact s.hlen_zero
    hlen_pos := fun r hr => by
      by_cases h : r = s.k + 1
      · subst h; rw [hlen'_eq]; exact hℓk_pos
      · rw [hlen'_le r (by omega)]; exact s.hlen_pos r (by omega)
    hlen_eq := fun r h1 hr => by
      by_cases h : r = s.k + 1
      · subst h; simp [hlen'_eq, hidx'_eq, ℓ_k, H_k]
      · rw [hlen'_le r (by omega), hidx'_lt (r - 1) (by omega)]; exact s.hlen_eq r h1 (by omega)
    gap := gap'
    hgap_eq := fun r h1 hr => by
      by_cases h : r = s.k + 1
      · subst h; simp [hgap'_eq, hidx'_eq, Δ_k, H_k]
      · rw [hgap'_le r (by omega), hidx'_lt (r - 1) (by omega)]; exact s.hgap_eq r h1 (by omega)
    hgap_lt_len := fun r h1 hr => by
      by_cases h : r = s.k + 1
      · subst h
        simp only [hgap'_eq, Nat.add_sub_cancel, hlen'_le s.k le_rfl]
        exact hG1
      · rw [hgap'_le r (by omega), hlen'_le (r - 1) (by omega)]
        exact s.hgap_lt_len r h1 (by omega)
    hlen_lt_gap := fun r h1 hr => by
      by_cases h : r = s.k + 1
      · subst h; simp [hlen'_eq, hgap'_eq, hℓk_lt_Δk]
      · rw [hlen'_le r (by omega), hgap'_le r (by omega)]; exact s.hlen_lt_gap r h1 (by omega)
    hm_ge := fun r h1 hr => by
      by_cases h : r = s.k + 1
      · subst h
        simp only [Nat.add_sub_cancel, hidx'_eq, hlen'_le s.k le_rfl, hm'_eq]
        dsimp only [m_k, H_k] at hm_k_half ⊢
        linarith
      · rw [hidx'_lt (r - 1) (by omega), hlen'_le (r - 1) (by omega), hm'_lt (r - 1) (by omega)]
        exact s.hm_ge r h1 (by omega)
    hH_growth := fun r h2 hr => by
      by_cases h : r = s.k + 1
      · subst h
        simp only [Nat.add_sub_cancel, hidx'_eq, hlen'_le s.k le_rfl]
        exact hG4
      · rw [hidx'_lt (r - 1) (by omega), hlen'_le (r - 1) (by omega)]
        exact s.hH_growth r h2 (by omega)
    nesting := fun r hr p hp i hi => by
      by_cases h : r = s.k
      · subst h
        have hp' : IsValidPath s.m s.k p := (hvp_congr s.k le_rfl p).mp hp
        rw [hm'_eq] at hi
        have hspec := (hchildren p hp').choose_spec.choose_spec.1 ⟨i, hi⟩
        simp only [leftPt', ↓reduceIte,
          show s.k ≠ s.k + 1 by omega, hlen'_eq, hlen'_le s.k le_rfl, hnewLeft_eq p hp' ⟨i, hi⟩]
        exact hspec.2.2.2.2
      · have hr_lt : r < s.k := by omega
        have hp' : IsValidPath s.m r p := (hvp_congr r hr_lt.le p).mp hp
        rw [hm'_lt r hr_lt] at hi
        simp only [leftPt', show r + 1 ≠ s.k + 1 by omega, show r ≠ s.k + 1 by omega, ↓reduceIte,
          hlen'_le (r + 1) (by omega), hlen'_le r hr_lt.le]
        exact s.nesting r hr_lt p hp' i hi
    gap_sep := fun r hr p hp i j hi hj hij => by
      by_cases h : r = s.k
      · subst h
        have hp' : IsValidPath s.m s.k p := (hvp_congr s.k le_rfl p).mp hp
        rw [hm'_eq] at hi hj
        have hne : (⟨i, hi⟩ : Fin m_k) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
        have hsep := (hchildren p hp').choose_spec.choose_spec.2.1 ⟨i, hi⟩ ⟨j, hj⟩ hne
        simp only [leftPt', ↓reduceIte, hlen'_eq, hgap'_eq,
          hnewLeft_eq p hp' ⟨i, hi⟩, hnewLeft_eq p hp' ⟨j, hj⟩]
        exact hsep
      · have hr_lt : r < s.k := by omega
        have hp' : IsValidPath s.m r p := (hvp_congr r hr_lt.le p).mp hp
        rw [hm'_lt r hr_lt] at hi hj
        simp only [leftPt', show r + 1 ≠ s.k + 1 by omega, ↓reduceIte,
          hlen'_le (r + 1) (by omega), hgap'_le (r + 1) (by omega)]
        exact s.gap_sep r hr_lt p hp' i j hi hj hij
    hcand := fun r hr p hp i hi => by
      by_cases h : r = s.k
      · subst h
        have hp' : IsValidPath s.m s.k p := (hvp_congr s.k le_rfl p).mp hp
        rw [hm'_eq] at hi
        have hspec := (hchildren p hp').choose_spec.choose_spec.1 ⟨i, hi⟩
        refine ⟨(hchildren p hp').choose_spec.choose ⟨i, hi⟩, ?_⟩
        simp only [leftPt', ↓reduceIte, hlen'_eq, hidx'_eq, hnewLeft_eq p hp' ⟨i, hi⟩]
        exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
      · have hr_lt : r < s.k := by omega
        have hp' : IsValidPath s.m r p := (hvp_congr r hr_lt.le p).mp hp
        rw [hm'_lt r hr_lt] at hi
        simp only [leftPt', show r + 1 ≠ s.k + 1 by omega, ↓reduceIte,
          hlen'_le (r + 1) (by omega), hidx'_lt r hr_lt]
        exact s.hcand r hr_lt p hp' i hi
    hinv := fun q hq => by
      have hne : q ≠ [] := by intro h; have := hq.1; simp [h] at this
      let p := q.dropLast
      let i := q[s.k]'(by have := hq.1; omega)
      have hq_eq : q = p ++ [i] := by
        have hlast : q.getLast hne = i := by
          rw [List.getLast_eq_getElem]; congr 1; simp [hq.1]
        rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
      have hi_lt : i < m_k := by
        have := hq.2 s.k (Nat.lt_succ_self s.k)
        rwa [hm'_eq] at this
      have hp' : IsValidPath s.m s.k p := by
        refine ⟨by simp [p, List.length_dropLast, hq.1], fun j hj => ?_⟩
        have h1 : p[j]'(by simp [p, List.length_dropLast, hq.1]; omega) =
            q[j]'(by have := hq.1; omega) := List.getElem_dropLast _
        rw [h1]
        have := hq.2 j (Nat.lt_trans hj (Nat.lt_succ_self s.k))
        rwa [hm'_lt j hj] at this
      simp only [leftPt', ↓reduceIte, hlen'_eq, Nat.add_sub_cancel, hidx'_eq,
        hq_eq, hnewLeft_eq p hp' ⟨i, hi_lt⟩]
      exact (hchildren p hp').choose_spec.choose_spec.2.2 ⟨i, hi_lt⟩
  }, rfl, hm'_lt, hidx'_lt, hlen'_le, hgap'_le, fun r hr _ => by simp [leftPt', show r ≠ s.k + 1 by omega]⟩

/-- Convert a `FinPath m k` to a `List ℕ` of length `k`. -/
private def finPathToList {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) : List ℕ :=
  List.ofFn (fun j : Fin k => (p j).val)

private lemma isValidPath_finPathToList {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) :
    IsValidPath m k (finPathToList p) := by
  refine ⟨by simp [finPathToList], fun j hj => ?_⟩
  simp [finPathToList, (p ⟨j, hj⟩).2]

private lemma finPathToList_snoc {m : ℕ → ℕ} {k : ℕ} (p : FinPath m k) (i : Fin (m k)) :
    finPathToList (FinPath.snoc p i) = finPathToList p ++ [i.val] := by
  apply List.ext_getElem
  · simp [finPathToList]
  · intro j hj1 hj2
    simp only [finPathToList, List.getElem_ofFn]
    by_cases hjk : j < k
    · rw [List.getElem_append_left (by simp [hjk])]
      simp [FinPath.snoc, hjk]
    · have hj_eq : j = k := by simp [finPathToList] at hj1; omega
      subst hj_eq
      rw [List.getElem_append_right (by simp)]
      simp [FinPath.snoc]

/-! ## Section 2: Proposition 4.1 (`cantor_exists_and_dimH`) -/

/-- **Proposition 4.1 (Recursive Cantor Set Construction & Dimension)**
(Sections 4.2–4.3 & 5.3): given `n ≥ 1`, an approximation function `Ψ` satisfying `(D)` and `(T)`,
and the regular-system input of Corollary 2.3, there exists `c_* > 0` and a nonempty Cantor set
inside `EStarUniform n Ψ c_*` attaining `dimH = dimFormula n Ψ`. -/
theorem cantor_exists_and_dimH (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ → ℝ)
    (hΨ : IsApproxFunc Ψ) (hD : HasDoubling Ψ) (hT : HasGeomTailDecay n Ψ)
    (hCor23 : ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (2 : ℝ) ^ (n * (n + 1)) * H ^ (-((n : ℝ) + 1)) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-(n * (n + 1) : ℝ))) * H ^ (n + 1) * (b - a) ≤ (R.card : ℝ)) :
    ∃ c_star : ℝ, 0 < c_star ∧
      (EStarUniform n Ψ c_star).Nonempty ∧
      dimH (EStarUniform n Ψ c_star) = dimFormula n Ψ ∧
      dimH (EStar n Ψ) = dimFormula n Ψ := by
  obtain ⟨C₁, hC₁_pos, hC₁_le, hCor23_body⟩ := hCor23
  obtain ⟨D, hD_ge, hD_bound⟩ := hD
  obtain ⟨A, hA_pos, hA_bound⟩ := hT
  have hA_gt : 1 < A := lemma_2_6_i_A_gt_one hΨ hA_bound
  let P : PruningParams := ⟨n, hn, C₁, hC₁_pos, hC₁_le, Ψ, hΨ, D, hD_ge, hD_bound, A, hA_gt, hA_bound⟩
  obtain ⟨T_seq, hT_strict, _hT_ge1, hT_tend⟩ := lemma_2_6_iii n hn hΨ ⟨D, hD_ge, hD_bound⟩ ⟨A, hA_pos, hA_bound⟩
  -- Build the infinite sequence of coherent Cantor states by recursion.
  let nextFn (s : CantorState P T_seq) : CantorState P T_seq :=
    (exists_nextCantorState P T_seq hT_strict hCor23_body s).choose
  have hnext (s : CantorState P T_seq) :=
    (exists_nextCantorState P T_seq hT_strict hCor23_body s).choose_spec
  let state : ℕ → CantorState P T_seq := fun k => Nat.rec (baseCantorState P T_seq) (fun _ s => nextFn s) k
  have hstate_k : ∀ k, (state k).k = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (hnext (state k)).1.trans (by rw [ih])
  -- Coherence between state t and earlier states.
  have hcohere_m : ∀ {t k j}, j < k → k ≤ t → (state t).m j = (state k).m j := by
    intro t k j hjk hkt
    induction t with
    | zero => have : k = 0 := Nat.eq_zero_of_le_zero hkt; subst this; omega
    | succ t ih =>
      by_cases h : k = t + 1
      · subst h; rfl
      · have hkt' : k ≤ t := by omega
        calc (state (t + 1)).m j
            = (state t).m j := (hnext (state t)).2.1 j (by rw [hstate_k]; omega)
          _ = (state k).m j := ih hkt'
  have hcohere_idx : ∀ {t k j}, j < k → k ≤ t → (state t).idx j = (state k).idx j := by
    intro t k j hjk hkt
    induction t with
    | zero => have : k = 0 := Nat.eq_zero_of_le_zero hkt; subst this; omega
    | succ t ih =>
      by_cases h : k = t + 1
      · subst h; rfl
      · have hkt' : k ≤ t := by omega
        calc (state (t + 1)).idx j
            = (state t).idx j := (hnext (state t)).2.2.1 j (by rw [hstate_k]; omega)
          _ = (state k).idx j := ih hkt'
  have hcohere_len : ∀ {t k r}, r ≤ k → k ≤ t → (state t).len r = (state k).len r := by
    intro t k r hrk hkt
    induction t with
    | zero => have : k = 0 := Nat.eq_zero_of_le_zero hkt; subst this; rfl
    | succ t ih =>
      by_cases h : k = t + 1
      · subst h; rfl
      · have hkt' : k ≤ t := by omega
        calc (state (t + 1)).len r
            = (state t).len r := (hnext (state t)).2.2.2.1 r (by rw [hstate_k]; omega)
          _ = (state k).len r := ih hkt'
  have hcohere_gap : ∀ {t k r}, r ≤ k → k ≤ t → (state t).gap r = (state k).gap r := by
    intro t k r hrk hkt
    induction t with
    | zero => have : k = 0 := Nat.eq_zero_of_le_zero hkt; subst this; rfl
    | succ t ih =>
      by_cases h : k = t + 1
      · subst h; rfl
      · have hkt' : k ≤ t := by omega
        calc (state (t + 1)).gap r
            = (state t).gap r := (hnext (state t)).2.2.2.2.1 r (by rw [hstate_k]; omega)
          _ = (state k).gap r := ih hkt'
  have hcohere_leftPt : ∀ {t k r} p, r ≤ k → k ≤ t →
      (state t).leftPt r p = (state k).leftPt r p := by
    intro t k r p hrk hkt
    induction t with
    | zero => have : k = 0 := Nat.eq_zero_of_le_zero hkt; subst this; rfl
    | succ t ih =>
      by_cases h : k = t + 1
      · subst h; rfl
      · have hkt' : k ≤ t := by omega
        calc (state (t + 1)).leftPt r p
            = (state t).leftPt r p := (hnext (state t)).2.2.2.2.2 r (by rw [hstate_k]; omega) p
          _ = (state k).leftPt r p := ih hkt'
  -- Diagonal global sequences.
  let mG : ℕ → ℕ := fun j => (state (j + 1)).m j
  let idxG : ℕ → ℕ := fun j => (state (j + 1)).idx j
  let lenG : ℕ → ℝ := fun r => (state r).len r
  let gapG : ℕ → ℝ := fun r => (state r).gap r
  let leftPtG : ∀ k, FinPath mG k → ℝ := fun k p => (state k).leftPt k (finPathToList p)
  let H_lev : ℕ → ℝ := fun k => heightOfT n (T_seq (idxG (k - 1)))
  have hvp_eq : ∀ k p, IsValidPath mG k p ↔ IsValidPath (state k).m k p := by
    intro k p
    simp only [IsValidPath]
    constructor <;> rintro ⟨hlen, hlt⟩ <;> refine ⟨hlen, fun j hj => ?_⟩
    · have := hlt j hj
      dsimp only [mG] at this
      rwa [← hcohere_m (t := k) (k := j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)] at this
    · have := hlt j hj
      dsimp only [mG]
      rwa [← hcohere_m (t := k) (k := j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)]
  -- Package into HomogeneousCantorTree.
  let T : HomogeneousCantorTree := {
    m := mG
    hm := fun j => (state (j + 1)).hm j (by rw [hstate_k (j + 1)]; exact Nat.lt_succ_self j)
    leftPt := leftPtG
    len := lenG
    len_zero := (state 0).hlen_zero
    len_pos := fun k => (state k).hlen_pos k (by rw [hstate_k k])
    nesting := fun k p i => by
      have hnest := (state (k + 1)).nesting k (by rw [hstate_k (k + 1)]; exact Nat.lt_succ_self k)
        (finPathToList p) ((hvp_eq k _).mp (isValidPath_finPathToList p) |> fun ⟨hl, hlt⟩ =>
          ⟨hl, fun j hj => by rw [hcohere_m hj (Nat.le_succ k)]; exact hlt j hj⟩)
        i.val (i.2)
      dsimp only [leftPtG, lenG]
      rw [finPathToList_snoc]
      have h1 : (state (k + 1)).leftPt k (finPathToList p) = (state k).leftPt k (finPathToList p) :=
        hcohere_leftPt _ le_rfl (Nat.le_succ k)
      have h2 : (state (k + 1)).len k = (state k).len k :=
        hcohere_len le_rfl (Nat.le_succ k)
      rwa [h1, h2] at hnest
    gap := gapG
    gap_sep := fun k p i j hij => by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hsep := (state (k + 1)).gap_sep k (by rw [hstate_k (k + 1)]; exact Nat.lt_succ_self k)
        (finPathToList p) ((hvp_eq k _).mp (isValidPath_finPathToList p) |> fun ⟨hl, hlt⟩ =>
          ⟨hl, fun r hr => by rw [hcohere_m hr (Nat.le_succ k)]; exact hlt r hr⟩)
        i.val j.val i.2 j.2 hne
      dsimp only [leftPtG, lenG, gapG]
      rw [finPathToList_snoc, finPathToList_snoc]
      exact hsep
  }
  -- Verify monotonicity of idxG and limit properties for Proposition 5.2.
  have hidxG_strict : StrictMono idxG := strictMono_nat_of_lt_succ fun j => by
    have h := (state (j + 2)).hidx_mono j (j + 1) (Nat.lt_succ_self j) (by rw [hstate_k (j + 2)]; omega)
    have h1 : (state (j + 2)).idx j = idxG j :=
      hcohere_idx (t := j + 2) (k := j + 1) (Nat.lt_succ_self j) (Nat.le_succ (j + 1))
    rwa [h1] at h
  have hH_top : Tendsto H_lev atTop atTop := by
    have h1 : Tendsto (fun k => heightOfT n (T_seq (idxG k))) atTop atTop :=
      (heightOfT_tendsto_atTop n).comp (hT_strict.tendsto_atTop.comp hidxG_strict.tendsto_atTop)
    exact (h1.comp (tendsto_sub_atTop_nat 1))
  have hlim : Tendsto (fun k => ((-Real.log (Ψ (H_lev k)) / Real.log (H_lev k) : ℝ) : EReal))
      atTop (nhds (lowerOrder Ψ)) := by
    have h1 : Tendsto (fun k => ((-Real.log (Ψ (heightOfT n (T_seq (idxG k)))) /
        Real.log (heightOfT n (T_seq (idxG k))) : ℝ) : EReal)) atTop (nhds (lowerOrder Ψ)) :=
      hT_tend.comp hidxG_strict.tendsto_atTop
    exact h1.comp (tendsto_sub_atTop_nat 1)
  have hdim_ge : dimFormula n Ψ ≤ dimH T.cantorSet :=
    proposition_5_2_cantor_dimH_ge T n hn Ψ hΨ H_lev P.c1' P.c2 P.κ
      P.c1'_pos P.c2_pos P.κ_pos
      (fun k hk => by
        have h := (state k).hlen_eq k hk (by rw [hstate_k k])
        have hidx_eq : (state k).idx (k - 1) = idxG (k - 1) :=
          hcohere_idx (t := k) (k := (k - 1) + 1) (Nat.lt_succ_self _) (by omega)
        rwa [hidx_eq] at h)
      (fun k hk => by
        have h := (state k).hgap_eq k hk (by rw [hstate_k k])
        have hidx_eq : (state k).idx (k - 1) = idxG (k - 1) :=
          hcohere_idx (t := k) (k := (k - 1) + 1) (Nat.lt_succ_self _) (by omega)
        rwa [hidx_eq] at h)
      (fun k hk => by
        have h := (state k).hgap_lt_len k hk (by rw [hstate_k k])
        have hlen_eq : (state k).len (k - 1) = lenG (k - 1) :=
          hcohere_len le_rfl (by omega)
        rwa [hlen_eq] at h)
      (fun k hk => (state k).hlen_lt_gap k hk (by rw [hstate_k k]))
      (fun k hk => by
        have h := (state k).hm_ge k hk (by rw [hstate_k k])
        have hidx_eq : (state k).idx (k - 1) = idxG (k - 1) :=
          hcohere_idx (t := k) (k := (k - 1) + 1) (Nat.lt_succ_self _) (by omega)
        have hlen_eq : (state k).len (k - 1) = lenG (k - 1) :=
          hcohere_len le_rfl (by omega)
        have hm_eq : (state k).m (k - 1) = mG (k - 1) :=
          hcohere_m (t := k) (k := (k - 1) + 1) (Nat.lt_succ_self _) (by omega)
        rw [hidx_eq, hlen_eq, hm_eq] at h
        exact h)
      (fun k hk2 => by
        have h := (state k).hH_growth k hk2 (by rw [hstate_k k])
        have hidx_eq : (state k).idx (k - 1) = idxG (k - 1) :=
          hcohere_idx (t := k) (k := (k - 1) + 1) (Nat.lt_succ_self _) (by omega)
        have hlen_eq : (state k).len (k - 1) = lenG (k - 1) :=
          hcohere_len le_rfl (by omega)
        rwa [hidx_eq, hlen_eq] at h)
      hlim hH_top
  -- Section 4.3: T.cantorSet ⊆ EStarUniform n Ψ c_star.
  let c_star : ℝ := min P.c (complexSepConst n / (A * Ψ 1 * (2 : ℝ) ^ (n + 1)))
  have hc_star_pos : 0 < c_star := by
    refine lt_min P.c_pos ?_
    have h1 : 0 < complexSepConst n := complexSepConst_pos n
    have h2 : 0 < Ψ 1 := hΨ.1 1 le_rfl
    positivity
  have hsub_EStarU : T.cantorSet ⊆ EStarUniform n Ψ c_star := by
    intro ξ hξ
    have hW : ξ ∈ WStar n Ψ := by
      -- For every k ≥ 1, extract α_k ∈ RealAlgDeg n with ε0 * H_lev k ≤ H(α_k) and |ξ - α_k| ≤ Ψ(H(α_k)).
      have happrox : ∀ k : ℕ, 1 ≤ k → ∃ α : ℂ, α ∈ AlgebraicOfDegLe n ∧
          P.ε0 * H_lev k ≤ (naiveHeight α : ℝ) ∧ ‖(ξ : ℂ) - α‖ ≤ Ψ (naiveHeight α) := by
        intro k hk
        have hlvl := Set.mem_iInter.mp hξ k
        rw [HomogeneousCantorTree.level, Set.mem_iUnion] at hlvl
        obtain ⟨p, hp⟩ := hlvl
        let q := finPathToList p
        have hq_vp : IsValidPath (state k).m k q := (hvp_eq k q).mp (isValidPath_finPathToList p)
        have hq_ne : q ≠ [] := by intro h; have := hq_vp.1; simp [h] at this; omega
        let pk : List ℕ := q.dropLast
        let ik : ℕ := q[k - 1]'(by rw [hq_vp.1]; omega)
        have hlist_eq : q = pk ++ [ik] := by
          have hlast : q.getLast hq_ne = ik := by
            rw [List.getLast_eq_getElem]; congr 1; simp [hq_vp.1]
          rw [← hlast]; exact (List.dropLast_append_getLast hq_ne).symm
        have hpk_vp : IsValidPath (state k).m (k - 1) pk := by
          refine ⟨by simp [pk, List.length_dropLast, hq_vp.1], fun j hj => ?_⟩
          have h1 : pk[j]'(by simp [pk, List.length_dropLast, hq_vp.1]; omega) =
              q[j]'(by rw [hq_vp.1]; omega) := List.getElem_dropLast _
          rw [h1]
          exact hq_vp.2 j (by omega)
        have hik_lt : ik < (state k).m (k - 1) := hq_vp.2 (k - 1) (by omega)
        have hc := (state k).hcand (k - 1) (by rw [hstate_k k]; omega) pk hpk_vp ik hik_lt
        have hk_eq : (k - 1) + 1 = k := by omega
        rw [hk_eq, ← hlist_eq] at hc
        obtain ⟨α, hα_deg, hα_lo, _hα_hi, hα_cand⟩ := hc
        have hidx_eq : (state k).idx (k - 1) = idxG (k - 1) :=
          hcohere_idx (t := k) (k := (k - 1) + 1) (Nat.lt_succ_self _) (by omega)
        rw [hidx_eq] at hα_lo
        have hξ_cand : ξ ∈ candidateInterval Ψ P.c α := hα_cand hp
        have hΨ_pos : 0 < Ψ (naiveHeight (α : ℂ)) :=
          hΨ.1 _ (by exact_mod_cast naiveHeight_pos hα_deg.1)
        refine ⟨(α : ℂ), ⟨hα_deg.1, hα_deg.2.le⟩, hα_lo, ?_⟩
        have hnorm_eq : ‖(ξ : ℂ) - (α : ℂ)‖ = |ξ - α| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq, abs_le]
        exact ⟨by linarith [hξ_cand.1, hξ_cand.2, mul_pos P.c_pos hΨ_pos],
               by linarith [hξ_cand.1, hξ_cand.2, mul_pos P.c_pos hΨ_pos]⟩
      by_contra hfin
      rw [WStar, Set.mem_ofPred_eq, Set.not_infinite] at hfin
      let M : ℝ := ((hfin.toFinset.sup (fun α => naiveHeight α) : ℕ) : ℝ)
      have hε0H_top : Tendsto (fun k => P.ε0 * H_lev k) atTop atTop :=
        hH_top.const_mul_atTop P.ε0_pos
      obtain ⟨k, hk1, hk_gt⟩ :=
        ((eventually_ge_atTop 1).and (hε0H_top.eventually (eventually_gt_atTop M))).exists
      obtain ⟨α, hα_deg, hα_lo, hα_app⟩ := happrox k hk1
      have hα_mem : α ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hα_deg, hα_app⟩
      have hle_M : (naiveHeight α : ℝ) ≤ M :=
        Nat.cast_le.mpr (Finset.le_sup (f := naiveHeight) hα_mem)
      linarith
    have hlow : ∀ α ∈ AlgebraicOfDegLe n, c_star * Ψ (naiveHeight α) ≤ ‖(ξ : ℂ) - α‖ := by
      intro α hα
      have hH_nat : 1 ≤ naiveHeight α := naiveHeight_pos hα.1
      have hH_ge1 : (1 : ℝ) ≤ (naiveHeight α : ℝ) := by exact_mod_cast hH_nat
      by_cases him : α.im = 0
      · -- Real algebraic number: use invariant (I1).
        have hα_eq : (α.re : ℂ) = α := Complex.ext rfl (by simp [him])
        have hβ_deg : α.re ∈ RealAlgDegLe n := by
          show (α.re : ℂ) ∈ AlgebraicOfDegLe n
          rwa [hα_eq]
        obtain ⟨k, hk1, hk_ge⟩ :=
          ((eventually_ge_atTop 1).and (hH_top.eventually (eventually_ge_atTop (naiveHeight (α.re : ℂ) : ℝ)))).exists
        have hlvl := Set.mem_iInter.mp hξ k
        rw [HomogeneousCantorTree.level, Set.mem_iUnion] at hlvl
        obtain ⟨p, hp⟩ := hlvl
        have hvp : IsValidPath (state k).m (state k).k (finPathToList p) := by
          rw [hstate_k k]; exact (hvp_eq k _).mp (isValidPath_finPathToList p)
        have hinv := (state k).hinv (finPathToList p) hvp
        have hidx_eq : (state k).idx (k - 1) = idxG (k - 1) :=
          hcohere_idx (t := k) (k := (k - 1) + 1) (Nat.lt_succ_self _) (by omega)
        have hI1 := hinv.2.2.2.1 α.re hβ_deg (by
          simp only [hstate_k k, hk1, ↓reduceIte, hidx_eq]
          exact hk_ge)
        rw [hstate_k k] at hI1
        have hnot_ball : ξ ∉ forbiddenBall Ψ P.c α.re := Set.disjoint_left.mp hI1 hp
        have hΨ_pos : 0 < Ψ (naiveHeight (α.re : ℂ)) :=
          hΨ.1 (naiveHeight (α.re : ℂ)) (by rw [hα_eq]; exact hH_ge1)
        have hcΨ_le : P.c * Ψ (naiveHeight (α.re : ℂ)) ≤ |ξ - α.re| := by
          rw [forbiddenBall, Set.mem_Ioo, not_and_or] at hnot_ball
          push Not at hnot_ball
          rcases hnot_ball with h | h
          · rw [abs_of_nonpos (by linarith [mul_pos P.c_pos hΨ_pos])]
            linarith
          · rw [abs_of_nonneg (by linarith [mul_pos P.c_pos hΨ_pos])]
            linarith
        have hnorm_eq : ‖(ξ : ℂ) - α‖ = |ξ - α.re| := by
          conv_lhs => rw [← hα_eq]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq, ← hα_eq]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hΨ_pos.le).trans hcΨ_le
      · -- Non-real algebraic number: use Lemma 2.5 + Lemma 2.6(i).
        have hsep := lemma_2_5_complex_root_sep n hn α hα him ξ
        have hupp := lemma_2_6_i_bound hΨ hA_bound (naiveHeight α : ℝ) hH_ge1
        set C0 : ℝ := A * Ψ 1 * (2 : ℝ) ^ (n + 1)
        have hC0_pos : 0 < C0 := by have := hΨ.1 1 le_rfl; positivity
        have hpow_le : (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1)) ≤
            (naiveHeight α : ℝ) ^ (-((n : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hH_ge1 (by linarith)
        calc c_star * Ψ (naiveHeight α)
            ≤ (complexSepConst n / C0) * (C0 * (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1))) :=
              mul_le_mul (min_le_right _ _) hupp (hΨ.1 _ hH_ge1).le (by positivity [complexSepConst_pos n])
          _ = complexSepConst n * (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1)) := by
              field_simp [hC0_pos.ne']
          _ ≤ complexSepConst n * (naiveHeight α : ℝ) ^ (-((n : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hpow_le (complexSepConst_pos n).le
          _ ≤ ‖(ξ : ℂ) - α‖ := hsep
    exact ⟨⟨hW, c_star, hc_star_pos, hlow⟩, hlow⟩
  have hsub_EStar : EStarUniform n Ψ c_star ⊆ EStar n Ψ := fun _ h => h.1
  have hdim_upp : dimH (EStar n Ψ) ≤ dimFormula n Ψ :=
    dimH_eStar_le n hn Ψ hΨ ⟨D, hD_ge, hD_bound⟩ ⟨A, hA_pos, hA_bound⟩
  have hdim_EStarU : dimH (EStarUniform n Ψ c_star) = dimFormula n Ψ :=
    le_antisymm ((dimH_mono hsub_EStar).trans hdim_upp) (hdim_ge.trans (dimH_mono hsub_EStarU))
  have hdim_EStar : dimH (EStar n Ψ) = dimFormula n Ψ :=
    le_antisymm hdim_upp (hdim_EStarU ▸ dimH_mono hsub_EStar)
  exact ⟨c_star, hc_star_pos, T.cantorSet_nonempty.mono hsub_EStarU, hdim_EStarU, hdim_EStar⟩

/-! ## Section 3: Full Theorem 1.2 & Theorem 1.1 Assembly (Section 5.3) -/

/-- **Theorem 1.2 (assembled from the pillars)**: combines `cantor_exists_and_dimH` with
Schmidt's Subspace Theorem (`hSchmidt`) to establish transcendence of every element of
`EStar n Ψ` alongside the exact Hausdorff dimension. -/
theorem theorem_1_2_of_pillars (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ → ℝ)
    (hΨ : IsApproxFunc Ψ) (hD : HasDoubling Ψ) (hT : HasGeomTailDecay n Ψ)
    (hCor23 : ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (2 : ℝ) ^ (n * (n + 1)) * H ^ (-((n : ℝ) + 1)) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-(n * (n + 1) : ℝ))) * H ^ (n + 1) * (b - a) ≤ (R.card : ℝ))
    (hSchmidt : ∀ (ξ : ℝ), IsAlgebraic ℚ (ξ : ℂ) → n < (minpoly ℚ (ξ : ℂ)).natDegree →
      ∀ ε : ℝ, 0 < ε →
        {α : ℂ | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ n ∧
          ‖(ξ : ℂ) - α‖ < (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε)}.Finite) :
    ∃ c_star : ℝ, 0 < c_star ∧
      (EStarUniform n Ψ c_star).Nonempty ∧
      (∀ ξ ∈ EStar n Ψ, Transcendental ℚ ξ) ∧
      dimH (EStarUniform n Ψ c_star) = dimFormula n Ψ ∧
      dimH (EStar n Ψ) = dimFormula n Ψ := by
  obtain ⟨c_star, hc_star_pos, hne, hdimU, hdim⟩ :=
    cantor_exists_and_dimH n hn Ψ hΨ hD hT hCor23
  refine ⟨c_star, hc_star_pos, hne, ?_, hdimU, hdim⟩
  intro ξ hξ hξ_alg
  have hξ_algC : IsAlgebraic ℚ (ξ : ℂ) := by
    obtain ⟨p, hp0, hpeval⟩ := hξ_alg
    refine ⟨p, hp0, ?_⟩
    have hmap := congrArg (Complex.ofRealHom) hpeval
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range] using hmap
  by_cases hd : (minpoly ℚ (ξ : ℂ)).natDegree ≤ n
  · -- Degree ≤ n contradicts the uniform lower bound c * Ψ(H(ξ)) ≤ |ξ - ξ| = 0.
    obtain ⟨c, hc_pos, hc_low⟩ := hξ.2
    have hself := hc_low (ξ : ℂ) ⟨hξ_algC, hd⟩
    simp only [sub_self, norm_zero] at hself
    have hH1 : (1 : ℝ) ≤ (naiveHeight (ξ : ℂ) : ℝ) := by
      exact_mod_cast naiveHeight_pos hξ_algC
    have hpos : 0 < c * Ψ (naiveHeight (ξ : ℂ)) := mul_pos hc_pos (hΨ.1 _ hH1)
    linarith
  · -- Degree > n contradicts Schmidt's Subspace Theorem + λ(Ψ) > n + 1.
    push Not at hd
    have hgt : (((n : ℝ) + 1 : ℝ) : EReal) < lowerOrder Ψ :=
      lemma_2_6_i_lowerOrder_gt hΨ hT
    obtain ⟨t_e, ht_lo, ht_hi⟩ := exists_between hgt
    cases t_e with
    | bot => exact absurd ht_lo not_lt_bot
    | top => exact absurd ht_hi not_top_lt
    | coe t =>
      have ht_gt : (n : ℝ) + 1 < t := EReal.coe_lt_coe_iff.mp ht_lo
      set ε : ℝ := (t - ((n : ℝ) + 1)) / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; linarith
      have hev : ∀ᶠ H : ℝ in atTop,
          (t : EReal) < ((-Real.log (Ψ H) / Real.log H : ℝ) : EReal) :=
        Filter.eventually_lt_of_lt_liminf ht_hi
      obtain ⟨H0, hH0⟩ := Filter.eventually_atTop.mp hev
      have hfin_schmidt := hSchmidt ξ hξ_algC hd ε hε_pos
      have hfin_small := finite_algebraicOfDegLe_height_le n (max H0 2)
      refine hξ.1 ((hfin_schmidt.union hfin_small).subset ?_)
      intro α ⟨hα_deg, hα_app⟩
      by_cases hH_big : max H0 2 ≤ (naiveHeight α : ℝ)
      · left
        have hH_ge2 : (2 : ℝ) ≤ (naiveHeight α : ℝ) := le_trans (le_max_right _ _) hH_big
        have hH_pos : 0 < (naiveHeight α : ℝ) := by linarith
        have hH1 : 1 ≤ (naiveHeight α : ℝ) := by linarith
        have hlogH : 0 < Real.log (naiveHeight α : ℝ) :=
          Real.log_pos (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hH_big))
        have hlt := EReal.coe_lt_coe_iff.mp (hH0 _ (le_trans (le_max_left _ _) hH_big))
        have h1 : t * Real.log (naiveHeight α : ℝ) < -Real.log (Ψ (naiveHeight α)) :=
          (lt_div_iff₀ hlogH).mp hlt
        have hΨ_lt : Ψ (naiveHeight α) < (naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε) := by
          have h2 : Real.log (Ψ (naiveHeight α)) <
              Real.log ((naiveHeight α : ℝ) ^ (-((n : ℝ) + 1) - ε)) := by
            rw [Real.log_rpow hH_pos]
            have : (-((n : ℝ) + 1) - ε) * Real.log (naiveHeight α : ℝ) >
                -t * Real.log (naiveHeight α : ℝ) := by
              have : -t < -((n : ℝ) + 1) - ε := by dsimp only [ε]; linarith
              exact mul_lt_mul_of_pos_right this hlogH
            linarith
          exact (Real.log_lt_log_iff (hΨ.1 _ hH1) (Real.rpow_pos_of_pos hH_pos _)).mp h2
        exact ⟨hα_deg.1, hα_deg.2, lt_of_le_of_lt hα_app hΨ_lt⟩
      · right
        exact ⟨hα_deg, le_of_not_ge hH_big⟩

/-- **Theorem 1.1 (Power-law specialization of Theorem 1.2)**:
for every `n ≥ 1` and `τ > 1`, `dimH (EStarPowUniform n τ c_star) = dimH (EStarPow n τ) = 1 / τ`. -/
theorem theorem_1_1_of_theorem_1_2
    (h12 : ∀ (n : ℕ), 1 ≤ n → ∀ (Ψ : ℝ → ℝ),
      IsApproxFunc Ψ → HasDoubling Ψ → HasGeomTailDecay n Ψ →
      ∃ c_star : ℝ, 0 < c_star ∧
        (EStarUniform n Ψ c_star).Nonempty ∧
        (∀ ξ ∈ EStar n Ψ, Transcendental ℚ ξ) ∧
        dimH (EStarUniform n Ψ c_star) = dimFormula n Ψ ∧
        dimH (EStar n Ψ) = dimFormula n Ψ)
    (n : ℕ) (hn : 1 ≤ n) (τ : ℝ) (hτ : 1 < τ) :
    ∃ c_star : ℝ, 0 < c_star ∧
      dimH (EStarPowUniform n τ c_star) = ENNReal.ofReal (1 / τ) ∧
      dimH (EStarPow n τ) = ENNReal.ofReal (1 / τ) ∧
      (EStarPow n τ).Nonempty ∧
      ∀ ξ ∈ EStarPow n τ, Transcendental ℚ ξ := by
  obtain ⟨c_star, hc_pos, hne, htrans, hdimU, hdim⟩ :=
    h12 n hn (psiPow n τ) (psiPow_isApproxFunc n τ hτ)
      (psiPow_hasDoubling n τ hτ) (psiPow_hasGeomTailDecay n τ hτ)
  rw [psiPow_dimFormula n τ hτ] at hdimU hdim
  exact ⟨c_star, hc_pos, hdimU, hdim, hne.mono (fun _ h => h.1), htrans⟩

end ExactOrderAlgebraic
