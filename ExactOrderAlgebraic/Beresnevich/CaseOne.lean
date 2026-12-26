import ExactOrderAlgebraic.Beresnevich.HeightAndPoly
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Case `n = 1` of Beresnevich's Regular System Theorem

Elementary proof of Theorem 2.1 for `n = 1` with explicit constant `C₁ = 1 / 16`,
using reduced fractions `p / q ∈ [a, b]` with `1 ≤ q ≤ Nat.sqrt T`.
-/

open scoped Polynomial

namespace ExactOrderAlgebraic.Beresnevich

/-! ### Elementary sum bounds for the coprime fraction count -/

/-- `∑_{d=2}^Q 1/d^2 ≤ 3/4`. -/
private lemma sum_inv_sq_le_three_fourths (Q : ℕ) :
    ∑ d ∈ Finset.Icc 2 Q, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 := by
  have htelescope : ∀ M : ℕ, 2 ≤ M →
      ∑ d ∈ Finset.Icc 3 M, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 2 - 1 / (M : ℝ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < 2
      · by_cases hk1 : k = 1
        · subst hk1; simp
        · omega
      · by_cases hk2 : k = 2
        · subst hk2; norm_num
        · have hk3 : 3 ≤ k := by omega
          have hsplit : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hih := ih (by omega)
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
              1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
            rw [div_sub_div _ _ (ne_of_gt hkpos) (ne_of_gt hk1pos)]
            push_cast
            have : (1 * (k + 1) - k * 1 : ℝ) = 1 := by ring
            rw [this]
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            nlinarith
          linarith
  by_cases hQ : Q < 2
  · have : Finset.Icc 2 Q = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; norm_num
  · by_cases hQ2 : Q = 2
    · subst hQ2
      simp only [Finset.Icc_self, Finset.sum_singleton]
      norm_num
    · have hsplit : Finset.Icc 2 Q = insert 2 (Finset.Icc 3 Q) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htel := htelescope Q (by omega)
      norm_num at htel ⊢
      have hQpos : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg Q)
      linarith

/-- `∑_{d=2}^Q 1/d ≤ 2 * √Q` (no logs or integrals needed). -/
private lemma sum_inv_le_two_sqrt (Q : ℕ) :
    ∑ d ∈ Finset.Icc 2 Q, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.sqrt Q := by
  set s := Real.sqrt Q
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg Q
  let A : Finset ℕ := (Finset.Icc 2 Q).filter (fun d : ℕ => (d : ℝ) ≤ s)
  let B : Finset ℕ := (Finset.Icc 2 Q).filter (fun d : ℕ => s < (d : ℝ))
  have hpart : Finset.Icc 2 Q ⊆ A ∪ B := by
    intro d hd
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    by_cases h : (d : ℝ) ≤ s
    · left; exact ⟨hd, h⟩
    · right; exact ⟨hd, lt_of_not_ge h⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d hdA hdB
    simp only [A, B, Finset.mem_filter] at hdA hdB
    linarith
  calc ∑ d ∈ Finset.Icc 2 Q, (1 : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ A ∪ B, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => by positivity)
    _ = ∑ d ∈ A, (1 : ℝ) / (d : ℝ) + ∑ d ∈ B, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_union hdisj
    _ ≤ s + s := by
          apply add_le_add
          · have hcard : (A.card : ℝ) ≤ s := by
              have hsub : A ⊆ Finset.Icc 1 (Nat.sqrt Q) := by
                intro d hd
                simp only [A, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
                refine ⟨by omega, ?_⟩
                rw [Nat.le_sqrt]
                have hd2 : ((d * d : ℕ) : ℝ) ≤ (Q : ℝ) := by
                  push_cast
                  calc (d : ℝ) * (d : ℝ) ≤ s * s :=
                        mul_le_mul hd.2 hd.2 (by positivity) hs_nonneg
                    _ = Q := Real.mul_self_sqrt (by positivity)
                exact_mod_cast hd2
              calc (A.card : ℝ)
                  ≤ ((Finset.Icc 1 (Nat.sqrt Q)).card : ℝ) := by
                      exact_mod_cast Finset.card_le_card hsub
                _ = (Nat.sqrt Q : ℝ) := by simp
                _ ≤ s := by
                      rw [Real.le_sqrt (by positivity) (by positivity)]
                      exact_mod_cast show Nat.sqrt Q ^ 2 ≤ Q by
                        simpa [pow_two] using Nat.sqrt_le Q
            calc ∑ d ∈ A, (1 : ℝ) / (d : ℝ)
                ≤ ∑ _d ∈ A, (1 : ℝ) := by
                    apply Finset.sum_le_sum
                    intro d hd
                    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hd
                    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
                    exact (div_le_one (by positivity)).mpr hd1
              _ = (A.card : ℝ) := by simp
              _ ≤ s := hcard
          · by_cases hQ0 : Q = 0
            · subst hQ0; simp [B, s]
            · have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (Nat.pos_of_ne_zero hQ0))
              have hcard : (B.card : ℝ) ≤ (Q : ℝ) := by
                have hsub : B ⊆ Finset.Icc 1 Q := by
                  intro d hd; simp only [B, Finset.mem_filter, Finset.mem_Icc] at hd ⊢; omega
                calc (B.card : ℝ)
                    ≤ ((Finset.Icc 1 Q).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
                  _ = (Q : ℝ) := by simp
              calc ∑ d ∈ B, (1 : ℝ) / (d : ℝ)
                  ≤ ∑ _d ∈ B, (1 : ℝ) / s := by
                      apply Finset.sum_le_sum
                      intro d hd
                      simp only [B, Finset.mem_filter] at hd
                      exact div_le_div_of_nonneg_left (by norm_num) hs_pos hd.2.le
                _ = (B.card : ℝ) * ((1 : ℝ) / s) := by simp
                _ ≤ (Q : ℝ) * ((1 : ℝ) / s) := mul_le_mul_of_nonneg_right hcard (by positivity)
                _ = s := by
                      have : (Q : ℝ) = s * s := (Real.mul_self_sqrt (by positivity)).symm
                      rw [this]; field_simp [ne_of_gt hs_pos]
    _ = 2 * s := by ring

/-- Counting integers in `[x, y]`. -/
private lemma card_int_Icc_ge (x y : ℝ) (_hxy : x ≤ y) :
    y - x - 1 ≤ ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) := by
  have hcard : (⌊y⌋ + 1 - ⌈x⌉).toNat = (Finset.Icc ⌈x⌉ ⌊y⌋).card := by
    rw [Int.card_Icc]
  rw [← hcard]
  by_cases h : ⌈x⌉ ≤ ⌊y⌋
  · have hnn : 0 ≤ ⌊y⌋ + 1 - ⌈x⌉ := by omega
    rw [show (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℕ) : ℝ) = ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hnn]
    push_cast
    have h1 : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
    have h2 : y - 1 < (⌊y⌋ : ℝ) := Int.sub_one_lt_floor y
    linarith
  · have hlt : (⌊y⌋ : ℝ) < (⌈x⌉ : ℝ) := by exact_mod_cast (lt_of_not_ge h)
    have hltZ : ⌊y⌋ + 1 ≤ ⌈x⌉ := by omega
    have h1' : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
    have h2' : y - 1 < (⌊y⌋ : ℝ) := Int.sub_one_lt_floor y
    have hltR : (⌊y⌋ : ℝ) + 1 ≤ (⌈x⌉ : ℝ) := by exact_mod_cast hltZ
    have : y - x - 1 ≤ 0 := by linarith
    exact le_trans this (by positivity)

private lemma card_int_Icc_le (x y : ℝ) (hxy : x ≤ y) :
    ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) ≤ y - x + 1 := by
  have hcard : (⌊y⌋ + 1 - ⌈x⌉).toNat = (Finset.Icc ⌈x⌉ ⌊y⌋).card := by
    rw [Int.card_Icc]
  rw [← hcard]
  by_cases h : 0 ≤ ⌊y⌋ + 1 - ⌈x⌉
  · rw [show (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℕ) : ℝ) = ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg h]
    push_cast
    have h1 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    have h2 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    linarith
  · simp [Int.toNat_of_nonpos (le_of_not_ge h)]
    linarith

/-- Lower bound on the number of coprime pairs `(q, p)` with `1 ≤ q ≤ Q` and `p / q ∈ [a, b]`. -/
private lemma card_coprime_pairs_ge (a b : ℝ) (hab : a < b) (Q : ℕ) :
    let allPairs : Finset (ℕ × ℤ) :=
      (Finset.Icc 1 Q).sigma (fun q => Finset.Icc ⌈(q : ℝ) * a⌉ ⌊(q : ℝ) * b⌋) |>.map
        ⟨fun x => (x.1, x.2), fun x y h => by
          cases x; cases y; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    let copPairs := allPairs.filter (fun x => Nat.Coprime x.2.natAbs x.1)
    (1 / 8 : ℝ) * (b - a) * (Q : ℝ) ^ 2 -
      ((b - a) + 3) * (Q : ℝ) * Real.sqrt Q - (Q : ℝ) ≤ (copPairs.card : ℝ) := by
  intro allPairs copPairs
  have hba : 0 < b - a := sub_pos.mpr hab
  have hAll_card : (allPairs.card : ℝ) ≥ (1 / 2 : ℝ) * (b - a) * (Q : ℝ) ^ 2 - (Q : ℝ) := by
    have hcard_eq : allPairs.card =
        ∑ q ∈ Finset.Icc 1 Q, (Finset.Icc ⌈(q : ℝ) * a⌉ ⌊(q : ℝ) * b⌋).card := by
      simp [allPairs, Finset.card_map, Finset.card_sigma]
    rw [hcard_eq]
    push_cast
    calc ∑ q ∈ Finset.Icc 1 Q, ((Finset.Icc ⌈(q : ℝ) * a⌉ ⌊(q : ℝ) * b⌋).card : ℝ)
        ≥ ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * (b - a) - 1) := by
            apply Finset.sum_le_sum
            intro q _
            have := card_int_Icc_ge ((q : ℝ) * a) ((q : ℝ) * b)
              (mul_le_mul_of_nonneg_left hab.le (by positivity))
            linarith
      _ = (b - a) * (∑ q ∈ Finset.Icc 1 Q, (q : ℝ)) - (Q : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; simp [mul_comm]
      _ ≥ (1 / 2 : ℝ) * (b - a) * (Q : ℝ) ^ 2 - (Q : ℝ) := by
            have hsum_q : (Q : ℝ) ^ 2 / 2 ≤ ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) := by
              have hnat : Q * (Q + 1) = 2 * ∑ q ∈ Finset.Icc 1 Q, q := by
                have hsum := Finset.sum_range_id_mul_two (Q + 1)
                have hrange : ∑ q ∈ Finset.Icc 1 Q, q = ∑ q ∈ Finset.range (Q + 1), q := by
                  rw [Finset.range_eq_Ico]
                  have : Finset.Ico 0 (Q + 1) = insert 0 (Finset.Icc 1 Q) := by
                    ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
                  rw [this, Finset.sum_insert (by simp), zero_add]
                rw [hrange]
                simp only [Nat.add_sub_cancel] at hsum
                linarith
              have hreal : (Q : ℝ) * ((Q : ℝ) + 1) = 2 * ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) := by
                have := congr_arg (fun n : ℕ => (n : ℝ)) hnat
                push_cast at this
                exact this
              nlinarith
            nlinarith
  let badPairs := allPairs.filter (fun x => ¬ Nat.Coprime x.2.natAbs x.1)
  have hpart : copPairs.card + badPairs.card = allPairs.card :=
    Finset.card_filter_add_card_filter_not _
  have hBad_card : (badPairs.card : ℝ) ≤
      (3 / 8 : ℝ) * (b - a) * (Q : ℝ) ^ 2 + ((b - a) + 3) * (Q : ℝ) * Real.sqrt Q := by
    let badForD' (d : ℕ) : Finset (ℕ × ℤ) :=
      ((Finset.Icc 1 (Q / d)).sigma
        (fun q' => Finset.Icc ⌈(q' : ℝ) * a⌉ ⌊(q' : ℝ) * b⌋)).image
        (fun x => (d * x.1, (d : ℤ) * x.2))
    have hsub : badPairs ⊆ (Finset.Icc 2 Q).biUnion badForD' := by
      intro ⟨q, p⟩ hqp
      simp only [badPairs, Finset.mem_filter, allPairs, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_Icc] at hqp
      rcases hqp with ⟨⟨⟨q₀, p₀⟩, ⟨hq₀, hp₀⟩, hEq⟩, hncop⟩
      dsimp only at hq₀ hp₀
      cases hEq
      set d := Nat.gcd p₀.natAbs q₀ with hd_def
      have hd_ne1 : d ≠ 1 := hncop
      have hd_dvd_q : d ∣ q₀ := Nat.gcd_dvd_right p₀.natAbs q₀
      have hd_dvd_p : d ∣ p₀.natAbs := Nat.gcd_dvd_left p₀.natAbs q₀
      have hq₀_pos : 0 < q₀ := by omega
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p₀.natAbs hq₀_pos
      have hd_ge2 : 2 ≤ d := by omega
      have hd_le_Q : d ≤ Q := le_trans (Nat.le_of_dvd hq₀_pos hd_dvd_q) hq₀.2
      rw [Finset.mem_biUnion]
      refine ⟨d, Finset.mem_Icc.mpr ⟨hd_ge2, hd_le_Q⟩, ?_⟩
      simp only [badForD', Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc]
      rcases hd_dvd_q with ⟨q', hq'⟩
      have hd_dvd_pZ : (d : ℤ) ∣ p₀ := Int.natCast_dvd.mpr hd_dvd_p
      rcases hd_dvd_pZ with ⟨p', hp'⟩
      refine ⟨⟨q', p'⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · by_contra h0; push Not at h0
        have hq'0 : q' = 0 := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp h0).le
        rw [hq'0, mul_zero] at hq'
        exact absurd hq' (ne_of_gt hq₀_pos)
      · rw [Nat.le_div_iff_mul_le hd_pos, mul_comm, ← hq']; exact hq₀.2
      · rw [Int.ceil_le]
        have h1 : (q₀ : ℝ) * a ≤ (p₀ : ℝ) := Int.ceil_le.mp hp₀.1
        rw [hq', hp'] at h1
        push_cast at h1
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      · rw [Int.le_floor]
        have h2 : (p₀ : ℝ) ≤ (q₀ : ℝ) * b := Int.le_floor.mp hp₀.2
        rw [hq', hp'] at h2
        push_cast at h2
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      · exact Prod.ext hq'.symm hp'.symm
    have hcard_d : ∀ d ∈ Finset.Icc 2 Q,
        ((badForD' d).card : ℝ) ≤
          (1 / 2 : ℝ) * (b - a) * (Q : ℝ) ^ 2 / (d : ℝ) ^ 2 +
          ((b - a) / 2 + 1) * (Q : ℝ) / (d : ℝ) := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      set M := Q / d
      have hM_le : (M : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self Q d
      calc ((badForD' d).card : ℝ)
          ≤ (((Finset.Icc 1 M).sigma
              (fun q' => Finset.Icc ⌈(q' : ℝ) * a⌉ ⌊(q' : ℝ) * b⌋)).card : ℝ) := by
              exact_mod_cast Finset.card_image_le
        _ = ∑ q' ∈ Finset.Icc 1 M, ((Finset.Icc ⌈(q' : ℝ) * a⌉ ⌊(q' : ℝ) * b⌋).card : ℝ) := by
              rw [Finset.card_sigma]; push_cast; rfl
        _ ≤ ∑ q' ∈ Finset.Icc 1 M, ((q' : ℝ) * (b - a) + 1) := by
              apply Finset.sum_le_sum
              intro q' _
              have := card_int_Icc_le ((q' : ℝ) * a) ((q' : ℝ) * b)
                (mul_le_mul_of_nonneg_left hab.le (by positivity))
              linarith
        _ = (b - a) * (∑ q' ∈ Finset.Icc 1 M, (q' : ℝ)) + (M : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp [mul_comm]
        _ ≤ (b - a) * (((M : ℝ) ^ 2 + (M : ℝ)) / 2) + (M : ℝ) := by
              have hsum_q : ∑ q' ∈ Finset.Icc 1 M, (q' : ℝ) ≤ ((M : ℝ) ^ 2 + (M : ℝ)) / 2 := by
                have hnat : 2 * ∑ q' ∈ Finset.Icc 1 M, q' = M * (M + 1) := by
                  have hsum := Finset.sum_range_id_mul_two (M + 1)
                  have hrange : ∑ q' ∈ Finset.Icc 1 M, q' = ∑ q' ∈ Finset.range (M + 1), q' := by
                    rw [Finset.range_eq_Ico]
                    have : Finset.Ico 0 (M + 1) = insert 0 (Finset.Icc 1 M) := by
                      ext x
                      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
                      constructor
                      · intro ⟨_, h2⟩; by_cases hx : x = 0; exact Or.inl hx; exact Or.inr ⟨Nat.one_le_iff_ne_zero.mpr hx, Nat.le_of_lt_succ h2⟩
                      · rintro (rfl | ⟨_, h2⟩)
                        · exact ⟨Nat.zero_le _, Nat.zero_lt_succ M⟩
                        · exact ⟨Nat.zero_le _, Nat.lt_succ_of_le h2⟩
                    rw [this, Finset.sum_insert (by simp), zero_add]
                  rw [hrange]
                  simp only [Nat.add_sub_cancel] at hsum
                  calc 2 * ∑ i ∈ Finset.range (M + 1), i
                      = (∑ i ∈ Finset.range (M + 1), i) * 2 := mul_comm _ _
                    _ = (M + 1) * M := hsum
                    _ = M * (M + 1) := mul_comm _ _
                have hreal : 2 * ∑ q' ∈ Finset.Icc 1 M, (q' : ℝ) = (M : ℝ) * ((M : ℝ) + 1) := by
                  have := congr_arg (fun n : ℕ => (n : ℝ)) hnat
                  push_cast at this
                  exact this
                linarith
              nlinarith
        _ ≤ (1 / 2 : ℝ) * (b - a) * ((Q : ℝ) / (d : ℝ)) ^ 2 +
            ((b - a) / 2 + 1) * ((Q : ℝ) / (d : ℝ)) := by
              have hsq : (M : ℝ) ^ 2 ≤ ((Q : ℝ) / (d : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hM_le 2
              nlinarith
        _ = (1 / 2 : ℝ) * (b - a) * (Q : ℝ) ^ 2 / (d : ℝ) ^ 2 +
            ((b - a) / 2 + 1) * (Q : ℝ) / (d : ℝ) := by
              ring
    calc (badPairs.card : ℝ)
        ≤ (((Finset.Icc 2 Q).biUnion badForD').card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.Icc 2 Q, ((badForD' d).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Icc 2 Q,
            ((1 / 2 : ℝ) * (b - a) * (Q : ℝ) ^ 2 / (d : ℝ) ^ 2 +
              ((b - a) / 2 + 1) * (Q : ℝ) / (d : ℝ)) := Finset.sum_le_sum hcard_d
      _ = (1 / 2 : ℝ) * (b - a) * (Q : ℝ) ^ 2 *
            (∑ d ∈ Finset.Icc 2 Q, (1 : ℝ) / (d : ℝ) ^ 2) +
          ((b - a) / 2 + 1) * (Q : ℝ) *
            (∑ d ∈ Finset.Icc 2 Q, (1 : ℝ) / (d : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro d _ <;> ring
      _ ≤ (1 / 2 : ℝ) * (b - a) * (Q : ℝ) ^ 2 * (3 / 4) +
          ((b - a) / 2 + 1) * (Q : ℝ) * (2 * Real.sqrt Q) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_three_fourths Q) (by positivity)
            · exact mul_le_mul_of_nonneg_left (sum_inv_le_two_sqrt Q) (by positivity)
      _ ≤ (3 / 8 : ℝ) * (b - a) * (Q : ℝ) ^ 2 + ((b - a) + 3) * (Q : ℝ) * Real.sqrt Q := by
            nlinarith [Real.sqrt_nonneg Q]
  have hpartR : (copPairs.card : ℝ) + (badPairs.card : ℝ) = (allPairs.card : ℝ) := by
    exact_mod_cast hpart
  linarith

/-- **Theorem 2.1, case `n = 1`**, with explicit constant `C₁ = 1 / 16`. -/
theorem beresnevich_regular_system_one :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = 1 ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ 1) ^ (1 + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ) := by
  refine ⟨1 / 16, by norm_num, by norm_num, ?_⟩
  intro a b hab
  have hba : 0 < b - a := sub_pos.mpr hab
  -- Choose `Q₀` large enough that `(1/8)(b-a)Q^2 - ((b-a)+3)Q√Q - Q ≥ (1/16)(b-a)(Q+1)^2`
  -- Wait: use `C₁ = 1/32`? No, we already gave `1/16`: for large Q, `(Q+1)^2 ≤ 1.5 Q^2` so `(1/8) Q^2 - o(Q^2) ≥ (1/16) (Q+1)^2`!
  -- Because `1/8 = 2/16 > 1/16`!
  let Q₀ : ℕ := max 20 (Nat.ceil ((64 * ((b - a) + 4) / (b - a)) ^ 2))
  refine ⟨(Q₀ + 1) ^ 2, ?_⟩
  intro T hT
  set Q := Nat.sqrt T with hQ_def
  have hQ_ge : Q₀ ≤ Q := by
    rw [Nat.le_sqrt]
    nlinarith
  have hQ_sq_le : Q ^ 2 ≤ T := by
    simpa [pow_two] using Nat.sqrt_le T
  have hT_lt : T < (Q + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt T
  have hQ_pos : 1 ≤ Q := by omega
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  let allPairs : Finset (ℕ × ℤ) :=
    ((Finset.Icc 1 Q).sigma (fun q => Finset.Icc ⌈(q : ℝ) * a⌉ ⌊(q : ℝ) * b⌋)).map
      ⟨fun x => (x.1, x.2), fun x y h => by
        cases x; cases y; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
  let copPairs := allPairs.filter (fun x => Nat.Coprime x.2.natAbs x.1)
  let f : ℕ × ℤ → ℝ := fun x => (x.2 : ℝ) / (x.1 : ℝ)
  have hf_inj : Set.InjOn f copPairs := by
    intro ⟨q₁, p₁⟩ h₁ ⟨q₂, p₂⟩ h₂ hfeq
    simp only [Finset.mem_coe, copPairs, Finset.mem_filter, allPairs, Finset.mem_map,
      Finset.mem_sigma, Finset.mem_Icc] at h₁ h₂
    rcases h₁ with ⟨⟨⟨q₁', p₁'⟩, ⟨hq₁, _⟩, hEq₁⟩, hcop₁⟩
    rcases h₂ with ⟨⟨⟨q₂', p₂'⟩, ⟨hq₂, _⟩, hEq₂⟩, hcop₂⟩
    dsimp only at hq₁ hq₂ hcop₁ hcop₂
    cases hEq₁; cases hEq₂
    simp only [f] at hfeq
    have hq₁R : (q₁' : ℝ) ≠ 0 := by exact_mod_cast (show q₁' ≠ 0 by omega)
    have hq₂R : (q₂' : ℝ) ≠ 0 := by exact_mod_cast (show q₂' ≠ 0 by omega)
    have hmulR : (p₁' : ℝ) * (q₂' : ℝ) = (p₂' : ℝ) * (q₁' : ℝ) := by
      field_simp [hq₁R, hq₂R] at hfeq; linarith
    have hmulZ : p₁' * (q₂' : ℤ) = p₂' * (q₁' : ℤ) := by exact_mod_cast hmulR
    have hmulN : p₁'.natAbs * q₂' = p₂'.natAbs * q₁' := by
      have := congr_arg Int.natAbs hmulZ
      simpa [Int.natAbs_mul] using this
    have hq₁_dvd_q₂ : q₁' ∣ q₂' := hcop₁.symm.dvd_of_dvd_mul_left ⟨p₂'.natAbs, by linarith⟩
    have hq₂_dvd_q₁ : q₂' ∣ q₁' := hcop₂.symm.dvd_of_dvd_mul_left ⟨p₁'.natAbs, by linarith⟩
    have hqeq : q₁' = q₂' := Nat.dvd_antisymm hq₁_dvd_q₂ hq₂_dvd_q₁
    subst hqeq
    have hpeq : p₁' = p₂' := mul_right_cancel₀ (by exact_mod_cast (show q₁' ≠ 0 by omega)) hmulZ
    exact Prod.ext rfl hpeq
  refine ⟨copPairs.image f, ?_, ?_, ?_⟩
  · -- Membership properties
    intro α hα
    rw [Finset.mem_image] at hα
    rcases hα with ⟨⟨q, p⟩, hqp, rfl⟩
    simp only [copPairs, Finset.mem_filter, allPairs, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_Icc] at hqp
    rcases hqp with ⟨⟨⟨q', p'⟩, ⟨hq, hp⟩, hEq⟩, hcop⟩
    dsimp only at hq hp hcop
    cases hEq
    have hq_pos : 1 ≤ q' := hq.1
    have hqR_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq_pos
    have hcast : ((f (q', p') : ℝ) : ℂ) = (((p' : ℚ) / (q' : ℚ) : ℚ) : ℂ) := by
      simp [f]
    have hmin := isMinimalIntPoly_rat hq_pos hcop
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcast]; exact isAlgebraic_of_isMinimalIntPoly hmin
    · rw [hcast, ← natDegree_eq_minpoly_of_isMinimalIntPoly hmin]
      have hq_ne : (q' : ℤ) ≠ 0 := by omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul hq_ne, Polynomial.natDegree_X]
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hq_ne, Polynomial.natDegree_X]
        omega
    · refine ⟨?_, ?_⟩
      · have := Int.ceil_le.mp hp.1
        show a ≤ (p' : ℝ) / (q' : ℝ)
        rwa [le_div_iff₀ hqR_pos, mul_comm]
      · have := Int.le_floor.mp hp.2
        show (p' : ℝ) / (q' : ℝ) ≤ b
        rwa [div_le_iff₀ hqR_pos, mul_comm]
    · rw [hcast, naiveHeight_rat_eq hq_pos hcop]
      have hH_le : ((max p'.natAbs q' : ℕ) : ℝ) ≤ (q' : ℝ) * (1 + |f (q', p')|) := by
        simp only [f]
        have hp_eq : (p'.natAbs : ℝ) = |(p' : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [Nat.cast_max, hp_eq, abs_div, abs_of_pos hqR_pos]
        apply max_le
        · have : (q' : ℝ) * (1 + |(p' : ℝ)| / (q' : ℝ)) = (q' : ℝ) + |(p' : ℝ)| := by
            field_simp [ne_of_gt hqR_pos]
          linarith
        · nlinarith [div_nonneg (abs_nonneg (p' : ℝ)) hqR_pos.le]
      have h1pos : (0 : ℝ) < 1 + |f (q', p')| := by linarith [abs_nonneg (f (q', p'))]
      have hdiv : ((max p'.natAbs q' : ℕ) : ℝ) / (1 + |f (q', p')|) ^ 1 ≤ (q' : ℝ) := by
        rw [pow_one, div_le_iff₀ h1pos]
        exact hH_le
      calc (((max p'.natAbs q' : ℕ) : ℝ) / (1 + |f (q', p')|) ^ 1) ^ (1 + 1)
          ≤ (q' : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
        _ ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq.2) 2
        _ ≤ (T : ℝ) := by exact_mod_cast hQ_sq_le
  · -- Pairwise separation
    intro α hα β hβ hne
    rw [Finset.mem_image] at hα hβ
    rcases hα with ⟨⟨q₁, p₁⟩, h₁, rfl⟩
    rcases hβ with ⟨⟨q₂, p₂⟩, h₂, rfl⟩
    simp only [copPairs, Finset.mem_filter, allPairs, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_Icc] at h₁ h₂
    rcases h₁ with ⟨⟨⟨q₁', p₁'⟩, ⟨hq₁, _⟩, hEq₁⟩, _⟩
    rcases h₂ with ⟨⟨⟨q₂', p₂'⟩, ⟨hq₂, _⟩, hEq₂⟩, _⟩
    dsimp only at hq₁ hq₂
    cases hEq₁; cases hEq₂
    have hq₁R : (0 : ℝ) < (q₁' : ℝ) := by exact_mod_cast (show 0 < q₁' by omega)
    have hq₂R : (0 : ℝ) < (q₂' : ℝ) := by exact_mod_cast (show 0 < q₂' by omega)
    have hdiff_ne : (p₁' : ℤ) * (q₂' : ℤ) - (p₂' : ℤ) * (q₁' : ℤ) ≠ 0 := by
      intro h0
      apply hne
      simp only [f]
      have h0R : (p₁' : ℝ) * (q₂' : ℝ) = (p₂' : ℝ) * (q₁' : ℝ) := by
        have := congr_arg (fun z : ℤ => (z : ℝ)) h0
        push_cast at this; linarith
      field_simp [ne_of_gt hq₁R, ne_of_gt hq₂R]
      linarith
    have hnum_ge : (1 : ℝ) ≤ |(p₁' : ℝ) * (q₂' : ℝ) - (p₂' : ℝ) * (q₁' : ℝ)| := by
      have : (1 : ℤ) ≤ |(p₁' * (q₂' : ℤ) - p₂' * (q₁' : ℤ))| := Int.one_le_abs hdiff_ne
      exact_mod_cast this
    have hden_le : (q₁' : ℝ) * (q₂' : ℝ) ≤ (T : ℝ) := by
      calc (q₁' : ℝ) * (q₂' : ℝ) ≤ (Q : ℝ) * (Q : ℝ) :=
            mul_le_mul (by exact_mod_cast hq₁.2) (by exact_mod_cast hq₂.2)
              hq₂R.le hQR_pos.le
        _ = (Q : ℝ) ^ 2 := (sq _).symm
        _ ≤ (T : ℝ) := by exact_mod_cast hQ_sq_le
    simp only [f]
    rw [div_sub_div _ _ (ne_of_gt hq₁R) (ne_of_gt hq₂R), abs_div,
      abs_of_pos (mul_pos hq₁R hq₂R)]
    calc (T : ℝ)⁻¹ = 1 / (T : ℝ) := (one_div _).symm
      _ ≤ 1 / ((q₁' : ℝ) * (q₂' : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos hq₁R hq₂R) hden_le
      _ ≤ |(p₁' : ℝ) * (q₂' : ℝ) - (p₂' : ℝ) * (q₁' : ℝ)| / ((q₁' : ℝ) * (q₂' : ℝ)) :=
            div_le_div_of_nonneg_right hnum_ge (mul_pos hq₁R hq₂R).le
      _ = |(p₁' : ℝ) * (q₂' : ℝ) - (q₁' : ℝ) * (p₂' : ℝ)| / ((q₁' : ℝ) * (q₂' : ℝ)) := by
            ring_nf
  · -- Cardinality lower bound
    rw [Finset.card_image_of_injOn hf_inj]
    have hcnt := card_coprime_pairs_ge a b hab Q
    have hsqrt_bound : 64 * ((b - a) + 4) / (b - a) ≤ Real.sqrt Q := by
      have hceil : (64 * ((b - a) + 4) / (b - a)) ^ 2 ≤ (Q₀ : ℝ) := by
        calc (64 * ((b - a) + 4) / (b - a)) ^ 2
            ≤ (Nat.ceil ((64 * ((b - a) + 4) / (b - a)) ^ 2) : ℝ) := Nat.le_ceil _
          _ ≤ (Q₀ : ℝ) := by exact_mod_cast le_max_right 20 _
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact le_trans hceil (by exact_mod_cast hQ_ge)
    have herr_le : ((b - a) + 3) * (Q : ℝ) * Real.sqrt Q + (Q : ℝ) ≤
        (1 / 64 : ℝ) * (b - a) * (Q : ℝ) ^ 2 := by
      have hsq_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQR_pos
      have h1 : (1 : ℝ) ≤ Real.sqrt Q := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast hQ_pos
      have h2 : ((b - a) + 3) * (Q : ℝ) * Real.sqrt Q + (Q : ℝ) ≤
          ((b - a) + 4) * (Q : ℝ) * Real.sqrt Q := by nlinarith
      have h3 : ((b - a) + 4) * (Q : ℝ) * Real.sqrt Q ≤
          (1 / 64 : ℝ) * (b - a) * (Q : ℝ) ^ 2 := by
        have hQeq : (Q : ℝ) ^ 2 = (Q : ℝ) * Real.sqrt Q * Real.sqrt Q := by
          rw [mul_assoc, Real.mul_self_sqrt hQR_pos.le]; ring
        rw [hQeq]
        have hkey : (b - a) + 4 ≤ (1 / 64 : ℝ) * (b - a) * Real.sqrt Q := by
          have := (div_le_iff₀ hba).mp hsqrt_bound
          linarith
        nlinarith [mul_nonneg hQR_pos.le hsq_pos.le]
      linarith
    have hT_le : (T : ℝ) ≤ (1 + 1 / 8 : ℝ) * (Q : ℝ) ^ 2 := by
      have hQ20 : (20 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (le_trans (le_max_left 20 _) hQ_ge)
      have hT_le' : (T : ℝ) ≤ ((Q : ℝ) + 1) ^ 2 := by
        exact_mod_cast hT_lt.le
      nlinarith
    nlinarith

end ExactOrderAlgebraic.Beresnevich
