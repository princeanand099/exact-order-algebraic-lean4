import Mathlib.NumberTheory.Real.Irrational
import ExactOrderAlgebraic.Schmidt.SubspaceFinal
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
# Unconditional Roth's Theorem via Auxiliary Polynomials and Roth's Lemma

Proves Roth's Theorem unconditionally using the prebuilt Schmidt infrastructure:
- `card_unbalanced_hetero_le`: Chebyshev counting bound for unequal degree boxes `∏ (r_h + 1)`.
- `exists_scaled_int_poly_root`: converts any `ℚ`-algebraic real `α` into a monic-after-scaling
  integer polynomial relation `(a₀ * α)^d = -∑_{j<d} b_j (a₀ * α)^j` (`a₀ ≥ 1`).
- `pow_eq_sum_int_basis_le`: integer power-basis expansion of `(a₀ * α)^k` with exponential
  coefficient bound `|c k j| ≤ C^k`.
- `eval_mvHasseDeriv_taylor`: multivariate Taylor expansion identity for `mvHasseDeriv J`.
- `roth_theorem_unconditional`: for any irrational `ℚ`-algebraic `α : ℝ` and any `ε > 0`,
  `{pq : ℤ × ℕ | 2 ≤ pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧ |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-2 - ε)}`
  is finite.
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Heterogeneous-degree Chebyshev bound -/

/-- For any `p` positive degree bounds `r : Fin p → ℕ` and `γ > 0`, the number of tuples
`I : Fin p → ℕ` in the box `∀ h, I h ≤ r h` with `(∑ h, I h / r h - p / 2)^2 > γ^2 * p`
is at most `(∏ h, (r h + 1)) / (4 * γ^2)`. -/
theorem card_unbalanced_hetero_le {p : ℕ} (r : Fin p → ℕ) (hr : ∀ h, 0 < r h)
    {γ : ℝ} (hγ : 0 < γ) :
    let box := Fintype.piFinset fun h : Fin p => Finset.range (r h + 1)
    let bad := box.filter fun a : Fin p → ℕ =>
      γ ^ 2 * (p : ℝ) < (∑ h : Fin p, (a h : ℝ) / (r h : ℝ) - (p : ℝ) / 2) ^ 2
    (bad.card : ℝ) ≤ (∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)) / (4 * γ ^ 2) := by
  intro box bad
  let f : (h : Fin p) → ℕ → ℝ := fun h x => (x : ℝ) / (r h : ℝ) - 1 / 2
  have hf_sum : ∀ h : Fin p, ∑ x ∈ Finset.range (r h + 1), f h x = 0 := by
    intro h
    have hr_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr h)
    have hsum_val : ∑ x ∈ Finset.range (r h + 1), (x : ℝ) =
        ((r h + 1 : ℕ) : ℝ) * (r h : ℝ) / 2 := by
      have h1 := Finset.sum_range_id (r h + 1)
      have h2 : (∑ i ∈ Finset.range (r h + 1), (i : ℝ)) =
          (((r h + 1) * r h / 2 : ℕ) : ℝ) := by
        simpa [Nat.add_sub_cancel] using congrArg (fun n : ℕ => (n : ℝ)) h1
      rw [h2]
      have heven : 2 ∣ (r h + 1) * r h := (Nat.even_mul_pred_self (r h + 1)).two_dvd
      have hcast : (((r h + 1) * r h / 2 : ℕ) : ℝ) = (((r h + 1) * r h : ℕ) : ℝ) / 2 := by
        have hmul : 2 * ((r h + 1) * r h / 2) = (r h + 1) * r h := Nat.mul_div_cancel' heven
        have hmulR : (2 : ℝ) * (((r h + 1) * r h / 2 : ℕ) : ℝ) =
            (((r h + 1) * r h : ℕ) : ℝ) := by exact_mod_cast hmul
        linarith
      rw [hcast]; push_cast; ring
    dsimp only [f]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_val, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp [hr_pos.ne']
    ring
  have hf_sq_le : ∀ (h : Fin p) (x : ℕ), x ∈ Finset.range (r h + 1) → f h x ^ 2 ≤ 1 / 4 := by
    intro h x hx
    have hx_le : (x : ℝ) ≤ (r h : ℝ) := by
      have : x ≤ r h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      exact_mod_cast this
    have hr_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr h)
    have h0 : 0 ≤ (x : ℝ) / (r h : ℝ) := div_nonneg (Nat.cast_nonneg _) hr_pos.le
    have h1 : (x : ℝ) / (r h : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hx_le
    dsimp only [f]
    nlinarith
  have hdev_eq : ∀ a : Fin p → ℕ,
      ∑ h : Fin p, (a h : ℝ) / (r h : ℝ) - (p : ℝ) / 2 = ∑ h : Fin p, f h (a h) := by
    intro a
    dsimp only [f]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbox_card : (box.card : ℝ) = ∏ h : Fin p, ((r h + 1 : ℕ) : ℝ) := by
    rw [Fintype.card_piFinset]
    simp [Finset.card_range]
  have hsum_sq : ∑ a ∈ box, (∑ h : Fin p, f h (a h)) ^ 2 =
      ∑ h : Fin p, ∑ a ∈ box, f h (a h) ^ 2 := by
    conv_lhs =>
      arg 2; ext a
      rw [sq, Finset.sum_mul]
      arg 2; ext h₁
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h₁ _
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single h₁]
    · apply Finset.sum_congr rfl; intro a _; ring
    · intro h₂ _ hne
      have hprod_eq : ∀ a : Fin p → ℕ,
          f h₁ (a h₁) * f h₂ (a h₂) =
            ∏ k : Fin p, (if k = h₁ then f h₁ (a k) else if k = h₂ then f h₂ (a k) else 1) := by
        intro a
        rw [Finset.prod_eq_mul_of_mem h₁ h₂ (Finset.mem_univ h₁) (Finset.mem_univ h₂) hne.symm]
        · simp [hne]
        · rintro k _ ⟨hk1, hk2⟩; simp [hk1, hk2]
      have hsum_box :
          ∑ a ∈ box, f h₁ (a h₁) * f h₂ (a h₂) =
          ∏ k : Fin p, ∑ x ∈ Finset.range (r k + 1),
            (if k = h₁ then f h₁ x else if k = h₂ then f h₂ x else 1) := by
        conv_lhs => arg 2; ext a; rw [hprod_eq a]
        have hpi := (Fintype.prod_sum (fun (k : Fin p) (x : Fin (r k + 1)) =>
          if k = h₁ then f h₁ x.val else if k = h₂ then f h₂ x.val else 1)).symm
        have hlhs : ∑ a ∈ box, ∏ k : Fin p,
              (if k = h₁ then f h₁ (a k) else if k = h₂ then f h₂ (a k) else 1) =
            ∑ a : (k : Fin p) → Fin (r k + 1), ∏ k : Fin p,
              (if k = h₁ then f h₁ (a k).val else if k = h₂ then f h₂ (a k).val else 1) := by
          refine Finset.sum_bij
            (fun a ha k => ⟨a k, Finset.mem_range.mp ((Fintype.mem_piFinset.mp ha) k)⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ heq => funext fun k => congrArg Fin.val (congrFun heq k))
            (fun b _ => ⟨fun k => (b k).val,
              Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (b k).isLt,
              funext fun _ => Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hlhs, hpi]
        apply Finset.prod_congr rfl; intro k _
        exact Fin.sum_univ_eq_sum_range
          (fun x => if k = h₁ then f h₁ x else if k = h₂ then f h₂ x else 1) (r k + 1)
      rw [hsum_box, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₂)]
      have hz : ∑ x ∈ Finset.range (r h₂ + 1),
          (if h₂ = h₁ then f h₁ x else if h₂ = h₂ then f h₂ x else 1) = 0 := by
        simp [hne, hf_sum h₂]
      rw [hz, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ h₁) h0
  have hvar_le : ∑ a ∈ box, (∑ h : Fin p, f h (a h)) ^ 2 ≤
      (p : ℝ) * (∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)) / 4 := by
    rw [hsum_sq]
    calc ∑ h : Fin p, ∑ a ∈ box, f h (a h) ^ 2
        ≤ ∑ _h : Fin p, ∑ _a ∈ box, (1 / 4 : ℝ) := by
          apply Finset.sum_le_sum; intro h _
          apply Finset.sum_le_sum; intro a ha
          exact hf_sq_le h (a h) ((Fintype.mem_piFinset.mp ha) h)
      _ = (p : ℝ) * ((box.card : ℝ) * (1 / 4 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (p : ℝ) * (∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)) / 4 := by
          rw [hbox_card]; ring
  have hmarkov : (γ ^ 2 * (p : ℝ)) * (bad.card : ℝ) ≤
      ∑ a ∈ box, (∑ h : Fin p, f h (a h)) ^ 2 := by
    calc (γ ^ 2 * (p : ℝ)) * (bad.card : ℝ)
        = ∑ _a ∈ bad, (γ ^ 2 * (p : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ bad, (∑ h : Fin p, f h (a h)) ^ 2 := by
          apply Finset.sum_le_sum; intro a ha
          have hmem := (Finset.mem_filter.mp ha).2
          rw [hdev_eq a] at hmem
          exact hmem.le
      _ ≤ ∑ a ∈ box, (∑ h : Fin p, f h (a h)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  by_cases hp0 : p = 0
  · subst hp0
    have : bad = ∅ := by
      ext a; simp only [bad, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro _; simp
    rw [this]; simp; positivity
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    have hcombined : (γ ^ 2 * (p : ℝ)) * (bad.card : ℝ) ≤
        (p : ℝ) * (∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)) / 4 := hmarkov.trans hvar_le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * γ ^ 2)]
    have : (p : ℝ) * ((bad.card : ℝ) * (4 * γ ^ 2)) ≤
        (p : ℝ) * (∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)) := by linarith
    exact le_of_mul_le_mul_left this hp_pos

/-! ### 2. Scaled algebraic integer power-basis expansion -/

/-- Any `ℚ`-algebraic real `α` satisfies a monic integer relation for `β = a₀ * α`
for some positive integer `a₀ ≥ 1` and degree `d ≥ 1`. -/
lemma exists_scaled_int_poly_root {α : ℝ} (hα : IsAlgebraic ℚ α) :
    ∃ (a₀ : ℕ) (d : ℕ) (b : Fin d → ℤ),
      1 ≤ a₀ ∧ 1 ≤ d ∧
      ((a₀ : ℝ) * α) ^ d = -∑ j : Fin d, (b j : ℝ) * ((a₀ : ℝ) * α) ^ j.val := by
  classical
  obtain ⟨P, hP_ne, hP_eval⟩ := hα
  let den : ℕ := (Finset.range (P.natDegree + 1)).lcm fun k => (P.coeff k).den
  have hden_pos : 0 < den := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨k, _, hk⟩ := h0
    exact (P.coeff k).den_nz hk
  let Qz : Fin (P.natDegree + 1) → ℤ := fun k => ((den : ℚ) * P.coeff k.val).num
  have hQz_cast : ∀ k : Fin (P.natDegree + 1), (Qz k : ℚ) = (den : ℚ) * P.coeff k.val := by
    intro k
    have hdvd : (P.coeff k.val).den ∣ den :=
      Finset.dvd_lcm (Finset.mem_range.mpr k.isLt)
    have hmul : (den : ℚ) * P.coeff k.val =
        (((den / (P.coeff k.val).den : ℕ) * (P.coeff k.val).num : ℤ) : ℚ) := by
      have hdiv : (den : ℚ) = ((den / (P.coeff k.val).den : ℕ) : ℚ) * ((P.coeff k.val).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      calc (den : ℚ) * P.coeff k.val
          = ((den / (P.coeff k.val).den : ℕ) : ℚ) * (((P.coeff k.val).den : ℚ) * P.coeff k.val) := by
            rw [hdiv]; ring
        _ = ((den / (P.coeff k.val).den : ℕ) : ℚ) * ((P.coeff k.val).num : ℚ) := by
            congr 1
            have hq_ne : ((P.coeff k.val).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff k.val).den_nz
            rw [← mul_div_cancel₀ ((P.coeff k.val).num : ℚ) hq_ne, Rat.num_div_den]
        _ = (((den / (P.coeff k.val).den : ℕ) * (P.coeff k.val).num : ℤ) : ℚ) := by
            push_cast; rfl
    dsimp [Qz]; rw [hmul, Rat.num_intCast]
  have hlead_ne : Qz ⟨P.natDegree, Nat.lt_succ_self _⟩ ≠ 0 := by
    intro h0
    have := hQz_cast ⟨P.natDegree, Nat.lt_succ_self _⟩
    rw [h0, Int.cast_zero] at this
    have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hlc : P.leadingCoeff = 0 := by
      have h := (mul_eq_zero.mp this.symm).resolve_left hden_ne
      exact h
    exact hP_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
  have hd_pos : 1 ≤ P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    have hPeq := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hPeq, Polynomial.aeval_C] at hP_eval
    have hc0 : P.coeff 0 = 0 := (algebraMap ℚ ℝ).injective (by simpa using hP_eval)
    rw [hPeq, hc0, map_zero] at hP_ne
    exact hP_ne rfl
  let d : ℕ := P.natDegree
  let L : ℤ := Qz ⟨d, Nat.lt_succ_self _⟩
  let a₀ : ℕ := L.natAbs
  have ha₀_pos : 1 ≤ a₀ := Int.natAbs_pos.mpr hlead_ne
  let sgn : ℤ := if 0 ≤ L then 1 else -1
  have hsgn_mul : sgn * L = (a₀ : ℤ) := by
    dsimp only [sgn, a₀]
    split_ifs with h
    · have := Int.natAbs_of_nonneg h; linarith
    · have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h); linarith
  have hsum_zero : ∑ k : Fin (d + 1), (Qz k : ℝ) * α ^ k.val = 0 := by
    have hPsum : Polynomial.aeval α P = ∑ k ∈ Finset.range (d + 1), (P.coeff k : ℝ) * α ^ k := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      apply Finset.sum_congr rfl; intro k _; rfl
    rw [hPsum] at hP_eval
    have hrew : ∑ k : Fin (d + 1), (Qz k : ℝ) * α ^ k.val =
        (den : ℝ) * ∑ k ∈ Finset.range (d + 1), (P.coeff k : ℝ) * α ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => (P.coeff k : ℝ) * α ^ k) (d + 1), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hc : (Qz k : ℝ) = (den : ℝ) * (P.coeff k.val : ℝ) := by
        exact_mod_cast hQz_cast k
      rw [hc]; ring
    rw [hrew, hP_eval, mul_zero]
  let b : Fin d → ℤ := fun j => sgn * Qz j.castSucc * (a₀ : ℤ) ^ (d - 1 - j.val)
  refine ⟨a₀, d, b, ha₀_pos, hd_pos, ?_⟩
  have hsplit : ∑ k : Fin (d + 1), (Qz k : ℝ) * α ^ k.val =
      (∑ j : Fin d, (Qz j.castSucc : ℝ) * α ^ j.val) + (L : ℝ) * α ^ d := by
    rw [Fin.sum_univ_castSucc]; rfl
  rw [hsplit] at hsum_zero
  have hscaled := congrArg (fun x : ℝ => (sgn : ℝ) * (a₀ : ℝ) ^ (d - 1) * x) hsum_zero
  simp only [mul_zero, mul_add, Finset.mul_sum] at hscaled
  have hlead_term : (sgn : ℝ) * (a₀ : ℝ) ^ (d - 1) * ((L : ℝ) * α ^ d) = ((a₀ : ℝ) * α) ^ d := by
    have hsgnR : (sgn : ℝ) * (L : ℝ) = (a₀ : ℝ) := by exact_mod_cast hsgn_mul
    calc (sgn : ℝ) * (a₀ : ℝ) ^ (d - 1) * ((L : ℝ) * α ^ d)
        = ((sgn : ℝ) * (L : ℝ)) * (a₀ : ℝ) ^ (d - 1) * α ^ d := by ring
      _ = (a₀ : ℝ) ^ (d - 1 + 1) * α ^ d := by rw [hsgnR, pow_succ']
      _ = ((a₀ : ℝ) * α) ^ d := by rw [Nat.sub_add_cancel hd_pos, mul_pow]
  have hlow_terms : ∑ j : Fin d, (sgn : ℝ) * (a₀ : ℝ) ^ (d - 1) * ((Qz j.castSucc : ℝ) * α ^ j.val) =
      ∑ j : Fin d, (b j : ℝ) * ((a₀ : ℝ) * α) ^ j.val := by
    apply Finset.sum_congr rfl; intro j _
    have hpow : (a₀ : ℝ) ^ (d - 1) = (a₀ : ℝ) ^ (d - 1 - j.val) * (a₀ : ℝ) ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ d - 1)]
    dsimp only [b]; push_cast
    rw [hpow, mul_pow]; ring
  rw [hlead_term, hlow_terms] at hscaled
  linarith

/-- Integer power-basis expansion of `β ^ k` with explicit exponential coefficient bound. -/
lemma pow_eq_sum_int_basis_le {d : ℕ} (hd : 1 ≤ d) {β : ℝ} {b : Fin d → ℤ}
    (hrel : β ^ d = -∑ j : Fin d, (b j : ℝ) * β ^ j.val) :
    let B₀ : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j => ((b j).natAbs : ℝ))
    let C : ℝ := 2 * B₀
    ∀ k : ℕ, ∃ c : Fin d → ℤ,
      β ^ k = ∑ j : Fin d, (c j : ℝ) * β ^ j.val ∧
      ∀ j : Fin d, |(c j : ℝ)| ≤ C ^ k := by
  intro B₀ C
  have hB0_ge1 : 1 ≤ B₀ := le_max_left _ _
  have hb_le : ∀ j : Fin d, |(b j : ℝ)| ≤ B₀ := fun j => by
    have h1 : |(b j : ℝ)| = ((b j).natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [h1]
    exact (Finset.le_sup' (fun j : Fin d => ((b j).natAbs : ℝ)) (Finset.mem_univ j)).trans
      (le_max_right _ _)
  have hC_ge1 : 1 ≤ C := by dsimp [C]; linarith
  intro k
  induction k with
  | zero =>
    refine ⟨fun j => if j.val = 0 then 1 else 0, ?_, ?_⟩
    · rw [pow_zero, Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j; simp only [pow_zero]; split_ifs <;> norm_num
  | succ k ih =>
    obtain ⟨c, hceq, hcbd⟩ := ih
    let clast : ℤ := c ⟨d - 1, by omega⟩
    let c' : Fin d → ℤ := fun j =>
      (if hj : j.val = 0 then 0 else c ⟨j.val - 1, by omega⟩) - clast * b j
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    refine ⟨c', ?_, ?_⟩
    · rw [pow_succ, hceq, Finset.sum_mul]
      have hsplit : ∑ j : Fin (d' + 1), (c j : ℝ) * β ^ j.val * β =
          (∑ j : Fin d', (c j.castSucc : ℝ) * β ^ (j.val + 1)) +
          (clast : ℝ) * β ^ (d' + 1) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl; intro j _
          simp only [Fin.val_castSucc]; rw [pow_succ]; ring
        · change (c (Fin.last d') : ℝ) * β ^ d' * β = (c ⟨d', by omega⟩ : ℝ) * β ^ (d' + 1)
          have hlast : Fin.last d' = (⟨d', by omega⟩ : Fin (d' + 1)) := rfl
          rw [hlast, pow_succ]; ring
      rw [hsplit, hrel, mul_neg, Finset.mul_sum]
      have hshift : ∑ j : Fin d', (c j.castSucc : ℝ) * β ^ (j.val + 1) =
          ∑ j : Fin (d' + 1), (if j.val = 0 then (0 : ℝ) else (c ⟨j.val - 1, by omega⟩ : ℝ)) * β ^ j.val := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, zero_mul, zero_add]
        apply Finset.sum_congr rfl; intro j _
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rfl
      rw [hshift, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [c']; split_ifs <;> push_cast <;> ring
    · intro j
      have h1 : |(if j.val = 0 then (0 : ℝ) else (c ⟨j.val - 1, by omega⟩ : ℝ))| ≤ C ^ k := by
        split_ifs
        · simp; positivity
        · exact hcbd ⟨j.val - 1, by omega⟩
      have h2 : |(clast : ℝ) * (b j : ℝ)| ≤ C ^ k * B₀ := by
        rw [abs_mul]
        exact mul_le_mul (hcbd ⟨d', by omega⟩) (hb_le j) (abs_nonneg _) (by positivity)
      calc |(c' j : ℝ)|
          = |(if j.val = 0 then (0 : ℝ) else (c ⟨j.val - 1, by omega⟩ : ℝ)) -
              (clast : ℝ) * (b j : ℝ)| := by dsimp only [c']; split_ifs <;> push_cast <;> rfl
        _ ≤ |(if j.val = 0 then (0 : ℝ) else (c ⟨j.val - 1, by omega⟩ : ℝ))| +
              |(clast : ℝ) * (b j : ℝ)| := abs_sub _ _
        _ ≤ C ^ k + C ^ k * B₀ := add_le_add h1 h2
        _ ≤ C ^ k * (2 * B₀) := by nlinarith [pow_nonneg (show 0 ≤ C by linarith) k]
        _ = C ^ (k + 1) := by dsimp [C]; rw [pow_succ]

/-! ### 3. Multivariate Taylor expansion for Hasse derivatives -/

/-- Composition identity for multivariate Hasse derivatives. -/
lemma mvHasseDeriv_comp {r : ℕ} {R : Type*} [CommRing R]
    (I J : Fin r →₀ ℕ) (P : MvPolynomial (Fin r) R) :
    mvHasseDeriv I (mvHasseDeriv J P) =
      (mvChoose (I + J) I : R) • mvHasseDeriv (I + J) P := by
  ext β
  rw [mvHasseDeriv_coeff, mvHasseDeriv_coeff, MvPolynomial.coeff_smul, mvHasseDeriv_coeff,
    smul_eq_mul]
  have hadd : β + I + J = β + (I + J) := by abel
  rw [hadd]
  have hnat : mvChoose (β + (I + J)) J * mvChoose (β + I) I =
      mvChoose (I + J) I * mvChoose (β + (I + J)) (I + J) := by
    unfold mvChoose
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro h _
    have hch : Nat.choose (β h + (I h + J h)) (J h) * Nat.choose (β h + I h) (I h) =
        Nat.choose (I h + J h) (I h) * Nat.choose (β h + (I h + J h)) (I h + J h) := by
      have h1 : β h + I h = (β h + (I h + J h)) - J h := by omega
      rw [h1]
      have hle : J h ≤ I h + J h := Nat.le_add_left _ _
      have hle2 : I h + J h ≤ β h + (I h + J h) := Nat.le_add_left _ _
      have hsub : I h + J h - J h = I h := Nat.add_sub_cancel _ _
      have hsub2 : β h + (I h + J h) - J h = β h + I h := by omega
      have hmul1 : Nat.choose (β h + (I h + J h)) (I h + J h) * Nat.choose (I h + J h) (J h) =
          Nat.choose (β h + (I h + J h)) (J h) * Nat.choose (β h + (I h + J h) - J h) (I h + J h - J h) :=
        Nat.choose_mul hle
      rw [hsub] at hmul1
      calc Nat.choose (β h + (I h + J h)) (J h) * Nat.choose (β h + (I h + J h) - J h) (I h)
          = Nat.choose (β h + (I h + J h)) (I h + J h) * Nat.choose (I h + J h) (J h) := hmul1.symm
        _ = Nat.choose (I h + J h) (I h) * Nat.choose (β h + (I h + J h)) (I h + J h) := by
            rw [Nat.choose_symm_add, mul_comm]
    simpa [Finsupp.coe_add, Pi.add_apply] using hch
  have hcast : ((mvChoose (β + (I + J)) J : ℕ) : R) * ((mvChoose (β + I) I : ℕ) : R) =
      ((mvChoose (I + J) I : ℕ) : R) * ((mvChoose (β + (I + J)) (I + J) : ℕ) : R) := by
    have := congrArg (fun n : ℕ => (n : R)) hnat
    simpa [Nat.cast_mul] using this
  calc ((mvChoose (β + I) I : ℕ) : R) *
          (((mvChoose (β + (I + J)) J : ℕ) : R) * P.coeff (β + (I + J)))
      = (((mvChoose (β + (I + J)) J : ℕ) : R) * ((mvChoose (β + I) I : ℕ) : R)) *
          P.coeff (β + (I + J)) := by ring
    _ = ((mvChoose (I + J) I : ℕ) : R) *
          (((mvChoose (β + (I + J)) (I + J) : ℕ) : R) * P.coeff (β + (I + J))) := by
        rw [hcast]; ring

/-- Exact Taylor expansion identity for `mvHasseDeriv J` over any commutative ring. -/
theorem eval_mvHasseDeriv_taylor {r : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin r) R) (J : Fin r →₀ ℕ) (a x : Fin r → R) :
    MvPolynomial.eval x (mvHasseDeriv J P) =
      ∑ I ∈ (Fintype.piFinset fun h : Fin r => Finset.range (P.degreeOf h + 1)),
        let I' : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm I
        (mvChoose (I' + J) I' : R) *
          MvPolynomial.eval a (mvHasseDeriv (I' + J) P) * ∏ h : Fin r, (x h - a h) ^ I h := by
  let Q : MvPolynomial (Fin r) R :=
    MvPolynomial.eval₂ MvPolynomial.C (fun h => MvPolynomial.X h + MvPolynomial.C (a h))
      (mvHasseDeriv J P)
  have hQ_eval : MvPolynomial.eval (fun h => x h - a h) Q = MvPolynomial.eval x (mvHasseDeriv J P) := by
    dsimp only [Q]
    have h := MvPolynomial.hom_eval₂ (mvHasseDeriv J P) MvPolynomial.C
      (MvPolynomial.eval₂Hom (RingHom.id R) (fun h => x h - a h))
      (fun h => MvPolynomial.X h + MvPolynomial.C (a h))
    have hcomp : (MvPolynomial.eval₂Hom (RingHom.id R) (fun h => x h - a h)).comp MvPolynomial.C =
        RingHom.id R := by ext c; simp
    change MvPolynomial.eval₂Hom (RingHom.id R) (fun h => x h - a h)
      (MvPolynomial.eval₂ MvPolynomial.C (fun h => MvPolynomial.X h + MvPolynomial.C (a h))
        (mvHasseDeriv J P)) = _
    rw [MvPolynomial.coe_eval₂Hom] at *
    simpa [hcomp] using h
  have hcoeff_Q : ∀ I : Fin r →₀ ℕ,
      Q.coeff I = (mvChoose (I + J) I : R) * MvPolynomial.eval a (mvHasseDeriv (I + J) P) := by
    intro I
    have hmono : ∀ (p : MvPolynomial (Fin r) R),
        (MvPolynomial.eval₂ MvPolynomial.C
          (fun h => MvPolynomial.X h + MvPolynomial.C (a h)) p).coeff I =
        MvPolynomial.eval a (mvHasseDeriv I p) := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | monomial α c =>
        simp only [MvPolynomial.eval₂_monomial, mvHasseDeriv_monomial]
        have hfinsupp_prod : (α.prod fun n e => (MvPolynomial.X n + MvPolynomial.C (a n)) ^ e) =
            ∏ h : Fin r, (MvPolynomial.X h + MvPolynomial.C (a h)) ^ (α h) := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hexp : ∏ h : Fin r, (MvPolynomial.X h + MvPolynomial.C (a h)) ^ (α h) =
            ∑ β ∈ Fintype.piFinset (fun h => Finset.range (α h + 1)),
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
                (∏ h : Fin r, (Nat.choose (α h) (β h) : R) * a h ^ (α h - β h)) := by
          have hbin : ∀ h : Fin r, (MvPolynomial.X h + MvPolynomial.C (a h)) ^ (α h) =
              ∑ k ∈ Finset.range (α h + 1),
                MvPolynomial.C ((Nat.choose (α h) k : R) * a h ^ (α h - k)) * MvPolynomial.X h ^ k := by
            intro h
            rw [add_pow]
            apply Finset.sum_congr rfl; intro k _
            rw [← map_pow, map_mul, map_natCast]; ring
          simp_rw [hbin]
          have hpi := Fintype.prod_sum (fun (h : Fin r) (k : Fin (α h + 1)) =>
            MvPolynomial.C ((Nat.choose (α h) k.val : R) * a h ^ (α h - k.val)) * MvPolynomial.X h ^ k.val)
          calc ∏ h : Fin r, ∑ k ∈ Finset.range (α h + 1),
                  MvPolynomial.C ((Nat.choose (α h) k : R) * a h ^ (α h - k)) * MvPolynomial.X h ^ k
              = ∏ h : Fin r, ∑ k : Fin (α h + 1),
                  MvPolynomial.C ((Nat.choose (α h) k.val : R) * a h ^ (α h - k.val)) * MvPolynomial.X h ^ k.val := by
                apply Finset.prod_congr rfl; intro h _
                exact (Fin.sum_univ_eq_sum_range _ (α h + 1)).symm
            _ = ∑ f : (h : Fin r) → Fin (α h + 1), ∏ h : Fin r,
                  MvPolynomial.C ((Nat.choose (α h) (f h).val : R) * a h ^ (α h - (f h).val)) *
                    MvPolynomial.X h ^ (f h).val := hpi
            _ = ∑ β ∈ Fintype.piFinset (fun h => Finset.range (α h + 1)),
                  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
                    (∏ h : Fin r, (Nat.choose (α h) (β h) : R) * a h ^ (α h - β h)) := by
                refine Finset.sum_bij (fun f _ h => (f h).val)
                  (fun f _ => Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (f h).isLt)
                  (fun _ _ _ _ h => funext fun k => Fin.ext (congrFun h k))
                  (fun β hβ => ⟨fun h => ⟨β h, Finset.mem_range.mp ((Fintype.mem_piFinset.mp hβ) h)⟩,
                    Finset.mem_univ _, rfl⟩)
                  (fun f _ => ?_)
                rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq]
                congr 1
                rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                apply Finset.prod_congr rfl; intro h _
                congr 1
        rw [hfinsupp_prod, hexp, Finset.mul_sum, MvPolynomial.coeff_sum]
        by_cases hle : I ≤ α
        · rw [Finset.sum_eq_single (fun h => I h)]
          · simp only [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
            have heqI : Finsupp.equivFunOnFinite.symm (fun h => I h) = I := by
              ext h; simp [Finsupp.equivFunOnFinite]
            rw [ite_eq_left heqI, ite_eq_left hle, MvPolynomial.eval_monomial,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_mul_distrib]
            unfold mvChoose; push_cast; simp only [Pi.sub_apply]; ring
          · intro β _ hne
            have hne' : Finsupp.equivFunOnFinite.symm β ≠ I := fun heq =>
              hne (funext fun h => by simpa using congrArg (fun f : Fin r →₀ ℕ => f h) heq)
            simp [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, hne']
          · intro hnot
            exact absurd (Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle h))) hnot
        · have hlhs : ∑ β ∈ Fintype.piFinset (fun h => Finset.range (α h + 1)),
              (MvPolynomial.C c * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
                (∏ h : Fin r, (Nat.choose (α h) (β h) : R) * a h ^ (α h - β h))).coeff I = 0 := by
            apply Finset.sum_eq_zero; intro β hβ
            have hnot_eq : ¬ ∀ h : Fin r, I h ≤ α h := hle
            push Not at hnot_eq
            obtain ⟨h0, hh0⟩ := hnot_eq
            have hβ0 : β h0 ≤ α h0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hβ) h0))
            have hne : Finsupp.equivFunOnFinite.symm β ≠ I := by
              intro heq
              have := congrArg (fun f : Fin r →₀ ℕ => f h0) heq
              simp at this; omega
            simp [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, hne]
          rw [hlhs, ite_eq_right hle, map_zero]
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [map_add, MvPolynomial.eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]
    dsimp only [Q]
    rw [hmono (mvHasseDeriv J P), mvHasseDeriv_comp, Algebra.smul_def, map_mul,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  rw [← hQ_eval, MvPolynomial.eval_eq']
  have hdeg_Q : ∀ I ∈ Q.support, ∀ h : Fin r, I h ≤ P.degreeOf h := by
    intro I hI h
    by_contra hgt
    push Not at hgt
    apply MvPolynomial.mem_support_iff.mp hI
    rw [hcoeff_Q I]
    have hz : mvHasseDeriv (I + J) P = 0 := by
      ext β; rw [mvHasseDeriv_coeff]
      by_cases hmem : β + (I + J) ∈ P.support
      · exfalso
        have h1 := MvPolynomial.le_degreeOf_of_mem_support h hmem
        simp only [Finsupp.coe_add, Pi.add_apply] at h1
        omega
      · simp [MvPolynomial.notMem_support_iff.mp hmem]
    rw [hz, map_zero, mul_zero]
  rw [Finset.sum_subset (s₁ := Q.support)
    (s₂ := (Fintype.piFinset fun h : Fin r => Finset.range (P.degreeOf h + 1)).image
      Finsupp.equivFunOnFinite.symm)]
  · rw [Finset.sum_image (fun _ _ _ _ h => Finsupp.equivFunOnFinite.symm.injective h)]
    apply Finset.sum_congr rfl; intro I _
    rw [hcoeff_Q (Finsupp.equivFunOnFinite.symm I)]
    rfl
  · intro I hI
    refine Finset.mem_image.mpr ⟨fun h => I h,
      Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg_Q I hI h)), ?_⟩
    ext h; simp [Finsupp.equivFunOnFinite]
  · intro I _ hnot
    simp [MvPolynomial.notMem_support_iff.mp hnot]

/-! ### 4. Unconditional Roth's Theorem -/

set_option maxHeartbeats 1600000 in
/-- **Roth's Theorem (unconditional)**:
for every irrational `ℚ`-algebraic real `α : ℝ` and every `ε > 0`, there are only finitely
many reduced rational approximations `p / q` (`q ≥ 2`, `gcd(p, q) = 1`) satisfying
`|α - p / q| < q ^ (-2 - ε)`. -/
theorem roth_theorem_unconditional {α : ℝ} (hα : IsAlgebraic ℚ α) (_hα_irr : Irrational α)
    {ε : ℝ} (hε : 0 < ε) :
    {pq : ℤ × ℕ | 2 ≤ pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-2 - ε)}.Finite := by
  classical
  -- Step 1: Work with `ε' = min ε 1`
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  suffices hfin' : {pq : ℤ × ℕ | 2 ≤ pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-2 - ε')}.Finite by
    refine hfin'.subset ?_
    rintro ⟨a, q⟩ ⟨hq2, hgcd, hlt⟩
    refine ⟨hq2, hgcd, hlt.trans_le ?_⟩
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by have := min_le_left ε 1; linarith)
  -- Step 2: Scaled algebraic integer relation for `β = a₀ * α`
  obtain ⟨a₀, d, b, ha₀_pos, hd_pos, hrel⟩ := exists_scaled_int_poly_root hα
  let B₀ : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ fun j => ((b j).natAbs : ℝ))
  let C_alg : ℝ := 2 * B₀
  have hC_alg_ge1 : 1 ≤ C_alg := by
    have h1 : 1 ≤ B₀ := le_max_left _ _
    dsimp [C_alg]; linarith
  have hpow := pow_eq_sum_int_basis_le hd_pos hrel
  -- Step 3: Choose number of variables `p`, threshold `σ_1 = 1`, `γ`
  let γ : ℝ := Real.sqrt (d : ℝ)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hγ_sq : γ ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  let p : ℕ := max 4 (Nat.ceil ((8 * (2 + ε') * γ / ε' + 8 * (2 + ε') / ε' + 4) ^ 2))
  have hp_pos : 1 ≤ p := by have := le_max_left 4 (Nat.ceil ((8 * (2 + ε') * γ / ε' + 8 * (2 + ε') / ε' + 4) ^ 2)); omega
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_p : 8 * (2 + ε') * γ / ε' + 8 * (2 + ε') / ε' + 4 ≤ Real.sqrt (p : ℝ) := by
    have h1 : (8 * (2 + ε') * γ / ε' + 8 * (2 + ε') / ε' + 4) ^ 2 ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact Real.le_sqrt_of_sq_le h1
  -- Step 4: Obtain `(ω₀, η)` from `RothsLemmaFull.roths_lemma` with `σ = 1`
  obtain ⟨ω₀, η, hω₀_pos, hη_pos, hroth⟩ := roths_lemma p hp_pos 1 zero_lt_one
  let ω : ℝ := min ω₀ (1 / 2)
  have hω_pos : 0 < ω := lt_min hω₀_pos (by norm_num)
  have hω_le_half : ω ≤ 1 / 2 := min_le_right _ _
  have hω_le_ω₀ : ω ≤ ω₀ := min_le_left _ _
  -- Step 5: Assume infinitely many solutions with `|α - p/q| < q^{-2-ε'}`
  by_contra hinf
  have hunb_q : ∀ M : ℝ, ∃ q : ℕ, (∃ a : ℤ, 2 ≤ q ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-2 - ε')) ∧ M ≤ (q : ℝ) := by
    intro M
    by_contra hnone
    push Not at hnone
    let N : ℕ := Nat.ceil (max 2 M)
    let box : Finset (ℤ × ℕ) :=
      Finset.Icc (-(Int.ofNat (N * Nat.ceil (|α| + 1)))) (Int.ofNat (N * Nat.ceil (|α| + 1))) ×ˢ
      Finset.range (N + 1)
    apply hinf
    refine box.finite_toSet.subset ?_
    rintro ⟨a, q⟩ ⟨hq2, hgcd, hlt⟩
    have hq_lt_M : (q : ℝ) < M := hnone q ⟨a, hq2, hgcd, hlt⟩
    have hq_le_N : q ≤ N := by
      have : (q : ℝ) ≤ (N : ℝ) := hq_lt_M.le.trans ((le_max_right 2 M).trans (Nat.le_ceil _))
      exact Nat.cast_le.mp this
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have hlt1 : |α - (a : ℝ) / (q : ℝ)| < 1 :=
      hlt.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith))
    have ha_bd : |(a : ℝ)| ≤ (q : ℝ) * (|α| + 1) := by
      have h1 : |(a : ℝ) / (q : ℝ)| ≤ |α| + 1 := by
        have := abs_sub_abs_le_abs_sub ((a : ℝ) / (q : ℝ)) α
        rw [abs_sub_comm] at this
        linarith
      rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at h1
      linarith
    have ha_nat : a.natAbs ≤ N * Nat.ceil (|α| + 1) := by
      have h1 : ((a.natAbs : ℝ)) ≤ (N : ℝ) * (Nat.ceil (|α| + 1) : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        exact ha_bd.trans (mul_le_mul (Nat.cast_le.mpr hq_le_N) (Nat.le_ceil _) (by positivity) (by positivity))
      exact_mod_cast h1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have h1 : |a| ≤ ((N * Nat.ceil (|α| + 1) : ℕ) : ℤ) := by
          have : (a.natAbs : ℤ) ≤ ((N * Nat.ceil (|α| + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr ha_nat
          rwa [Int.natCast_natAbs] at this
        exact (abs_le.mp h1).1,
      by
        have h1 : |a| ≤ ((N * Nat.ceil (|α| + 1) : ℕ) : ℤ) := by
          have : (a.natAbs : ℤ) ≤ ((N * Nat.ceil (|α| + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr ha_nat
          rwa [Int.natCast_natAbs] at this
        exact (abs_le.mp h1).2⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le_N)⟩
  -- Step 6: Uniform constants `K_ht` (for `mvPolyHeight P`) and `K_tot` (for Taylor sum)
  let K_ht : ℝ := 16 * (a₀ : ℝ) ^ 2 * C_alg ^ 2
  have hK_ht_ge1 : 1 ≤ K_ht := by
    have ha1 : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_pos
    dsimp [K_ht]; nlinarith [show 1 ≤ (a₀ : ℝ) ^ 2 by nlinarith, show 1 ≤ C_alg ^ 2 by nlinarith]
  let K_tot : ℝ := 256 * (|α| + 1) ^ 2 * K_ht
  have hK_tot_ge1 : 1 ≤ K_tot := by
    have hα1 : (1 : ℝ) ≤ |α| + 1 := by linarith [abs_nonneg α]
    dsimp [K_tot]; nlinarith [show 1 ≤ (|α| + 1) ^ 2 by nlinarith]
  let η_eff : ℝ := min η (ε' * (p : ℝ) / 8)
  have hη_eff_pos : 0 < η_eff := lt_min hη_pos (by positivity)
  let Q₀ : ℝ := max (max 4 ((2 : ℝ) ^ (1 / η))) (K_tot ^ (2 / η_eff))
  have hQ₀_ge2 : 2 ≤ Q₀ :=
    (show (2 : ℝ) ≤ 4 by norm_num).trans ((le_max_left _ _).trans (le_max_left _ _))
  let ρ : ℝ := 2 / ω
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; rw [one_lt_div hω_pos]; linarith
  -- Step 7: Extract `p` rapidly growing reduced solutions `(a_h, q_h)`
  let S_q : Set ℝ := {x : ℝ | ∃ (a : ℤ) (q : ℕ), x = (q : ℝ) ∧ 2 ≤ q ∧ Int.gcd a q = 1 ∧
    |α - (a : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-2 - ε')}
  have hunb_S : ∀ M : ℝ, ∃ x ∈ S_q, M ≤ x := by
    intro M
    obtain ⟨q, ⟨a, hq2, hgcd, hlt⟩, hM⟩ := hunb_q M
    exact ⟨(q : ℝ), ⟨a, q, rfl, hq2, hgcd, hlt⟩, hM⟩
  obtain ⟨Q_r, hQr_mem, hQ0_le, hQr_grow⟩ := exists_rapid_growth_scales hunb_S hp_pos hQ₀_ge2 hρ_gt1
  let a_s : Fin p → ℤ := fun h => (hQr_mem h).choose
  let q_s : Fin p → ℕ := fun h => (hQr_mem h).choose_spec.choose
  have hQ_eq : ∀ h : Fin p, Q_r h = (q_s h : ℝ) := fun h => (hQr_mem h).choose_spec.choose_spec.1
  have hq_ge2 : ∀ h : Fin p, 2 ≤ q_s h := fun h => (hQr_mem h).choose_spec.choose_spec.2.1
  have hgcd_s : ∀ h : Fin p, Int.gcd (a_s h) (q_s h) = 1 :=
    fun h => (hQr_mem h).choose_spec.choose_spec.2.2.1
  have happrox_s : ∀ h : Fin p, |α - (a_s h : ℝ) / (q_s h : ℝ)| < (q_s h : ℝ) ^ (-2 - ε') :=
    fun h => (hQr_mem h).choose_spec.choose_spec.2.2.2
  have hq0_ge_Q0 : Q₀ ≤ (q_s ⟨0, hp_pos⟩ : ℝ) := by simpa [hQ_eq] using hQ0_le
  have hq0_ge4 : (4 : ℝ) ≤ (q_s ⟨0, hp_pos⟩ : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hq0_ge_Q0
  have hq0_eta : (2 : ℝ) ^ (1 / η) ≤ (q_s ⟨0, hp_pos⟩ : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hq0_ge_Q0
  have hK_tot_lt : K_tot < (q_s ⟨0, hp_pos⟩ : ℝ) ^ η_eff := by
    have h1 : K_tot ^ (2 / η_eff) ≤ (q_s ⟨0, hp_pos⟩ : ℝ) := (le_max_right _ _).trans hq0_ge_Q0
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ η_eff / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at h2
    have hc : (2 / η_eff) * (η_eff / 2) = 1 := by field_simp [hη_eff_pos.ne']
    rw [hc, Real.rpow_one] at h2
    have hq_gt1 : 1 < (q_s ⟨0, hp_pos⟩ : ℝ) := by linarith
    have hstrict : (q_s ⟨0, hp_pos⟩ : ℝ) ^ (η_eff / 2) < (q_s ⟨0, hp_pos⟩ : ℝ) ^ η_eff :=
      Real.rpow_lt_rpow_of_exponent_lt hq_gt1 (by linarith)
    exact lt_of_le_of_lt h2 hstrict
  have hq_grow : ∀ (h : Fin p) (hh : h.val + 1 < p),
      (q_s h : ℝ) ^ ρ ≤ (q_s ⟨h.val + 1, hh⟩ : ℝ) := by
    intro h hh; simpa [hQ_eq] using hQr_grow h hh
  have hq_pos : ∀ h : Fin p, (0 : ℝ) < (q_s h : ℝ) := fun h => Nat.cast_pos.mpr (by have := hq_ge2 h; omega)
  have hlog_pos : ∀ h : Fin p, 0 < Real.log (q_s h : ℝ) := fun h => by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (q_s h : ℝ) := by exact_mod_cast hq_ge2 h
    linarith
  have hlog_grow : ∀ (h : Fin p) (hh : h.val + 1 < p),
      ρ * Real.log (q_s h : ℝ) ≤ Real.log (q_s ⟨h.val + 1, hh⟩ : ℝ) := by
    intro h hh
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (hq_pos h) _) (hq_grow h hh)
    rwa [Real.log_rpow (hq_pos h)] at h1
  -- Step 8: Choose degrees `r_h` with `r_0` huge
  let δ' : ℝ := ε' / 8
  have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
  let r₀ : ℕ := max 4 (Nat.ceil (2 * Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) / (δ' * Real.log (q_s ⟨0, hp_pos⟩ : ℝ))))
  let r : Fin p → ℕ := fun h =>
    if h.val = 0 then r₀
    else Nat.ceil ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ))
  have hr0_eq : r ⟨0, hp_pos⟩ = r₀ := by simp [r]
  have hr_pos : ∀ h : Fin p, 1 ≤ r h := by
    intro h
    dsimp only [r]
    split_ifs with hz
    · have : 4 ≤ r₀ := le_max_left _ _; omega
    · exact Nat.one_le_iff_ne_zero.mpr (by
        have hr0_pos : 0 < r₀ := by have := le_max_left 4 (Nat.ceil (2 * Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) / (δ' * Real.log (q_s ⟨0, hp_pos⟩ : ℝ)))); omega
        have := div_pos (mul_pos (Nat.cast_pos.mpr hr0_pos) (hlog_pos ⟨0, hp_pos⟩)) (hlog_pos h)
        exact (Nat.ceil_pos.mpr this).ne')
  have hqr_ge : ∀ h : Fin p, (q_s ⟨0, hp_pos⟩ : ℝ) ^ (r ⟨0, hp_pos⟩) ≤ (q_s h : ℝ) ^ (r h) := by
    intro h
    rw [hr0_eq]
    by_cases hz : h.val = 0
    · have heq : h = ⟨0, hp_pos⟩ := Fin.ext hz
      subst heq; simp [r]
    · have hlog_le : (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) ≤ (r h : ℝ) * Real.log (q_s h : ℝ) := by
        have hc : (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ) ≤ (r h : ℝ) := by
          dsimp only [r]; simp only [hz, ↓reduceIte]; exact Nat.le_ceil _
        exact (div_le_iff₀ (hlog_pos h)).mp hc
      have h1 : Real.log ((q_s ⟨0, hp_pos⟩ : ℝ) ^ r₀) ≤ Real.log ((q_s h : ℝ) ^ (r h)) := by
        rw [Real.log_pow, Real.log_pow]; exact hlog_le
      exact (Real.log_le_log_iff (pow_pos (hq_pos _) _) (pow_pos (hq_pos _) _)).mp h1
  have hlog_mono : ∀ (h₁ h₂ : Fin p), h₁.val ≤ h₂.val → Real.log (q_s h₁ : ℝ) ≤ Real.log (q_s h₂ : ℝ) := by
    intro h₁ h₂ hle
    have : ∀ k : ℕ, (hk : h₁.val + k < p) → Real.log (q_s h₁ : ℝ) ≤ Real.log (q_s ⟨h₁.val + k, hk⟩ : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        have hstep := hlog_grow ⟨h₁.val + k, by omega⟩ (by omega)
        have hge : Real.log (q_s ⟨h₁.val + k, by omega⟩ : ℝ) ≤
            ρ * Real.log (q_s ⟨h₁.val + k, by omega⟩ : ℝ) := by
          nlinarith [hlog_pos ⟨h₁.val + k, by omega⟩]
        exact hprev.trans (hge.trans hstep)
    have hkeq : h₁.val + (h₂.val - h₁.val) = h₂.val := by omega
    have h := this (h₂.val - h₁.val) (by omega)
    have heq : (⟨h₁.val + (h₂.val - h₁.val), by omega⟩ : Fin p) = h₂ := Fin.ext hkeq
    rwa [heq] at h
  have hratio_gen : ∀ (c_t : ℝ), ω ≤ c_t →
      ∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ c_t * (r h : ℝ) := by
    intro c_t hct h hh
    have h1 : (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ) ≤ (r h : ℝ) := by
      dsimp only [r]; split_ifs with hz
      · have heq : h = ⟨0, hp_pos⟩ := Fin.ext hz
        rw [heq, mul_div_cancel_right₀ _ (hlog_pos _).ne']
      · exact Nat.le_ceil _
    have hnum_big : 2 / δ' ≤ (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s ⟨h.val + 1, hh⟩ : ℝ) := by
      have hlog_le : Real.log (q_s ⟨h.val + 1, hh⟩ : ℝ) ≤ Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) :=
        hlog_mono _ _ (show h.val + 1 ≤ p - 1 by omega)
      have hceil : 2 * Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) / (δ' * Real.log (q_s ⟨0, hp_pos⟩ : ℝ)) ≤ (r₀ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have h2 : 2 * Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) / δ' ≤ (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) := by
        rw [div_le_iff₀ (mul_pos hδ'_pos (hlog_pos ⟨0, hp_pos⟩))] at hceil
        rw [div_le_iff₀ hδ'_pos]; linarith
      rw [div_le_div_iff₀ hδ'_pos (hlog_pos ⟨h.val + 1, hh⟩)]
      rw [div_le_iff₀ hδ'_pos] at h2
      linarith
    have hupper : (r ⟨h.val + 1, hh⟩ : ℝ) ≤
        (1 + δ' / 2) * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s ⟨h.val + 1, hh⟩ : ℝ)) := by
      have hnz : h.val + 1 ≠ 0 := Nat.succ_ne_zero _
      have hceil_lt : (r ⟨h.val + 1, hh⟩ : ℝ) <
          (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s ⟨h.val + 1, hh⟩ : ℝ) + 1 := by
        dsimp only [r]; simp only [hnz, ↓reduceIte]
        exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlog_pos _).le) (hlog_pos _).le)
      have h1_le : (1 : ℝ) ≤ (δ' / 2) * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s ⟨h.val + 1, hh⟩ : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hnum_big (show 0 ≤ δ' / 2 by linarith)
        have hcancel : (δ' / 2) * (2 / δ') = 1 := by field_simp [hδ'_pos.ne']
        linarith
      linarith
    have hstep_div : (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s ⟨h.val + 1, hh⟩ : ℝ) ≤
        (ω / 2) * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ)) := by
      have hlg := hlog_grow h hh
      dsimp only [ρ] at hlg
      have hnum_nn : 0 ≤ (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) :=
        mul_nonneg (Nat.cast_nonneg r₀) (hlog_pos ⟨0, hp_pos⟩).le
      have h1' := div_le_div_of_nonneg_left hnum_nn
        (mul_pos (div_pos (by norm_num) hω_pos) (hlog_pos h)) hlg
      have hrew : (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / ((2 / ω) * Real.log (q_s h : ℝ)) =
          (ω / 2) * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ)) := by
        field_simp [hω_pos.ne', (hlog_pos h).ne']
      linarith
    have hfactor : (1 + δ' / 2) * (ω / 2) ≤ c_t := by
      have hδ'_lt1 : δ' < 1 := by dsimp [δ']; linarith
      nlinarith
    calc (r ⟨h.val + 1, hh⟩ : ℝ)
        ≤ (1 + δ' / 2) * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s ⟨h.val + 1, hh⟩ : ℝ)) := hupper
      _ ≤ (1 + δ' / 2) * ((ω / 2) * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep_div (by linarith)
      _ = ((1 + δ' / 2) * (ω / 2)) * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ)) := by ring
      _ ≤ c_t * (r h : ℝ) := mul_le_mul hfactor h1 (by positivity) (by linarith)
  have hratio : ∀ (h : Fin p) (hh : h.val + 1 < p), (r ⟨h.val + 1, hh⟩ : ℝ) ≤ ω₀ * (r h : ℝ) :=
    hratio_gen ω₀ hω_le_ω₀
  have hsum_r_le : (∑ h : Fin p, (r h : ℝ)) ≤ 2 * (r₀ : ℝ) := by
    have hhalf := hratio_gen (1 / 2) hω_le_half
    have hgeom : ∀ (k : ℕ) (hk : k < p), (r ⟨k, hk⟩ : ℝ) ≤ (1 / 2 : ℝ) ^ k * (r₀ : ℝ) := by
      intro k
      induction k with
      | zero => intro hk; simp [r]
      | succ k ihk =>
        intro hk
        calc (r ⟨k + 1, hk⟩ : ℝ) ≤ (1 / 2) * (r ⟨k, by omega⟩ : ℝ) := hhalf ⟨k, by omega⟩ hk
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * (r₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left (ihk (by omega)) (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * (r₀ : ℝ) := by rw [pow_succ]; ring
    calc ∑ h : Fin p, (r h : ℝ)
        ≤ ∑ h : Fin p, (1 / 2 : ℝ) ^ h.val * (r₀ : ℝ) := Finset.sum_le_sum fun h _ => hgeom h.val h.isLt
      _ = (∑ h : Fin p, (1 / 2 : ℝ) ^ h.val) * (r₀ : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (r₀ : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k) p]
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ p := by positivity
          have heq : ((1 / 2 : ℝ) ^ p - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ p := by ring
          linarith
  have hqr_le : ∀ h : Fin p, (q_s h : ℝ) ^ (r h) ≤ (q_s ⟨0, hp_pos⟩ : ℝ) ^ ((1 + δ') * (r₀ : ℝ)) := by
    intro h
    by_cases hz : h.val = 0
    · have heq : h = ⟨0, hp_pos⟩ := Fin.ext hz
      subst heq; rw [hr0_eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    · have hnum_big : 2 / δ' ≤ (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ) := by
        have hlog_le : Real.log (q_s h : ℝ) ≤ Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) :=
          hlog_mono _ _ (show h.val ≤ p - 1 by omega)
        have hceil : 2 * Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) / (δ' * Real.log (q_s ⟨0, hp_pos⟩ : ℝ)) ≤ (r₀ : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
        have h2 : 2 * Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) / δ' ≤ (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) := by
          rw [div_le_iff₀ (mul_pos hδ'_pos (hlog_pos ⟨0, hp_pos⟩))] at hceil
          rw [div_le_iff₀ hδ'_pos]; linarith
        rw [div_le_div_iff₀ hδ'_pos (hlog_pos h)]
        rw [div_le_iff₀ hδ'_pos] at h2
        linarith
      have hceil_lt : (r h : ℝ) <
          (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ) + 1 := by
        dsimp only [r]; simp only [hz, ↓reduceIte]
        exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlog_pos _).le) (hlog_pos _).le)
      have h1_le : (1 : ℝ) ≤ δ' * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hnum_big hδ'_pos.le
        have hcancel : δ' * (2 / δ') = 2 := by field_simp [hδ'_pos.ne']
        linarith
      have hlog_bd : (r h : ℝ) * Real.log (q_s h : ℝ) ≤
          (1 + δ') * (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) := by
        have hle : (r h : ℝ) ≤ (1 + δ') * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ)) := by
          linarith
        have := mul_le_mul_of_nonneg_right hle (hlog_pos h).le
        calc (r h : ℝ) * Real.log (q_s h : ℝ)
            ≤ (1 + δ') * ((r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) / Real.log (q_s h : ℝ)) * Real.log (q_s h : ℝ) := this
          _ = (1 + δ') * (r₀ : ℝ) * Real.log (q_s ⟨0, hp_pos⟩ : ℝ) := by field_simp [(hlog_pos h).ne']
      have hlog_iff := Real.log_le_log_iff
        (pow_pos (hq_pos h) (r h))
        (Real.rpow_pos_of_pos (hq_pos ⟨0, hp_pos⟩) ((1 + δ') * (r₀ : ℝ)))
      rw [Real.log_pow, Real.log_rpow (hq_pos ⟨0, hp_pos⟩)] at hlog_iff
      exact hlog_iff.mp hlog_bd
  -- Step 9: Construct auxiliary polynomial `P : MvPolynomial (Fin p) ℤ` using Siegel's lemma
  let σ₀ : ℝ := (p : ℝ) / 2 - γ * Real.sqrt (p : ℝ)
  let box : Finset (Fin p → ℕ) := Fintype.piFinset fun h : Fin p => Finset.range (r h + 1)
  let bad : Finset (Fin p → ℕ) := box.filter fun I =>
    γ ^ 2 * (p : ℝ) < (∑ h : Fin p, (I h : ℝ) / (r h : ℝ) - (p : ℝ) / 2) ^ 2
  have hbad_card : (bad.card : ℝ) ≤ (box.card : ℝ) / (4 * (d : ℝ)) := by
    have h := card_unbalanced_hetero_le r (fun h => by have := hr_pos h; omega) hγ_pos
    have hbc : (box.card : ℝ) = ∏ h : Fin p, ((r h + 1 : ℕ) : ℝ) := by
      dsimp only [box]
      rw [Fintype.card_piFinset, Nat.cast_prod]
      exact Finset.prod_congr rfl fun h _ => congrArg (fun n : ℕ => (n : ℝ)) (Finset.card_range (r h + 1))
    rw [hbc, ← hγ_sq]
    exact h
  let s : ℕ := box.card
  let q_eq : ℕ := bad.card
  let t : ℕ := d * q_eq
  have hs_pos : 0 < s := by
    dsimp only [s, box]
    rw [Fintype.card_piFinset]
    exact Finset.prod_pos fun h _ => by simp
  have h2t_le_s : 2 * t ≤ s := by
    have hd_r : (0 : ℝ) < 4 * (d : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hd_pos)
    have h1 : (bad.card : ℝ) * (4 * (d : ℝ)) ≤ (box.card : ℝ) := (le_div_iff₀ hd_r).mp hbad_card
    have h2 : ((2 * t : ℕ) : ℝ) ≤ (s : ℝ) := by
      change ((2 * (d * bad.card) : ℕ) : ℝ) ≤ (box.card : ℝ)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hbn : (0 : ℝ) ≤ (bad.card : ℝ) := Nat.cast_nonneg bad.card
      linarith [mul_nonneg hdn hbn]
    exact Nat.cast_le.mp h2
  have hq_eq_pos : 0 < q_eq := by
    refine Finset.card_pos.mpr ⟨fun _ => 0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (Nat.succ_pos _)
    · simp only [Nat.cast_zero, zero_div, Finset.sum_const_zero, zero_sub, neg_sq, hγ_sq]
      have h2 : 4 * γ < Real.sqrt (p : ℝ) := by
        have hge1 : (1 : ℝ) ≤ (2 + ε') / ε' := by rw [le_div_iff₀ hε'_pos]; linarith
        have h8g : 8 * γ ≤ 8 * (2 + ε') * γ / ε' := by
          have := mul_le_mul_of_nonneg_right hge1 hγ_pos.le
          have hrew : 8 * ((2 + ε') / ε' * γ) = 8 * (2 + ε') * γ / ε' := by ring
          linarith
        linarith [show 0 < 8 * (2 + ε') / ε' by positivity]
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (p : ℝ)]) h2
      rw [Real.sq_sqrt (Nat.cast_nonneg p)] at hsq
      have : 16 * (d : ℝ) < (p : ℝ) := by nlinarith [hγ_sq]
      nlinarith
  have ht_pos : 0 < t := Nat.mul_pos hd_pos hq_eq_pos
  have ht_lt_s : t < s := by omega
  let e_box : Fin s ≃ box := (finCongr (Fintype.card_coe box).symm).trans (Fintype.equivFin box).symm
  let e_bad : Fin q_eq ≃ bad := (finCongr (Fintype.card_coe bad).symm).trans (Fintype.equivFin bad).symm
  let E : Fin s → (Fin p →₀ ℕ) := fun j => Finsupp.equivFunOnFinite.symm (e_box j).val
  have hE_inj : Function.Injective E := fun _ _ h =>
    e_box.injective (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
  let R_sum : ℕ := ∑ h : Fin p, r h
  let c_pow : (k : ℕ) → Fin d → ℤ := fun k => (hpow k).choose
  have hc_pow_eq : ∀ k : ℕ, ((a₀ : ℝ) * α) ^ k = ∑ l : Fin d, (c_pow k l : ℝ) * ((a₀ : ℝ) * α) ^ l.val :=
    fun k => (hpow k).choose_spec.1
  have hc_pow_bd : ∀ k : ℕ, ∀ l : Fin d, |(c_pow k l : ℝ)| ≤ C_alg ^ k :=
    fun k l => (hpow k).choose_spec.2 l
  let e_t : Fin t ≃ Fin d × Fin q_eq := finProdFinEquiv.symm
  let A_mat : Matrix (Fin t) (Fin s) ℤ := fun u j =>
    let l := (e_t u).1
    let I := (e_bad (e_t u).2).val
    let β := (e_box j).val
    if ∀ h : Fin p, I h ≤ β h then
      let deg : ℕ := ∑ h : Fin p, (β h - I h)
      (∏ h : Fin p, (Nat.choose (β h) (I h) : ℤ)) *
        (a₀ : ℤ) ^ (R_sum - deg) * c_pow deg l
    else 0
  let B_mat : ℝ := (2 : ℝ) ^ R_sum * (a₀ : ℝ) ^ R_sum * C_alg ^ R_sum
  have hB_mat_ge1 : 1 ≤ B_mat := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ R_sum := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (a₀ : ℝ) ^ R_sum := one_le_pow₀ (by exact_mod_cast ha₀_pos)
    have h3 : (1 : ℝ) ≤ C_alg ^ R_sum := one_le_pow₀ hC_alg_ge1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hA_bd : ∀ u j, |(A_mat u j : ℝ)| ≤ B_mat := by
    intro u j
    dsimp only [A_mat]
    split_ifs with hle
    · push_cast
      rw [abs_mul, abs_mul]
      have hdeg_le : ∑ h : Fin p, ((e_box j).val h - (e_bad (e_t u).2).val h) ≤ R_sum :=
        Finset.sum_le_sum fun h _ => (Nat.sub_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (e_box j).property) h)))
      have hch_le : |∏ h : Fin p, (Nat.choose ((e_box j).val h) ((e_bad (e_t u).2).val h) : ℝ)| ≤
          (2 : ℝ) ^ R_sum := by
        rw [Finset.abs_prod]
        calc ∏ h : Fin p, |(Nat.choose ((e_box j).val h) ((e_bad (e_t u).2).val h) : ℝ)|
            ≤ ∏ h : Fin p, (2 : ℝ) ^ (r h) := by
              gcongr with h _
              rw [abs_of_nonneg (Nat.cast_nonneg _)]
              have hβh : (e_box j).val h ≤ r h :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (e_box j).property) h))
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hβh)
          _ = (2 : ℝ) ^ R_sum := by rw [← Finset.prod_pow_eq_pow_sum]
      have ha_le : |((a₀ : ℝ) ^ (R_sum - ∑ h : Fin p, ((e_box j).val h - (e_bad (e_t u).2).val h)))| ≤
          (a₀ : ℝ) ^ R_sum := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ (by exact_mod_cast ha₀_pos) (Nat.sub_le _ _)
      have hc_le : |(c_pow (∑ h : Fin p, ((e_box j).val h - (e_bad (e_t u).2).val h)) (e_t u).1 : ℝ)| ≤
          C_alg ^ R_sum :=
        (hc_pow_bd _ _).trans (pow_le_pow_right₀ hC_alg_ge1 hdeg_le)
      exact mul_le_mul (mul_le_mul hch_le ha_le (abs_nonneg _) (by positivity)) hc_le
        (abs_nonneg _) (by positivity)
    · simp; linarith
  obtain ⟨P, hP_ne, hP_supp, hP_lin, hP_ht⟩ :=
    exists_auxiliary_mvPoly ht_pos ht_lt_s E hE_inj A_mat B_mat hB_mat_ge1 hA_bd
  have hP_deg : ∀ β ∈ P.support, ∀ h : Fin p, β h ≤ r h := by
    intro β hβ h
    obtain ⟨j, rfl⟩ := hP_supp β hβ
    simpa [E] using Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (e_box j).property) h))
  -- Step 10: Show `(D_I P)(α, ..., α) = 0` for all `I ∈ bad`
  have hP_vanish_bad : ∀ I ∈ bad,
      MvPolynomial.eval (fun _ : Fin p => α)
        (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I) P)) = 0 := by
    intro I hI
    let i_q : Fin q_eq := e_bad.symm ⟨I, hI⟩
    have hmul_zero : (a₀ : ℝ) ^ R_sum *
        MvPolynomial.eval (fun _ : Fin p => α)
          (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I) P)) = 0 := by
      have hbasis_zero : ∀ l : Fin d,
          ∑ j : Fin s, (A_mat (e_t.symm (l, i_q)) j : ℝ) * (P.coeff (E j) : ℝ) = 0 := by
        intro l; exact_mod_cast hP_lin (e_t.symm (l, i_q))
      have hsum_d : ∑ l : Fin d,
          (∑ j : Fin s, (A_mat (e_t.symm (l, i_q)) j : ℝ) * (P.coeff (E j) : ℝ)) *
            ((a₀ : ℝ) * α) ^ l.val = 0 := by
        apply Finset.sum_eq_zero; intro l _; rw [hbasis_zero l, zero_mul]
      rw [← hsum_d]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hP_expand : MvPolynomial.eval (fun _ : Fin p => α)
          (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I) P)) =
          ∑ j : Fin s, (P.coeff (E j) : ℝ) *
            (if ∀ h : Fin p, I h ≤ (e_box j).val h then
              (∏ h : Fin p, (Nat.choose ((e_box j).val h) (I h) : ℝ)) *
                α ^ (∑ h : Fin p, ((e_box j).val h - I h))
             else 0) := by
        have hP_eq : P = ∑ j : Fin s, MvPolynomial.monomial (E j) (P.coeff (E j)) := by
          ext β
          simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          by_cases hmem : β ∈ P.support
          · obtain ⟨j₀, hj₀⟩ := hP_supp β hmem
            rw [Finset.sum_eq_single j₀]
            · simp [hj₀]
            · intro j _ hne
              have : E j ≠ β := fun heq => hne (hE_inj (heq.trans hj₀.symm))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            symm; apply Finset.sum_eq_zero; intro j _
            split_ifs with heq
            · subst heq; exact MvPolynomial.notMem_support_iff.mp hmem
            · rfl
        conv_lhs => rw [hP_eq]
        rw [map_sum, map_sum, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [mvHasseDeriv_monomial]
        by_cases hle : ∀ h : Fin p, I h ≤ (e_box j).val h
        · have hle' : Finsupp.equivFunOnFinite.symm I ≤ E j := fun h => by simpa [E] using hle h
          rw [ite_eq_left hle', ite_eq_left hle, map_monomial, MvPolynomial.eval_monomial,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_pow_eq_pow_sum]
          push_cast
          have hch : ∏ h : Fin p, (Nat.choose ((E j) h) ((Finsupp.equivFunOnFinite.symm I) h) : ℝ) =
              ∏ h : Fin p, (Nat.choose ((e_box j).val h) (I h) : ℝ) := by
            apply Finset.prod_congr rfl; intro h _; simp [E]
          have hsum_e : ∑ h : Fin p, (E j - Finsupp.equivFunOnFinite.symm I) h =
              ∑ h : Fin p, ((e_box j).val h - I h) := by
            apply Finset.sum_congr rfl; intro h _; simp [E]
          unfold mvChoose
          have hch_nat : (∏ h : Fin p, Nat.choose ((E j) h) ((Finsupp.equivFunOnFinite.symm I) h) : ℕ) =
              ∏ h : Fin p, Nat.choose ((e_box j).val h) (I h) := by
            apply Finset.prod_congr rfl; intro h _; simp [E]
          have hsum_e' : ∑ i : Fin p, (⇑(E j) - ⇑(Finsupp.equivFunOnFinite.symm I)) i =
              ∑ h : Fin p, ((e_box j).val h - I h) := by
            apply Finset.sum_congr rfl; intro h _; simp [E, Pi.sub_apply]
          simp only [map_mul, eq_intCast]
          rw [hch_nat, hsum_e']
          push_cast; ring
        · have hle' : ¬ Finsupp.equivFunOnFinite.symm I ≤ E j := fun h => hle fun k => by simpa [E] using h k
          rw [ite_eq_right hle', ite_eq_right hle, map_zero, map_zero, mul_zero]
      rw [hP_expand, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [A_mat]
      have het : e_t (e_t.symm (⟨0, hd_pos⟩, i_q)) = (⟨0, hd_pos⟩, i_q) := Equiv.apply_symm_apply _ _
      simp only [Equiv.apply_symm_apply, i_q]
      split_ifs with hle
      · set deg : ℕ := ∑ h : Fin p, ((e_box j).val h - I h)
        have hdeg_le : deg ≤ R_sum :=
          Finset.sum_le_sum fun h _ => (Nat.sub_le _ _).trans
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (e_box j).property) h)))
        have hpow_a : (a₀ : ℝ) ^ R_sum = (a₀ : ℝ) ^ (R_sum - deg) * (a₀ : ℝ) ^ deg := by
          rw [← pow_add, Nat.sub_add_cancel hdeg_le]
        have hbasis : ∑ l : Fin d, (c_pow deg l : ℝ) * ((a₀ : ℝ) * α) ^ l.val =
            (a₀ : ℝ) ^ deg * α ^ deg := by
          rw [← mul_pow]; exact (hc_pow_eq deg).symm
        calc (a₀ : ℝ) ^ R_sum * ((P.coeff (E j) : ℝ) *
                ((∏ h : Fin p, (Nat.choose ((e_box j).val h) (I h) : ℝ)) * α ^ deg))
            = (P.coeff (E j) : ℝ) * (∏ h : Fin p, (Nat.choose ((e_box j).val h) (I h) : ℝ)) *
                (a₀ : ℝ) ^ (R_sum - deg) * ((a₀ : ℝ) ^ deg * α ^ deg) := by rw [hpow_a]; ring
          _ = (P.coeff (E j) : ℝ) * (∏ h : Fin p, (Nat.choose ((e_box j).val h) (I h) : ℝ)) *
                (a₀ : ℝ) ^ (R_sum - deg) * ∑ l : Fin d, (c_pow deg l : ℝ) * ((a₀ : ℝ) * α) ^ l.val := by
              rw [hbasis]
          _ = ∑ l : Fin d,
                (((∏ h : Fin p, (Nat.choose ((e_box j).val h) (I h) : ℤ)) *
                  (a₀ : ℤ) ^ (R_sum - deg) * c_pow deg l : ℤ) : ℝ) *
                (P.coeff (E j) : ℝ) * ((a₀ : ℝ) * α) ^ l.val := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; push_cast; ring
      · simp
    exact (mul_eq_zero.mp hmul_zero).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
  -- Step 11: Height bound `mvPolyHeight P ≤ K_ht ^ r₀ ≤ q₀ ^ (η * r₀)`
  have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ R_sum := by
    have hsc : (s : ℝ) = ∏ h : Fin p, ((r h + 1 : ℕ) : ℝ) := by
      dsimp only [s]; rw [Fintype.card_piFinset]; simp [Finset.card_range]
    rw [hsc]
    calc ∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)
        ≤ ∏ h : Fin p, (2 : ℝ) ^ r h := by
          gcongr with h _
          exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      _ = (2 : ℝ) ^ R_sum := by rw [← Finset.prod_pow_eq_pow_sum]
  have hP_ht_K : (mvPolyHeight P : ℝ) ≤ K_ht ^ (r₀ : ℝ) := by
    have hexp_le : (t : ℝ) / ((s : ℝ) - (t : ℝ)) ≤ 1 := by
      have hpos : (0 : ℝ) < (s : ℝ) - (t : ℝ) := by
        have : (t : ℝ) < (s : ℝ) := Nat.cast_lt.mpr ht_lt_s; linarith
      rw [div_le_one hpos]
      have : (2 : ℝ) * (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2t_le_s
      linarith
    have hsB_ge1 : 1 ≤ (s : ℝ) * B_mat := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
      nlinarith
    have hsB_le : (s : ℝ) * B_mat ≤ K_ht ^ (r₀ : ℝ) := by
      have h1 : (s : ℝ) * B_mat ≤ (4 * (a₀ : ℝ) * C_alg) ^ R_sum := by
        have := mul_le_mul_of_nonneg_right hs_le (show 0 ≤ B_mat by linarith)
        calc (s : ℝ) * B_mat ≤ (2 : ℝ) ^ R_sum * ((2 : ℝ) ^ R_sum * (a₀ : ℝ) ^ R_sum * C_alg ^ R_sum) := this
          _ = (4 * (a₀ : ℝ) * C_alg) ^ R_sum := by
              rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
      have hbase_le : (4 * (a₀ : ℝ) * C_alg) ^ (2 : ℝ) = K_ht := by
        dsimp [K_ht]; rw [Real.rpow_two]; ring
      have hbase_ge1 : 1 ≤ 4 * (a₀ : ℝ) * C_alg := by
        have ha1 : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_pos
        nlinarith [hC_alg_ge1]
      have hR_le : (R_sum : ℝ) ≤ 2 * (r₀ : ℝ) := by
        have hcast : (R_sum : ℝ) = ∑ h : Fin p, (r h : ℝ) := by
          dsimp [R_sum]; exact Nat.cast_sum _ _
        rwa [hcast]
      calc (s : ℝ) * B_mat ≤ (4 * (a₀ : ℝ) * C_alg) ^ (R_sum : ℝ) := by rwa [Real.rpow_natCast]
        _ ≤ (4 * (a₀ : ℝ) * C_alg) ^ (2 * (r₀ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hR_le
        _ = ((4 * (a₀ : ℝ) * C_alg) ^ (2 : ℝ)) ^ (r₀ : ℝ) := by rw [Real.rpow_mul (by positivity)]
        _ = K_ht ^ (r₀ : ℝ) := by rw [hbase_le]
    calc (mvPolyHeight P : ℝ)
        ≤ ((s : ℝ) * B_mat) ^ ((t : ℝ) / ((s : ℝ) - (t : ℝ))) := hP_ht
      _ ≤ ((s : ℝ) * B_mat) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hsB_ge1 hexp_le
      _ = (s : ℝ) * B_mat := Real.rpow_one _
      _ ≤ K_ht ^ (r₀ : ℝ) := hsB_le
  have hP_ht_bd : (mvPolyHeight P : ℝ) ≤ (q_s ⟨0, hp_pos⟩ : ℝ) ^ (η * (r ⟨0, hp_pos⟩ : ℝ)) := by
    have hK_ht_le_tot : K_ht ≤ K_tot := by
      dsimp [K_tot]
      have hα1 : (1 : ℝ) ≤ (|α| + 1) ^ 2 := by nlinarith [abs_nonneg α]
      nlinarith
    have hK_le : K_ht ≤ (q_s ⟨0, hp_pos⟩ : ℝ) ^ η :=
      hK_ht_le_tot.trans (hK_tot_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_left _ _)))
    calc (mvPolyHeight P : ℝ)
        ≤ K_ht ^ (r₀ : ℝ) := hP_ht_K
      _ ≤ ((q_s ⟨0, hp_pos⟩ : ℝ) ^ η) ^ (r₀ : ℝ) := Real.rpow_le_rpow (by positivity) hK_le (Nat.cast_nonneg _)
      _ = (q_s ⟨0, hp_pos⟩ : ℝ) ^ (η * (r ⟨0, hp_pos⟩ : ℝ)) := by
          rw [hr0_eq, ← Real.rpow_mul (hq_pos _).le]
  -- Step 12: Apply `roths_lemma` to `(P, r, a_s, q_s)` with threshold `1`
  apply hroth P hP_ne r hr_pos hP_deg hratio a_s q_s hgcd_s hq_ge2 hqr_ge hP_ht_bd hq0_eta
  intro J hJ_wt
  have hL1_le : (mvL1Norm P : ℝ) ≤ (2 : ℝ) ^ R_sum * (mvPolyHeight P : ℝ) := by
    have h1 : (mvL1Norm P : ℝ) ≤ (∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)) * (mvPolyHeight P : ℝ) := by
      exact_mod_cast mvL1Norm_le_prod_mul_height P r hP_deg
    have h2 : (∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ R_sum := by
      calc ∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)
          ≤ ∏ h : Fin p, (2 : ℝ) ^ r h := by
            gcongr with h _
            exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
        _ = (2 : ℝ) ^ R_sum := by rw [← Finset.prod_pow_eq_pow_sum]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  have hdeg_le_r : ∀ h : Fin p, P.degreeOf h ≤ r h := fun h =>
    MvPolynomial.degreeOf_le_iff.mpr fun β hβ => hP_deg β hβ h
  have htaylor := eval_mvHasseDeriv_taylor (MvPolynomial.map (Int.castRingHom ℝ) P) J
    (fun _ : Fin p => α) (fun h : Fin p => (a_s h : ℝ) / (q_s h : ℝ))
  have habs_eval : |MvPolynomial.eval (fun h => (a_s h : ℝ) / (q_s h : ℝ))
      (mvHasseDeriv J (MvPolynomial.map (Int.castRingHom ℝ) P))| <
      (∏ h : Fin p, (q_s h : ℝ) ^ (r h))⁻¹ := by
    rw [htaylor]
    have hdeg_map_le : ∀ h : Fin p, (MvPolynomial.map (Int.castRingHom ℝ) P).degreeOf h ≤ P.degreeOf h := by
      intro h
      exact MvPolynomial.degreeOf_le_iff.mpr fun β hβ =>
        MvPolynomial.le_degreeOf_of_mem_support h (MvPolynomial.support_map_subset _ _ hβ)
    have hsub : Fintype.piFinset (fun h : Fin p => Finset.range ((MvPolynomial.map (Int.castRingHom ℝ) P).degreeOf h + 1)) ⊆ box := by
      intro I hI
      refine Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr ?_
      have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hI) h))
      exact Nat.lt_succ_of_le ((h1.trans (hdeg_map_le h)).trans (hdeg_le_r h))
    have hsum_le : |∑ I ∈ Fintype.piFinset (fun h : Fin p => Finset.range ((MvPolynomial.map (Int.castRingHom ℝ) P).degreeOf h + 1)),
          let I' := Finsupp.equivFunOnFinite.symm I
          (mvChoose (I' + J) I' : ℝ) *
            MvPolynomial.eval (fun _ : Fin p => α)
              (mvHasseDeriv (I' + J) (MvPolynomial.map (Int.castRingHom ℝ) P)) *
            ∏ h : Fin p, ((a_s h : ℝ) / (q_s h : ℝ) - α) ^ I h| ≤
        (2 : ℝ) ^ R_sum * ∑ I ∈ box,
          |MvPolynomial.eval (fun _ : Fin p => α)
            (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P))| *
            ∏ h : Fin p, |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h := by
      rw [Finset.mul_sum]
      calc |∑ I ∈ Fintype.piFinset (fun h : Fin p => Finset.range ((MvPolynomial.map (Int.castRingHom ℝ) P).degreeOf h + 1)),
              (mvChoose (Finsupp.equivFunOnFinite.symm I + J) (Finsupp.equivFunOnFinite.symm I) : ℝ) *
                MvPolynomial.eval (fun _ : Fin p => α)
                  (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) (MvPolynomial.map (Int.castRingHom ℝ) P)) *
                ∏ h : Fin p, ((a_s h : ℝ) / (q_s h : ℝ) - α) ^ I h|
          ≤ ∑ I ∈ Fintype.piFinset (fun h : Fin p => Finset.range ((MvPolynomial.map (Int.castRingHom ℝ) P).degreeOf h + 1)),
              |(mvChoose (Finsupp.equivFunOnFinite.symm I + J) (Finsupp.equivFunOnFinite.symm I) : ℝ) *
                MvPolynomial.eval (fun _ : Fin p => α)
                  (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) (MvPolynomial.map (Int.castRingHom ℝ) P)) *
                ∏ h : Fin p, ((a_s h : ℝ) / (q_s h : ℝ) - α) ^ I h| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ I ∈ box,
              |(mvChoose (Finsupp.equivFunOnFinite.symm I + J) (Finsupp.equivFunOnFinite.symm I) : ℝ) *
                MvPolynomial.eval (fun _ : Fin p => α)
                  (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) (MvPolynomial.map (Int.castRingHom ℝ) P)) *
                ∏ h : Fin p, ((a_s h : ℝ) / (q_s h : ℝ) - α) ^ I h| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
        _ ≤ ∑ I ∈ box, (2 : ℝ) ^ R_sum *
              (|MvPolynomial.eval (fun _ : Fin p => α)
                (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P))| *
                ∏ h : Fin p, |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h) := by
          apply Finset.sum_le_sum; intro I hI_box
          rw [abs_mul, abs_mul, Finset.abs_prod, abs_of_nonneg (Nat.cast_nonneg _)]
          have heq_map : mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) (MvPolynomial.map (Int.castRingHom ℝ) P) =
              MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P) :=
            mvHasseDeriv_map (Int.castRingHom ℝ) (Finsupp.equivFunOnFinite.symm I + J) P
          rw [heq_map]
          have hpow_eq : ∏ h : Fin p, |((a_s h : ℝ) / (q_s h : ℝ) - α) ^ I h| =
              ∏ h : Fin p, |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h :=
            Finset.prod_congr rfl fun h _ => abs_pow _ _
          rw [hpow_eq]
          by_cases hz : MvPolynomial.eval (fun _ : Fin p => α)
              (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P)) = 0
          · simp [hz]
          · have hdeg_IJ : ∀ h : Fin p, I h + J h ≤ r h := by
              intro h
              by_contra hgt; push Not at hgt
              apply hz
              have hzero_deriv : mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P = 0 := by
                ext β; rw [mvHasseDeriv_coeff]
                by_cases hmem : β + (Finsupp.equivFunOnFinite.symm I + J) ∈ P.support
                · exfalso
                  have hle := hP_deg _ hmem h
                  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply] at hle
                  omega
                · simp [MvPolynomial.notMem_support_iff.mp hmem]
              rw [hzero_deriv, map_zero, map_zero]
            have hch_bd : (mvChoose (Finsupp.equivFunOnFinite.symm I + J) (Finsupp.equivFunOnFinite.symm I) : ℝ) ≤
                (2 : ℝ) ^ R_sum := by
              unfold mvChoose; push_cast
              calc ∏ h : Fin p, ((Nat.choose (I h + J h) (I h) : ℕ) : ℝ)
                  ≤ ∏ h : Fin p, (2 : ℝ) ^ (r h) := by
                    gcongr with h _
                    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (hdeg_IJ h))
                _ = (2 : ℝ) ^ R_sum := by rw [← Finset.prod_pow_eq_pow_sum]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hch_bd (abs_nonneg _))
              (Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
    refine lt_of_le_of_lt hsum_le ?_
    have hterm_bd : ∀ I ∈ box,
        |MvPolynomial.eval (fun _ : Fin p => α)
          (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P))| *
          ∏ h : Fin p, |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h ≤
        ((2 : ℝ) ^ R_sum * (mvL1Norm P : ℝ) * (|α| + 1) ^ R_sum) *
          (q_s ⟨0, hp_pos⟩ : ℝ) ^ (-(2 + ε') * (r₀ : ℝ) * (σ₀ - 1)) := by
      intro I _
      by_cases hbox_IJ : (fun h => I h + J h) ∈ box
      · by_cases hbad_IJ : (fun h => I h + J h) ∈ bad
        · have heq : Finsupp.equivFunOnFinite.symm I + J = Finsupp.equivFunOnFinite.symm (fun h => I h + J h) := by
            ext h; simp [Finsupp.equivFunOnFinite]
          rw [heq, hP_vanish_bad _ hbad_IJ, abs_zero, zero_mul]; positivity
        · have hnot_lt : ¬ γ ^ 2 * (p : ℝ) <
              (∑ h : Fin p, ((I h + J h : ℕ) : ℝ) / (r h : ℝ) - (p : ℝ) / 2) ^ 2 :=
            fun hlt => hbad_IJ (Finset.mem_filter.mpr ⟨hbox_IJ, hlt⟩)
          have hsq : (∑ h : Fin p, ((I h + J h : ℕ) : ℝ) / (r h : ℝ) - (p : ℝ) / 2) ^ 2 ≤
              (γ * Real.sqrt (p : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; linarith
          have hge := (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).1
          have hwt_IJ : σ₀ ≤ mvWeight r (Finsupp.equivFunOnFinite.symm I + J) := by
            dsimp only [σ₀, mvWeight]
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
            linarith
          have hwt_I : σ₀ - 1 ≤ mvWeight r (Finsupp.equivFunOnFinite.symm I) := by
            have hadd : mvWeight r (Finsupp.equivFunOnFinite.symm I + J) =
                mvWeight r (Finsupp.equivFunOnFinite.symm I) + mvWeight r J := by
              dsimp only [mvWeight]; simp [add_div, Finset.sum_add_distrib]
            linarith
          have hd_bd : |MvPolynomial.eval (fun _ : Fin p => α)
              (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P))| ≤
              (2 : ℝ) ^ R_sum * (mvL1Norm P : ℝ) * (|α| + 1) ^ R_sum := by
            have h1 := mvEval_hasseDeriv_abs_le P r hP_deg (Finsupp.equivFunOnFinite.symm I + J)
              (fun _ => α) (fun _ => |α| + 1) (fun _ => by linarith [abs_nonneg α]) (fun _ => by linarith)
            simpa only [Finset.prod_pow_eq_pow_sum, R_sum] using h1
          have hdiff_bd : ∏ h : Fin p, |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h ≤
              (q_s ⟨0, hp_pos⟩ : ℝ) ^ (-(2 + ε') * (r₀ : ℝ) * (σ₀ - 1)) := by
            have h1 : ∏ h : Fin p, |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h ≤
                ∏ h : Fin p, ((q_s h : ℝ) ^ (r h)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) := by
              gcongr with h _
              have hr_ne : (r h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hr_pos h; omega)
              have hstep : |(a_s h : ℝ) / (q_s h : ℝ) - α| ≤ (q_s h : ℝ) ^ (-2 - ε') := by
                rw [abs_sub_comm]; exact (happrox_s h).le
              calc |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h
                  ≤ ((q_s h : ℝ) ^ (-2 - ε')) ^ (I h : ℝ) := by
                    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (abs_nonneg _) hstep _
                _ = ((q_s h : ℝ) ^ (r h)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) := by
                    rw [← Real.rpow_natCast (q_s h : ℝ) (r h), ← Real.rpow_mul (hq_pos h).le,
                      ← Real.rpow_mul (hq_pos h).le]
                    congr 1; field_simp [hr_ne]; ring
            have h2 : ∏ h : Fin p, ((q_s h : ℝ) ^ (r h)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) ≤
                ∏ h : Fin p, ((q_s ⟨0, hp_pos⟩ : ℝ) ^ (r₀ : ℝ)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) := by
              have hpt : ∀ h : Fin p,
                  ((q_s h : ℝ) ^ (r h)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) ≤
                  ((q_s ⟨0, hp_pos⟩ : ℝ) ^ (r₀ : ℝ)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) := by
                intro h
                have hqr0 : (q_s ⟨0, hp_pos⟩ : ℝ) ^ (r₀ : ℝ) ≤ (q_s h : ℝ) ^ (r h) := by
                  rw [Real.rpow_natCast, ← hr0_eq]; exact hqr_ge h
                have hqr0_pos : 0 < (q_s ⟨0, hp_pos⟩ : ℝ) ^ (r₀ : ℝ) := by positivity
                have hnonpos : -(2 + ε') * ((I h : ℝ) / (r h : ℝ)) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
                exact Real.rpow_le_rpow_of_nonpos hqr0_pos hqr0 hnonpos
              have hind : ∀ S : Finset (Fin p),
                  ∏ h ∈ S, ((q_s h : ℝ) ^ (r h)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) ≤
                  ∏ h ∈ S, ((q_s ⟨0, hp_pos⟩ : ℝ) ^ (r₀ : ℝ)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) := by
                intro S
                induction S using Finset.cons_induction with
                | empty => simp
                | cons a s ha ih =>
                  rw [Finset.prod_cons, Finset.prod_cons]
                  exact mul_le_mul (hpt a) ih
                    (Finset.prod_nonneg fun h _ => Real.rpow_nonneg (pow_nonneg (hq_pos h).le _) _)
                    (Real.rpow_nonneg (Real.rpow_nonneg (hq_pos _).le _) _)
              exact hind Finset.univ
            calc ∏ h : Fin p, |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h
                ≤ ∏ h : Fin p, ((q_s ⟨0, hp_pos⟩ : ℝ) ^ (r₀ : ℝ)) ^ (-(2 + ε') * ((I h : ℝ) / (r h : ℝ))) :=
                  h1.trans h2
              _ = (q_s ⟨0, hp_pos⟩ : ℝ) ^ (-(2 + ε') * (r₀ : ℝ) * mvWeight r (Finsupp.equivFunOnFinite.symm I)) := by
                  rw [← Real.rpow_sum_of_pos (by positivity), ← Real.rpow_mul (hq_pos _).le]
                  congr 1; dsimp only [mvWeight]
                  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
                  rw [Finset.mul_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro h _; ring
              _ ≤ (q_s ⟨0, hp_pos⟩ : ℝ) ^ (-(2 + ε') * (r₀ : ℝ) * (σ₀ - 1)) := by
                  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
                  have hpos : 0 ≤ (2 + ε') * (r₀ : ℝ) := by positivity
                  nlinarith [hwt_I]
          exact mul_le_mul hd_bd hdiff_bd
            (Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _) (by positivity)
      · have hz : mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P = 0 := by
          ext β; rw [mvHasseDeriv_coeff, AddMonoidAlgebra.coeff_zero]
          by_cases hmem : β + (Finsupp.equivFunOnFinite.symm I + J) ∈ P.support
          · exfalso; apply hbox_IJ
            refine Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
            have h1 := hP_deg _ hmem h
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply] at h1
            omega
          · simp [MvPolynomial.notMem_support_iff.mp hmem]
        rw [hz, map_zero, map_zero, abs_zero, zero_mul]; positivity
    have hprod_qr_le : ∏ h : Fin p, (q_s h : ℝ) ^ (r h) ≤
        (q_s ⟨0, hp_pos⟩ : ℝ) ^ ((p : ℝ) * (1 + δ') * (r₀ : ℝ)) := by
      calc ∏ h : Fin p, (q_s h : ℝ) ^ (r h)
          ≤ ∏ _h : Fin p, (q_s ⟨0, hp_pos⟩ : ℝ) ^ ((1 + δ') * (r₀ : ℝ)) := by
            gcongr with h _
            exact hqr_le h
        _ = ((q_s ⟨0, hp_pos⟩ : ℝ) ^ ((1 + δ') * (r₀ : ℝ))) ^ p := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (q_s ⟨0, hp_pos⟩ : ℝ) ^ ((p : ℝ) * (1 + δ') * (r₀ : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hq_pos _).le]; congr 1; ring
    have hexp_gap : (p : ℝ) * (1 + δ') + (ε' * (p : ℝ)) / 8 ≤ (2 + ε') * (σ₀ - 1) := by
      dsimp only [σ₀, δ']
      have h1 : 8 * (2 + ε') * γ / ε' + 8 * (2 + ε') / ε' ≤ Real.sqrt (p : ℝ) := by linarith
      have hsqrt1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp_pos)
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg p)
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (p : ℝ))
      have h4 : (8 * (2 + ε') * γ / ε') * Real.sqrt (p : ℝ) + 8 * (2 + ε') / ε' ≤ (p : ℝ) := by
        nlinarith [show 0 ≤ 8 * (2 + ε') / ε' by positivity]
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ ε' / 8 by positivity)
      have hc1 : (ε' / 8) * (8 * (2 + ε') * γ / ε') = (2 + ε') * γ := by field_simp [hε'_pos.ne']
      have hc2 : (ε' / 8) * (8 * (2 + ε') / ε') = 2 + ε' := by field_simp [hε'_pos.ne']
      have h5' : (2 + ε') * γ * Real.sqrt (p : ℝ) + (2 + ε') ≤ (ε' / 8) * (p : ℝ) := by
        rw [mul_add, ← mul_assoc, hc1, hc2] at h5; exact h5
      have hε'p : 0 < ε' * (p : ℝ) := by positivity
      linarith
    have hbox_le : (box.card : ℝ) ≤ (2 : ℝ) ^ R_sum := by
      have hsc : (box.card : ℝ) = ∏ h : Fin p, ((r h + 1 : ℕ) : ℝ) := by
        rw [Fintype.card_piFinset]; simp [Finset.card_range]
      rw [hsc]
      calc ∏ h : Fin p, ((r h + 1 : ℕ) : ℝ)
          ≤ ∏ h : Fin p, (2 : ℝ) ^ r h := by
            gcongr with h _
            exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
        _ = (2 : ℝ) ^ R_sum := by rw [← Finset.prod_pow_eq_pow_sum]
    have hC_tot : (2 : ℝ) ^ R_sum * ((box.card : ℝ) * ((2 : ℝ) ^ R_sum * (mvL1Norm P : ℝ) * (|α| + 1) ^ R_sum)) <
        (q_s ⟨0, hp_pos⟩ : ℝ) ^ ((ε' * (p : ℝ) / 8) * (r₀ : ℝ)) := by
      have hR_le : (R_sum : ℝ) ≤ 2 * (r₀ : ℝ) := by
        have hcast : (R_sum : ℝ) = ∑ h : Fin p, (r h : ℝ) := by
          dsimp [R_sum]; exact Nat.cast_sum _ _
        rwa [hcast]
      calc (2 : ℝ) ^ R_sum * ((box.card : ℝ) * ((2 : ℝ) ^ R_sum * (mvL1Norm P : ℝ) * (|α| + 1) ^ R_sum))
          ≤ (2 : ℝ) ^ R_sum * ((2 : ℝ) ^ R_sum * ((2 : ℝ) ^ R_sum * ((2 : ℝ) ^ R_sum * (mvPolyHeight P : ℝ)) * (|α| + 1) ^ R_sum)) := by
            gcongr
        _ = ((16 * (|α| + 1)) ^ R_sum) * (mvPolyHeight P : ℝ) := by
            rw [mul_pow, show (16 : ℝ) = (2 : ℝ) * 2 * 2 * 2 by norm_num, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ (16 * (|α| + 1)) ^ (2 * (r₀ : ℝ)) * K_ht ^ (r₀ : ℝ) := by
            apply mul_le_mul _ hP_ht_K (Nat.cast_nonneg _) (by positivity)
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg α]) hR_le
        _ = K_tot ^ (r₀ : ℝ) := by
            have hbase : (16 * (|α| + 1)) ^ (2 : ℝ) * K_ht = K_tot := by
              dsimp [K_tot]; rw [Real.rpow_two]; ring
            rw [Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity), hbase]
        _ < ((q_s ⟨0, hp_pos⟩ : ℝ) ^ η_eff) ^ (r₀ : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hK_tot_lt
              (Nat.cast_pos.mpr (by have := le_max_left 4 (Nat.ceil (2 * Real.log (q_s ⟨p - 1, by omega⟩ : ℝ) / (δ' * Real.log (q_s ⟨0, hp_pos⟩ : ℝ)))); omega))
        _ ≤ (q_s ⟨0, hp_pos⟩ : ℝ) ^ ((ε' * (p : ℝ) / 8) * (r₀ : ℝ)) := by
            rw [← Real.rpow_mul (hq_pos _).le]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith)
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    calc (2 : ℝ) ^ R_sum * ∑ I ∈ box,
            |MvPolynomial.eval (fun _ : Fin p => α)
              (MvPolynomial.map (Int.castRingHom ℝ) (mvHasseDeriv (Finsupp.equivFunOnFinite.symm I + J) P))| *
              ∏ h : Fin p, |(a_s h : ℝ) / (q_s h : ℝ) - α| ^ I h
        ≤ (2 : ℝ) ^ R_sum * ∑ _I ∈ box, ((2 : ℝ) ^ R_sum * (mvL1Norm P : ℝ) * (|α| + 1) ^ R_sum) *
            (q_s ⟨0, hp_pos⟩ : ℝ) ^ (-(2 + ε') * (r₀ : ℝ) * (σ₀ - 1)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I hI => hterm_bd I hI) (by positivity)
      _ = ((2 : ℝ) ^ R_sum * ((box.card : ℝ) * ((2 : ℝ) ^ R_sum * (mvL1Norm P : ℝ) * (|α| + 1) ^ R_sum))) *
            (q_s ⟨0, hp_pos⟩ : ℝ) ^ (-(2 + ε') * (r₀ : ℝ) * (σ₀ - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ < (q_s ⟨0, hp_pos⟩ : ℝ) ^ ((ε' * (p : ℝ) / 8) * (r₀ : ℝ)) *
            (q_s ⟨0, hp_pos⟩ : ℝ) ^ (-(2 + ε') * (r₀ : ℝ) * (σ₀ - 1)) :=
          mul_lt_mul_of_pos_right hC_tot (by positivity)
      _ = (q_s ⟨0, hp_pos⟩ : ℝ) ^ (((ε' * (p : ℝ) / 8) - (2 + ε') * (σ₀ - 1)) * (r₀ : ℝ)) := by
          rw [← Real.rpow_add (hq_pos _)]; congr 1; ring
      _ ≤ (q_s ⟨0, hp_pos⟩ : ℝ) ^ (-(p : ℝ) * (1 + δ') * (r₀ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) r₀])
      _ = ((q_s ⟨0, hp_pos⟩ : ℝ) ^ ((p : ℝ) * (1 + δ') * (r₀ : ℝ)))⁻¹ := by
          rw [← Real.rpow_neg (hq_pos _).le]; congr 1; ring
      _ ≤ (∏ h : Fin p, (q_s h : ℝ) ^ (r h))⁻¹ :=
          inv_anti₀ (Finset.prod_pos fun h _ => pow_pos (hq_pos h) _) hprod_qr_le
  -- Clear denominators to show `(D_J P)(a_s / q_s) = 0`
  have hzero_R : MvPolynomial.eval (fun h => (a_s h : ℝ) / (q_s h : ℝ))
      (mvHasseDeriv J (MvPolynomial.map (Int.castRingHom ℝ) P)) = 0 := by
    let den_prod : ℕ := ∏ h : Fin p, q_s h ^ r h
    let val_int : ℤ := ∑ β ∈ (mvHasseDeriv J P).support,
      (mvHasseDeriv J P).coeff β *
        ∏ h : Fin p, a_s h ^ β h * (q_s h : ℤ) ^ (r h - β h)
    have hcast : (val_int : ℝ) = (den_prod : ℝ) *
        MvPolynomial.eval (fun h => (a_s h : ℝ) / (q_s h : ℝ))
          (mvHasseDeriv J (MvPolynomial.map (Int.castRingHom ℝ) P)) := by
      rw [mvHasseDeriv_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq', Finset.mul_sum]
      dsimp only [val_int, den_prod]
      push_cast
      apply Finset.sum_congr rfl; intro β hβ
      have hβ_le : ∀ h : Fin p, β h ≤ r h := mvDegree_mvHasseDeriv_le P r hP_deg J β hβ
      have hprod_eq : ∏ h : Fin p, ((a_s h : ℝ) ^ β h * (q_s h : ℝ) ^ (r h - β h)) =
          (∏ h : Fin p, (q_s h : ℝ) ^ r h) * ∏ h : Fin p, ((a_s h : ℝ) / (q_s h : ℝ)) ^ β h := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro h _
        rw [div_pow]
        have hpow : (q_s h : ℝ) ^ r h = (q_s h : ℝ) ^ (r h - β h) * (q_s h : ℝ) ^ β h := by
          rw [← pow_add, Nat.sub_add_cancel (hβ_le h)]
        rw [hpow]; field_simp [(pow_pos (hq_pos h) _).ne']
      rw [hprod_eq]; simp only [eq_intCast]; ring
    have hden_pos : (0 : ℝ) < (den_prod : ℝ) := by
      dsimp only [den_prod]
      rw [Nat.cast_prod]
      exact Finset.prod_pos fun h _ => by rw [Nat.cast_pow]; exact pow_pos (hq_pos h) _
    have hlt1 : |(val_int : ℝ)| < 1 := by
      rw [hcast, abs_mul, abs_of_pos hden_pos]
      have hden_eq : (den_prod : ℝ) = ∏ h : Fin p, (q_s h : ℝ) ^ r h := by
        dsimp [den_prod]; push_cast; rfl
      rw [hden_eq]
      calc (∏ h : Fin p, (q_s h : ℝ) ^ r h) *
              |MvPolynomial.eval (fun h => (a_s h : ℝ) / (q_s h : ℝ))
                (mvHasseDeriv J (MvPolynomial.map (Int.castRingHom ℝ) P))|
          < (∏ h : Fin p, (q_s h : ℝ) ^ r h) * (∏ h : Fin p, (q_s h : ℝ) ^ r h)⁻¹ :=
            mul_lt_mul_of_pos_left habs_eval (Finset.prod_pos fun h _ => pow_pos (hq_pos h) _)
        _ = 1 := mul_inv_cancel₀ (Finset.prod_pos fun h _ => pow_pos (hq_pos h) _).ne'
    have hval0 : val_int = 0 := by
      have h1 : (val_int.natAbs : ℝ) < 1 := by
        rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have : val_int.natAbs < 1 := by exact_mod_cast h1
      omega
    rw [hval0, Int.cast_zero] at hcast
    exact (mul_eq_zero.mp hcast.symm).resolve_left hden_pos.ne'
  have hcast_Q : ((MvPolynomial.eval (fun h => (a_s h : ℚ) / (q_s h : ℚ))
      (mvHasseDeriv J (MvPolynomial.map (Int.castRingHom ℚ) P)) : ℚ) : ℝ) =
      MvPolynomial.eval (fun h => (a_s h : ℝ) / (q_s h : ℝ))
        (mvHasseDeriv J (MvPolynomial.map (Int.castRingHom ℝ) P)) := by
    rw [mvHasseDeriv_map, mvHasseDeriv_map, MvPolynomial.eval_map, MvPolynomial.eval_map]
    have h := MvPolynomial.hom_eval₂ (mvHasseDeriv J P) (Int.castRingHom ℚ) (Rat.castHom ℝ)
      (fun h => (a_s h : ℚ) / (q_s h : ℚ))
    have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext fun z => by simp
    simpa [hcomp] using h
  exact Rat.cast_eq_zero.mp (hcast_Q.trans hzero_R)

end Schmidt

end ExactOrderAlgebraic
