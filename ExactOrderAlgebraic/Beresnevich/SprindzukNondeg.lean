import ExactOrderAlgebraic.Beresnevich.SprindzukRootClusters
import Mathlib.Tactic

/-!
# Unconditional Non-Degenerate Primitive Irreducible Bound (`hnondeg`, all `n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukRootClusters` (without
editing any existing `.lean` files) and proves three elementary, unconditional, `sorry`-free
results that completely close the `hnondeg` hypothesis of
`SprindzukPrimIrred.measure_prim_irred_of_nondeg_and_near_mult` and
`SprindzukPrimIrred.measure_very_small_deriv_prim_of_red_nondeg_mult` for **all `n ≥ 3`** on
`[a, b] ⊆ [-1/2, 1/2]`:

1. **`card_divisors_le_rpow`**: elementary divisor bound
   `((Nat.divisors m).card : ℝ) ≤ C * (m : ℝ) ^ η` for all `η > 0` and `m ≥ 1`.
2. **`measure_deg_two_small_eval_bounded_deriv_pow`**: quadratic small-evaluation + bounded-derivative
   power-law bound on `[-1/2, 1/2]`:
   `volume {y ∈ [-1/2, 1/2] | ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0, |evalR D y| ≤ C₀ * Q^(-(1+δ)) ∧ |derivR D y| < M₀} ≤ ENNReal.ofReal (C' * Q^(-(δ/2)))`.
3. **`measure_prim_irred_nondeg_all_n_pow`**: unconditional `hnondeg` for all `n ≥ 3` and
   all `0 < ε₁ < 1` on `[a, b] ⊆ [-1/2, 1/2]`.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### Step 1: Elementary divisor bound -/

/-- For every `η > 0`, there exists `C > 0` such that for all `m ≥ 1`,
`((Nat.divisors m).card : ℝ) ≤ C * (m : ℝ) ^ η`. -/
theorem card_divisors_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ((Nat.divisors m).card : ℝ) ≤ C * (m : ℝ) ^ η := by
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / η)) + 1
  let S : Finset ℕ := (Finset.range P₀).filter Nat.Prime
  let B (p : ℕ) : ℝ := max 1 (((p : ℝ) ^ η - 1)⁻¹)
  have hB_ge1 : ∀ p : ℕ, 1 ≤ B p := fun p => le_max_left _ _
  have hsmall_p : ∀ p : ℕ, Nat.Prime p → ∀ e : ℕ,
      ((e : ℝ) + 1) ≤ B p * ((p : ℝ) ^ η) ^ e := by
    intro p hp e
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpr_gt1 : (1 : ℝ) < (p : ℝ) ^ η := Real.one_lt_rpow hp_gt1 hη
    let r : ℝ := (p : ℝ) ^ η - 1
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hbern : 1 + (e : ℝ) * r ≤ (1 + r) ^ e := by
      have h := one_add_mul_le_pow (a := r) (by linarith) e
      exact h
    have hpow_eq : (1 + r) ^ e = ((p : ℝ) ^ η) ^ e := by dsimp [r]; ring_nf
    rw [hpow_eq] at hbern
    have hB1 : 1 ≤ B p := hB_ge1 p
    have hBr : 1 ≤ B p * r := by
      have h1 : r⁻¹ ≤ B p := le_max_right _ _
      calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr_pos.ne').symm
        _ ≤ B p * r := mul_le_mul_of_nonneg_right h1 hr_pos.le
    calc ((e : ℝ) + 1)
        ≤ B p + (e : ℝ) * (B p * r) := by nlinarith
      _ = B p * (1 + (e : ℝ) * r) := by ring
      _ ≤ B p * ((p : ℝ) ^ η) ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)
  have hlarge_p : ∀ p : ℕ, Nat.Prime p → p ∉ S → ∀ e : ℕ,
      ((e : ℝ) + 1) ≤ ((p : ℝ) ^ η) ^ e := by
    intro p hp hnot e
    have hge_P0 : P₀ ≤ p := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    have h2_le_pη : (2 : ℝ) ≤ (p : ℝ) ^ η := by
      have h1 : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
        have hc := Nat.le_ceil ((2 : ℝ) ^ (1 / η))
        have hP : (Nat.ceil ((2 : ℝ) ^ (1 / η)) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (1 / η)) ≤ p)
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 hη.le
      have hcancel : ((2 : ℝ) ^ (1 / η)) ^ η = 2 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne', Real.rpow_one]
      rwa [hcancel] at h2
    have he_le_2e : ((e : ℝ) + 1) ≤ (2 : ℝ) ^ e := by
      induction e with
      | zero => norm_num
      | succ k ih =>
        push_cast [pow_succ]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        linarith
    exact he_le_2e.trans (pow_le_pow_left₀ (by norm_num) h2_le_pη e)
  let C : ℝ := ∏ p ∈ S, B p
  have hprod_one_le : ∀ (T : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ T, 1 ≤ f x) → 1 ≤ ∏ x ∈ T, f x := by
    intro T f hf
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a t))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hC_ge1 : 1 ≤ C := hprod_one_le S B fun p _ => hB_ge1 p
  refine ⟨C, by linarith, fun m hm => ?_⟩
  have hm_ne : m ≠ 0 := by omega
  have hcard_eq : ((Nat.divisors m).card : ℝ) =
      ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) := by
    have h := Nat.card_divisors hm_ne
    rw [h]
    push_cast
    rfl
  have hprod_le : ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) ≤
      ∏ p ∈ m.primeFactors, (if p ∈ S then B p else 1) * ((p : ℝ) ^ η) ^ (m.factorization p) := by
    have haux : ∀ (T : Finset ℕ) (f g : ℕ → ℝ),
        (∀ x ∈ T, 0 ≤ f x) → (∀ x ∈ T, f x ≤ g x) → ∏ x ∈ T, f x ≤ ∏ x ∈ T, g x := by
      intro T f g hf hfg
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
        have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
        have ht_nn : 0 ≤ ∏ x ∈ t, f x :=
          Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
        exact mul_le_mul ha_le
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
              (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
          ht_nn (ha_nn.trans ha_le)
    refine haux _ _ _ (fun _ _ => by positivity) fun p hp => ?_
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    by_cases hpS : p ∈ S
    · simp only [hpS, ↓reduceIte]
      exact hsmall_p p hpr (m.factorization p)
    · simp only [hpS, ↓reduceIte, one_mul]
      exact hlarge_p p hpr hpS (m.factorization p)
  have hB_prod_le : ∏ p ∈ m.primeFactors, (if p ∈ S then B p else 1) ≤ C := by
    have hsub : m.primeFactors.filter (· ∈ S) ⊆ S := fun p hp => (Finset.mem_filter.mp hp).2
    calc ∏ p ∈ m.primeFactors, (if p ∈ S then B p else 1)
        = ∏ p ∈ m.primeFactors.filter (· ∈ S), B p := by rw [← Finset.prod_filter]
      _ ≤ ∏ p ∈ S, B p := by
            rw [← Finset.prod_sdiff hsub]
            exact le_mul_of_one_le_left
              (Finset.prod_nonneg fun p _ => by linarith [hB_ge1 p])
              (hprod_one_le _ B fun p _ => hB_ge1 p)
  have hm_prod_eq : ∏ p ∈ m.primeFactors, ((p : ℝ) ^ η) ^ (m.factorization p) = (m : ℝ) ^ η := by
    have h1 : ∀ p ∈ m.primeFactors,
        ((p : ℝ) ^ η) ^ (m.factorization p) = ((p : ℝ) ^ (m.factorization p)) ^ η := by
      intro p _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm η, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [Finset.prod_congr rfl h1]
    have hpr : ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ η =
        (∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p)) ^ η :=
      Real.finsetProd_rpow m.primeFactors (fun p => (p : ℝ) ^ (m.factorization p))
        (fun p _ => by positivity) η
    rw [hpr]
    congr 1
    have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      have h := Nat.prod_factorization_pow_eq_self hm_ne
      simpa [Finsupp.prod, Nat.support_factorization] using h
    have hcast : ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p =
        ((∏ p ∈ m.primeFactors, p ^ m.factorization p : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hfac]
  calc ((Nat.divisors m).card : ℝ)
      = ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) := hcard_eq
    _ ≤ ∏ p ∈ m.primeFactors,
          (if p ∈ S then B p else 1) * ((p : ℝ) ^ η) ^ (m.factorization p) := hprod_le
    _ = (∏ p ∈ m.primeFactors, if p ∈ S then B p else 1) *
          ∏ p ∈ m.primeFactors, ((p : ℝ) ^ η) ^ (m.factorization p) := Finset.prod_mul_distrib
    _ = (∏ p ∈ m.primeFactors, if p ∈ S then B p else 1) * (m : ℝ) ^ η := by rw [hm_prod_eq]
    _ ≤ C * (m : ℝ) ^ η := mul_le_mul_of_nonneg_right hB_prod_le (by positivity)

/-! ### Step 2: Quadratic small-eval + bounded-deriv power-law bound -/

/-- Helper: explicit formula for `evalR D y` and `derivR D y` when `D.natDegree ≤ 2`. -/
private lemma evalR_derivR_deg_le_two {D : ℤ[X]} (hdeg : D.natDegree ≤ 2) (y : ℝ) :
    evalR D y = (D.coeff 2 : ℝ) * y ^ 2 + (D.coeff 1 : ℝ) * y + (D.coeff 0 : ℝ) ∧
    derivR D y = 2 * (D.coeff 2 : ℝ) * y + (D.coeff 1 : ℝ) := by
  let c2 : ℤ := D.coeff 2
  let c1 : ℤ := D.coeff 1
  let c0 : ℤ := D.coeff 0
  have hD_eq : D = Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
    ext m
    match m with
    | 0 => simp [c0, Polynomial.coeff_X_pow]
    | 1 =>
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right (by norm_num : (1 : ℕ) ≠ 2), mul_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, zero_add,
        Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0), add_zero]
    | 2 =>
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_self, mul_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, ite_eq_right (by norm_num : (1 : ℕ) ≠ 2), mul_zero, add_zero,
        Polynomial.coeff_C_of_ne_zero (by norm_num : (2 : ℕ) ≠ 0), add_zero]
    | m + 3 =>
      have hm0 : D.coeff (m + 3) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < m + 3)
      rw [hm0, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right (by omega : m + 3 ≠ 2), mul_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by omega : 1 ≠ m + 3),
        mul_zero, add_zero, Polynomial.coeff_C_of_ne_zero (by omega : m + 3 ≠ 0), add_zero]
  change evalR D y = (c2 : ℝ) * y ^ 2 + (c1 : ℝ) * y + (c0 : ℝ) ∧
    derivR D y = 2 * (c2 : ℝ) * y + (c1 : ℝ)
  constructor
  · rw [hD_eq]
    unfold evalR
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, eq_intCast]
  · rw [hD_eq]
    unfold derivR
    have hd : Polynomial.derivative (Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0) =
        Polynomial.C (2 * c2) * Polynomial.X + Polynomial.C c1 := by
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, add_zero, map_mul, map_ofNat]
      ring
    rw [hd, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_C]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eq_intCast, Int.cast_mul, Int.cast_ofNat]

/-- Measure bound for Case 2 (`c₂ ≠ 0`, discriminant `Δ = 0`) of Step 2. -/
private lemma measure_deg_two_disc_zero_le {Q : ℕ} {η : ℝ}
    (hQ : 1 ≤ Q) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) :
    volume {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
      ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
        D.coeff 2 ≠ 0 ∧ (D.coeff 1) ^ 2 - 4 * D.coeff 2 * D.coeff 0 = 0 ∧
        |evalR D y| ≤ η} ≤
      ENNReal.ofReal (12 * Real.sqrt (2 * (Q : ℝ) * η)) := by
  let S : ℕ := Nat.sqrt (2 * Q)
  let U : Finset ℤ := (Finset.Icc (-(S : ℤ)) (S : ℤ)).erase 0
  let V (u : ℤ) : Finset ℤ := Finset.Icc (-(u.natAbs : ℤ)) (u.natAbs : ℤ)
  have hsub : {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
      ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
        D.coeff 2 ≠ 0 ∧ (D.coeff 1) ^ 2 - 4 * D.coeff 2 * D.coeff 0 = 0 ∧
        |evalR D y| ≤ η} ⊆
      ⋃ u ∈ U, ⋃ v ∈ V u,
        Set.Icc (-(v : ℝ) / (u : ℝ) - Real.sqrt η / |(u : ℝ)|)
                (-(v : ℝ) / (u : ℝ) + Real.sqrt η / |(u : ℝ)|) := by
    intro y ⟨hy, D, hD, hc2_ne, hdisc, hDy⟩
    have hD_deg : D.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hD).2).1
    have hD_h : polyHeight D ≤ 2 * Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hD).2).2
    let c2 : ℤ := D.coeff 2
    let c1 : ℤ := D.coeff 1
    let c0 : ℤ := D.coeff 0
    have hev := (evalR_derivR_deg_le_two hD_deg y).1
    change evalR D y = (c2 : ℝ) * y ^ 2 + (c1 : ℝ) * y + (c0 : ℝ) at hev
    have hdisc_eq : c1 ^ 2 = 4 * c2 * c0 := by dsimp [c1, c2, c0]; omega
    -- `2 ∣ c1`
    have h2_dvd_c1 : (2 : ℤ) ∣ c1 := by
      have h2_sq : (2 : ℤ) ∣ c1 ^ 2 := ⟨2 * c2 * c0, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow h2_sq
    obtain ⟨b, hb⟩ := h2_dvd_c1
    have hb_sq : b ^ 2 = c2 * c0 := by rw [hb] at hdisc_eq; linarith
    -- Reduce fraction `b / c2`
    let g : ℕ := Int.gcd c2 b
    have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left b hc2_ne
    have hg_neZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    let u : ℤ := c2 / (g : ℤ)
    let v : ℤ := b / (g : ℤ)
    have hgu : (g : ℤ) * u = c2 := Int.mul_ediv_cancel' (Int.gcd_dvd_left c2 b)
    have hgv : (g : ℤ) * v = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right c2 b)
    have hu_ne : u ≠ 0 := fun h => hc2_ne (by show c2 = 0; rw [← hgu, h, mul_zero])
    have hcop : Nat.Coprime u.natAbs v.natAbs := by
      have h1 : c2.natAbs = g * u.natAbs := by
        have := congrArg Int.natAbs hgu
        simpa [Int.natAbs_mul] using this.symm
      have h2 : b.natAbs = g * v.natAbs := by
        have := congrArg Int.natAbs hgv
        simpa [Int.natAbs_mul] using this.symm
      have hgcd_nat : Nat.gcd c2.natAbs b.natAbs = g := rfl
      have hdiv_u : c2.natAbs / g = u.natAbs := by rw [h1, Nat.mul_div_cancel_left _ hg_pos]
      have hdiv_v : b.natAbs / g = v.natAbs := by rw [h2, Nat.mul_div_cancel_left _ hg_pos]
      rw [← hdiv_u, ← hdiv_v]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hu_dvd_g : u.natAbs ∣ g := by
      have heq_g : (g : ℤ) * v ^ 2 = u * c0 := by
        have : (g : ℤ) * ((g : ℤ) * v ^ 2) = (g : ℤ) * (u * c0) := by
          calc (g : ℤ) * ((g : ℤ) * v ^ 2) = ((g : ℤ) * v) ^ 2 := by ring
            _ = b ^ 2 := by rw [hgv]
            _ = c2 * c0 := hb_sq
            _ = (g : ℤ) * (u * c0) := by rw [← hgu]; ring
        exact mul_left_cancel₀ hg_neZ this
      have hnat_eq : g * v.natAbs ^ 2 = u.natAbs * c0.natAbs := by
        have := congrArg Int.natAbs heq_g
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have hdvd : u.natAbs ∣ g * v.natAbs ^ 2 := ⟨c0.natAbs, hnat_eq⟩
      exact (hcop.pow_right 2).dvd_of_dvd_mul_right hdvd
    have hu_le_g : u.natAbs ≤ g := Nat.le_of_dvd hg_pos hu_dvd_g
    have hc2_nat_eq : c2.natAbs = g * u.natAbs := by
      have := congrArg Int.natAbs hgu
      simpa [Int.natAbs_mul] using this.symm
    have hu_sq_le_c2 : u.natAbs ^ 2 ≤ c2.natAbs := by
      calc u.natAbs ^ 2 = u.natAbs * u.natAbs := sq _
        _ ≤ g * u.natAbs := Nat.mul_le_mul_right _ hu_le_g
        _ = c2.natAbs := hc2_nat_eq.symm
    have hc2_le_2Q : c2.natAbs ≤ 2 * Q := (polyHeight_le_iff D (2 * Q)).mp hD_h 2
    have hu_le_S : u.natAbs ≤ S := Nat.le_sqrt.mpr (by rw [← sq]; exact hu_sq_le_c2.trans hc2_le_2Q)
    have hu_mem : u ∈ U := Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    -- Evaluation equals `c2 * (y + v / u)^2`
    let t : ℝ := y + (v : ℝ) / (u : ℝ)
    have huR_ne : (u : ℝ) ≠ 0 := by exact_mod_cast hu_ne
    have hbv_eq : (b : ℝ) / (c2 : ℝ) = (v : ℝ) / (u : ℝ) := by
      have h1 : (c2 : ℝ) = (g : ℝ) * (u : ℝ) := by exact_mod_cast hgu.symm
      have h2 : (b : ℝ) = (g : ℝ) * (v : ℝ) := by exact_mod_cast hgv.symm
      have hgR_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      rw [h1, h2]; field_simp [hgR_ne, huR_ne]
    have hev_t : evalR D y = (c2 : ℝ) * t ^ 2 := by
      have hc2R_ne : (c2 : ℝ) ≠ 0 := by exact_mod_cast hc2_ne
      have hc1R : (c1 : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hb
      have hc0R : (c0 : ℝ) = (b : ℝ) ^ 2 / (c2 : ℝ) := by
        have h : (b : ℝ) ^ 2 = (c2 : ℝ) * (c0 : ℝ) := by exact_mod_cast hb_sq
        field_simp [hc2R_ne]; linarith
      rw [hev, hc1R, hc0R]; dsimp [t]; rw [← hbv_eq]
      field_simp [hc2R_ne]; ring
    rw [hev_t, abs_mul, abs_of_nonneg (sq_nonneg t)] at hDy
    have hc2_ge1 : (1 : ℝ) ≤ |(c2 : ℝ)| := by exact_mod_cast Int.one_le_abs hc2_ne
    have ht_sq_le : t ^ 2 ≤ η / |(c2 : ℝ)| := (le_div_iff₀' (by linarith)).mpr hDy
    have ht_abs_le_half : |t| ≤ 1 / 2 := by
      have h1 : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have : η / |(c2 : ℝ)| ≤ η := div_le_self hη_pos.le hc2_ge1
        linarith
      exact abs_le_of_sq_le_sq h1 (by norm_num)
    have hv_mem : v ∈ V u := by
      have hy_abs : |y| ≤ 1 / 2 := abs_le.mpr hy
      have hratio : |(v : ℝ) / (u : ℝ)| ≤ 1 := by
        calc |(v : ℝ) / (u : ℝ)| = |t - y| := by dsimp [t]; ring_nf
          _ ≤ |t| + |y| := abs_sub _ _
          _ ≤ 1 := by linarith
      have hv_le_uR : |(v : ℝ)| ≤ |(u : ℝ)| := by
        rw [abs_div] at hratio
        exact (div_le_one (abs_pos.mpr huR_ne)).mp hratio
      have hv_le_u : v.natAbs ≤ u.natAbs := by
        have h1 : |(v : ℝ)| = (v.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have h2 : |(u : ℝ)| = (u.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        exact_mod_cast (show (v.natAbs : ℝ) ≤ (u.natAbs : ℝ) by linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have ht_le_rad : |t| ≤ Real.sqrt η / |(u : ℝ)| := by
      have hu_sq_R : |(u : ℝ)| ^ 2 ≤ |(c2 : ℝ)| := by
        have h1 : |(u : ℝ)| = (u.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have h2 : |(c2 : ℝ)| = (c2.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [h1, h2]; exact_mod_cast hu_sq_le_c2
      have hsq : t ^ 2 ≤ (Real.sqrt η / |(u : ℝ)|) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hη_pos.le]
        exact ht_sq_le.trans (div_le_div_of_nonneg_left hη_pos.le (by positivity) hu_sq_R)
      exact abs_le_of_sq_le_sq hsq (by positivity)
    refine Set.mem_biUnion hu_mem (Set.mem_biUnion hv_mem ?_)
    have heq_t : y - (-(v : ℝ) / (u : ℝ)) = t := by dsimp [t]; ring
    rw [← heq_t, abs_le] at ht_le_rad
    exact ⟨by linarith, by linarith⟩
  have hstep : ∀ u ∈ U,
      ∑ _v ∈ V u, ENNReal.ofReal (2 * (Real.sqrt η / |(u : ℝ)|)) ≤
        ENNReal.ofReal (6 * Real.sqrt η) := by
    intro u hu
    have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hu_ge1 : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu_ne
    have hcard : (V u).card = 2 * u.natAbs + 1 := by dsimp [V]; rw [Int.card_Icc]; omega
    have hu_abs_eq : |(u : ℝ)| = (u.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hcard_le : ((V u).card : ℝ) ≤ 3 * |(u : ℝ)| := by
      rw [hcard, hu_abs_eq]
      have h1 : (1 : ℝ) ≤ (u.natAbs : ℝ) := by exact_mod_cast hu_ge1
      push_cast; linarith
    have hu_pos : 0 < |(u : ℝ)| := abs_pos.mpr (by exact_mod_cast hu_ne)
    calc ∑ _v ∈ V u, ENNReal.ofReal (2 * (Real.sqrt η / |(u : ℝ)|))
        = ((V u).card : ℝ≥0∞) * ENNReal.ofReal (2 * (Real.sqrt η / |(u : ℝ)|)) := by simp
      _ = ENNReal.ofReal (((V u).card : ℝ) * (2 * (Real.sqrt η / |(u : ℝ)|))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((3 * |(u : ℝ)|) * (2 * (Real.sqrt η / |(u : ℝ)|))) := by
            apply ENNReal.ofReal_le_ofReal; gcongr
      _ = ENNReal.ofReal (6 * Real.sqrt η) := by
            congr 1; field_simp [hu_pos.ne']; ring
  have hU_card : (U.card : ℝ) ≤ 2 * Real.sqrt (2 * (Q : ℝ)) := by
    have h1 : U.card ≤ 2 * S := by
      have hcard_Icc : (Finset.Icc (-(S : ℤ)) (S : ℤ)).card = 2 * S + 1 := by
        rw [Int.card_Icc]; omega
      have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(S : ℤ)) (S : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp [U]; rw [Finset.card_erase_of_mem hmem0, hcard_Icc]; omega
    have hS_le : (S : ℝ) ≤ Real.sqrt (2 * (Q : ℝ)) := by
      have h := Nat.sqrt_le (2 * Q)
      have hR : (S : ℝ) ^ 2 ≤ 2 * (Q : ℝ) := by
        have : (S * S : ℕ) ≤ 2 * Q := h
        rw [sq]; exact_mod_cast this
      exact (Real.le_sqrt (Nat.cast_nonneg S) (by positivity)).mpr hR
    calc (U.card : ℝ) ≤ ((2 * S : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 2 * (S : ℝ) := by push_cast; ring
      _ ≤ 2 * Real.sqrt (2 * (Q : ℝ)) := by linarith
  calc volume {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
          ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
            D.coeff 2 ≠ 0 ∧ (D.coeff 1) ^ 2 - 4 * D.coeff 2 * D.coeff 0 = 0 ∧
            |evalR D y| ≤ η}
      ≤ volume (⋃ u ∈ U, ⋃ v ∈ V u,
          Set.Icc (-(v : ℝ) / (u : ℝ) - Real.sqrt η / |(u : ℝ)|)
                  (-(v : ℝ) / (u : ℝ) + Real.sqrt η / |(u : ℝ)|)) := measure_mono hsub
    _ ≤ ∑ u ∈ U, volume (⋃ v ∈ V u,
          Set.Icc (-(v : ℝ) / (u : ℝ) - Real.sqrt η / |(u : ℝ)|)
                  (-(v : ℝ) / (u : ℝ) + Real.sqrt η / |(u : ℝ)|)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ u ∈ U, ∑ v ∈ V u,
          volume (Set.Icc (-(v : ℝ) / (u : ℝ) - Real.sqrt η / |(u : ℝ)|)
                          (-(v : ℝ) / (u : ℝ) + Real.sqrt η / |(u : ℝ)|)) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ = ∑ u ∈ U, ∑ _v ∈ V u, ENNReal.ofReal (2 * (Real.sqrt η / |(u : ℝ)|)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Real.volume_Icc]; congr 1; ring
    _ ≤ ∑ _u ∈ U, ENNReal.ofReal (6 * Real.sqrt η) := Finset.sum_le_sum hstep
    _ = (U.card : ℝ≥0∞) * ENNReal.ofReal (6 * Real.sqrt η) := by simp
    _ = ENNReal.ofReal ((U.card : ℝ) * (6 * Real.sqrt η)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (12 * Real.sqrt (2 * (Q : ℝ) * η)) := by
        apply ENNReal.ofReal_le_ofReal
        calc (U.card : ℝ) * (6 * Real.sqrt η)
            ≤ (2 * Real.sqrt (2 * (Q : ℝ))) * (6 * Real.sqrt η) := by gcongr
          _ = 12 * (Real.sqrt (2 * (Q : ℝ)) * Real.sqrt η) := by ring
          _ = 12 * Real.sqrt (2 * (Q : ℝ) * η) := by
              rw [← Real.sqrt_mul (by positivity)]

set_option maxHeartbeats 400000 in
/-- **Step 2: Quadratic small-eval + bounded-deriv power-law bound on `[-1/2, 1/2]`**. -/
theorem measure_deg_two_small_eval_bounded_deriv_pow {δ C₀ M₀ : ℝ}
    (hδ : 0 < δ) (hC₀ : 0 < C₀) (hM₀ : 0 < M₀) :
    ∃ (C' : ℝ) (Q₀ : ℕ), 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
        ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
          |evalR D y| ≤ C₀ * (Q : ℝ) ^ (-(1 + δ)) ∧ |derivR D y| < M₀} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-(δ / 2))) := by
  let _ := hM₀
  obtain ⟨Cdiv, hCdiv_pos, hCdiv⟩ := card_divisors_le_rpow (η := δ / 4) (by positivity)
  let Δmax : ℕ := Nat.floor (M₀ ^ 2) + 1
  have hΔmax_pos : (0 : ℝ) < (Δmax : ℝ) := by exact_mod_cast Nat.succ_pos _
  let K_div : ℝ := (Δmax : ℝ) * (8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) * (8 * C₀)
  let C' : ℝ := 80 * C₀ + 12 * Real.sqrt (2 * C₀) + K_div
  let Q_thr : ℕ := Nat.ceil ((16 * C₀) ^ (1 / δ)) + Nat.ceil (4 * C₀) + 2
  refine ⟨C', Q_thr, by positivity, fun Q hQ => ?_⟩
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  let η : ℝ := C₀ * (Q : ℝ) ^ (-(1 + δ))
  have hη_pos : 0 < η := by positivity
  -- Threshold inequalities
  have h8C_Qδ : 8 * C₀ * (Q : ℝ) ^ (-δ) < 1 / 2 := by
    have h1 : (16 * C₀) ^ (1 / δ) < (Q : ℝ) := by
      have hc := Nat.le_ceil ((16 * C₀) ^ (1 / δ))
      have h2 : (Nat.ceil ((16 * C₀) ^ (1 / δ)) : ℝ) < (Q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((16 * C₀) ^ (1 / δ)) < Q)
      linarith
    have h2 : 16 * C₀ < (Q : ℝ) ^ δ := by
      have := Real.rpow_lt_rpow (by positivity) h1 hδ
      have hcancel : ((16 * C₀) ^ (1 / δ)) ^ δ = 16 * C₀ := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      rwa [hcancel] at this
    rw [Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hQ_pos δ)]
    linarith
  have hη_le_quarter : η ≤ 1 / 4 := by
    have h1 : (4 * C₀) ≤ (Q : ℝ) := by
      have hc := Nat.le_ceil (4 * C₀)
      have h2 : (Nat.ceil (4 * C₀) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (4 * C₀) ≤ Q)
      linarith
    have hpow_le : (Q : ℝ) ^ (-(1 + δ)) ≤ (Q : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
    rw [Real.rpow_neg_one] at hpow_le
    calc η = C₀ * (Q : ℝ) ^ (-(1 + δ)) := rfl
      _ ≤ C₀ * (Q : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow_le hC₀.le
      _ = C₀ / (Q : ℝ) := (div_eq_mul_inv _ _).symm
      _ ≤ 1 / 4 := (div_le_div_iff₀ hQ_pos (by norm_num)).mpr (by linarith)
  have hη_lt1 : η < 1 := by linarith
  -- Partition into 3 cases
  let E1 : Set ℝ := {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
    ∃ D ∈ (boundedPolys 1 (2 * Q)).erase 0, |evalR D y| ≤ η}
  let E2 : Set ℝ := {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
    ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
      D.coeff 2 ≠ 0 ∧ (D.coeff 1) ^ 2 - 4 * D.coeff 2 * D.coeff 0 = 0 ∧
      |evalR D y| ≤ η}
  let E3 : Set ℝ := {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
    ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
      D.coeff 2 ≠ 0 ∧ (D.coeff 1) ^ 2 - 4 * D.coeff 2 * D.coeff 0 ≠ 0 ∧
      |evalR D y| ≤ η ∧ |derivR D y| < M₀}
  have hpart : {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
      ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0, |evalR D y| ≤ η ∧ |derivR D y| < M₀} ⊆
      E1 ∪ (E2 ∪ E3) := by
    intro y ⟨hy, D, hD, hDy, hDdy⟩
    by_cases hc2 : D.coeff 2 = 0
    · left
      have hD_deg : D.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hD).2).1
      have hD_h : polyHeight D ≤ 2 * Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hD).2).2
      have hD_deg1 : D.natDegree ≤ 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        by_cases h2 : m = 2
        · subst h2; exact hc2
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hD1 : D ∈ (boundedPolys 1 (2 * Q)).erase 0 :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hD).1, mem_boundedPolys_iff.mpr ⟨hD_deg1, hD_h⟩⟩
      exact ⟨hy, D, hD1, hDy⟩
    · right
      by_cases hdisc : (D.coeff 1) ^ 2 - 4 * D.coeff 2 * D.coeff 0 = 0
      · exact Or.inl ⟨hy, D, hD, hc2, hdisc, hDy⟩
      · exact Or.inr ⟨hy, D, hD, hc2, hdisc, hDy, hDdy⟩
  -- Case 1 bound
  have hE1 : volume E1 ≤ ENNReal.ofReal (80 * C₀ * (Q : ℝ) ^ (-(δ / 2))) := by
    refine (measure_deg_one_small_eval_le (H := 2 * Q) (by omega) hη_pos hη_lt1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hmul : (Q : ℝ) * (Q : ℝ) ^ (-(1 + δ)) = (Q : ℝ) ^ (-δ) := by
      nth_rw 1 [← Real.rpow_one (Q : ℝ)]
      rw [← Real.rpow_add hQ_pos]; congr 1; ring
    have hrpow_le : (Q : ℝ) ^ (-δ) ≤ (Q : ℝ) ^ (-(δ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
    calc 40 * ((2 * Q : ℕ) : ℝ) * η
        = 80 * C₀ * ((Q : ℝ) * (Q : ℝ) ^ (-(1 + δ))) := by dsimp [η]; push_cast; ring
      _ = 80 * C₀ * (Q : ℝ) ^ (-δ) := by rw [hmul]
      _ ≤ 80 * C₀ * (Q : ℝ) ^ (-(δ / 2)) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  -- Case 2 bound
  have hE2 : volume E2 ≤ ENNReal.ofReal (12 * Real.sqrt (2 * C₀) * (Q : ℝ) ^ (-(δ / 2))) := by
    refine (measure_deg_two_disc_zero_le hQ_ge1 hη_pos hη_le_quarter).trans_eq ?_
    congr 1
    have hsqrt_eq : Real.sqrt (2 * (Q : ℝ) * η) = Real.sqrt (2 * C₀) * (Q : ℝ) ^ (-(δ / 2)) := by
      have h1 : 2 * (Q : ℝ) * η = (2 * C₀) * ((Q : ℝ) ^ (-(δ / 2))) ^ 2 := by
        have hsq : ((Q : ℝ) ^ (-(δ / 2))) ^ 2 = (Q : ℝ) ^ (-δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring
        have hmul : (Q : ℝ) * (Q : ℝ) ^ (-(1 + δ)) = (Q : ℝ) ^ (-δ) := by
          nth_rw 1 [← Real.rpow_one (Q : ℝ)]
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        rw [hsq]; dsimp [η]
        calc 2 * (Q : ℝ) * (C₀ * (Q : ℝ) ^ (-(1 + δ)))
            = (2 * C₀) * ((Q : ℝ) * (Q : ℝ) ^ (-(1 + δ))) := by ring
          _ = (2 * C₀) * (Q : ℝ) ^ (-δ) := by rw [hmul]
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]; ring
  -- Case 3 bound
  let Δs : Finset ℤ := Finset.Icc (1 : ℤ) (Δmax : ℤ)
  let C1s : Finset ℤ := Finset.Icc (-(2 * Q : ℤ)) (2 * Q : ℤ)
  let C2s (Δ c1 : ℤ) : Finset ℤ :=
    ((Finset.Icc (-(2 * Q : ℤ)) (2 * Q : ℤ)).erase 0).filter
      (fun c2 => (4 * c2) ∣ (c1 ^ 2 - Δ))
  let r : ℝ := 2 * C₀ * (Q : ℝ) ^ (-(1 + δ))
  let Jpair (Δ c1 c2 : ℤ) : Set ℝ :=
    Set.Icc (-(c1 : ℝ) / (2 * c2) + Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|) - r)
            (-(c1 : ℝ) / (2 * c2) + Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|) + r) ∪
    Set.Icc (-(c1 : ℝ) / (2 * c2) - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|) - r)
            (-(c1 : ℝ) / (2 * c2) - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|) + r)
  have hE3_sub : E3 ⊆ ⋃ Δ ∈ Δs, ⋃ c1 ∈ C1s, ⋃ c2 ∈ C2s Δ c1, Jpair Δ c1 c2 := by
    intro y ⟨_, D, hD, hc2_ne, hdisc_ne, hDy, hDdy⟩
    have hD_deg : D.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hD).2).1
    have hD_h : polyHeight D ≤ 2 * Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hD).2).2
    let c2 : ℤ := D.coeff 2
    let c1 : ℤ := D.coeff 1
    let c0 : ℤ := D.coeff 0
    let Δ : ℤ := c1 ^ 2 - 4 * c2 * c0
    have ⟨hev, hdv⟩ := evalR_derivR_deg_le_two hD_deg y
    change evalR D y = (c2 : ℝ) * y ^ 2 + (c1 : ℝ) * y + (c0 : ℝ) at hev
    change derivR D y = 2 * (c2 : ℝ) * y + (c1 : ℝ) at hdv
    let t : ℝ := y + (c1 : ℝ) / (2 * (c2 : ℝ))
    have hc2R_ne : (c2 : ℝ) ≠ 0 := by exact_mod_cast hc2_ne
    have h2c2t : 2 * (c2 : ℝ) * t = derivR D y := by
      rw [hdv]; dsimp [t]; field_simp [hc2R_ne]
    have h4ev : 4 * (c2 : ℝ) * evalR D y = (2 * (c2 : ℝ) * t) ^ 2 - (Δ : ℝ) := by
      rw [hev]; dsimp [t, Δ]; push_cast; field_simp [hc2R_ne]; ring
    have hc2_le_2Q : c2.natAbs ≤ 2 * Q := (polyHeight_le_iff D (2 * Q)).mp hD_h 2
    have hc1_le_2Q : c1.natAbs ≤ 2 * Q := (polyHeight_le_iff D (2 * Q)).mp hD_h 1
    have hc2_abs_le : |(c2 : ℝ)| ≤ 2 * (Q : ℝ) := by
      have h1 : |(c2 : ℝ)| = (c2.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [h1]; exact_mod_cast hc2_le_2Q
    have hdiff_le : |(2 * (c2 : ℝ) * t) ^ 2 - (Δ : ℝ)| ≤ 4 * |(c2 : ℝ)| * η := by
      rw [← h4ev, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left hDy (by positivity)
    have hdiff_lt_half : |(2 * (c2 : ℝ) * t) ^ 2 - (Δ : ℝ)| < 1 / 2 := by
      have hmul : (Q : ℝ) * (Q : ℝ) ^ (-(1 + δ)) = (Q : ℝ) ^ (-δ) := by
        nth_rw 1 [← Real.rpow_one (Q : ℝ)]
        rw [← Real.rpow_add hQ_pos]; congr 1; ring
      have h1 : 4 * |(c2 : ℝ)| * η ≤ 8 * C₀ * (Q : ℝ) ^ (-δ) := by
        calc 4 * |(c2 : ℝ)| * η
            ≤ 4 * (2 * (Q : ℝ)) * η := by gcongr
          _ = 8 * C₀ * ((Q : ℝ) * (Q : ℝ) ^ (-(1 + δ))) := by dsimp [η]; ring
          _ = 8 * C₀ * (Q : ℝ) ^ (-δ) := by rw [hmul]
      linarith
    have hsq_lt : (2 * (c2 : ℝ) * t) ^ 2 < M₀ ^ 2 := by
      rw [h2c2t]
      exact (sq_lt_sq' (by linarith [abs_lt.mp hDdy]) (abs_lt.mp hDdy).2)
    have hΔ_ge1 : 1 ≤ Δ := by
      have h1 : -(1 / 2 : ℝ) < (Δ : ℝ) := by
        have := (abs_lt.mp hdiff_lt_half).2
        linarith [sq_nonneg (2 * (c2 : ℝ) * t)]
      have h2 : (-1 : ℤ) < Δ := by
        exact_mod_cast (by linarith : (-1 : ℝ) < (Δ : ℝ))
      have h3 : Δ ≠ 0 := hdisc_ne
      omega
    have hΔ_le : Δ ≤ (Δmax : ℤ) := by
      have h1 : (Δ : ℝ) < M₀ ^ 2 + 1 / 2 := by
        have := (abs_lt.mp hdiff_lt_half).1
        linarith
      have h2 : (Δ : ℝ) < ((Nat.floor (M₀ ^ 2) + 1 : ℕ) : ℝ) + 1 / 2 := by
        have := Nat.lt_floor_add_one (M₀ ^ 2)
        push_cast; linarith
      have h3 : (Δ : ℝ) < (Δmax : ℝ) + 1 := by dsimp [Δmax]; linarith
      have h4 : Δ < (Δmax : ℤ) + 1 := by exact_mod_cast h3
      omega
    have hΔ_mem : Δ ∈ Δs := Finset.mem_Icc.mpr ⟨hΔ_ge1, hΔ_le⟩
    have hc1_mem : c1 ∈ C1s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc2_mem : c2 ∈ C2s Δ c1 := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hc2_ne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        ⟨c0, by dsimp [Δ]; ring⟩⟩
    -- Distance of `|t|` to `√Δ / (2 |c2|)` is `≤ r`
    have hΔ_posR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have hΔ_ge1R : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge1
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Δ : ℝ) := by
      have := Real.sqrt_le_sqrt hΔ_ge1R; simpa using this
    let A : ℝ := 2 * |(c2 : ℝ)| * |t|
    have hA_nn : 0 ≤ A := by positivity
    have hfac : |A - Real.sqrt (Δ : ℝ)| * (A + Real.sqrt (Δ : ℝ)) =
        |(2 * (c2 : ℝ) * t) ^ 2 - (Δ : ℝ)| := by
      have hpos : 0 ≤ A + Real.sqrt (Δ : ℝ) := by positivity
      rw [← abs_of_nonneg hpos, ← abs_mul]
      congr 1
      have hAsq : A ^ 2 = (2 * (c2 : ℝ) * t) ^ 2 := by
        dsimp [A]; rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      nlinarith [Real.sq_sqrt hΔ_posR.le]
    have hA_diff : |A - Real.sqrt (Δ : ℝ)| ≤ 4 * |(c2 : ℝ)| * η := by
      have h1 : |A - Real.sqrt (Δ : ℝ)| * 1 ≤ |A - Real.sqrt (Δ : ℝ)| * (A + Real.sqrt (Δ : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      rw [mul_one, hfac] at h1
      exact h1.trans hdiff_le
    have htdist : abs (|t| - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|)) ≤ r := by
      have hden_pos : 0 < 2 * |(c2 : ℝ)| := by positivity
      have heq : (2 * |(c2 : ℝ)|) * (|t| - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|)) =
          A - Real.sqrt (Δ : ℝ) := by
        dsimp [A]; field_simp [hden_pos.ne']
      have hmul : (2 * |(c2 : ℝ)|) * abs (|t| - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|)) ≤
          4 * |(c2 : ℝ)| * η := by
        calc (2 * |(c2 : ℝ)|) * abs (|t| - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|))
            = abs (2 * |(c2 : ℝ)|) * abs (|t| - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|)) := by
                rw [abs_of_pos hden_pos]
          _ = abs ((2 * |(c2 : ℝ)|) * (|t| - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|))) :=
                (abs_mul _ _).symm
          _ = |A - Real.sqrt (Δ : ℝ)| := by rw [heq]
          _ ≤ 4 * |(c2 : ℝ)| * η := hA_diff
      have hdiv := (le_div_iff₀' hden_pos).mpr hmul
      refine hdiv.trans_eq ?_
      dsimp [r, η]; field_simp [hden_pos.ne']; ring
    refine Set.mem_biUnion hΔ_mem (Set.mem_biUnion hc1_mem (Set.mem_biUnion hc2_mem ?_))
    have hy_eq : y = -(c1 : ℝ) / (2 * (c2 : ℝ)) + t := by dsimp [t]; ring
    by_cases ht_nn : 0 ≤ t
    · left
      rw [abs_of_nonneg ht_nn, abs_le] at htdist
      rw [hy_eq]; exact ⟨by linarith, by linarith⟩
    · right
      rw [abs_of_neg (lt_of_not_ge ht_nn), abs_le] at htdist
      rw [hy_eq]; exact ⟨by linarith, by linarith⟩
  have hJ_vol : ∀ Δ c1 c2 : ℤ, volume (Jpair Δ c1 c2) ≤ ENNReal.ofReal (4 * r) := by
    intro Δ c1 c2
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    apply ENNReal.ofReal_le_ofReal; linarith
  have hcount_Δ : ∀ Δ ∈ Δs,
      (∑ c1 ∈ C1s, (C2s Δ c1).card : ℝ) ≤
        (8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) * (Q : ℝ) ^ (1 + δ / 2) := by
    intro Δ hΔ
    have hΔ_ge1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
    have hΔ_le : Δ ≤ (Δmax : ℤ) := (Finset.mem_Icc.mp hΔ).2
    let T1 := C1s.filter (fun c1 => c1 ^ 2 = Δ)
    let T2 := C1s.filter (fun c1 => c1 ^ 2 ≠ Δ)
    have hsplit : ∑ c1 ∈ C1s, (C2s Δ c1).card =
        (∑ c1 ∈ T1, (C2s Δ c1).card) + (∑ c1 ∈ T2, (C2s Δ c1).card) :=
      (Finset.sum_filter_add_sum_filter_not C1s (fun c1 => c1 ^ 2 = Δ) _).symm
    have hT1_card : T1.card ≤ 2 := by
      by_cases hne : T1.Nonempty
      · obtain ⟨a, ha⟩ := hne
        have ha_eq : a ^ 2 = Δ := (Finset.mem_filter.mp ha).2
        have hsubT : T1 ⊆ ({a, -a} : Finset ℤ) := by
          intro c hc
          have hc_eq : c ^ 2 = a ^ 2 := (Finset.mem_filter.mp hc).2.trans ha_eq.symm
          have hsq : c = a ∨ c = -a := sq_eq_sq_iff_eq_or_eq_neg.mp hc_eq
          simp [hsq]
        exact (Finset.card_le_card hsubT).trans Finset.card_le_two
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    have hT1_sum : (∑ c1 ∈ T1, (C2s Δ c1).card : ℝ) ≤ 8 * (Q : ℝ) := by
      have h1 : ∀ c1 ∈ T1, (C2s Δ c1).card ≤ 4 * Q := fun c1 _ => by
        calc (C2s Δ c1).card
            ≤ ((Finset.Icc (-(2 * Q : ℤ)) (2 * Q : ℤ)).erase 0).card := Finset.card_filter_le _ _
          _ = 4 * Q := by
              have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(2 * Q : ℤ)) (2 * Q : ℤ) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [Finset.card_erase_of_mem hmem0, Int.card_Icc]; omega
      have hsum_nat : ∑ c1 ∈ T1, (C2s Δ c1).card ≤ 8 * Q := by
        calc ∑ c1 ∈ T1, (C2s Δ c1).card
            ≤ ∑ _c1 ∈ T1, (4 * Q) := Finset.sum_le_sum h1
          _ = T1.card * (4 * Q) := by simp
          _ ≤ 2 * (4 * Q) := Nat.mul_le_mul_right _ hT1_card
          _ = 8 * Q := by ring
      exact_mod_cast hsum_nat
    have hT2_each : ∀ c1 ∈ T2, ((C2s Δ c1).card : ℝ) ≤
        2 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2) := by
      intro c1 hc1
      have hc1_mem : c1 ∈ C1s := (Finset.mem_filter.mp hc1).1
      have hc1_ne : c1 ^ 2 - Δ ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hc1).2
      let m : ℕ := (c1 ^ 2 - Δ).natAbs
      have hm_ge1 : 1 ≤ m := Int.natAbs_pos.mpr hc1_ne
      have hm_le : (m : ℝ) ≤ ((4 + Δmax : ℕ) : ℝ) * (Q : ℝ) ^ 2 := by
        have hc1_abs : c1.natAbs ≤ 2 * Q := by
          have := Finset.mem_Icc.mp hc1_mem; omega
        have hm_nat : m ≤ 4 * Q ^ 2 + Δmax := by
          have h1 : (c1.natAbs : ℕ) ^ 2 ≤ (2 * Q) ^ 2 := Nat.pow_le_pow_left hc1_abs 2
          have hcsq : (c1 ^ 2).natAbs = c1.natAbs ^ 2 := Int.natAbs_pow c1 2
          have htri : m ≤ (c1 ^ 2).natAbs + Δ.natAbs := Int.natAbs_sub_le (c1 ^ 2) Δ
          have hΔ_nat : Δ.natAbs ≤ Δmax := by omega
          calc m ≤ (c1 ^ 2).natAbs + Δ.natAbs := htri
            _ = c1.natAbs ^ 2 + Δ.natAbs := by rw [hcsq]
            _ ≤ (2 * Q) ^ 2 + Δmax := Nat.add_le_add h1 hΔ_nat
            _ = 4 * Q ^ 2 + Δmax := by ring
        calc (m : ℝ) ≤ ((4 * Q ^ 2 + Δmax : ℕ) : ℝ) := by exact_mod_cast hm_nat
          _ = 4 * (Q : ℝ) ^ 2 + (Δmax : ℝ) := by push_cast; ring
          _ ≤ 4 * (Q : ℝ) ^ 2 + (Δmax : ℝ) * (Q : ℝ) ^ 2 := by
                have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
                nlinarith
          _ = ((4 + Δmax : ℕ) : ℝ) * (Q : ℝ) ^ 2 := by push_cast; ring
      have hcard_le_div : (C2s Δ c1).card ≤ 2 * (Nat.divisors m).card := by
        let Dset := (Nat.divisors m).biUnion (fun d : ℕ => ({(d : ℤ), -(d : ℤ)} : Finset ℤ))
        have hsubC : C2s Δ c1 ⊆ Dset := by
          intro c2 hc2
          have hc2_ne : c2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc2).1).1
          have hdvd : c2 ∣ (c1 ^ 2 - Δ) :=
            (dvd_trans (dvd_mul_left c2 4) (Finset.mem_filter.mp hc2).2)
          have hdvd_nat : c2.natAbs ∣ m := Int.natAbs_dvd_natAbs.mpr hdvd
          have hd_mem : c2.natAbs ∈ Nat.divisors m :=
            Nat.mem_divisors.mpr ⟨hdvd_nat, by omega⟩
          refine Finset.mem_biUnion.mpr ⟨c2.natAbs, hd_mem, ?_⟩
          rcases Int.natAbs_eq c2 with heq | heq
          · exact Finset.mem_insert.mpr (Or.inl heq)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
        calc (C2s Δ c1).card ≤ Dset.card := Finset.card_le_card hsubC
          _ ≤ ∑ d ∈ Nat.divisors m, ({(d : ℤ), -(d : ℤ)} : Finset ℤ).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ Nat.divisors m, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
          _ = 2 * (Nat.divisors m).card := by simp [mul_comm]
      have hdiv_rpow : ((Nat.divisors m).card : ℝ) ≤
          Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2) := by
        have h1 := hCdiv m hm_ge1
        have h2 : (m : ℝ) ^ (δ / 4) ≤ (((4 + Δmax : ℕ) : ℝ) * (Q : ℝ) ^ 2) ^ (δ / 4) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by positivity)
        have h3 : (((4 + Δmax : ℕ) : ℝ) * (Q : ℝ) ^ 2) ^ (δ / 4) =
            ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (Q : ℝ) 2, ← Real.rpow_mul hQ_pos.le]
          congr 2; push_cast; ring
        calc ((Nat.divisors m).card : ℝ) ≤ Cdiv * (m : ℝ) ^ (δ / 4) := h1
          _ ≤ Cdiv * (((4 + Δmax : ℕ) : ℝ) * (Q : ℝ) ^ 2) ^ (δ / 4) :=
                mul_le_mul_of_nonneg_left h2 hCdiv_pos.le
          _ = Cdiv * (((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2)) := by rw [h3]
          _ = Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2) := by ring
      calc ((C2s Δ c1).card : ℝ) ≤ 2 * ((Nat.divisors m).card : ℝ) := by exact_mod_cast hcard_le_div
        _ ≤ 2 * (Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2)) := by gcongr
        _ = _ := by ring
    have hT2_card : (T2.card : ℝ) ≤ 5 * (Q : ℝ) := by
      have h1 : T2.card ≤ C1s.card := Finset.card_filter_le _ _
      have h2 : C1s.card = 4 * Q + 1 := by dsimp [C1s]; rw [Int.card_Icc]; omega
      calc (T2.card : ℝ) ≤ ((4 * Q + 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2.le
        _ = 4 * (Q : ℝ) + 1 := by push_cast; ring
        _ ≤ 5 * (Q : ℝ) := by linarith
    have hT2_sum : (∑ c1 ∈ T2, (C2s Δ c1).card : ℝ) ≤
        10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (1 + δ / 2) := by
      have hQ_rpow : (Q : ℝ) * (Q : ℝ) ^ (δ / 2) = (Q : ℝ) ^ (1 + δ / 2) := by
        nth_rw 1 [← Real.rpow_one (Q : ℝ)]
        rw [← Real.rpow_add hQ_pos]
      calc (∑ c1 ∈ T2, (C2s Δ c1).card : ℝ)
          = ∑ c1 ∈ T2, ((C2s Δ c1).card : ℝ) := rfl
        _ ≤ ∑ _c1 ∈ T2, (2 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2)) :=
            Finset.sum_le_sum hT2_each
        _ = (T2.card : ℝ) * (2 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2)) := by simp
        _ ≤ (5 * (Q : ℝ)) * (2 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 2)) := by
            gcongr
        _ = 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * ((Q : ℝ) * (Q : ℝ) ^ (δ / 2)) := by ring
        _ = 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (1 + δ / 2) := by rw [hQ_rpow]
    have hQ_le_pow : (Q : ℝ) ≤ (Q : ℝ) ^ (1 + δ / 2) := by
      nth_rw 1 [← Real.rpow_one (Q : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
    calc (∑ c1 ∈ C1s, (C2s Δ c1).card : ℝ)
        = (∑ c1 ∈ T1, (C2s Δ c1).card : ℝ) + (∑ c1 ∈ T2, (C2s Δ c1).card : ℝ) := by
            exact_mod_cast hsplit
      _ ≤ 8 * (Q : ℝ) ^ (1 + δ / 2) +
            10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (1 + δ / 2) :=
          add_le_add (hT1_sum.trans (by linarith)) hT2_sum
      _ = (8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) * (Q : ℝ) ^ (1 + δ / 2) := by ring
  have hE3 : volume E3 ≤ ENNReal.ofReal (K_div * (Q : ℝ) ^ (-(δ / 2))) := by
    have hΔs_card : (Δs.card : ℝ) = (Δmax : ℝ) := by
      have h : Δs.card = Δmax := by dsimp [Δs]; rw [Int.card_Icc]; omega
      exact_mod_cast h
    have hQ_prod : (Q : ℝ) ^ (1 + δ / 2) * (Q : ℝ) ^ (-(1 + δ)) = (Q : ℝ) ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hQ_pos]; congr 1; ring
    calc volume E3
        ≤ volume (⋃ Δ ∈ Δs, ⋃ c1 ∈ C1s, ⋃ c2 ∈ C2s Δ c1, Jpair Δ c1 c2) := measure_mono hE3_sub
      _ ≤ ∑ Δ ∈ Δs, ∑ c1 ∈ C1s, ∑ c2 ∈ C2s Δ c1, volume (Jpair Δ c1 c2) :=
          (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
            (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
              measure_biUnion_finset_le _ _
      _ ≤ ∑ Δ ∈ Δs, ∑ c1 ∈ C1s, ∑ _c2 ∈ C2s Δ c1, ENNReal.ofReal (4 * r) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => hJ_vol _ _ _
      _ = ∑ Δ ∈ Δs, ((∑ c1 ∈ C1s, (C2s Δ c1).card : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * r) := by
          refine Finset.sum_congr rfl fun Δ _ => ?_
          rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c1 _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _Δ ∈ Δs,
            ENNReal.ofReal ((8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) *
              (Q : ℝ) ^ (1 + δ / 2) * (4 * r)) := by
          refine Finset.sum_le_sum fun Δ hΔ => ?_
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          have hr_nn : 0 ≤ 4 * r := by dsimp [r]; positivity
          have hcnt : ((∑ c1 ∈ C1s, (C2s Δ c1).card : ℕ) : ℝ) ≤
              (8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) * (Q : ℝ) ^ (1 + δ / 2) := by
            rw [Nat.cast_sum]; exact hcount_Δ Δ hΔ
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcnt hr_nn)
      _ = ENNReal.ofReal ((Δs.card : ℝ) *
            ((8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) *
              (Q : ℝ) ^ (1 + δ / 2) * (4 * r))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (K_div * (Q : ℝ) ^ (-(δ / 2))) := by
          rw [hΔs_card]
          congr 1; dsimp [K_div, r]
          calc (Δmax : ℝ) *
                ((8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) *
                  (Q : ℝ) ^ (1 + δ / 2) * (4 * (2 * C₀ * (Q : ℝ) ^ (-(1 + δ)))))
              = (Δmax : ℝ) * (8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) * (8 * C₀) *
                  ((Q : ℝ) ^ (1 + δ / 2) * (Q : ℝ) ^ (-(1 + δ))) := by ring
            _ = (Δmax : ℝ) * (8 + 10 * Cdiv * ((4 + Δmax : ℕ) : ℝ) ^ (δ / 4)) * (8 * C₀) *
                  (Q : ℝ) ^ (-(δ / 2)) := by rw [hQ_prod]
  -- Combine all 3 cases
  calc volume {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
          ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0, |evalR D y| ≤ η ∧ |derivR D y| < M₀}
      ≤ volume (E1 ∪ (E2 ∪ E3)) := measure_mono hpart
    _ ≤ volume E1 + (volume E2 + volume E3) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (80 * C₀ * (Q : ℝ) ^ (-(δ / 2))) +
          (ENNReal.ofReal (12 * Real.sqrt (2 * C₀) * (Q : ℝ) ^ (-(δ / 2))) +
            ENNReal.ofReal (K_div * (Q : ℝ) ^ (-(δ / 2)))) :=
        add_le_add hE1 (add_le_add hE2 hE3)
    _ = ENNReal.ofReal (C' * (Q : ℝ) ^ (-(δ / 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C']; ring

/-! ### Step 3: Unconditional `hnondeg` for ALL `n ≥ 3` -/

/-- **Unconditional `hnondeg` power-law bound for ALL `n ≥ 3`** and every `0 < ε₁ < 1` on
`[a, b] ⊆ [-1/2, 1/2]`. Matches the exact hypothesis signature of
`SprindzukPrimIrred.measure_prim_irred_of_nondeg_and_near_mult` and
`SprindzukPrimIrred.measure_very_small_deriv_prim_of_red_nondeg_mult`. -/
theorem measure_prim_irred_nondeg_all_n_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε m₀ ε₁ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) :
    ∃ (δ₁ C₁ : ℝ) (Q₁ : ℕ), 0 < δ₁ ∧ 0 < C₁ ∧ ∀ Q : ℕ, Q₁ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
          ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀ ∧
          ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)} ≤
        ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ₁)) := by
  let δ : ℝ := (1 - ε₁) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_half : δ < 1 / 2 := by dsimp [δ]; linarith
  let C₀ : ℝ := 2 * Cε + 3 * m₀
  let M₀ : ℝ := 3 * m₀
  obtain ⟨C', Q₂, hC'_pos, hQ₂⟩ :=
    measure_deg_two_small_eval_bounded_deriv_pow hδ_pos (by positivity : 0 < C₀) (by positivity : 0 < M₀)
  let Csing : ℝ := 2 * (3 : ℝ) ^ (n - 2) * (n : ℝ) * (2 : ℝ) ^ n * Cε
  let δ₁ : ℝ := δ / 2
  let C₁ : ℝ := C' + Csing
  let Q_L : ℕ := Nat.ceil ((2 * (n : ℝ) ^ 3 / m₀) ^ (1 / δ)) + Nat.ceil ((2 : ℝ) ^ (1 / (1 + δ))) + 2
  refine ⟨δ₁, C₁, max Q₂ Q_L, by positivity, by positivity, fun Q hQ => ?_⟩
  have hQ_2 : Q₂ ≤ Q := (le_max_left _ _).trans hQ
  have hQ_L : Q_L ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  let L : ℝ := (Q : ℝ) ^ (-(1 + δ))
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hQ_pos _
  have hL_le_half : L ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (1 / (1 + δ)) ≤ (Q : ℝ) := by
      have hc := Nat.le_ceil ((2 : ℝ) ^ (1 / (1 + δ)))
      have h2 : (Nat.ceil ((2 : ℝ) ^ (1 / (1 + δ))) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (1 / (1 + δ))) ≤ Q)
      linarith
    have h2 : (2 : ℝ) ≤ (Q : ℝ) ^ (1 + δ) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 + δ)
      have hc : ((2 : ℝ) ^ (1 / (1 + δ))) ^ (1 + δ) = 2 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (by positivity),
            Real.rpow_one]
      rwa [hc] at this
    dsimp [L]
    rw [Real.rpow_neg hQ_pos.le, one_div]
    exact inv_anti₀ (by norm_num) h2
  have hn3QL_lt : (n : ℝ) ^ 3 * (Q : ℝ) * L < m₀ / 2 := by
    have h1 : (2 * (n : ℝ) ^ 3 / m₀) ^ (1 / δ) < (Q : ℝ) := by
      have hc := Nat.le_ceil ((2 * (n : ℝ) ^ 3 / m₀) ^ (1 / δ))
      have h2 : (Nat.ceil ((2 * (n : ℝ) ^ 3 / m₀) ^ (1 / δ)) : ℝ) < (Q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 * (n : ℝ) ^ 3 / m₀) ^ (1 / δ)) < Q)
      linarith
    have h2 : 2 * (n : ℝ) ^ 3 / m₀ < (Q : ℝ) ^ δ := by
      have := Real.rpow_lt_rpow (by positivity) h1 hδ_pos
      have hc : ((2 * (n : ℝ) ^ 3 / m₀) ^ (1 / δ)) ^ δ = 2 * (n : ℝ) ^ 3 / m₀ := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
      rwa [hc] at this
    have hQL : (Q : ℝ) * L = (Q : ℝ) ^ (-δ) := by
      dsimp [L]; nth_rw 1 [← Real.rpow_one (Q : ℝ)]
      rw [← Real.rpow_add hQ_pos]; congr 1; ring
    rw [mul_assoc, hQL, Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv,
        div_lt_div_iff₀ (Real.rpow_pos_of_pos hQ_pos δ) (by norm_num)]
    have h3 : 2 * (n : ℝ) ^ 3 < (Q : ℝ) ^ δ * m₀ := (div_lt_iff₀ hm₀).mp h2
    linarith
  -- Interval partition of `[-1/2, 1/2]`
  let M : ℕ := Nat.ceil ((Q : ℝ) ^ (1 + δ))
  have hM_ge1 : 1 ≤ M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hQ_pos _)
  have hM_le : (M : ℝ) ≤ 2 * (Q : ℝ) ^ (1 + δ) := by
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hQ_pos.le (1 + δ))
    have h2 : (1 : ℝ) ≤ (Q : ℝ) ^ (1 + δ) := Real.one_le_rpow hQ_ge1R (by positivity)
    linarith
  let I (j : Fin M) : Set ℝ :=
    Set.Icc (-(1 / 2 : ℝ) + (j.val : ℝ) * L)
            (min (1 / 2 : ℝ) (-(1 / 2 : ℝ) + ((j.val : ℝ) + 1) * L))
  have hI_sub : ∀ j : Fin M, I j ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := fun j x hx =>
    ⟨by have : (0 : ℝ) ≤ (j.val : ℝ) * L := by positivity
        linarith [hx.1],
     hx.2.trans (min_le_left _ _)⟩
  have hI_diam : ∀ j : Fin M, ∀ x ∈ I j, ∀ y ∈ I j, |x - y| ≤ L := fun j x hx y hy => by
    have hx2 : x ≤ -(1 / 2 : ℝ) + ((j.val : ℝ) + 1) * L := hx.2.trans (min_le_right _ _)
    have hy2 : y ≤ -(1 / 2 : ℝ) + ((j.val : ℝ) + 1) * L := hy.2.trans (min_le_right _ _)
    rw [abs_le]; constructor <;> linarith [hx.1, hy.1]
  have hI_cover : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∃ j : Fin M, x ∈ I j := by
    intro x ⟨hx1, hx2⟩
    let t : ℝ := (x + 1 / 2) / L
    have ht_nn : 0 ≤ t := div_nonneg (by linarith) hL_pos.le
    have ht_le_M : t ≤ (M : ℝ) := by
      have hML : 1 ≤ (M : ℝ) * L := by
        have h1 : (Q : ℝ) ^ (1 + δ) ≤ (M : ℝ) := Nat.le_ceil _
        have h2 : (Q : ℝ) ^ (1 + δ) * L = 1 := by
          dsimp [L]; rw [← Real.rpow_add hQ_pos]; simp
        nlinarith
      dsimp [t]; rw [div_le_iff₀ hL_pos]; linarith
    by_cases hlt : Nat.floor t < M
    · refine ⟨⟨Nat.floor t, hlt⟩, ?_, le_min hx2 ?_⟩
      · have := Nat.floor_le ht_nn
        have h1 : (Nat.floor t : ℝ) * L ≤ x + 1 / 2 := (le_div_iff₀ hL_pos).mp this
        linarith
      · have := Nat.lt_floor_add_one t
        have h1 : x + 1 / 2 < ((Nat.floor t : ℝ) + 1) * L := (div_lt_iff₀ hL_pos).mp this
        linarith
    · have heq : Nat.floor t = M := le_antisymm (Nat.floor_le_of_le ht_le_M) (by omega)
      refine ⟨⟨M - 1, by omega⟩, ?_, le_min hx2 ?_⟩
      · have h1 : (M : ℝ) ≤ t := by rw [← heq]; exact Nat.floor_le ht_nn
        have h2 : (M : ℝ) * L ≤ x + 1 / 2 := (le_div_iff₀ hL_pos).mp h1
        have h3 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        nlinarith
      · have h1 : t ≤ (M : ℝ) := ht_le_M
        have h2 : x + 1 / 2 ≤ (M : ℝ) * L := (div_le_iff₀ hL_pos).mp h1
        have h3 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
        rw [h3]; linarith
  -- Predicate for a witness
  let good (P : ℤ[X]) (x : ℝ) : Prop :=
    P ∈ (boundedPolys n Q).erase 0 ∧
    P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
    ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
      (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
      ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀ ∧
      ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)
  -- Buckets by top `n - 2` coefficients
  let key (P : ℤ[X]) : Fin (n - 2) → ℤ := fun i => P.coeff (n - i.val)
  let B_all : Finset (Fin (n - 2) → ℤ) :=
    Fintype.piFinset fun _ : Fin (n - 2) => Finset.Icc (-(Q : ℤ)) (Q : ℤ)
  have hkey_mem : ∀ P ∈ (boundedPolys n Q).erase 0, key P ∈ B_all := by
    intro P hP
    have hH : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hle : (P.coeff (n - i.val)).natAbs ≤ Q := (polyHeight_le_iff P Q).mp hH (n - i.val)
    dsimp [key]; omega
  -- Split the target set into Collision and Singleton parts
  let E_coll : Set ℝ := {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
    ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0, |evalR D y| ≤ C₀ * L ∧ |derivR D y| < M₀}
  let hits (j : Fin M) (k : Fin (n - 2) → ℤ) : Finset ℤ[X] :=
    by
      classical
      exact ((boundedPolys n Q).erase 0).filter
        (fun P => key P = k ∧ ∃ x ∈ I j ∩ Set.Icc a b, good P x)
  let singleSet (j : Fin M) (k : Fin (n - 2) → ℤ) : Set ℝ :=
    by
      classical
      exact if h : (hits j k).card = 1 then
        let P := (Finset.card_eq_one.mp h).choose
        {x ∈ I j ∩ Set.Icc a b |
          ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
            ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)}
      else ∅
  have hsub : {x ∈ Set.Icc a b | ∃ P, good P x} ⊆
      E_coll ∪ ⋃ j : Fin M, ⋃ k ∈ B_all, singleSet j k := by
    classical
    intro x ⟨hx_ab, P, hP_good⟩
    have hx_half : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hx_ab.1], by linarith [hx_ab.2]⟩
    obtain ⟨j, hx_j⟩ := hI_cover x hx_half
    let k := key P
    have hk_mem : k ∈ B_all := hkey_mem P hP_good.1
    have hP_in : P ∈ hits j k :=
      Finset.mem_filter.mpr ⟨hP_good.1, rfl, ⟨x, ⟨hx_j, hx_ab⟩, hP_good⟩⟩
    by_cases hcard1 : (hits j k).card = 1
    · right
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_biUnion hk_mem ?_⟩
      dsimp only [singleSet]
      rw [dite_eq_left hcard1]
      have hP_eq : P = (Finset.card_eq_one.mp hcard1).choose := by
        have hspec := (Finset.card_eq_one.mp hcard1).choose_spec
        exact Finset.mem_singleton.mp (hspec ▸ hP_in)
      obtain ⟨_, _, _, _, _, _, α₁, hα₁, _, _, hdist⟩ := hP_good
      exact ⟨⟨hx_j, hx_ab⟩, α₁, hP_eq ▸ hα₁, hdist⟩
    · left
      have hcard_ge2 : 1 < (hits j k).card := by
        have hpos : 0 < (hits j k).card := Finset.card_pos.mpr ⟨P, hP_in⟩
        omega
      obtain ⟨R, hR_in, hRP_ne⟩ := Finset.exists_mem_ne hcard_ge2 P
      have hR_spec := Finset.mem_filter.mp hR_in
      obtain ⟨xR, ⟨hxR_j, _⟩, hR_good⟩ := hR_spec.2.2
      have htop : ∀ i : ℕ, i < n - 2 → P.coeff (n - i) = R.coeff (n - i) := by
        intro i hi
        have h1 : key P ⟨i, hi⟩ = key R ⟨i, hi⟩ := by rw [hR_spec.2.1]
        exact h1
      obtain ⟨hD_mem, hD_bnd⟩ := top_coeffs_elim_on_interval (k := n - 2) (by omega) (by omega)
        (hI_sub j) (hI_diam j) hL_le_half hP_good.1 hR_good.1 hP_good.2.2.1 hR_good.2.2.1
        htop hRP_ne.symm hx_j hxR_j hP_good.2.2.2.2.1 hP_good.2.2.2.2.2.1
        hR_good.2.2.2.2.1 hR_good.2.2.2.2.2.1
      rw [show n - (n - 2) = 2 by omega] at hD_mem
      refine ⟨hx_half, P - R, hD_mem, ?_, ?_⟩
      · have h1 := (hD_bnd x hx_j).1
        have hpow_le : (Q : ℝ)⁻¹ ^ n ≤ L := by
          dsimp [L]
          rw [inv_pow, ← Real.rpow_natCast (Q : ℝ) n, ← Real.rpow_neg hQ_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
            have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith)
        calc |evalR (P - R) x|
            ≤ 2 * (Cε * (Q : ℝ)⁻¹ ^ n + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L) := h1
          _ ≤ 2 * (Cε * L + (m₀ + m₀ / 2) * L) := by gcongr
          _ = C₀ * L := by dsimp [C₀]; ring
      · have h2 := (hD_bnd x hx_j).2
        dsimp [M₀]; linarith
  -- Collision volume bound (Step 2)
  have hE_coll_vol : volume E_coll ≤ ENNReal.ofReal (C' * (Q : ℝ) ^ (-δ₁)) := hQ₂ Q hQ_2
  -- Singleton volume bound
  have hsingle_vol : ∀ j : Fin M, ∀ k ∈ B_all,
      volume (singleSet j k) ≤ ENNReal.ofReal ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) := by
    classical
    intro j k _
    dsimp only [singleSet]
    by_cases hcard1 : (hits j k).card = 1
    · rw [dite_eq_left hcard1]
      let P := (Finset.card_eq_one.mp hcard1).choose
      have hP_in : P ∈ hits j k := by
        have hspec := (Finset.card_eq_one.mp hcard1).choose_spec
        rw [hspec]; exact Finset.mem_singleton_self P
      have hP_ne : P ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hP_in).1).1
      have hP_deg : P.natDegree = n := by
        obtain ⟨_, _, hg⟩ := (Finset.mem_filter.mp hP_in).2.2
        exact hg.2.2.1
      let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
      have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
      let Rset : Finset ℂ := Pc.roots.toFinset
      have hRcard : (Rset.card : ℝ) ≤ (n : ℝ) := by
        have h1 : Rset.card ≤ Pc.roots.card := Multiset.toFinset_card_le Pc.roots
        have h2 : Pc.roots.card ≤ Pc.natDegree := Polynomial.card_roots' Pc
        have h3 : Pc.natDegree = n := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
        exact_mod_cast h1.trans (h2.trans h3.le)
      have hsubS : {x ∈ I j ∩ Set.Icc a b |
          ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
            ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)} ⊆
          ⋃ α₁ ∈ Rset,
            {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)} := by
        intro x ⟨_, α₁, hα₁, hdist⟩
        have hmem : α₁ ∈ Rset := Multiset.mem_toFinset.mpr <|
          (Polynomial.mem_roots hPc_ne).mpr <| by
            simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using hα₁
        exact Set.mem_biUnion hmem hdist
      calc volume {x ∈ I j ∩ Set.Icc a b |
              ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
                ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)}
          ≤ volume (⋃ α₁ ∈ Rset,
              {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)}) :=
            measure_mono hsubS
        _ ≤ ∑ α₁ ∈ Rset, volume
              {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _α₁ ∈ Rset, ENNReal.ofReal ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) :=
            Finset.sum_le_sum fun _ _ => volume_nondeg_ball_le (by omega) hQ_ge1 hCε
        _ = (Rset.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) := by
            simp
        _ = ENNReal.ofReal ((Rset.card : ℝ) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) := by
            apply ENNReal.ofReal_le_ofReal
            calc (Rset.card : ℝ) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))
                ≤ (n : ℝ) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) := by gcongr
              _ = _ := by ring
    · rw [dite_eq_right hcard1]; simp
  have hB_card : (B_all.card : ℝ) ≤ (3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2) := by
    have h1 : B_all.card = (2 * Q + 1) ^ (n - 2) := by
      dsimp [B_all]
      rw [Fintype.card_piFinset]
      simp [Int.card_Icc]; congr 1; omega
    have h2 : ((2 * Q + 1 : ℕ) : ℝ) ≤ 3 * (Q : ℝ) := by push_cast; linarith
    calc (B_all.card : ℝ) = (((2 * Q + 1 : ℕ) : ℝ)) ^ (n - 2) := by rw [h1]; push_cast; rfl
      _ ≤ (3 * (Q : ℝ)) ^ (n - 2) := pow_le_pow_left₀ (by positivity) h2 (n - 2)
      _ = (3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2) := mul_pow _ _ _
  have hsing_total : volume (⋃ j : Fin M, ⋃ k ∈ B_all, singleSet j k) ≤
      ENNReal.ofReal (Csing * (Q : ℝ) ^ (-δ₁)) := by
    have hrpow_eq : (Q : ℝ) ^ (1 + δ) * (Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-(n : ℝ) + ε₁) =
        (Q : ℝ) ^ (-δ) := by
      rw [← Real.rpow_natCast (Q : ℝ) (n - 2), ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
      congr 1
      rw [Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast; dsimp [δ]; ring
    have hrpow_le : (Q : ℝ) ^ (-δ) ≤ (Q : ℝ) ^ (-δ₁) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [δ₁]; linarith)
    calc volume (⋃ j : Fin M, ⋃ k ∈ B_all, singleSet j k)
        ≤ ∑ j : Fin M, ∑ k ∈ B_all, volume (singleSet j k) :=
          (measure_iUnion_fintype_le _ _).trans <|
            Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ _j : Fin M, ∑ _k ∈ B_all,
            ENNReal.ofReal ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k hk => hsingle_vol j k hk
      _ = ENNReal.ofReal (((M : ℝ) * (B_all.card : ℝ)) *
            ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))) := by
          simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (Csing * (Q : ℝ) ^ (-δ₁)) := by
          apply ENNReal.ofReal_le_ofReal
          calc ((M : ℝ) * (B_all.card : ℝ)) *
                ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁))
              ≤ ((2 * (Q : ℝ) ^ (1 + δ)) * ((3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2))) *
                  ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) := by gcongr
            _ = Csing * ((Q : ℝ) ^ (1 + δ) * (Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) := by
                dsimp [Csing]; ring
            _ = Csing * (Q : ℝ) ^ (-δ) := by rw [hrpow_eq]
            _ ≤ Csing * (Q : ℝ) ^ (-δ₁) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  -- Final assembly
  calc volume {x ∈ Set.Icc a b | ∃ P, good P x}
      ≤ volume (E_coll ∪ ⋃ j : Fin M, ⋃ k ∈ B_all, singleSet j k) := measure_mono hsub
    _ ≤ volume E_coll + volume (⋃ j : Fin M, ⋃ k ∈ B_all, singleSet j k) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C' * (Q : ℝ) ^ (-δ₁)) + ENNReal.ofReal (Csing * (Q : ℝ) ^ (-δ₁)) :=
        add_le_add hE_coll_vol hsing_total
    _ = ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ₁)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C₁]; ring

end ExactOrderAlgebraic.Beresnevich
