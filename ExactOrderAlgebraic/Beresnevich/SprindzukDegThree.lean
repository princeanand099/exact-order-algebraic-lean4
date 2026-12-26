import ExactOrderAlgebraic.Beresnevich.SprindzukNondeg
import ExactOrderAlgebraic.Beresnevich.SprindzukClusterClosure
import ExactOrderAlgebraic.Beresnevich.SprindzukPrimIrred
import Mathlib.Tactic

/-!
# Unconditional Sprindžuk's Theorem for `n = 2`, Cubic Tiny-Derivative Bound, and Ordered-Root Wrapper

This module builds directly on `SprindzukNondeg`, `SprindzukClusterClosure`, and
`SprindzukPrimIrred` (without modifying any existing file) and proves:

1. **`measure_sprindzuk_deg_two_pow`**: Unconditional Sprindžuk's theorem for `n = 2` on
   `[a, b] ⊆ [-1/2, 1/2]` with **NO derivative bound**:
   `volume {x ∈ [a, b] | ∃ R ∈ (boundedPolys 2 Q).erase 0, |evalR R x| ≤ C * Q ^ (-(2 + δ))} ≤ C' * Q ^ (-γ)`.
2. **`measure_deg_three_tiny_deriv_pow`**: Unconditional power-law bound for the cubic
   well-separated tiny-derivative regime `‖P'(α 0)‖ < Q ^ (-(2 + δ))`.
3. **`measure_prim_irred_all_n_of_tight_cluster`**: Clean ordered-root bridge for all `n ≥ 3`
   combining `SprindzukNondeg.measure_prim_irred_nondeg_all_n_pow` and
   `SprindzukClusterClosure.measure_prim_irred_near_mult_of_tight_cluster` to reduce the entire
   primitive irreducible exact-degree `n` power-law bound to the single ordered tight-cluster
   hypothesis `‖P'(α 0)‖ < Q ^ (-ε₁) ∧ ‖P'(α 0)‖ * ‖α 0 - α 1‖ < Q ^ (-(2 - γ))`.
-/

open scoped BigOperators
open Polynomial MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### Private elementary helpers -/

private lemma evalR_derivR_deg_le_two' {D : ℤ[X]} (hdeg : D.natDegree ≤ 2) (y : ℝ) :
    evalR D y = (D.coeff 2 : ℝ) * y ^ 2 + (D.coeff 1 : ℝ) * y + (D.coeff 0 : ℝ) ∧
    derivR D y = 2 * (D.coeff 2 : ℝ) * y + (D.coeff 1 : ℝ) := by
  have hD_eq : D = Polynomial.C (D.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (D.coeff 1) * Polynomial.X + Polynomial.C (D.coeff 0) := by
    ext k
    match k with
    | 0 => simp [Polynomial.coeff_X_pow]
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
    | k + 3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < k + 3),
        Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right (by omega : k + 3 ≠ 2), mul_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by omega : 1 ≠ k + 3),
        mul_zero, add_zero, Polynomial.coeff_C_of_ne_zero (by omega : k + 3 ≠ 0), add_zero]
  constructor
  · simp only [evalR]
    conv_lhs => rw [hD_eq]
    simp
  · simp only [derivR]
    conv_lhs => rw [hD_eq]
    simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

/-- Elementary telescoping bound `∑_{k=1}^N 1 / √k ≤ 2 * √N`. -/
private lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (m + 1) ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos m)
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hpos]
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
      have hsq2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      nlinarith
    linarith

/-- For any quadratic `R` with `R(x) = c₂ x² + c₁ x + c₀`, `Δ = c₁² - 4 c₂ c₀`, `c₂ ≠ 0`:
if `Δ > 0` and `|4 c₂ R(x)| ≤ B`, then `x` lies within `B / (2 |c₂| √Δ)` of one of the two
roots `(-c₁ ± √Δ) / (2 c₂)`. -/
private lemma abs_dist_to_quad_root_le {c2 c1 c0 : ℤ} {x B : ℝ}
    (hc2 : c2 ≠ 0) (hΔ_pos : (0 : ℝ) < ((c1 ^ 2 - 4 * c2 * c0 : ℤ) : ℝ))
    (hB : |4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ))| ≤ B) :
    let Δ : ℝ := ((c1 ^ 2 - 4 * c2 * c0 : ℤ) : ℝ)
    let r : ℝ := B / (2 * |(c2 : ℝ)| * Real.sqrt Δ)
    x ∈ Set.Icc (-(c1 : ℝ) / (2 * (c2 : ℝ)) + Real.sqrt Δ / (2 * |(c2 : ℝ)|) - r)
                (-(c1 : ℝ) / (2 * (c2 : ℝ)) + Real.sqrt Δ / (2 * |(c2 : ℝ)|) + r) ∪
        Set.Icc (-(c1 : ℝ) / (2 * (c2 : ℝ)) - Real.sqrt Δ / (2 * |(c2 : ℝ)|) - r)
                (-(c1 : ℝ) / (2 * (c2 : ℝ)) - Real.sqrt Δ / (2 * |(c2 : ℝ)|) + r) := by
  intro Δ r
  have hc2R : (c2 : ℝ) ≠ 0 := by exact_mod_cast hc2
  have hc2_pos : 0 < |(c2 : ℝ)| := abs_pos.mpr hc2R
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  let t : ℝ := x + (c1 : ℝ) / (2 * (c2 : ℝ))
  let A : ℝ := 2 * |(c2 : ℝ)| * |t|
  have hA_nn : 0 ≤ A := by positivity
  have h4eq : 4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ)) =
      (2 * (c2 : ℝ) * t) ^ 2 - Δ := by
    dsimp [t, Δ]; push_cast; field_simp [hc2R]; ring
  have hAsq : A ^ 2 = (2 * (c2 : ℝ) * t) ^ 2 := by
    dsimp [A]; rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have hfac : |A - Real.sqrt Δ| * (A + Real.sqrt Δ) =
      |(2 * (c2 : ℝ) * t) ^ 2 - Δ| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ A + Real.sqrt Δ), ← abs_mul]
    congr 1; nlinarith [Real.sq_sqrt hΔ_pos.le]
  have hA_diff : |A - Real.sqrt Δ| ≤ B / Real.sqrt Δ := by
    rw [le_div_iff₀ hsqrt_pos]
    calc |A - Real.sqrt Δ| * Real.sqrt Δ
        ≤ |A - Real.sqrt Δ| * (A + Real.sqrt Δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |(2 * (c2 : ℝ) * t) ^ 2 - Δ| := hfac
      _ = |4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ))| := by rw [h4eq]
      _ ≤ B := hB
  have htdist : abs (|t| - Real.sqrt Δ / (2 * |(c2 : ℝ)|)) ≤ r := by
    have hden_pos : 0 < 2 * |(c2 : ℝ)| := by positivity
    have heq : (2 * |(c2 : ℝ)|) * (|t| - Real.sqrt Δ / (2 * |(c2 : ℝ)|)) = A - Real.sqrt Δ := by
      dsimp [A]; field_simp [hden_pos.ne']
    have hmul : (2 * |(c2 : ℝ)|) * abs (|t| - Real.sqrt Δ / (2 * |(c2 : ℝ)|)) ≤
        B / Real.sqrt Δ := by
      calc (2 * |(c2 : ℝ)|) * abs (|t| - Real.sqrt Δ / (2 * |(c2 : ℝ)|))
          = abs (2 * |(c2 : ℝ)|) * abs (|t| - Real.sqrt Δ / (2 * |(c2 : ℝ)|)) := by
              rw [abs_of_pos hden_pos]
        _ = abs ((2 * |(c2 : ℝ)|) * (|t| - Real.sqrt Δ / (2 * |(c2 : ℝ)|))) :=
              (abs_mul _ _).symm
        _ = |A - Real.sqrt Δ| := by rw [heq]
        _ ≤ B / Real.sqrt Δ := hA_diff
    have hdiv := (le_div_iff₀' hden_pos).mpr hmul
    refine hdiv.trans_eq ?_
    dsimp [r]; ring
  have hx_eq : x = -(c1 : ℝ) / (2 * (c2 : ℝ)) + t := by dsimp [t]; ring
  by_cases ht_nn : 0 ≤ t
  · left
    rw [abs_of_nonneg ht_nn, abs_le] at htdist
    rw [hx_eq]; exact ⟨by linarith, by linarith⟩
  · right
    rw [abs_of_neg (lt_of_not_ge ht_nn), abs_le] at htdist
    rw [hx_eq]; exact ⟨by linarith, by linarith⟩

/-! ### 1. Unconditional Sprindžuk's Theorem for `n = 2` (NO derivative bound) -/

set_option maxHeartbeats 400000 in
/-- **Unconditional Sprindžuk's Theorem for `n = 2`** on `[a, b] ⊆ [-1/2, 1/2]` with **NO
derivative bound**: there exist `γ > 0`, `C' > 0`, `Q₀ : ℕ` such that for all `Q ≥ Q₀`,
`volume {x ∈ [a, b] | ∃ R ∈ (boundedPolys 2 Q).erase 0, |evalR R x| ≤ C * Q ^ (-(2 + δ))}
≤ C' * Q ^ (-γ)`. -/
theorem measure_sprindzuk_deg_two_pow {a b C δ : ℝ}
    (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ (γ C' : ℝ) (Q₀ : ℕ), 0 < γ ∧ 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ R ∈ (boundedPolys 2 Q).erase 0,
        |evalR R x| ≤ C * (Q : ℝ) ^ (-(2 + δ))} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-γ)) := by
  -- Without loss of generality cap δ at 1 so that 2 - δ' ≥ 1
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hδ'_leδ : δ' ≤ δ := min_le_left _ _
  -- Reuse SprindzukNondeg for the bounded-derivative regime |derivR R x| < 1
  obtain ⟨C0', Q0', hC0'_pos, hQ0'⟩ :=
    measure_deg_two_small_eval_bounded_deriv_pow (δ := 1 + δ') (C₀ := C) (M₀ := 1)
      (by linarith) hC (by norm_num)
  -- Divisor bound for the intermediate-derivative regime
  obtain ⟨Cdiv, hCdiv_pos, hCdiv⟩ := card_divisors_le_rpow (η := δ' / 8) (by positivity)
  let K_cnt : ℝ := 4 + 6 * Cdiv * (3 : ℝ) ^ (δ' / 8)
  let C1 : ℝ := 40 * C
  let C2 : ℝ := 432 * C
  let C3 : ℝ := 24 * C * K_cnt
  let γ : ℝ := δ' / 2
  let C' : ℝ := C0' + C1 + C2 + C3
  let Q_thr : ℕ := max 2 (max Q0' (Nat.ceil ((8 * C) ^ (1 / (1 + δ'))) + Nat.ceil C + 2))
  refine ⟨γ, C', Q_thr, by positivity, by positivity, fun Q hQ => ?_⟩
  have hQ_ge2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_0' : Q0' ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_c : Nat.ceil ((8 * C) ^ (1 / (1 + δ'))) + Nat.ceil C + 2 ≤ Q :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  let η : ℝ := C * (Q : ℝ) ^ (-(2 + δ'))
  have hη_pos : 0 < η := by positivity
  -- Key threshold inequalities
  have h4Qη_lt_half : 4 * (Q : ℝ) * η < 1 / 2 := by
    have h1 : (8 * C) ^ (1 / (1 + δ')) < (Q : ℝ) := by
      have hc := Nat.le_ceil ((8 * C) ^ (1 / (1 + δ')))
      have h2 : (Nat.ceil ((8 * C) ^ (1 / (1 + δ'))) : ℝ) < (Q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((8 * C) ^ (1 / (1 + δ'))) < Q)
      linarith
    have h2 : 8 * C < (Q : ℝ) ^ (1 + δ') := by
      have := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < 1 + δ')
      have hc : ((8 * C) ^ (1 / (1 + δ'))) ^ (1 + δ') = 8 * C := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
      rwa [hc] at this
    have hmul : (Q : ℝ) * (Q : ℝ) ^ (-(2 + δ')) = (Q : ℝ) ^ (-(1 + δ')) := by
      nth_rw 1 [← Real.rpow_one (Q : ℝ)]
      rw [← Real.rpow_add hQ_pos]; congr 1; ring
    have heq : 4 * (Q : ℝ) * η = 4 * C / (Q : ℝ) ^ (1 + δ') := by
      dsimp [η]
      calc 4 * (Q : ℝ) * (C * (Q : ℝ) ^ (-(2 + δ')))
          = 4 * C * ((Q : ℝ) * (Q : ℝ) ^ (-(2 + δ'))) := by ring
        _ = 4 * C * (Q : ℝ) ^ (-(1 + δ')) := by rw [hmul]
        _ = 4 * C / (Q : ℝ) ^ (1 + δ') := by rw [Real.rpow_neg hQ_pos.le, div_eq_mul_inv]
    rw [heq, div_lt_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    linarith
  have hη_lt1 : η < 1 := by
    have hC_lt : C < (Q : ℝ) := by
      have hc := Nat.le_ceil C
      have h2 : (Nat.ceil C : ℝ) < (Q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil C < Q)
      linarith
    have hpow : (Q : ℝ) ^ (-(2 + δ')) ≤ (Q : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
    rw [Real.rpow_neg_one] at hpow
    calc η = C * (Q : ℝ) ^ (-(2 + δ')) := rfl
      _ ≤ C * (Q : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow hC.le
      _ = C / (Q : ℝ) := (div_eq_mul_inv _ _).symm
      _ < 1 := (div_lt_one hQ_pos).mpr hC_lt
  -- Partition into 4 subsets
  let S0 : Set ℝ := {x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
    ∃ R ∈ (boundedPolys 2 (2 * Q)).erase 0,
      |evalR R x| ≤ C * (Q : ℝ) ^ (-(1 + (1 + δ'))) ∧ |derivR R x| < 1}
  let S1 : Set ℝ := {x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
    ∃ R ∈ (boundedPolys 1 Q).erase 0, |evalR R x| ≤ η}
  let S2 : Set ℝ := {x ∈ Set.Icc a b |
    ∃ R ∈ (boundedPolys 2 Q).erase 0,
      R.coeff 2 ≠ 0 ∧ |evalR R x| ≤ η ∧ (Q : ℝ) ^ (1 - δ' / 2) ≤ |derivR R x|}
  let S3 : Set ℝ := {x ∈ Set.Icc a b |
    ∃ R ∈ (boundedPolys 2 Q).erase 0,
      R.coeff 2 ≠ 0 ∧ |evalR R x| ≤ η ∧ 1 ≤ |derivR R x| ∧ |derivR R x| < (Q : ℝ) ^ (1 - δ' / 2)}
  have hpart : {x ∈ Set.Icc a b | ∃ R ∈ (boundedPolys 2 Q).erase 0,
      |evalR R x| ≤ C * (Q : ℝ) ^ (-(2 + δ))} ⊆ S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
    intro x ⟨hx, R, hR, hRx⟩
    have hxI : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hRx' : |evalR R x| ≤ η := hRx.trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)) hC.le
    by_cases hder1 : |derivR R x| < 1
    · left
      have hR_deg : R.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).1
      have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).2
      have hR2 : R ∈ (boundedPolys 2 (2 * Q)).erase 0 :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hR).1,
          mem_boundedPolys_iff.mpr ⟨hR_deg, by omega⟩⟩
      have hpow_eq : -(1 + (1 + δ')) = -(2 + δ') := by ring
      exact ⟨hxI, R, hR2, by rwa [hpow_eq], hder1⟩
    · push Not at hder1
      by_cases hc2 : R.coeff 2 = 0
      · right; left
        have hR_deg : R.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).1
        have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).2
        have hR_deg1 : R.natDegree ≤ 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          by_cases h2 : m = 2
          · subst h2; exact hc2
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hR1 : R ∈ (boundedPolys 1 Q).erase 0 :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hR).1,
            mem_boundedPolys_iff.mpr ⟨hR_deg1, hR_h⟩⟩
        exact ⟨hxI, R, hR1, hRx'⟩
      · by_cases hderQ : (Q : ℝ) ^ (1 - δ' / 2) ≤ |derivR R x|
        · right; right; left
          exact ⟨hx, R, hR, hc2, hRx', hderQ⟩
        · right; right; right
          exact ⟨hx, R, hR, hc2, hRx', hder1, lt_of_not_ge hderQ⟩
  -- Bound S0 (|derivR R x| < 1) via SprindzukNondeg
  have hS0 : volume S0 ≤ ENNReal.ofReal (C0' * (Q : ℝ) ^ (-γ)) := by
    refine (hQ0' Q hQ_0').trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [γ]; linarith)) hC0'_pos.le
  -- Bound S1 (coeff 2 = 0) via measure_deg_one_small_eval_le
  have hS1 : volume S1 ≤ ENNReal.ofReal (C1 * (Q : ℝ) ^ (-γ)) := by
    refine (measure_deg_one_small_eval_le hQ_ge1 hη_pos hη_lt1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul : (Q : ℝ) * (Q : ℝ) ^ (-(2 + δ')) = (Q : ℝ) ^ (-(1 + δ')) := by
      nth_rw 1 [← Real.rpow_one (Q : ℝ)]
      rw [← Real.rpow_add hQ_pos]; congr 1; ring
    have hle : (Q : ℝ) ^ (-(1 + δ')) ≤ (Q : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [γ]; linarith)
    calc 40 * (Q : ℝ) * η
        = C1 * ((Q : ℝ) * (Q : ℝ) ^ (-(2 + δ'))) := by dsimp [η, C1]; ring
      _ = C1 * (Q : ℝ) ^ (-(1 + δ')) := by rw [hmul]
      _ ≤ C1 * (Q : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_left hle (by positivity)
  -- Bound S2 (coeff 2 ≠ 0, |derivR R x| ≥ Q ^ (1 - δ'/2)) by summing over all (2Q+1)^3 polynomials
  have hS2 : volume S2 ≤ ENNReal.ofReal (C2 * (Q : ℝ) ^ (-γ)) := by
    let r2 : ℝ := 4 * C * (Q : ℝ) ^ (-(3 + δ' / 2))
    have hr2_nn : 0 ≤ r2 := by positivity
    let J2 (R : ℤ[X]) : Set ℝ :=
      let c2 := R.coeff 2; let c1 := R.coeff 1; let c0 := R.coeff 0
      let Δ : ℝ := ((c1 ^ 2 - 4 * c2 * c0 : ℤ) : ℝ)
      Set.Icc (-(c1 : ℝ) / (2 * (c2 : ℝ)) + Real.sqrt Δ / (2 * |(c2 : ℝ)|) - r2)
              (-(c1 : ℝ) / (2 * (c2 : ℝ)) + Real.sqrt Δ / (2 * |(c2 : ℝ)|) + r2) ∪
      Set.Icc (-(c1 : ℝ) / (2 * (c2 : ℝ)) - Real.sqrt Δ / (2 * |(c2 : ℝ)|) - r2)
              (-(c1 : ℝ) / (2 * (c2 : ℝ)) - Real.sqrt Δ / (2 * |(c2 : ℝ)|) + r2)
    have hsub2 : S2 ⊆ ⋃ R ∈ (boundedPolys 2 Q).erase 0, J2 R := by
      intro x ⟨_, R, hR, hc2_ne, hRx', hderQ⟩
      have hR_deg : R.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).1
      have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).2
      have ⟨hev, hder⟩ := evalR_derivR_deg_le_two' hR_deg x
      let c2 := R.coeff 2; let c1 := R.coeff 1; let c0 := R.coeff 0
      let Δ : ℝ := ((c1 ^ 2 - 4 * c2 * c0 : ℤ) : ℝ)
      have hc2_abs : |(c2 : ℝ)| ≤ (Q : ℝ) := by
        have h1 : c2.natAbs ≤ Q := (polyHeight_le_iff R Q).mp hR_h 2
        have h2 : |(c2 : ℝ)| = (c2.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [h2]; exact_mod_cast h1
      have hc2_pos : 0 < |(c2 : ℝ)| := abs_pos.mpr (by exact_mod_cast hc2_ne)
      have h4B : |4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ))| ≤
          4 * |(c2 : ℝ)| * η := by
        rw [← hev, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left hRx' (by positivity)
      have h4B_lt : |4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ))| <
          1 / 2 := by
        have h1 : 4 * |(c2 : ℝ)| * η ≤ 4 * (Q : ℝ) * η := by gcongr
        linarith
      have h4eq : 4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ)) =
          (derivR R x) ^ 2 - Δ := by
        rw [hder]; dsimp [Δ]; push_cast; ring
      have hder_sq_ge : (Q : ℝ) ^ (2 - δ') ≤ (derivR R x) ^ 2 := by
        have h1 : ((Q : ℝ) ^ (1 - δ' / 2)) ^ 2 = (Q : ℝ) ^ (2 - δ') := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring
        rw [← h1]
        have h2 : |(Q : ℝ) ^ (1 - δ' / 2)| ≤ |derivR R x| := by
          rwa [abs_of_pos (Real.rpow_pos_of_pos hQ_pos _)]
        exact sq_le_sq.mpr h2
      have hQ2d_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ (2 - δ') :=
        Real.one_le_rpow hQ_ge1R (by linarith)
      have hΔ_ge : (1 / 2 : ℝ) * (Q : ℝ) ^ (2 - δ') ≤ Δ := by
        have := (abs_lt.mp h4B_lt).2
        rw [h4eq] at this
        linarith
      have hΔ_pos : 0 < Δ := by linarith
      have hsqrt_ge : (1 / 2 : ℝ) * (Q : ℝ) ^ (1 - δ' / 2) ≤ Real.sqrt Δ := by
        have hsq : ((1 / 2 : ℝ) * (Q : ℝ) ^ (1 - δ' / 2)) ^ 2 ≤ Δ := by
          have h1 : ((Q : ℝ) ^ (1 - δ' / 2)) ^ 2 = (Q : ℝ) ^ (2 - δ') := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring
          rw [mul_pow, h1]; linarith
        exact Real.le_sqrt_of_sq_le hsq
      have hrad_le : (4 * |(c2 : ℝ)| * η) / (2 * |(c2 : ℝ)| * Real.sqrt Δ) ≤ r2 := by
        have hcancel : (4 * |(c2 : ℝ)| * η) / (2 * |(c2 : ℝ)| * Real.sqrt Δ) =
            2 * η / Real.sqrt Δ := by
          field_simp [hc2_pos.ne', (Real.sqrt_pos.mpr hΔ_pos).ne']; ring
        rw [hcancel, div_le_iff₀ (Real.sqrt_pos.mpr hΔ_pos)]
        have hpow_mul : (Q : ℝ) ^ (-(3 + δ' / 2)) * (Q : ℝ) ^ (1 - δ' / 2) =
            (Q : ℝ) ^ (-(2 + δ')) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        calc 2 * η = 4 * C * ((1 / 2 : ℝ) * (Q : ℝ) ^ (-(2 + δ'))) := by dsimp [η]; ring
          _ = r2 * ((1 / 2 : ℝ) * (Q : ℝ) ^ (1 - δ' / 2)) := by
              dsimp [r2]; rw [← hpow_mul]; ring
          _ ≤ r2 * Real.sqrt Δ := mul_le_mul_of_nonneg_left hsqrt_ge hr2_nn
      have hmem := abs_dist_to_quad_root_le (c2 := c2) (c1 := c1) (c0 := c0)
        hc2_ne hΔ_pos h4B
      refine Set.mem_biUnion hR ?_
      rcases hmem with hL | hRr
      · exact Or.inl ⟨by linarith [hL.1], by linarith [hL.2]⟩
      · exact Or.inr ⟨by linarith [hRr.1], by linarith [hRr.2]⟩
    have hcard : (((boundedPolys 2 Q).erase 0).card : ℝ) ≤ 27 * (Q : ℝ) ^ 3 := by
      have h1 : ((boundedPolys 2 Q).erase 0).card ≤ (2 * Q + 1) ^ 3 := by
        calc ((boundedPolys 2 Q).erase 0).card
            ≤ (boundedPolys 2 Q).card := Finset.card_erase_le
          _ ≤ (2 * Q + 1) ^ (2 + 1) := card_boundedPolys_le 2 Q
      calc (((boundedPolys 2 Q).erase 0).card : ℝ)
          ≤ ((2 * Q + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast h1
        _ = (2 * (Q : ℝ) + 1) ^ 3 := by push_cast; ring
        _ ≤ (3 * (Q : ℝ)) ^ 3 := by gcongr; linarith
        _ = 27 * (Q : ℝ) ^ 3 := by ring
    have hJ2_vol : ∀ R ∈ (boundedPolys 2 Q).erase 0, volume (J2 R) ≤ ENNReal.ofReal (4 * r2) := by
      intro R _
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      apply ENNReal.ofReal_le_ofReal; linarith
    calc volume S2
        ≤ volume (⋃ R ∈ (boundedPolys 2 Q).erase 0, J2 R) := measure_mono hsub2
      _ ≤ ∑ R ∈ (boundedPolys 2 Q).erase 0, volume (J2 R) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _R ∈ (boundedPolys 2 Q).erase 0, ENNReal.ofReal (4 * r2) := Finset.sum_le_sum hJ2_vol
      _ = ENNReal.ofReal ((((boundedPolys 2 Q).erase 0).card : ℝ) * (4 * r2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((27 * (Q : ℝ) ^ 3) * (4 * r2)) := by
          apply ENNReal.ofReal_le_ofReal; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ENNReal.ofReal (C2 * (Q : ℝ) ^ (-γ)) := by
          congr 1
          have hpow : (Q : ℝ) ^ 3 * (Q : ℝ) ^ (-(3 + δ' / 2)) = (Q : ℝ) ^ (-γ) := by
            rw [← Real.rpow_natCast (Q : ℝ) 3, ← Real.rpow_add hQ_pos]
            dsimp [γ]; congr 1; ring
          calc (27 * (Q : ℝ) ^ 3) * (4 * r2)
              = 432 * C * ((Q : ℝ) ^ 3 * (Q : ℝ) ^ (-(3 + δ' / 2))) := by dsimp [r2]; ring
            _ = C2 * (Q : ℝ) ^ (-γ) := by rw [hpow]
  -- Bound S3 (coeff 2 ≠ 0, 1 ≤ |derivR R x| < Q ^ (1 - δ'/2)) via discriminant & divisor bound
  have hS3 : volume S3 ≤ ENNReal.ofReal (C3 * (Q : ℝ) ^ (-γ)) := by
    let Δmax : ℕ := Nat.floor ((Q : ℝ) ^ (2 - δ')) + 1
    let Δs : Finset ℤ := Finset.Icc 1 (Δmax : ℤ)
    let C1s : Finset ℤ := Finset.Icc (-(Q : ℤ)) (Q : ℤ)
    let C2s (Δ c1 : ℤ) : Finset ℤ :=
      ((Finset.Icc (-(Q : ℤ)) (Q : ℤ)).erase 0).filter (fun c2 => (4 * c2) ∣ (c1 ^ 2 - Δ))
    let r3 (Δ : ℤ) : ℝ := 2 * η / Real.sqrt (Δ : ℝ)
    let J3 (Δ c1 c2 : ℤ) : Set ℝ :=
      Set.Icc (-(c1 : ℝ) / (2 * (c2 : ℝ)) + Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|) - r3 Δ)
              (-(c1 : ℝ) / (2 * (c2 : ℝ)) + Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|) + r3 Δ) ∪
      Set.Icc (-(c1 : ℝ) / (2 * (c2 : ℝ)) - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|) - r3 Δ)
              (-(c1 : ℝ) / (2 * (c2 : ℝ)) - Real.sqrt (Δ : ℝ) / (2 * |(c2 : ℝ)|) + r3 Δ)
    have hsub3 : S3 ⊆ ⋃ Δ ∈ Δs, ⋃ c1 ∈ C1s, ⋃ c2 ∈ C2s Δ c1, J3 Δ c1 c2 := by
      intro x ⟨_, R, hR, hc2_ne, hRx', hder1, hderQ⟩
      have hR_deg : R.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).1
      have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR).2).2
      have ⟨hev, hder⟩ := evalR_derivR_deg_le_two' hR_deg x
      let c2 := R.coeff 2; let c1 := R.coeff 1; let c0 := R.coeff 0
      let Δ : ℤ := c1 ^ 2 - 4 * c2 * c0
      have hc2_abs : c2.natAbs ≤ Q := (polyHeight_le_iff R Q).mp hR_h 2
      have hc1_abs : c1.natAbs ≤ Q := (polyHeight_le_iff R Q).mp hR_h 1
      have hc2_absR : |(c2 : ℝ)| ≤ (Q : ℝ) := by
        have h2 : |(c2 : ℝ)| = (c2.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [h2]; exact_mod_cast hc2_abs
      have hc2_pos : 0 < |(c2 : ℝ)| := abs_pos.mpr (by exact_mod_cast hc2_ne)
      have h4B : |4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ))| ≤
          4 * |(c2 : ℝ)| * η := by
        rw [← hev, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left hRx' (by positivity)
      have h4B_lt : |4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ))| < 1 / 2 := by
        have h1 : 4 * |(c2 : ℝ)| * η ≤ 4 * (Q : ℝ) * η := by gcongr
        linarith
      have h4eq : 4 * (c2 : ℝ) * ((c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ)) =
          (derivR R x) ^ 2 - (Δ : ℝ) := by
        rw [hder]; dsimp [Δ]; push_cast; ring
      have hder_sq_ge1 : (1 : ℝ) ≤ (derivR R x) ^ 2 := by
        have h1 : |1| ≤ |derivR R x| := by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1)]
        have := sq_le_sq.mpr h1; linarith
      have hder_sq_lt : (derivR R x) ^ 2 < (Q : ℝ) ^ (2 - δ') := by
        have h1 : ((Q : ℝ) ^ (1 - δ' / 2)) ^ 2 = (Q : ℝ) ^ (2 - δ') := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring
        rw [← h1]
        have h2 : |derivR R x| < |(Q : ℝ) ^ (1 - δ' / 2)| := by
          rwa [abs_of_pos (Real.rpow_pos_of_pos hQ_pos _)]
        exact sq_lt_sq.mpr h2
      have hΔ_ge1 : 1 ≤ Δ := by
        have h1 : (1 / 2 : ℝ) < (Δ : ℝ) := by
          have := (abs_lt.mp h4B_lt).2; rw [h4eq] at this; linarith
        have h2 : (0 : ℤ) < Δ := by exact_mod_cast (by linarith : (0 : ℝ) < (Δ : ℝ))
        omega
      have hΔ_le : Δ ≤ (Δmax : ℤ) := by
        have h1 : (Δ : ℝ) < (Q : ℝ) ^ (2 - δ') + 1 / 2 := by
          have := (abs_lt.mp h4B_lt).1; rw [h4eq] at this; linarith
        have h2 : (Q : ℝ) ^ (2 - δ') < (Nat.floor ((Q : ℝ) ^ (2 - δ')) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h3 : (Δ : ℝ) < (Δmax : ℝ) + 1 := by dsimp [Δmax]; push_cast; linarith
        have h4 : Δ < (Δmax : ℤ) + 1 := by exact_mod_cast h3
        omega
      have hΔ_posR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
      have hΔ_mem : Δ ∈ Δs := Finset.mem_Icc.mpr ⟨hΔ_ge1, hΔ_le⟩
      have hc1_mem : c1 ∈ C1s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc2_mem : c2 ∈ C2s Δ c1 := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hc2_ne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
          ⟨c0, by dsimp [Δ]; ring⟩⟩
      have hmem := abs_dist_to_quad_root_le (c2 := c2) (c1 := c1) (c0 := c0)
        hc2_ne hΔ_posR h4B
      have hrad_eq : (4 * |(c2 : ℝ)| * η) / (2 * |(c2 : ℝ)| * Real.sqrt (Δ : ℝ)) = r3 Δ := by
        dsimp [r3]; field_simp [hc2_pos.ne', (Real.sqrt_pos.mpr hΔ_posR).ne']; ring
      refine Set.mem_biUnion hΔ_mem (Set.mem_biUnion hc1_mem (Set.mem_biUnion hc2_mem ?_))
      dsimp only at hmem
      dsimp only [J3]
      change 4 * |(c2 : ℝ)| * η / (2 * |(c2 : ℝ)| * Real.sqrt (Δ : ℝ)) = r3 Δ at hrad_eq
      change x ∈ Set.Icc _ _ ∪ Set.Icc _ _ at hmem
      rw [hrad_eq] at hmem
      exact hmem
    have hΔmax_le : (Δmax : ℝ) ≤ 2 * (Q : ℝ) ^ (2 - δ') := by
      have h1 : (Nat.floor ((Q : ℝ) ^ (2 - δ')) : ℝ) ≤ (Q : ℝ) ^ (2 - δ') :=
        Nat.floor_le (by positivity)
      have h2 : (1 : ℝ) ≤ (Q : ℝ) ^ (2 - δ') := Real.one_le_rpow hQ_ge1R (by linarith)
      dsimp [Δmax]; push_cast; linarith
    have hcount_Δ : ∀ Δ ∈ Δs,
        (∑ c1 ∈ C1s, (C2s Δ c1).card : ℝ) ≤ K_cnt * (Q : ℝ) ^ (1 + δ' / 4) := by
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
        · obtain ⟨u, hu⟩ := hne
          have hu_eq : u ^ 2 = Δ := (Finset.mem_filter.mp hu).2
          have hsubT : T1 ⊆ ({u, -u} : Finset ℤ) := by
            intro c hc
            have hsq : c = u ∨ c = -u :=
              sq_eq_sq_iff_eq_or_eq_neg.mp ((Finset.mem_filter.mp hc).2.trans hu_eq.symm)
            simp [hsq]
          exact (Finset.card_le_card hsubT).trans Finset.card_le_two
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      have hT1_sum : (∑ c1 ∈ T1, (C2s Δ c1).card : ℝ) ≤ 4 * (Q : ℝ) := by
        have h1 : ∀ c1 ∈ T1, (C2s Δ c1).card ≤ 2 * Q := fun c1 _ => by
          calc (C2s Δ c1).card
              ≤ ((Finset.Icc (-(Q : ℤ)) (Q : ℤ)).erase 0).card := Finset.card_filter_le _ _
            _ = 2 * Q := by
                have h0 : (0 : ℤ) ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ) :=
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                rw [Finset.card_erase_of_mem h0, Int.card_Icc]; omega
        have hsum_nat : ∑ c1 ∈ T1, (C2s Δ c1).card ≤ 4 * Q := by
          calc ∑ c1 ∈ T1, (C2s Δ c1).card
              ≤ ∑ _c1 ∈ T1, (2 * Q) := Finset.sum_le_sum h1
            _ = T1.card * (2 * Q) := by simp
            _ ≤ 2 * (2 * Q) := Nat.mul_le_mul_right _ hT1_card
            _ = 4 * Q := by ring
        exact_mod_cast hsum_nat
      have hT2_each : ∀ c1 ∈ T2, ((C2s Δ c1).card : ℝ) ≤
          2 * Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4) := by
        intro c1 hc1
        have hc1_mem : c1 ∈ C1s := (Finset.mem_filter.mp hc1).1
        have hc1_ne : c1 ^ 2 - Δ ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hc1).2
        let m : ℕ := (c1 ^ 2 - Δ).natAbs
        have hm_ge1 : 1 ≤ m := Int.natAbs_pos.mpr hc1_ne
        have hm_le : (m : ℝ) ≤ 3 * (Q : ℝ) ^ 2 := by
          have hc1_abs : c1.natAbs ≤ Q := by have := Finset.mem_Icc.mp hc1_mem; omega
          have hm_nat : m ≤ Q ^ 2 + Δmax := by
            have h1 : c1.natAbs ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hc1_abs 2
            have hcsq : (c1 ^ 2).natAbs = c1.natAbs ^ 2 := Int.natAbs_pow c1 2
            have htri : m ≤ (c1 ^ 2).natAbs + Δ.natAbs := Int.natAbs_sub_le (c1 ^ 2) Δ
            have hΔ_nat : Δ.natAbs ≤ Δmax := by omega
            omega
          have hQ2d_le : (Q : ℝ) ^ (2 - δ') ≤ (Q : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast (Q : ℝ) 2]
            exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by push_cast; linarith)
          calc (m : ℝ) ≤ ((Q ^ 2 + Δmax : ℕ) : ℝ) := by exact_mod_cast hm_nat
            _ = (Q : ℝ) ^ 2 + (Δmax : ℝ) := by push_cast; ring
            _ ≤ (Q : ℝ) ^ 2 + 2 * (Q : ℝ) ^ (2 - δ') := by linarith
            _ ≤ 3 * (Q : ℝ) ^ 2 := by linarith
        have hcard_le_div : (C2s Δ c1).card ≤ 2 * (Nat.divisors m).card := by
          let Dset := (Nat.divisors m).biUnion (fun d : ℕ => ({(d : ℤ), -(d : ℤ)} : Finset ℤ))
          have hsubC : C2s Δ c1 ⊆ Dset := by
            intro c2 hc2
            have hdvd : c2 ∣ (c1 ^ 2 - Δ) :=
              dvd_trans (dvd_mul_left c2 4) (Finset.mem_filter.mp hc2).2
            have hd_mem : c2.natAbs ∈ Nat.divisors m :=
              Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hdvd, by omega⟩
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
            Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4) := by
          have h1 := hCdiv m hm_ge1
          have h2 : (m : ℝ) ^ (δ' / 8) ≤ (3 * (Q : ℝ) ^ 2) ^ (δ' / 8) :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by positivity)
          have h3 : (3 * (Q : ℝ) ^ 2) ^ (δ' / 8) = (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (Q : ℝ) 2, ← Real.rpow_mul hQ_pos.le]
            congr 2; push_cast; ring
          calc ((Nat.divisors m).card : ℝ) ≤ Cdiv * (m : ℝ) ^ (δ' / 8) := h1
            _ ≤ Cdiv * (3 * (Q : ℝ) ^ 2) ^ (δ' / 8) := mul_le_mul_of_nonneg_left h2 hCdiv_pos.le
            _ = Cdiv * ((3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4)) := by rw [h3]
            _ = Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4) := by ring
        calc ((C2s Δ c1).card : ℝ) ≤ 2 * ((Nat.divisors m).card : ℝ) := by exact_mod_cast hcard_le_div
          _ ≤ 2 * (Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4)) := by gcongr
          _ = _ := by ring
      have hT2_card : (T2.card : ℝ) ≤ 3 * (Q : ℝ) := by
        have h1 : T2.card ≤ C1s.card := Finset.card_filter_le _ _
        have h2 : C1s.card = 2 * Q + 1 := by dsimp [C1s]; rw [Int.card_Icc]; omega
        calc (T2.card : ℝ) ≤ ((2 * Q + 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2.le
          _ = 2 * (Q : ℝ) + 1 := by push_cast; ring
          _ ≤ 3 * (Q : ℝ) := by linarith
      have hQ_rpow : (Q : ℝ) * (Q : ℝ) ^ (δ' / 4) = (Q : ℝ) ^ (1 + δ' / 4) := by
        nth_rw 1 [← Real.rpow_one (Q : ℝ)]; rw [← Real.rpow_add hQ_pos]
      have hT2_sum : (∑ c1 ∈ T2, (C2s Δ c1).card : ℝ) ≤
          6 * Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (1 + δ' / 4) := by
        calc (∑ c1 ∈ T2, (C2s Δ c1).card : ℝ)
            = ∑ c1 ∈ T2, ((C2s Δ c1).card : ℝ) := rfl
          _ ≤ ∑ _c1 ∈ T2, (2 * Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4)) :=
              Finset.sum_le_sum hT2_each
          _ = (T2.card : ℝ) * (2 * Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4)) := by simp
          _ ≤ (3 * (Q : ℝ)) * (2 * Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (δ' / 4)) := by gcongr
          _ = 6 * Cdiv * (3 : ℝ) ^ (δ' / 8) * ((Q : ℝ) * (Q : ℝ) ^ (δ' / 4)) := by ring
          _ = 6 * Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (1 + δ' / 4) := by rw [hQ_rpow]
      have hQ_le : (Q : ℝ) ≤ (Q : ℝ) ^ (1 + δ' / 4) := by
        nth_rw 1 [← Real.rpow_one (Q : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
      calc (∑ c1 ∈ C1s, (C2s Δ c1).card : ℝ)
          = (∑ c1 ∈ T1, (C2s Δ c1).card : ℝ) + (∑ c1 ∈ T2, (C2s Δ c1).card : ℝ) := by
              exact_mod_cast hsplit
        _ ≤ 4 * (Q : ℝ) + 6 * Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (1 + δ' / 4) :=
              add_le_add hT1_sum hT2_sum
        _ ≤ 4 * (Q : ℝ) ^ (1 + δ' / 4) +
              6 * Cdiv * (3 : ℝ) ^ (δ' / 8) * (Q : ℝ) ^ (1 + δ' / 4) := by gcongr
        _ = K_cnt * (Q : ℝ) ^ (1 + δ' / 4) := by dsimp [K_cnt]; ring
    have hJ3_vol : ∀ Δ c1 c2 : ℤ, volume (J3 Δ c1 c2) ≤ ENNReal.ofReal (4 * r3 Δ) := by
      intro Δ c1 c2
      have hr_nn : 0 ≤ r3 Δ := by dsimp [r3]; positivity
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      apply ENNReal.ofReal_le_ofReal; linarith
    have hsum_inv_Δ : ∑ Δ ∈ Δs, (1 : ℝ) / Real.sqrt (Δ : ℝ) ≤ 3 * (Q : ℝ) ^ (1 - δ' / 2) := by
      have heq : ∑ Δ ∈ Δs, (1 : ℝ) / Real.sqrt (Δ : ℝ) =
          ∑ k ∈ Finset.Icc 1 Δmax, (1 : ℝ) / Real.sqrt (k : ℝ) := by
        refine Finset.sum_nbij' (fun Δ => Δ.toNat) (fun k => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
        · intro Δ hΔ
          have h := Finset.mem_Icc.mp hΔ
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k hk
          have h := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro Δ hΔ
          have h := (Finset.mem_Icc.mp hΔ).1
          exact Int.toNat_of_nonneg (by omega)
        · intro k _
          exact Int.toNat_natCast k
        · intro Δ hΔ
          have h := (Finset.mem_Icc.mp hΔ).1
          have h1 : (Δ.toNat : ℝ) = (Δ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ Δ)
          rw [h1]
      have hsqrt_max : 2 * Real.sqrt (Δmax : ℝ) ≤ 3 * (Q : ℝ) ^ (1 - δ' / 2) := by
        have h1 : (2 * Real.sqrt (Δmax : ℝ)) ^ 2 ≤ (3 * (Q : ℝ) ^ (1 - δ' / 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
              ← Real.rpow_natCast ((Q : ℝ) ^ (1 - δ' / 2)) 2, ← Real.rpow_mul hQ_pos.le]
          have hexp : (1 - δ' / 2) * ((2 : ℕ) : ℝ) = 2 - δ' := by push_cast; ring
          rw [hexp]; linarith
        nlinarith [Real.sqrt_nonneg (Δmax : ℝ), Real.rpow_pos_of_pos hQ_pos (1 - δ' / 2)]
      rw [heq]; exact (sum_inv_sqrt_le Δmax).trans hsqrt_max
    have hinner : ∀ Δ ∈ Δs,
        volume (⋃ c1 ∈ C1s, ⋃ c2 ∈ C2s Δ c1, J3 Δ c1 c2) ≤
          ENNReal.ofReal ((8 * C * K_cnt) * (Q : ℝ) ^ (-(1 + 3 * δ' / 4)) *
            ((1 : ℝ) / Real.sqrt (Δ : ℝ))) := by
      intro Δ hΔ
      have hΔ_posR : (0 : ℝ) < (Δ : ℝ) := by
        have := (Finset.mem_Icc.mp hΔ).1; exact_mod_cast (by omega : 0 < Δ)
      have hr_nn : 0 ≤ 4 * r3 Δ := by dsimp [r3]; positivity
      have hpow : (Q : ℝ) ^ (1 + δ' / 4) * (Q : ℝ) ^ (-(2 + δ')) =
          (Q : ℝ) ^ (-(1 + 3 * δ' / 4)) := by
        rw [← Real.rpow_add hQ_pos]; congr 1; ring
      calc volume (⋃ c1 ∈ C1s, ⋃ c2 ∈ C2s Δ c1, J3 Δ c1 c2)
          ≤ ∑ c1 ∈ C1s, volume (⋃ c2 ∈ C2s Δ c1, J3 Δ c1 c2) := measure_biUnion_finset_le _ _
        _ ≤ ∑ c1 ∈ C1s, ∑ c2 ∈ C2s Δ c1, volume (J3 Δ c1 c2) :=
              Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
        _ ≤ ∑ c1 ∈ C1s, ∑ _c2 ∈ C2s Δ c1, ENNReal.ofReal (4 * r3 Δ) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hJ3_vol Δ _ _
        _ = ENNReal.ofReal ((∑ c1 ∈ C1s, (C2s Δ c1).card : ℝ) * (4 * r3 Δ)) := by
              have hterm : ∀ c1 ∈ C1s, ∑ _c2 ∈ C2s Δ c1, ENNReal.ofReal (4 * r3 Δ) =
                  ENNReal.ofReal (((C2s Δ c1).card : ℝ) * (4 * r3 Δ)) := fun c1 _ => by
                rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              rw [Finset.sum_congr rfl hterm,
                  ← ENNReal.ofReal_sum_of_nonneg (fun c1 _ => mul_nonneg (Nat.cast_nonneg _) hr_nn),
                  ← Finset.sum_mul]
        _ ≤ ENNReal.ofReal ((K_cnt * (Q : ℝ) ^ (1 + δ' / 4)) * (4 * r3 Δ)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcount_Δ Δ hΔ) hr_nn)
        _ = ENNReal.ofReal ((8 * C * K_cnt) * (Q : ℝ) ^ (-(1 + 3 * δ' / 4)) *
              ((1 : ℝ) / Real.sqrt (Δ : ℝ))) := by
              congr 1
              calc (K_cnt * (Q : ℝ) ^ (1 + δ' / 4)) * (4 * r3 Δ)
                  = 8 * C * K_cnt * ((Q : ℝ) ^ (1 + δ' / 4) * (Q : ℝ) ^ (-(2 + δ'))) *
                      ((1 : ℝ) / Real.sqrt (Δ : ℝ)) := by dsimp [r3, η]; ring
                _ = _ := by rw [hpow]
    calc volume S3
        ≤ volume (⋃ Δ ∈ Δs, ⋃ c1 ∈ C1s, ⋃ c2 ∈ C2s Δ c1, J3 Δ c1 c2) := measure_mono hsub3
      _ ≤ ∑ Δ ∈ Δs, volume (⋃ c1 ∈ C1s, ⋃ c2 ∈ C2s Δ c1, J3 Δ c1 c2) :=
            measure_biUnion_finset_le _ _
      _ ≤ ∑ Δ ∈ Δs, ENNReal.ofReal ((8 * C * K_cnt) * (Q : ℝ) ^ (-(1 + 3 * δ' / 4)) *
            ((1 : ℝ) / Real.sqrt (Δ : ℝ))) := Finset.sum_le_sum hinner
      _ = ENNReal.ofReal ((8 * C * K_cnt) * (Q : ℝ) ^ (-(1 + 3 * δ' / 4)) *
            ∑ Δ ∈ Δs, (1 : ℝ) / Real.sqrt (Δ : ℝ)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((8 * C * K_cnt) * (Q : ℝ) ^ (-(1 + 3 * δ' / 4)) *
            (3 * (Q : ℝ) ^ (1 - δ' / 2))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_inv_Δ (by positivity))
      _ ≤ ENNReal.ofReal (C3 * (Q : ℝ) ^ (-γ)) := by
            apply ENNReal.ofReal_le_ofReal
            have hpow : (Q : ℝ) ^ (-(1 + 3 * δ' / 4)) * (Q : ℝ) ^ (1 - δ' / 2) =
                (Q : ℝ) ^ (-(5 * δ' / 4)) := by
              rw [← Real.rpow_add hQ_pos]; congr 1; ring
            have hle : (Q : ℝ) ^ (-(5 * δ' / 4)) ≤ (Q : ℝ) ^ (-γ) :=
              Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [γ]; linarith)
            calc (8 * C * K_cnt) * (Q : ℝ) ^ (-(1 + 3 * δ' / 4)) * (3 * (Q : ℝ) ^ (1 - δ' / 2))
                = C3 * ((Q : ℝ) ^ (-(1 + 3 * δ' / 4)) * (Q : ℝ) ^ (1 - δ' / 2)) := by
                    dsimp [C3]; ring
              _ = C3 * (Q : ℝ) ^ (-(5 * δ' / 4)) := by rw [hpow]
              _ ≤ C3 * (Q : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_left hle (by positivity)
  -- Combine all 4 bounds
  calc volume {x ∈ Set.Icc a b | ∃ R ∈ (boundedPolys 2 Q).erase 0,
          |evalR R x| ≤ C * (Q : ℝ) ^ (-(2 + δ))}
      ≤ volume (S0 ∪ (S1 ∪ (S2 ∪ S3))) := measure_mono hpart
    _ ≤ volume S0 + (volume S1 + (volume S2 + volume S3)) := by
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (C0' * (Q : ℝ) ^ (-γ)) + (ENNReal.ofReal (C1 * (Q : ℝ) ^ (-γ)) +
          (ENNReal.ofReal (C2 * (Q : ℝ) ^ (-γ)) + ENNReal.ofReal (C3 * (Q : ℝ) ^ (-γ)))) := by
        gcongr
    _ = ENNReal.ofReal (C' * (Q : ℝ) ^ (-γ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C']; ring

/-! ### 2. Unconditional cubic tiny-derivative power-law bound -/

/-- **Unconditional cubic well-separated tiny-derivative power-law bound**:
using `SprindzukClusterClosure.derivative_mem_boundedPolys_and_small_eval_deg_three` and
`measure_sprindzuk_deg_two_pow` at height `3 * Q`. -/
theorem measure_deg_three_tiny_deriv_pow {a b δ : ℝ}
    (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) (hδ : 0 < δ) :
    ∃ (γ C' : ℝ) (Q₀ : ℕ), 0 < γ ∧ 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
        P.natDegree = 3 ∧
        ∃ α : Fin 3 → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (∀ j : Fin 3, j ≠ 0 → 4 * ‖(x : ℂ) - α 0‖ ≤ ‖α 0 - α j‖) ∧
          ‖Polynomial.eval (α 0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ <
            (Q : ℝ) ^ (-(2 + δ))} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-γ)) := by
  let C : ℝ := (16 / 3 : ℝ) * (3 : ℝ) ^ (2 + δ)
  have hC_pos : 0 < C := by positivity
  obtain ⟨γ, C', Q₀, hγ_pos, hC'_pos, hQ₀⟩ :=
    measure_sprindzuk_deg_two_pow ha hb hC_pos hδ
  refine ⟨γ, C', max 1 Q₀, hγ_pos, hC'_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 3 Q).erase 0,
      P.natDegree = 3 ∧
      ∃ α : Fin 3 → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        (∀ j : Fin 3, j ≠ 0 → 4 * ‖(x : ℂ) - α 0‖ ≤ ‖α 0 - α j‖) ∧
        ‖Polynomial.eval (α 0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ <
          (Q : ℝ) ^ (-(2 + δ))} ⊆
      {x ∈ Set.Icc a b | ∃ R ∈ (boundedPolys 2 (3 * Q)).erase 0,
        |evalR R x| ≤ C * ((3 * Q : ℕ) : ℝ) ^ (-(2 + δ))} := by
    intro x ⟨hx, P, hP, hdeg, α, hfac, hord, hsep, hsmall⟩
    obtain ⟨hd_mem, hd_ev⟩ :=
      derivative_mem_boundedPolys_and_small_eval_deg_three hP hdeg hfac hord hsep hsmall
    refine ⟨hx, Polynomial.derivative P, hd_mem, hd_ev.trans_eq ?_⟩
    dsimp [C]; push_cast
    rw [Real.mul_rpow (by norm_num) hQ_pos.le]
    have hc : (3 : ℝ) ^ (2 + δ) * (3 : ℝ) ^ (-(2 + δ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    calc (16 / 3 : ℝ) * (Q : ℝ) ^ (-(2 + δ))
        = (16 / 3 : ℝ) * ((3 : ℝ) ^ (2 + δ) * (3 : ℝ) ^ (-(2 + δ))) * (Q : ℝ) ^ (-(2 + δ)) := by
            rw [hc]; ring
      _ = (16 / 3 : ℝ) * (3 : ℝ) ^ (2 + δ) * ((3 : ℝ) ^ (-(2 + δ)) * (Q : ℝ) ^ (-(2 + δ))) := by
            ring
  refine (measure_mono hsub).trans ((hQ₀ (3 * Q) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_))
  apply mul_le_mul_of_nonneg_left _ hC'_pos.le
  exact Real.rpow_le_rpow_of_nonpos hQ_pos (by push_cast; linarith) (by linarith)

/-! ### 3. Ordered-root bridge into `SprindzukPrimIrred` for all `n ≥ 3` -/

/-- **Unconditional ordered-root wrapper for all `n ≥ 3`**: combines
`SprindzukNondeg.measure_prim_irred_nondeg_all_n_pow` and
`SprindzukClusterClosure.measure_prim_irred_near_mult_of_tight_cluster` directly via
`SprindzukRootClusters.exists_ordered_roots_of_natDegree_eq` and
`SprindzukInessential.norm_deriv_at_closest_root_lt_two_m0`. Reduces the entire primitive
irreducible exact-degree `n ≥ 3` power-law bound on `[a, b] ⊆ [-1/2, 1/2]` to the single ordered
tight-cluster hypothesis `‖P'(α 0)‖ < Q ^ (-ε₁) ∧ ‖P'(α 0)‖ * ‖α 0 - α 1‖ < Q ^ (-(2 - γ))`. -/
theorem measure_prim_irred_all_n_of_tight_cluster (n : ℕ) (hn : 3 ≤ n)
    {a b Cε m₀ ε₁ γ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (htight : ∃ (δt Ct : ℝ) (Qt : ℕ), 0 < δt ∧ 0 < Ct ∧ ∀ Q : ℕ, Qt ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          ‖Polynomial.eval (α ⟨0, by omega⟩)
              (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁) ∧
          ‖Polynomial.eval (α ⟨0, by omega⟩)
              (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
            ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖ < (Q : ℝ) ^ (-(2 - γ))} ≤
        ENNReal.ofReal (Ct * (Q : ℝ) ^ (-δt))) :
    ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
  obtain ⟨δ₁, C₁, Q₁, hδ₁, hC₁, hQ₁⟩ :=
    measure_prim_irred_nondeg_all_n_pow n hn ha hb hCε hm₀ hε₁ hε₁_lt
  obtain ⟨δ₂, C₂, Q₂, hδ₂, hC₂, hQ₂⟩ :=
    measure_prim_irred_near_mult_of_tight_cluster n hn ha hb hCε hε₁ hγ_pos hγ_le htight
  obtain ⟨Q_m0, hQ_m0⟩ :=
    norm_deriv_at_closest_root_lt_two_m0 n (by omega) hCε hm₀
  let δ : ℝ := min δ₁ δ₂
  let C : ℝ := C₁ + C₂
  refine ⟨δ, C, max 1 (max Q_m0 (max Q₁ Q₂)), lt_min hδ₁ hδ₂, add_pos hC₁ hC₂, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_m : Q_m0 ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_1 : Q₁ ≤ Q := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
  have hQ_2 : Q₂ ≤ Q := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  let S₁ := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
    ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
      (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
      ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀ ∧
      ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)}
  let S₂ := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
    ∃ α : Fin n → ℂ,
      P.map (Int.castRingHom ℂ) =
        Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
      (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
      ‖Polynomial.eval (α ⟨0, by omega⟩)
          (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁)}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ⊆ S₁ ∪ S₂ := by
    intro x ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx⟩
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨ha.trans hx.1, hx.2.trans hb⟩
    obtain ⟨α, hfac, hord, hev_eq, hder_eq, htri⟩ :=
      exists_ordered_roots_of_natDegree_eq (by omega : 1 ≤ n) hdeg x
    let i0 : Fin n := ⟨0, by omega⟩
    have hα0_root : Polynomial.aeval (α i0) P = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      change Polynomial.eval (α i0) (P.map (Int.castRingHom ℂ)) = 0
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp))
    have hder_aeval : ‖Polynomial.aeval (α i0) (Polynomial.derivative P)‖ =
        ‖Polynomial.eval (α i0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.derivative_map]
      rfl
    -- Sprindžuk inequality for the ordered closest root `α i0`
    have hspr : ‖(x : ℂ) - α i0‖ * ‖Polynomial.aeval (α i0) (Polynomial.derivative P)‖ ≤
        (2 : ℝ) ^ (n - 1) * |evalR P x| := by
      rw [hder_aeval, hder_eq, hev_eq]
      have hcard : (Finset.univ.erase i0).card = n - 1 := by simp [Finset.card_erase_of_mem]
      have hprod_le : ∏ j ∈ Finset.univ.erase i0, ‖α i0 - α j‖ ≤
          (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i0, ‖(x : ℂ) - α j‖ := by
        calc ∏ j ∈ Finset.univ.erase i0, ‖α i0 - α j‖
            ≤ ∏ j ∈ Finset.univ.erase i0, (2 * ‖(x : ℂ) - α j‖) := by
              gcongr with j hj
              exact (htri j (Finset.mem_erase.mp hj).1).1
          _ = (∏ _j ∈ Finset.univ.erase i0, (2 : ℝ)) * ∏ j ∈ Finset.univ.erase i0, ‖(x : ℂ) - α j‖ :=
              Finset.prod_mul_distrib
          _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i0, ‖(x : ℂ) - α j‖ := by
              rw [Finset.prod_const, hcard]
      have hprod_split : ∏ j : Fin n, ‖(x : ℂ) - α j‖ =
          ‖(x : ℂ) - α i0‖ * ∏ j ∈ Finset.univ.erase i0, ‖(x : ℂ) - α j‖ :=
        (Finset.mul_prod_erase Finset.univ (fun j => ‖(x : ℂ) - α j‖) (Finset.mem_univ i0)).symm
      rw [hprod_split]
      calc ‖(x : ℂ) - α i0‖ * (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase i0, ‖α i0 - α j‖)
          ≤ ‖(x : ℂ) - α i0‖ * (|(P.leadingCoeff : ℝ)| *
              ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i0, ‖(x : ℂ) - α j‖)) := by gcongr
        _ = (2 : ℝ) ^ (n - 1) * (|(P.leadingCoeff : ℝ)| *
              (‖(x : ℂ) - α i0‖ * ∏ j ∈ Finset.univ.erase i0, ‖(x : ℂ) - α j‖)) := by ring
    by_cases hge : (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.eval (α i0)
        (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖
    · left
      have hge' : (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval (α i0) (Polynomial.derivative P)‖ := by
        rwa [hder_aeval]
      have hlt : ‖Polynomial.aeval (α i0) (Polynomial.derivative P)‖ < 2 * m₀ :=
        hQ_m0 Q hQ_m hP hx_abs hPx hPdx hspr
      have hdist : ‖(x : ℂ) - α i0‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁) := by
        have hq_pos : 0 < (Q : ℝ) ^ (-ε₁) := Real.rpow_pos_of_pos hQ_pos _
        have hmul : ‖(x : ℂ) - α i0‖ * (Q : ℝ) ^ (-ε₁) ≤
            (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹ ^ n := by
          calc ‖(x : ℂ) - α i0‖ * (Q : ℝ) ^ (-ε₁)
              ≤ ‖(x : ℂ) - α i0‖ * ‖Polynomial.aeval (α i0) (Polynomial.derivative P)‖ :=
                mul_le_mul_of_nonneg_left hge' (norm_nonneg _)
            _ ≤ (2 : ℝ) ^ (n - 1) * |evalR P x| := hspr
            _ ≤ (2 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ)⁻¹ ^ n) := by gcongr
            _ = (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹ ^ n := by ring
        have hrpow : (Q : ℝ)⁻¹ ^ n / (Q : ℝ) ^ (-ε₁) = (Q : ℝ) ^ (-(n : ℝ) + ε₁) := by
          rw [inv_pow, ← Real.rpow_natCast (Q : ℝ) n, ← Real.rpow_neg hQ_pos.le,
              ← Real.rpow_sub hQ_pos]; congr 1; ring
        have hdiv := (le_div_iff₀ hq_pos).mpr hmul
        rwa [mul_div_assoc, hrpow] at hdiv
      exact ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α i0, hα0_root, hge', hlt, hdist⟩
    · right
      exact ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α, hfac, hord, lt_of_not_ge hge⟩
  have h1 : volume S₁ ≤ ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ)) :=
    (hQ₁ Q hQ_1).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_left δ₁ δ₂])) hC₁.le)
  have h2 : volume S₂ ≤ ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ)) :=
    (hQ₂ Q hQ_2).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_right δ₁ δ₂])) hC₂.le)
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
      ≤ volume (S₁ ∪ S₂) := measure_mono hsub
    _ ≤ volume S₁ + volume S₂ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ)) + ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C]; ring

end ExactOrderAlgebraic.Beresnevich
