import ExactOrderAlgebraic.Beresnevich.VerySmallDeriv
import Mathlib.Tactic

/-!
# Very Small Derivative Measure Bound (General Infrastructure & Unconditional `n = 2`)

This module proves:
1. `measure_very_small_deriv_deg_zero`: for all `n ≥ 1`, the degree-0 part of the
   very-small-derivative set is empty (hence measure `0`) for sufficiently large `Q`.
2. `measure_very_small_deriv_deg_one`: for all `n ≥ 2`, the degree-1 part has measure
   `O_{a,b,m₀,Cε}(Q^{-n}) → 0` as `Q → ∞`.
3. `measure_very_small_deriv_two_full`: the **complete, unconditional** very-small-derivative
   measure bound `hvsd` for `n = 2` (removing the `Irreducible` and `natDegree = 2` restrictions
   from `VerySmallDeriv.measure_very_small_deriv_le_two`).

Note on `n ≥ 3`: the general `n ≥ 3` bound (`hvsd` for all `P ∈ (boundedPolys n Q).erase 0`
without restriction) is the remaining open component needed to instantiate
`beresnevich_regular_system_of_very_small_deriv` and `corollary_2_3_of_very_small_deriv`
for `n ≥ 3`.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Degree-0 and degree-1 cases (all `n ≥ 2`) -/

/-- For any `n ≥ 1` and `Cε > 0`, once `Q > Cε`, no nonzero constant polynomial satisfies
`|P(x)| ≤ Cε * Q⁻¹ ^ n`. -/
lemma measure_very_small_deriv_deg_zero (n : ℕ) (hn : 1 ≤ n)
    {a b Cε m₀ : ℝ} (hCε : 0 < Cε) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.natDegree = 0 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} = 0 := by
  refine ⟨max 1 (Nat.ceil Cε + 1), fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ_gt_Cε : Cε < (Q : ℝ) := by
    have h1 : Nat.ceil Cε + 1 ≤ Q := (le_max_right _ _).trans hQ
    have h2 : Cε ≤ (Nat.ceil Cε : ℝ) := Nat.le_ceil Cε
    have h3 : (Nat.ceil Cε : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast h1
    linarith
  have hlt1 : Cε * (Q : ℝ)⁻¹ ^ n < 1 := by
    have hpow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ := by
      have : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      simpa using pow_le_pow_of_le_one (by positivity) this hn
    calc Cε * (Q : ℝ)⁻¹ ^ n ≤ Cε * (Q : ℝ)⁻¹ := by gcongr
      _ < (Q : ℝ) * (Q : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hQ_pos.ne'
  have hemp : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.natDegree = 0 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ P hPmem hdeg hPx _
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPmem).1
    have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0_ne : P.coeff 0 ≠ 0 := fun h0 => hP0 (by rw [hP_eq, h0, map_zero])
    have hge1 : (1 : ℝ) ≤ |evalR P x| := by
      have hev : evalR P x = (P.coeff 0 : ℝ) := by
        rw [hP_eq, evalR, Polynomial.map_C, Polynomial.eval_C]; simp
      rw [hev]
      exact_mod_cast Int.one_le_abs hc0_ne
    linarith
  rw [hemp, measure_empty]

/-- For any `n ≥ 2`, `a < b`, `Cε > 0`, `m₀ > 0`, and any `η > 0`, the measure of
`{x ∈ [a, b] | ∃ P ∈ (boundedPolys n Q).erase 0, deg P = 1 ∧ |P(x)| ≤ Cε Q^{-n} ∧ |P'(x)| < m₀}`
is at most `η` for all sufficiently large `Q`. -/
lemma measure_very_small_deriv_deg_one (n : ℕ) (hn : 2 ≤ n)
    {a b Cε m₀ η : ℝ} (_hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.natDegree = 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
        ≤ ENNReal.ofReal η := by
  let X : ℝ := max |a| |b|
  have hX_nn : 0 ≤ X := le_max_of_le_left (abs_nonneg a)
  let M₁ : ℕ := ⌈m₀⌉₊
  let M₀ : ℕ := ⌈1 + m₀ * X⌉₊
  let S : Finset ℤ[X] :=
    ((Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ)).erase 0).biUnion fun a₁ =>
      (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).image fun a₀ =>
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
  let Q₁ : ℕ := max 1 (Nat.ceil Cε + 1)
  let Q₂ : ℕ := Nat.ceil (2 * Cε * (S.card : ℝ) / η) + 1
  refine ⟨max Q₁ Q₂, fun Q hQ => ?_⟩
  have hQ_ge_Q₁ : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_Q₂ : Q₂ ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ_ge_Q₁
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hε_le1 : Cε * (Q : ℝ)⁻¹ ^ n ≤ 1 := by
    have hQ_gt_Cε : Cε < (Q : ℝ) := by
      have h1 : Nat.ceil Cε + 1 ≤ Q := (le_max_right _ _).trans hQ_ge_Q₁
      linarith [Nat.le_ceil Cε, show (Nat.ceil Cε : ℝ) + 1 ≤ (Q : ℝ) by exact_mod_cast h1]
    have hpow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ := by
      have : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      simpa using pow_le_pow_of_le_one (by positivity) this (by omega : 1 ≤ n)
    calc Cε * (Q : ℝ)⁻¹ ^ n ≤ Cε * (Q : ℝ)⁻¹ := by gcongr
      _ ≤ (Q : ℝ) * (Q : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hQ_pos.ne'
  let ε : ℝ := Cε * (Q : ℝ)⁻¹ ^ n
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.natDegree = 1 ∧ |evalR P x| ≤ ε ∧ |derivR P x| < m₀} ⊆
      ⋃ P ∈ S, {x ∈ Set.Icc a b | |evalR P x| ≤ ε} := by
    intro x ⟨hx, P, hPmem, hdeg, hPx, hPdx⟩
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPmem).1
    have hP_eq : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
      ext j
      match j with
      | 0 => simp
      | 1 =>
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
      | k + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one (by omega),
          mul_zero, zero_add, Polynomial.coeff_C_of_ne_zero (by omega)]
    have ha1_ne : P.coeff 1 ≠ 0 := by
      rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hderiv_eq : derivR P x = (P.coeff 1 : ℝ) := by
      have hd : Polynomial.derivative P = Polynomial.C (P.coeff 1) := by
        conv_lhs => rw [hP_eq]
        simp
      rw [derivR, hd]; simp
    have hP_eval : evalR P x = (P.coeff 1 : ℝ) * x + (P.coeff 0 : ℝ) := by
      conv_lhs => rw [evalR, hP_eq]
      simp
    have ha1_bd : |(P.coeff 1 : ℝ)| ≤ (M₁ : ℝ) := by
      rw [hderiv_eq] at hPdx
      exact hPdx.le.trans (Nat.le_ceil m₀)
    have ha1_mem : P.coeff 1 ∈ (Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ)).erase 0 := by
      refine Finset.mem_erase.mpr ⟨ha1_ne, Finset.mem_Icc.mpr ?_⟩
      have h : -(M₁ : ℝ) ≤ (P.coeff 1 : ℝ) ∧ (P.coeff 1 : ℝ) ≤ (M₁ : ℝ) := abs_le.mp ha1_bd
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hx_abs : |x| ≤ X := by
      rw [abs_le]
      have ha : |a| ≤ X := le_max_left _ _
      have hb : |b| ≤ X := le_max_right _ _
      exact ⟨by linarith [(abs_le.mp ha).1, hx.1], by linarith [(abs_le.mp hb).2, hx.2]⟩
    have ha0_bd : |(P.coeff 0 : ℝ)| ≤ (M₀ : ℝ) := by
      have h0 : (P.coeff 0 : ℝ) = evalR P x - (P.coeff 1 : ℝ) * x := by linarith
      rw [h0]
      have h1 : |evalR P x - (P.coeff 1 : ℝ) * x| ≤ |evalR P x| + |(P.coeff 1 : ℝ)| * |x| := by
        simpa [abs_mul] using abs_sub (evalR P x) ((P.coeff 1 : ℝ) * x)
      have h2 : |(P.coeff 1 : ℝ)| * |x| ≤ m₀ * X := by
        rw [hderiv_eq] at hPdx
        exact mul_le_mul hPdx.le hx_abs (abs_nonneg _) hm₀.le
      exact (h1.trans (add_le_add (hPx.trans hε_le1) h2)).trans (Nat.le_ceil _)
    have ha0_mem : P.coeff 0 ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) := by
      have h : -(M₀ : ℝ) ≤ (P.coeff 0 : ℝ) ∧ (P.coeff 0 : ℝ) ≤ (M₀ : ℝ) := abs_le.mp ha0_bd
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hP_in_S : P ∈ S := by
      refine Finset.mem_biUnion.mpr ⟨P.coeff 1, ha1_mem, ?_⟩
      exact Finset.mem_image.mpr ⟨P.coeff 0, ha0_mem, hP_eq.symm⟩
    exact Set.mem_biUnion hP_in_S ⟨hx, hPx⟩
  have hmeas_each : ∀ P ∈ S, volume {x ∈ Set.Icc a b | |evalR P x| ≤ ε} ≤ ENNReal.ofReal (2 * ε) := by
    intro P hP
    rcases Finset.mem_biUnion.mp hP with ⟨a₁, ha1, hPimg⟩
    rcases Finset.mem_image.mp hPimg with ⟨a₀, _, rfl⟩
    have ha1_ne : a₁ ≠ 0 := (Finset.mem_erase.mp ha1).1
    have ha1R_ge1 : (1 : ℝ) ≤ |(a₁ : ℝ)| := by exact_mod_cast Int.one_le_abs ha1_ne
    have ha1R_pos : 0 < |(a₁ : ℝ)| := by linarith
    let r : ℝ := -(a₀ : ℝ) / (a₁ : ℝ)
    let δ : ℝ := ε / |(a₁ : ℝ)|
    have hsub' : {x ∈ Set.Icc a b | |evalR (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) x| ≤ ε} ⊆
        Set.Icc (r - δ) (r + δ) := by
      intro x ⟨_, hPx⟩
      have hev : evalR (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) x = (a₁ : ℝ) * (x - r) := by
        have ha1R_ne : (a₁ : ℝ) ≠ 0 := by exact_mod_cast ha1_ne
        dsimp [evalR, r]; simp; field_simp [ha1R_ne]; ring
      rw [hev, abs_mul] at hPx
      have hdx : |x - r| ≤ δ := (le_div_iff₀' ha1R_pos).mpr hPx
      exact abs_sub_le_iff.mp hdx |> fun h => ⟨by linarith, by linarith⟩
    calc volume {x ∈ Set.Icc a b | |evalR (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) x| ≤ ε}
        ≤ volume (Set.Icc (r - δ) (r + δ)) := measure_mono hsub'
      _ = ENNReal.ofReal (2 * δ) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ ENNReal.ofReal (2 * ε) := by
          apply ENNReal.ofReal_le_ofReal
          have : δ ≤ ε := div_le_self hε_pos.le ha1R_ge1
          linarith
  have hQ_large : 2 * Cε * (S.card : ℝ) / η ≤ (Q : ℝ) := by
    have h1 : Nat.ceil (2 * Cε * (S.card : ℝ) / η) ≤ Q := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hfinal : (S.card : ℝ) * (2 * ε) ≤ η := by
    have hpow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ := by
      have : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      simpa using pow_le_pow_of_le_one (by positivity) this (by omega : 1 ≤ n)
    calc (S.card : ℝ) * (2 * ε)
        = (2 * Cε * (S.card : ℝ)) * (Q : ℝ)⁻¹ ^ n := by dsimp [ε]; ring
      _ ≤ (2 * Cε * (S.card : ℝ)) * (Q : ℝ)⁻¹ := by gcongr
      _ = (2 * Cε * (S.card : ℝ)) / (Q : ℝ) := div_eq_mul_inv _ _
      _ ≤ η := by
          rw [div_le_iff₀ hQ_pos]
          have := (div_le_iff₀ hη).mp hQ_large
          linarith
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.natDegree = 1 ∧ |evalR P x| ≤ ε ∧ |derivR P x| < m₀}
      ≤ ∑ P ∈ S, volume {x ∈ Set.Icc a b | |evalR P x| ≤ ε} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le S _)
    _ ≤ ∑ _P ∈ S, ENNReal.ofReal (2 * ε) := Finset.sum_le_sum hmeas_each
    _ = ENNReal.ofReal ((S.card : ℝ) * (2 * ε)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hfinal

/-! ### 2. Unconditional `n = 2` very-small-derivative bound (all polynomials) -/

/-- For `n = 2`, the degree-2 polynomials with discriminant `Δ = 0` satisfy `P = c (q x - s)^2`
with `1 ≤ q ≤ √Q`, so the union of `{x ∈ [a, b] | |P(x)| ≤ Cε Q⁻²}` has measure
`O_{a,b,Cε}(Q^{-1/2}) → 0`. -/
private lemma measure_very_small_deriv_two_disc_zero
    {a b Cε η : ℝ} (hab : a < b) (hCε : 0 < Cε) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
        P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0 ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2}
        ≤ ENNReal.ofReal η := by
  have hba_nn : 0 ≤ b - a := (sub_pos.mpr hab).le
  let K : ℝ := 2 * Real.sqrt Cε * (b - a + 5)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let Q₁ : ℕ := max 1 (Nat.ceil Cε + 1)
  let Q₂ : ℕ := Nat.ceil ((K / η) ^ 2) + 1
  refine ⟨max Q₁ Q₂, fun Q hQ => ?_⟩
  have hQ_ge_Q₁ : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_Q₂ : Q₂ ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ_ge_Q₁
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hε_le1 : Cε * (Q : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have hQ_gt_Cε : Cε < (Q : ℝ) := by
      have h1 : Nat.ceil Cε + 1 ≤ Q := (le_max_right _ _).trans hQ_ge_Q₁
      linarith [Nat.le_ceil Cε, show (Nat.ceil Cε : ℝ) + 1 ≤ (Q : ℝ) by exact_mod_cast h1]
    have hpow : (Q : ℝ)⁻¹ ^ 2 ≤ (Q : ℝ)⁻¹ := by
      have : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      simpa using pow_le_pow_of_le_one (by positivity) this (by norm_num : 1 ≤ 2)
    calc Cε * (Q : ℝ)⁻¹ ^ 2 ≤ Cε * (Q : ℝ)⁻¹ := by gcongr
      _ ≤ (Q : ℝ) * (Q : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hQ_pos.ne'
  let Mq : ℕ := Nat.sqrt Q
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
      P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0 ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2} ⊆
      ⋃ q ∈ Finset.Icc 1 Mq,
        ⋃ s ∈ Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉,
          Set.Icc ((s : ℝ) / (q : ℝ) - Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
            ((s : ℝ) / (q : ℝ) + Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) := by
    intro x ⟨hx, P, hPmem, hdeg, hΔ0, hPx⟩
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPmem).1
    have hPbd : P ∈ boundedPolys 2 Q := (Finset.mem_erase.mp hPmem).2
    have ha2_ne : P.coeff 2 ≠ 0 := by
      rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have ha2_leQ : (P.coeff 2).natAbs ≤ Q := (polyHeight_le_iff P Q).mp (mem_boundedPolys_iff.mp hPbd).2 2
    -- Factor out content of `P` to get primitive `P₀` with `Δ(P₀) = 0`, hence `|a_2(P₀)| = q^2`.
    let c₀ : ℤ := P.content
    let P₀ : ℤ[X] := P.primPart
    have hP_eq : P = Polynomial.C c₀ * P₀ := Polynomial.eq_C_content_mul_primPart P
    have hc0_ne : c₀ ≠ 0 := fun h0 => hP0 (by rw [hP_eq, h0, map_zero, zero_mul])
    have hP₀_prim : P₀.IsPrimitive := Polynomial.isPrimitive_primPart P
    have hP₀_coeff : ∀ j, P.coeff j = c₀ * P₀.coeff j := fun j => by
      rw [hP_eq, Polynomial.coeff_C_mul]
    have hΔ₀ : P₀.coeff 1 ^ 2 - 4 * P₀.coeff 2 * P₀.coeff 0 = 0 := by
      have : c₀ ^ 2 * (P₀.coeff 1 ^ 2 - 4 * P₀.coeff 2 * P₀.coeff 0) = 0 := by
        rw [hP₀_coeff 1, hP₀_coeff 2, hP₀_coeff 0] at hΔ0
        linarith
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hc0_ne)
    have hA_ne : P₀.coeff 2 ≠ 0 := fun h0 => ha2_ne (by rw [hP₀_coeff 2, h0, mul_zero])
    -- From `b^2 = 4 a d`, `b = 2 k`, `k^2 = a d`, and `gcd(|a|, |d|) = 1` (by primitivity).
    have hb_even : 2 ∣ P₀.coeff 1 := by
      have hsq : 2 ∣ P₀.coeff 1 ^ 2 := ⟨2 * P₀.coeff 2 * P₀.coeff 0, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow hsq
    rcases hb_even with ⟨k, hk⟩
    have hk_eq : k ^ 2 = P₀.coeff 2 * P₀.coeff 0 := by
      rw [hk] at hΔ₀; linarith
    have hcop_ad : Nat.Coprime (P₀.coeff 2).natAbs (P₀.coeff 0).natAbs := by
      by_contra hncop
      obtain ⟨p, hp_prime, hpdvd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd _ _ ≠ 1 from hncop)
      have hpa' : (p : ℤ) ∣ P₀.coeff 2 := Int.natCast_dvd.mpr (hpdvd.trans (Nat.gcd_dvd_left _ _))
      have hpd' : (p : ℤ) ∣ P₀.coeff 0 := Int.natCast_dvd.mpr (hpdvd.trans (Nat.gcd_dvd_right _ _))
      have hpk_sq : (p : ℤ) ∣ k ^ 2 := by rw [hk_eq]; exact dvd_mul_of_dvd_left hpa' _
      have hpk : (p : ℤ) ∣ k := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).dvd_of_dvd_pow hpk_sq
      have hpb : (p : ℤ) ∣ P₀.coeff 1 := by rw [hk]; exact dvd_mul_of_dvd_right hpk 2
      have hC_dvd : Polynomial.C (p : ℤ) ∣ P₀ := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro j
        match j with
        | 0 => exact hpd'
        | 1 => exact hpb
        | 2 => exact hpa'
        | m + 3 =>
          have hP₀_deg : P₀.natDegree = 2 := by
            have h1 := congr_arg Polynomial.natDegree hP_eq
            have hP₀_ne : P₀ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hP_eq; exact hP0 hP_eq
            rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc0_ne) hP₀_ne,
              Polynomial.natDegree_C, zero_add, hdeg] at h1
            exact h1.symm
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact dvd_zero _
      have hunit : IsUnit (p : ℤ) :=
        Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP₀_prim (p : ℤ) hC_dvd
      have hp1 : p = 1 := by
        have := Int.isUnit_iff.mp hunit
        omega
      exact hp_prime.ne_one hp1
    have hprod_nat : k.natAbs ^ 2 = (P₀.coeff 2).natAbs * (P₀.coeff 0).natAbs := by
      have := congr_arg Int.natAbs hk_eq
      rwa [Int.natAbs_pow, Int.natAbs_mul] at this
    obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, (P₀.coeff 2).natAbs = q ^ 2 := by
      have ha_pos : 0 < (P₀.coeff 2).natAbs := Int.natAbs_pos.mpr hA_ne
      refine ⟨Nat.sqrt (P₀.coeff 2).natAbs, ?_⟩
      -- By coprimality, every prime dividing `a` has even valuation in `a * d = k^2`, hence in `a`.
      have hfac_eq : ∀ p : ℕ, p.Prime → Even ((P₀.coeff 2).natAbs.factorization p) := by
        intro p hp
        by_cases hpa : p ∣ (P₀.coeff 2).natAbs
        · have hpd : ¬ p ∣ (P₀.coeff 0).natAbs := fun hpd =>
            hp.not_dvd_one (hcop_ad ▸ Nat.dvd_gcd hpa hpd)
          have hvd : (P₀.coeff 0).natAbs.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hpd
          have hv : (k.natAbs ^ 2).factorization p =
              (P₀.coeff 2).natAbs.factorization p + (P₀.coeff 0).natAbs.factorization p := by
            have hd0 : (P₀.coeff 0).natAbs ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hprod_nat
              have hcop0 := hcop_ad; rw [h0, Nat.coprime_zero_right] at hcop0
              -- wait: if d = 0, then a = 1 = 1^2 anyway!
              exact absurd h0 (by
                intro h; rw [h, Nat.coprime_zero_right] at hcop_ad
                rw [hcop_ad] at hpa; exact hp.not_dvd_one hpa)
            rw [hprod_nat, Nat.factorization_mul ha_pos.ne' hd0, Finsupp.add_apply]
          rw [hvd, add_zero, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
          exact ⟨k.natAbs.factorization p, by omega⟩
        · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact ⟨0, rfl⟩
      have hsq : IsSquare (P₀.coeff 2).natAbs := by
        have hprod_eq : (P₀.coeff 2).natAbs =
            ∏ p ∈ (P₀.coeff 2).natAbs.primeFactors, p ^ ((P₀.coeff 2).natAbs.factorization p) := by
          rw [← Nat.support_factorization]
          exact (Nat.prod_factorization_pow_eq_self ha_pos.ne').symm
        let q0 : ℕ := ∏ p ∈ (P₀.coeff 2).natAbs.primeFactors, p ^ ((P₀.coeff 2).natAbs.factorization p / 2)
        refine ⟨q0, ?_⟩
        rw [hprod_eq, show q0 * q0 = q0 ^ 2 by ring, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [← pow_mul]
        congr 1
        rcases hfac_eq p (Nat.prime_of_mem_primeFactors hp) with ⟨m, hm⟩
        omega
      rcases hsq with ⟨q0, hq0⟩
      rw [hq0, Nat.sqrt_eq, sq]
    have hq_ge1 : 1 ≤ q := by
      have hpos : 0 < (P₀.coeff 2).natAbs := Int.natAbs_pos.mpr hA_ne
      by_contra h0; push Not at h0
      interval_cases q; simp at hq_eq; omega
    have hq_le_Mq : q ≤ Mq := by
      apply Nat.le_sqrt.mpr
      calc q * q = q ^ 2 := (sq q).symm
        _ = (P₀.coeff 2).natAbs := hq_eq.symm
        _ ≤ c₀.natAbs * (P₀.coeff 2).natAbs :=
            Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc0_ne)
        _ = (P.coeff 2).natAbs := by rw [hP₀_coeff 2, Int.natAbs_mul]
        _ ≤ Q := ha2_leQ
    -- Since `q^2 | k^2`, we have `q | k`, so `k = q * s` for some `s : ℤ`.
    have hq_dvd_k : (q : ℤ) ∣ k := by
      have h1 : q ^ 2 ∣ k.natAbs ^ 2 := ⟨(P₀.coeff 0).natAbs, by rw [hprod_nat, hq_eq]⟩
      have h2 : q ∣ k.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h1
      exact Int.natCast_dvd.mpr h2
    rcases hq_dvd_k with ⟨s, hs_eq⟩
    have hP_eval_eq : evalR P x =
        (P.coeff 2 : ℝ) * x ^ 2 + (P.coeff 1 : ℝ) * x + (P.coeff 0 : ℝ) := by
      rw [evalR, Polynomial.eval_eq_sum_range,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective P, hdeg]
      simp [Finset.sum_range_succ]; ring
    let σ : ℤ := if 0 ≤ P₀.coeff 2 then 1 else -1
    have hσ_sqZ : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_sq : (σ : ℝ) ^ 2 = 1 := by exact_mod_cast hσ_sqZ
    have hσ_abs : |(σ : ℝ)| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hfac : |evalR P x| = (c₀.natAbs : ℝ) * ((q : ℝ) * x + (s : ℝ) * (σ : ℝ)) ^ 2 := by
      have hA_sgn : P₀.coeff 2 = σ * (q : ℤ) ^ 2 := by
        have habs : |P₀.coeff 2| = (q : ℤ) ^ 2 := by
          rw [← Int.natCast_natAbs, hq_eq]; push_cast; rfl
        dsimp [σ]
        split_ifs with h
        · rw [one_mul, ← habs, abs_of_nonneg h]
        · rw [neg_one_mul, ← habs, abs_of_neg (by omega)]; ring
      have hD_eq : P₀.coeff 0 = σ * s ^ 2 := by
        have h1 : (q : ℤ) ^ 2 * (σ * P₀.coeff 0) = (q : ℤ) ^ 2 * s ^ 2 := by
          have : k ^ 2 = (q : ℤ) ^ 2 * s ^ 2 := by rw [hs_eq]; ring
          rw [← this, hk_eq, hA_sgn]; ring
        have h2 : σ * P₀.coeff 0 = s ^ 2 :=
          mul_left_cancel₀ (by positivity : (q : ℤ) ^ 2 ≠ 0) h1
        calc P₀.coeff 0 = σ ^ 2 * P₀.coeff 0 := by rw [hσ_sqZ, one_mul]
          _ = σ * (σ * P₀.coeff 0) := by ring
          _ = σ * s ^ 2 := by rw [h2]
      have hquad : evalR P x = (c₀ : ℝ) * (σ : ℝ) * ((q : ℝ) * x + (s : ℝ) * (σ : ℝ)) ^ 2 := by
        rw [hP_eval_eq, hP₀_coeff 2, hP₀_coeff 1, hP₀_coeff 0, hA_sgn, hk, hs_eq, hD_eq]
        push_cast
        linear_combination -((c₀ : ℝ) * (σ : ℝ) * (s : ℝ) ^ 2 + 2 * (c₀ : ℝ) * (q : ℝ) * x * (s : ℝ)) * hσ_sq
      rw [hquad, abs_mul, abs_mul, hσ_abs, mul_one]
      rw [show |(c₀ : ℝ)| = (c₀.natAbs : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl,
        abs_of_nonneg (sq_nonneg _)]
    let t : ℤ := -(s * σ)
    have hsq_le : ((q : ℝ) * x - (t : ℝ)) ^ 2 ≤ Cε * (Q : ℝ)⁻¹ ^ 2 := by
      have hc1 : (1 : ℝ) ≤ (c₀.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hc0_ne
      have heq : (q : ℝ) * x - (t : ℝ) = (q : ℝ) * x + (s : ℝ) * (σ : ℝ) := by
        dsimp [t]; push_cast; ring
      rw [heq]
      nlinarith [hfac, hPx, sq_nonneg ((q : ℝ) * x + (s : ℝ) * (σ : ℝ))]
    have hdist_qx : |(q : ℝ) * x - (t : ℝ)| ≤ Real.sqrt Cε / (Q : ℝ) := by
      have hrhs : (Real.sqrt Cε / (Q : ℝ)) ^ 2 = Cε * (Q : ℝ)⁻¹ ^ 2 := by
        rw [div_pow, Real.sq_sqrt hCε.le, div_eq_mul_inv, inv_pow]
      have h1 : |(q : ℝ) * x - (t : ℝ)| ^ 2 ≤ (Real.sqrt Cε / (Q : ℝ)) ^ 2 := by
        rw [sq_abs, hrhs]; exact hsq_le
      nlinarith [abs_nonneg ((q : ℝ) * x - (t : ℝ)), show 0 ≤ Real.sqrt Cε / (Q : ℝ) by positivity]
    have hdist_x : |x - (t : ℝ) / (q : ℝ)| ≤ Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)) := by
      have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have : x - (t : ℝ) / (q : ℝ) = ((q : ℝ) * x - (t : ℝ)) / (q : ℝ) := by
        field_simp [hqR_pos.ne']
      rw [this, abs_div, abs_of_pos hqR_pos]
      calc |(q : ℝ) * x - (t : ℝ)| / (q : ℝ)
          ≤ (Real.sqrt Cε / (Q : ℝ)) / (q : ℝ) := div_le_div_of_nonneg_right hdist_qx hqR_pos.le
        _ = Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)) := by rw [div_div, mul_comm]
    have hsqrt_le1 : Real.sqrt Cε / (Q : ℝ) ≤ 1 := by
      have h1 : (Real.sqrt Cε / (Q : ℝ)) ^ 2 ≤ 1 := by
        rw [div_pow, Real.sq_sqrt hCε.le, div_eq_mul_inv, ← inv_pow]; exact hε_le1
      nlinarith [show 0 ≤ Real.sqrt Cε / (Q : ℝ) by positivity]
    have ht_lo : ⌊(q : ℝ) * (a - 1)⌋ ≤ t := by
      have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have h1 : (q : ℝ) * (a - 1) ≤ (t : ℝ) := by
        have hqx : (q : ℝ) * a ≤ (q : ℝ) * x := mul_le_mul_of_nonneg_left hx.1 hqR_pos.le
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
        linarith [(abs_le.mp hdist_qx).2]
      exact Int.floor_le_iff.mpr (by linarith)
    have ht_hi : t ≤ ⌈(q : ℝ) * (b + 1)⌉ := by
      have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have h1 : (t : ℝ) ≤ (q : ℝ) * (b + 1) := by
        have hqx : (q : ℝ) * x ≤ (q : ℝ) * b := mul_le_mul_of_nonneg_left hx.2 hqR_pos.le
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
        linarith [(abs_le.mp hdist_qx).1]
      exact_mod_cast h1.trans (Int.le_ceil _)
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq_ge1, hq_le_Mq⟩)
      (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨ht_lo, ht_hi⟩) ?_)
    exact abs_sub_le_iff.mp hdist_x |> fun h => ⟨by linarith, by linarith⟩
  have hsum_le :
      (∑ q ∈ Finset.Icc 1 Mq,
        ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) *
          (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) ≤ η := by
    have hcard_t : ∀ q ∈ Finset.Icc 1 Mq,
        ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) ≤
          (q : ℝ) * (b - a + 5) := by
      intro q hq
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      rw [Int.card_Icc]
      have hlo : (q : ℝ) * (a - 1) - 1 < (⌊(q : ℝ) * (a - 1)⌋ : ℝ) := Int.sub_one_lt_floor _
      have hhi : (⌈(q : ℝ) * (b + 1)⌉ : ℝ) < (q : ℝ) * (b + 1) + 1 := Int.ceil_lt_add_one _
      have hsub_le : (⌈(q : ℝ) * (b + 1)⌉ : ℝ) + 1 - (⌊(q : ℝ) * (a - 1)⌋ : ℝ) ≤
          (q : ℝ) * (b - a + 5) := by nlinarith
      by_cases hnn : 0 ≤ ⌈(q : ℝ) * (b + 1)⌉ + 1 - ⌊(q : ℝ) * (a - 1)⌋
      · have : (((⌈(q : ℝ) * (b + 1)⌉ + 1 - ⌊(q : ℝ) * (a - 1)⌋).toNat : ℕ) : ℝ) =
            (⌈(q : ℝ) * (b + 1)⌉ : ℝ) + 1 - (⌊(q : ℝ) * (a - 1)⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        linarith
      · have : (⌈(q : ℝ) * (b + 1)⌉ + 1 - ⌊(q : ℝ) * (a - 1)⌋).toNat = 0 :=
          Int.toNat_eq_zero.mpr (by omega)
        rw [this]; simp; nlinarith
    have hMq_le : (Mq : ℝ) ≤ Real.sqrt (Q : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le Q
    have hsqrt_large : K / η ≤ Real.sqrt (Q : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h1 : (K / η) ^ 2 ≤ (Q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil _ ≤ Q by omega))
      exact h1
    have hsqrt_inv : Real.sqrt (Q : ℝ) / (Q : ℝ) = (Real.sqrt (Q : ℝ))⁻¹ := by
      have hspos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ_pos
      have hmul : (Q : ℝ) = Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ) := (Real.mul_self_sqrt hQ_pos.le).symm
      calc Real.sqrt (Q : ℝ) / (Q : ℝ)
          = Real.sqrt (Q : ℝ) / (Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ)) := by rw [← hmul]
        _ = (Real.sqrt (Q : ℝ))⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
    calc ∑ q ∈ Finset.Icc 1 Mq,
            ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) *
              (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
        ≤ ∑ q ∈ Finset.Icc 1 Mq,
            ((q : ℝ) * (b - a + 5)) * (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) := by
          gcongr with q hq
          exact hcard_t q hq
      _ = ∑ _q ∈ Finset.Icc 1 Mq, K / (Q : ℝ) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
          dsimp [K]; field_simp [hq_pos.ne', hQ_pos.ne']
      _ = (Mq : ℝ) * (K / (Q : ℝ)) := by
          simp [Nat.card_Icc]
      _ ≤ Real.sqrt (Q : ℝ) * (K / (Q : ℝ)) := by gcongr
      _ = K / Real.sqrt (Q : ℝ) := by
          rw [show Real.sqrt (Q : ℝ) * (K / (Q : ℝ)) = K * (Real.sqrt (Q : ℝ) / (Q : ℝ)) by ring,
            hsqrt_inv, div_eq_mul_inv]
      _ ≤ η := by
          have hspos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ_pos
          rw [div_le_iff₀ hspos]
          have := (div_le_iff₀ hη).mp hsqrt_large
          linarith
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
          P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0 ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2}
      ≤ ∑ q ∈ Finset.Icc 1 Mq,
          volume (⋃ s ∈ Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉,
            Set.Icc ((s : ℝ) / (q : ℝ) - Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
              ((s : ℝ) / (q : ℝ) + Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ q ∈ Finset.Icc 1 Mq,
          ∑ s ∈ Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉,
            volume (Set.Icc ((s : ℝ) / (q : ℝ) - Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
              ((s : ℝ) / (q : ℝ) + Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ = ∑ q ∈ Finset.Icc 1 Mq,
          ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ≥0∞) *
            ENNReal.ofReal (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hvol : ∀ s : ℤ,
            volume (Set.Icc ((s : ℝ) / (q : ℝ) - Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))
              ((s : ℝ) / (q : ℝ) + Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) =
              ENNReal.ofReal (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ))) := fun s => by
          rw [Real.volume_Icc]; congr 1; ring
        simp [hvol]
    _ = ENNReal.ofReal (∑ q ∈ Finset.Icc 1 Mq,
          ((Finset.Icc ⌊(q : ℝ) * (a - 1)⌋ ⌈(q : ℝ) * (b + 1)⌉).card : ℝ) *
            (2 * Real.sqrt Cε / ((q : ℝ) * (Q : ℝ)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hsum_le

private lemma card_quad_bounded_disc' (Q M : ℕ) (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hMQ : M ≤ Q ^ 2) :
    (((boundedPolys 2 Q).filter (fun P =>
      P.natDegree = 2 ∧
      let Δ := P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0
      1 ≤ Δ ∧ Δ ≤ (M : ℤ))).card : ℝ) ≤
    4 * (M : ℝ) * (Q : ℝ) +
      4 * (M : ℝ) * (2 * (Q : ℝ) + 1) * (41 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) * Real.sqrt (Q : ℝ) := by
  let S := (boundedPolys 2 Q).filter (fun P =>
    P.natDegree = 2 ∧
    let Δ := P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0
    1 ≤ Δ ∧ Δ ≤ (M : ℤ))
  let S_zero := S.filter (fun P => P.coeff 1 ^ 2 = P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0)
  let S_nz := S.filter (fun P => P.coeff 1 ^ 2 ≠ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0)
  have hS_split : S.card = S_zero.card + S_nz.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext P; simp [S_zero, S_nz]; tauto
    · rw [Finset.disjoint_left]; intro P h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hS_zero : S_zero.card ≤ 4 * M * Q := by
    let a1s := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
    let a2s := (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).erase 0
    have hcard_a1s : a1s.card = 2 * M := by
      rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]; omega
    have hcard_a2s : a2s.card = 2 * Q := by
      rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]; omega
    have hinj : Set.InjOn (fun P : ℤ[X] => (P.coeff 1, P.coeff 2)) S_zero := by
      intro P₁ hP₁ P₂ hP₂ heq
      have h1 := Finset.mem_filter.mp hP₁
      have h2 := Finset.mem_filter.mp hP₂
      have hd1 := (Finset.mem_filter.mp h1.1).2.1
      have hd2 := (Finset.mem_filter.mp h2.1).2.1
      have ha2_1 : P₁.coeff 2 ≠ 0 := by
        rw [← hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hd1; omega)
      have ha2_2 : P₂.coeff 2 ≠ 0 := by
        rw [← hd2]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hd2; omega)
      have ha0_1 : P₁.coeff 0 = 0 := (mul_eq_zero.mp (by linarith [h1.2])).resolve_left ha2_1
      have ha0_2 : P₂.coeff 0 = 0 := (mul_eq_zero.mp (by linarith [h2.2])).resolve_left ha2_2
      ext j
      match j with
      | 0 => rw [ha0_1, ha0_2]
      | 1 => exact congr_arg Prod.fst heq
      | 2 => exact congr_arg Prod.snd heq
      | k + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hmaps : ∀ P ∈ S_zero, (P.coeff 1, P.coeff 2) ∈ a1s ×ˢ a2s := by
      intro P hP
      have h1 := Finset.mem_filter.mp hP
      have hS := Finset.mem_filter.mp h1.1
      have hbd := mem_boundedPolys_iff.mp hS.1
      have hc2 : (P.coeff 2).natAbs ≤ Q := (polyHeight_le_iff P Q).mp hbd.2 2
      have ha2_ne : P.coeff 2 ≠ 0 := by
        rw [← hS.2.1]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hS; omega)
      have hsq_lo : 1 ≤ P.coeff 1 ^ 2 := by linarith [h1.2, hS.2.2.1]
      have hsq_hi : P.coeff 1 ^ 2 ≤ (M : ℤ) := by linarith [h1.2, hS.2.2.2]
      have ha1_ne : P.coeff 1 ≠ 0 := by intro h0; rw [h0] at hsq_lo; norm_num at hsq_lo
      have hlin : (P.coeff 1).natAbs ≤ M := by
        have : P.coeff 1 ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
        have hnat : (P.coeff 1).natAbs ^ 2 ≤ M ^ 2 := by zify; simpa [sq_abs] using this
        nlinarith
      rw [Finset.mem_product]
      exact ⟨Finset.mem_erase.mpr ⟨ha1_ne, Finset.mem_Icc.mpr (by omega)⟩,
        Finset.mem_erase.mpr ⟨ha2_ne, Finset.mem_Icc.mpr (by omega)⟩⟩
    calc S_zero.card
        = (S_zero.image (fun P : ℤ[X] => (P.coeff 1, P.coeff 2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (a1s ×ˢ a2s).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = a1s.card * a2s.card := Finset.card_product _ _
      _ = 4 * M * Q := by rw [hcard_a1s, hcard_a2s]; ring
  let base : Finset (ℤ × ℤ) := Finset.Icc (-(Q : ℤ)) (Q : ℤ) ×ˢ Finset.Icc (1 : ℤ) (M : ℤ)
  let key : ℤ[X] → ℤ × ℤ := fun P => (P.coeff 1, P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0)
  have hmaps_nz : ∀ P ∈ S_nz, key P ∈ base := by
    intro P hP
    have hS := Finset.mem_filter.mp (Finset.mem_filter.mp hP).1
    have hbd := mem_boundedPolys_iff.mp hS.1
    have hc1 : (P.coeff 1).natAbs ≤ Q := (polyHeight_le_iff P Q).mp hbd.2 1
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only [key]
    exact ⟨by omega, hS.2.2⟩
  let Dbound : ℝ := 4 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ)
  have hDbound_ge : ∀ N : ℕ, 0 < N → N ≤ 2 * Q ^ 2 →
      (2 * (Nat.divisors N).card : ℝ) ≤ Dbound := by
    intro N hN hNle
    have hpow4 : ((Nat.divisors N).card : ℝ) ^ 4 ≤ (41 : ℝ) ^ 6 * (2 * (Q : ℝ) ^ 2) := by
      exact_mod_cast (card_divisors_pow_four_le hN).trans (Nat.mul_le_mul_left (41 ^ 6) hNle)
    have hsq : ((Nat.divisors N).card : ℝ) ^ 2 ≤ (41 : ℝ) ^ 3 * (2 * (Q : ℝ)) := by
      have hrhs : (41 : ℝ) ^ 6 * (2 * (Q : ℝ) ^ 2) ≤ ((41 : ℝ) ^ 3 * (2 * (Q : ℝ))) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (41 : ℝ) ^ 6 * (Q : ℝ) ^ 2 by positivity]
      have h4 : (((Nat.divisors N).card : ℝ) ^ 2) ^ 2 ≤ ((41 : ℝ) ^ 3 * (2 * (Q : ℝ))) ^ 2 := by
        calc (((Nat.divisors N).card : ℝ) ^ 2) ^ 2 = ((Nat.divisors N).card : ℝ) ^ 4 := by ring
          _ ≤ (41 : ℝ) ^ 6 * (2 * (Q : ℝ) ^ 2) := hpow4
          _ ≤ ((41 : ℝ) ^ 3 * (2 * (Q : ℝ))) ^ 2 := hrhs
      nlinarith [sq_nonneg ((Nat.divisors N).card : ℝ),
        show (0 : ℝ) ≤ (41 : ℝ) ^ 3 * (2 * (Q : ℝ)) by positivity]
    have h41_eq : (41 : ℝ) ^ 3 = ((41 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((41 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hQ_eq : (Q : ℝ) = (Real.sqrt (Q : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have h1 : ((Nat.divisors N).card : ℝ) ^ 2 ≤
        (2 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, ← h41_eq, ← hQ_eq]
      nlinarith [show (0 : ℝ) ≤ (41 : ℝ) ^ 3 * (Q : ℝ) by positivity]
    have hcard_le : ((Nat.divisors N).card : ℝ) ≤
        2 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.divisors N).card,
        show (0 : ℝ) ≤ 2 * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ) by positivity]
    dsimp [Dbound]; linarith
  have hfiber : ∀ p ∈ base, ((S_nz.filter (fun P => key P = p)).card : ℝ) ≤ Dbound := by
    intro p hp
    rcases p with ⟨a1, Δ⟩
    let F := S_nz.filter (fun P => key P = (a1, Δ))
    change (F.card : ℝ) ≤ Dbound
    let N : ℕ := (a1 ^ 2 - Δ).natAbs
    by_cases hN0 : N = 0
    · have hemp : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro P hP
        have h1 := Finset.mem_filter.mp hP
        have hnz := (Finset.mem_filter.mp h1.1).2
        have ha1_eq : P.coeff 1 = a1 := congr_arg Prod.fst h1.2
        have hΔ_eq : P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = Δ := congr_arg Prod.snd h1.2
        have hsub0 : a1 ^ 2 - Δ = 0 := Int.natAbs_eq_zero.mp hN0
        exact hnz (by rw [hΔ_eq, ha1_eq]; linarith)
      rw [hemp]; simp [Dbound]; positivity
    · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
      have hN_le : N ≤ 2 * Q ^ 2 := by
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
        have ha1_sq : a1 ^ 2 ≤ (Q : ℤ) ^ 2 := by nlinarith
        have hN_int : (N : ℤ) ≤ 2 * (Q : ℤ) ^ 2 := by
          have : (N : ℤ) = |a1 ^ 2 - Δ| := by dsimp [N]; rw [Int.natCast_natAbs]
          rw [this, abs_le]; constructor <;> nlinarith [hp.2.1, hp.2.2, hMQ]
        exact_mod_cast hN_int
      let divs : Finset ℤ := (Nat.divisors N).biUnion fun d => ({(d : ℤ), -(d : ℤ)} : Finset ℤ)
      have hdivs_card : divs.card ≤ 2 * (Nat.divisors N).card := by
        calc divs.card
            ≤ ∑ d ∈ Nat.divisors N, ({(d : ℤ), -(d : ℤ)} : Finset ℤ).card := Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ Nat.divisors N, 2 := Finset.sum_le_sum fun d _ => by
              exact (Finset.card_insert_le _ _).trans (by simp)
          _ = 2 * (Nat.divisors N).card := by simp [mul_comm]
      have hinj : Set.InjOn (fun P : ℤ[X] => P.coeff 2) F := by
        intro P₁ hP₁ P₂ hP₂ heq
        have h1 := Finset.mem_filter.mp hP₁
        have h2 := Finset.mem_filter.mp hP₂
        have hd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.1
        have hd2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).2.1
        have ha1_1 : P₁.coeff 1 = a1 := congr_arg Prod.fst h1.2
        have ha1_2 : P₂.coeff 1 = a1 := congr_arg Prod.fst h2.2
        have hΔ_1 : P₁.coeff 1 ^ 2 - 4 * P₁.coeff 2 * P₁.coeff 0 = Δ := congr_arg Prod.snd h1.2
        have hΔ_2 : P₂.coeff 1 ^ 2 - 4 * P₂.coeff 2 * P₂.coeff 0 = Δ := congr_arg Prod.snd h2.2
        have ha2_ne : P₁.coeff 2 ≠ 0 := by
          rw [← hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hd1; omega)
        have ha0_eq : P₁.coeff 0 = P₂.coeff 0 := by
          have heq' : P₁.coeff 2 = P₂.coeff 2 := heq
          have hmul : P₁.coeff 2 * P₁.coeff 0 = P₁.coeff 2 * P₂.coeff 0 := by
            rw [← heq'] at hΔ_2; rw [ha1_1] at hΔ_1; rw [ha1_2] at hΔ_2; linarith
          exact mul_left_cancel₀ ha2_ne hmul
        ext j
        match j with
        | 0 => exact ha0_eq
        | 1 => rw [ha1_1, ha1_2]
        | 2 => exact heq
        | k + 3 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have hmaps : ∀ P ∈ F, P.coeff 2 ∈ divs := by
        intro P hP
        have h1 := Finset.mem_filter.mp hP
        have hdvd_nat : (P.coeff 2).natAbs ∣ N := by
          have ha1_eq : P.coeff 1 = a1 := congr_arg Prod.fst h1.2
          have hΔ_eq : P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = Δ := congr_arg Prod.snd h1.2
          have hdvd_int : P.coeff 2 ∣ a1 ^ 2 - Δ := ⟨4 * P.coeff 0, by rw [← ha1_eq, ← hΔ_eq]; ring⟩
          exact Int.natAbs_dvd_natAbs.mpr hdvd_int
        have hmem_div : (P.coeff 2).natAbs ∈ Nat.divisors N :=
          Nat.mem_divisors.mpr ⟨hdvd_nat, hN_pos.ne'⟩
        refine Finset.mem_biUnion.mpr ⟨(P.coeff 2).natAbs, hmem_div, ?_⟩
        rcases Int.natAbs_eq (P.coeff 2) with h | h
        · simp [← h]
        · simp only [Finset.mem_insert, Finset.mem_singleton]; right; omega
      have hF_le : F.card ≤ 2 * (Nat.divisors N).card := calc
        F.card = (F.image (fun P : ℤ[X] => P.coeff 2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ divs.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ ≤ 2 * (Nat.divisors N).card := hdivs_card
      exact (by exact_mod_cast hF_le : (F.card : ℝ) ≤ (2 * (Nat.divisors N).card : ℝ)).trans
        (hDbound_ge N hN_pos hN_le)
  have hS_nz_card : (S_nz.card : ℝ) ≤ (base.card : ℝ) * Dbound := by
    have hsplit : S_nz.card = ∑ p ∈ base, (S_nz.filter (fun P => key P = p)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hP; exact ⟨key P, hmaps_nz P hP, hP, rfl⟩
        · rintro ⟨_, _, hP, _⟩; exact hP
      · intro p _ q _ hpq
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro P h1 h2
        exact hpq ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsplit, Nat.cast_sum]
    calc ∑ p ∈ base, ((S_nz.filter (fun P => key P = p)).card : ℝ)
        ≤ ∑ _p ∈ base, Dbound := Finset.sum_le_sum hfiber
      _ = (base.card : ℝ) * Dbound := by simp
  have hbase_card : base.card = (2 * Q + 1) * M := by
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have h1 : ((Q : ℤ) + 1 - -(Q : ℤ)).toNat = 2 * Q + 1 := by omega
    have h2 : ((M : ℤ) + 1 - 1).toNat = M := by omega
    rw [h1, h2]
  rw [hS_split, Nat.cast_add]
  have h1 : (S_zero.card : ℝ) ≤ 4 * (M : ℝ) * (Q : ℝ) := by exact_mod_cast hS_zero
  have h2 : (S_nz.card : ℝ) ≤
      4 * (M : ℝ) * (2 * (Q : ℝ) + 1) * (41 : ℝ) ^ (3 / 2 : ℝ) * 2 * Real.sqrt (Q : ℝ) := by
    refine hS_nz_card.trans ?_
    rw [hbase_card]; dsimp [Dbound]; push_cast
    linarith [show (0 : ℝ) ≤ (M : ℝ) * (2 * (Q : ℝ) + 1) * (41 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Q : ℝ) by positivity]
  exact add_le_add h1 h2

/-- For `n = 2`, the degree-2 polynomials with nonzero discriminant satisfy `1 ≤ Δ ≤ M`
(negative discriminant is impossible for large `Q`), and the measure of the target set is at most `η`
for all sufficiently large `Q`. No irreducibility assumption is needed. -/
private lemma measure_very_small_deriv_two_disc_ne_zero
    {a b Cε m₀ η : ℝ} (_hab : a < b) (hCε : 0 < Cε) (_hm₀ : 0 < m₀) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
        P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 ≠ 0 ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
        ≤ ENNReal.ofReal η := by
  let M : ℕ := ⌈m₀ ^ 2⌉₊ + 1
  have hM_ge1 : 1 ≤ M := by omega
  let K : ℝ := 4 * (M : ℝ) + 12 * (M : ℝ) * (41 : ℝ) ^ (3 / 2 : ℝ) * 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let Q₁ : ℕ := max 1 (max (Nat.ceil (4 * Cε) + 1) (Nat.ceil (Real.sqrt M) + 1))
  let Q₂ : ℕ := Nat.ceil ((K * (8 * Cε) / η) ^ 2) + 1
  refine ⟨max Q₁ Q₂, fun Q hQ => ?_⟩
  have hQ_ge_Q₁ : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_Q₂ : Q₂ ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ_ge_Q₁
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ_gt_4Cε : 4 * Cε < (Q : ℝ) := by
    have : Nat.ceil (4 * Cε) + 1 ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ_ge_Q₁)
    linarith [Nat.le_ceil (4 * Cε), show (Nat.ceil (4 * Cε) : ℝ) + 1 ≤ (Q : ℝ) by exact_mod_cast this]
  have hMQ : M ≤ Q ^ 2 := by
    have : Nat.ceil (Real.sqrt M) + 1 ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans hQ_ge_Q₁)
    have h1 : Real.sqrt M ≤ (Q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (Real.sqrt M) ≤ Q by omega))
    have h2 : (M : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg M]) h1
      rwa [Real.sq_sqrt (by positivity)] at this
    exact_mod_cast h2
  let S : Finset ℤ[X] := (boundedPolys 2 Q).filter (fun P =>
    P.natDegree = 2 ∧
    let Δ := P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0
    1 ≤ Δ ∧ Δ ≤ (M : ℤ))
  let r : ℝ := 2 * Cε * (Q : ℝ)⁻¹ ^ 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
      P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 ≠ 0 ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀} ⊆
      ⋃ P ∈ S, ⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset, Set.Icc (α - r) (α + r) := by
    intro x ⟨_, P, hPmem, hPdeg, hΔ_ne, hPx, hPdx⟩
    have hPbd : P ∈ boundedPolys 2 Q := (Finset.mem_erase.mp hPmem).2
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPmem).1
    have hP_eval_eq : evalR P x =
        (P.coeff 2 : ℝ) * x ^ 2 + (P.coeff 1 : ℝ) * x + (P.coeff 0 : ℝ) := by
      rw [evalR, Polynomial.eval_eq_sum_range,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective P, hPdeg]
      simp [Finset.sum_range_succ]; ring
    have hP_deriv_eq : derivR P x = 2 * (P.coeff 2 : ℝ) * x + (P.coeff 1 : ℝ) := by
      rw [derivR, Polynomial.eval_eq_sum_range]
      have hd_le : ((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
        exact (Polynomial.natDegree_derivative_le P).trans (by omega)
      have hsub' : Finset.range (((Polynomial.derivative P).map (Int.castRingHom ℝ)).natDegree + 1)
          ⊆ Finset.range 2 := Finset.range_mono (by omega)
      rw [Finset.sum_subset hsub' (fun j _ hj => by
        simp only [Finset.mem_range, not_lt] at hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul])]
      simp [Finset.sum_range_succ, Polynomial.coeff_derivative]; ring
    let Δ : ℤ := P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0
    have hdisc_id : derivR P x ^ 2 - 4 * (P.coeff 2 : ℝ) * evalR P x = (Δ : ℝ) := by
      rw [hP_eval_eq, hP_deriv_eq]; dsimp [Δ]; push_cast; ring
    have ha2_ne : P.coeff 2 ≠ 0 := by
      rw [← hPdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have ha2_abs_ge1 : (1 : ℝ) ≤ |(P.coeff 2 : ℝ)| := by exact_mod_cast Int.one_le_abs ha2_ne
    have ha2_abs_leQ : |(P.coeff 2 : ℝ)| ≤ (Q : ℝ) := by
      have hc := (polyHeight_le_iff P Q).mp (mem_boundedPolys_iff.mp hPbd).2 2
      have : ((P.coeff 2).natAbs : ℝ) = |(P.coeff 2 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← this]; exact_mod_cast hc
    have hΔ_le : Δ ≤ (M : ℤ) := by
      have hupper : (Δ : ℝ) ≤ m₀ ^ 2 + 4 * Cε * (Q : ℝ)⁻¹ := by
        rw [← hdisc_id]
        have h1 : derivR P x ^ 2 ≤ m₀ ^ 2 := by have := abs_le.mp hPdx.le; nlinarith
        have h2 : |4 * (P.coeff 2 : ℝ) * evalR P x| ≤ 4 * Cε * (Q : ℝ)⁻¹ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          calc 4 * |(P.coeff 2 : ℝ)| * |evalR P x|
              ≤ 4 * (Q : ℝ) * (Cε * (Q : ℝ)⁻¹ ^ 2) := by gcongr
            _ = 4 * Cε * (Q : ℝ)⁻¹ := by field_simp
        linarith [(abs_le.mp h2).1]
      have h4Cε_inv : 4 * Cε * (Q : ℝ)⁻¹ < 1 := by rw [mul_inv_lt_iff₀ hQ_pos]; linarith
      exact_mod_cast (show (Δ : ℝ) ≤ (M : ℝ) by dsimp [M]; push_cast; linarith [Nat.le_ceil (m₀ ^ 2)])
    have hΔ_ge1 : 1 ≤ Δ := by
      by_contra hlt; push Not at hlt
      have hΔ_neg : Δ ≤ -1 := by omega
      have hnegR : (Δ : ℝ) ≤ -1 := by exact_mod_cast hΔ_neg
      have h4 : 1 ≤ 4 * (P.coeff 2 : ℝ) * evalR P x := by linarith [sq_nonneg (derivR P x), hdisc_id]
      have hbound : 4 * (P.coeff 2 : ℝ) * evalR P x ≤ 4 * Cε * (Q : ℝ)⁻¹ := by
        calc 4 * (P.coeff 2 : ℝ) * evalR P x
            ≤ |4 * (P.coeff 2 : ℝ) * evalR P x| := le_abs_self _
          _ = 4 * |(P.coeff 2 : ℝ)| * |evalR P x| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          _ ≤ 4 * (Q : ℝ) * (Cε * (Q : ℝ)⁻¹ ^ 2) := by gcongr
          _ = 4 * Cε * (Q : ℝ)⁻¹ := by field_simp
      have hlt1 : 4 * Cε * (Q : ℝ)⁻¹ < 1 := by rw [mul_inv_lt_iff₀ hQ_pos]; linarith
      linarith
    have hP_in_S : P ∈ S := Finset.mem_filter.mpr ⟨hPbd, hPdeg, hΔ_ge1, hΔ_le⟩
    have ha2R_ne : (P.coeff 2 : ℝ) ≠ 0 := by exact_mod_cast ha2_ne
    have hΔR_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge1
    let s : ℝ := Real.sqrt (Δ : ℝ)
    have hs_ge1 : 1 ≤ s := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    let α₁ : ℝ := (-(P.coeff 1 : ℝ) + s) / (2 * (P.coeff 2 : ℝ))
    let α₂ : ℝ := (-(P.coeff 1 : ℝ) - s) / (2 * (P.coeff 2 : ℝ))
    have hquad_fact : ∀ t : ℝ, (P.coeff 2 : ℝ) * t ^ 2 + (P.coeff 1 : ℝ) * t + (P.coeff 0 : ℝ) =
        (P.coeff 2 : ℝ) * (t - α₁) * (t - α₂) := by
      intro t; dsimp [α₁, α₂]
      have hs2 : s ^ 2 = (Δ : ℝ) := Real.sq_sqrt (by linarith)
      have hΔ_cast : (Δ : ℝ) = (P.coeff 1 : ℝ) ^ 2 - 4 * (P.coeff 2 : ℝ) * (P.coeff 0 : ℝ) := by
        dsimp [Δ]; push_cast; rfl
      field_simp [ha2R_ne]; linear_combination hs2.trans hΔ_cast
    have hfact : evalR P x = (P.coeff 2 : ℝ) * (x - α₁) * (x - α₂) := by
      rw [hP_eval_eq]; exact hquad_fact x
    have hroot₁ : evalR P α₁ = 0 := by
      have h1 : evalR P α₁ =
          (P.coeff 2 : ℝ) * α₁ ^ 2 + (P.coeff 1 : ℝ) * α₁ + (P.coeff 0 : ℝ) := by
        rw [evalR, Polynomial.eval_eq_sum_range,
          Polynomial.natDegree_map_eq_of_injective Int.cast_injective P, hPdeg]
        simp [Finset.sum_range_succ]; ring
      rw [h1, hquad_fact α₁]; ring
    have hroot₂ : evalR P α₂ = 0 := by
      have h1 : evalR P α₂ =
          (P.coeff 2 : ℝ) * α₂ ^ 2 + (P.coeff 1 : ℝ) * α₂ + (P.coeff 0 : ℝ) := by
        rw [evalR, Polynomial.eval_eq_sum_range,
          Polynomial.natDegree_map_eq_of_injective Int.cast_injective P, hPdeg]
        simp [Finset.sum_range_succ]; ring
      rw [h1, hquad_fact α₂]; ring
    have hsep : (1 : ℝ) / |(P.coeff 2 : ℝ)| ≤ |α₁ - α₂| := by
      have : α₁ - α₂ = s / (P.coeff 2 : ℝ) := by dsimp [α₁, α₂]; field_simp [ha2R_ne]; ring
      rw [this, abs_div, abs_of_pos (lt_of_lt_of_le one_pos hs_ge1)]
      exact div_le_div_of_nonneg_right hs_ge1 (abs_nonneg _)
    have hPr_ne : P.map (Int.castRingHom ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP0
    refine Set.mem_biUnion hP_in_S ?_
    by_cases hle : |x - α₁| ≤ |x - α₂|
    · have hα₂_lb : (1 : ℝ) / (2 * |(P.coeff 2 : ℝ)|) ≤ |x - α₂| := by
        have htri : |α₁ - α₂| ≤ |x - α₁| + |x - α₂| := by
          calc |α₁ - α₂| = |(x - α₂) - (x - α₁)| := by ring_nf
            _ ≤ |x - α₂| + |x - α₁| := abs_sub _ _
            _ = |x - α₁| + |x - α₂| := add_comm _ _
        linarith [show (1 : ℝ) / (2 * |(P.coeff 2 : ℝ)|) = ((1 : ℝ) / |(P.coeff 2 : ℝ)|) / 2 by ring]
      have hdist : |x - α₁| ≤ r := by
        have hprod : (1 / 2 : ℝ) * |x - α₁| ≤ |evalR P x| := by
          rw [hfact, abs_mul, abs_mul]
          calc (1 / 2 : ℝ) * |x - α₁|
              = |(P.coeff 2 : ℝ)| * |x - α₁| * (1 / (2 * |(P.coeff 2 : ℝ)|)) := by
                field_simp [abs_ne_zero.mpr ha2R_ne]
            _ ≤ |(P.coeff 2 : ℝ)| * |x - α₁| * |x - α₂| := by gcongr
        dsimp [r]; linarith
      refine Set.mem_biUnion (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hPr_ne).mpr hroot₁)) (abs_sub_le_iff.mp hdist |> fun h =>
        ⟨by linarith, by linarith⟩)
    · push Not at hle
      have hα₁_lb : (1 : ℝ) / (2 * |(P.coeff 2 : ℝ)|) ≤ |x - α₁| := by
        have htri : |α₁ - α₂| ≤ |x - α₁| + |x - α₂| := by
          calc |α₁ - α₂| = |(x - α₂) - (x - α₁)| := by ring_nf
            _ ≤ |x - α₂| + |x - α₁| := abs_sub _ _
            _ = |x - α₁| + |x - α₂| := add_comm _ _
        linarith [show (1 : ℝ) / (2 * |(P.coeff 2 : ℝ)|) = ((1 : ℝ) / |(P.coeff 2 : ℝ)|) / 2 by ring]
      have hdist : |x - α₂| ≤ r := by
        have hprod : (1 / 2 : ℝ) * |x - α₂| ≤ |evalR P x| := by
          rw [hfact, abs_mul, abs_mul]
          calc (1 / 2 : ℝ) * |x - α₂|
              = |(P.coeff 2 : ℝ)| * (1 / (2 * |(P.coeff 2 : ℝ)|)) * |x - α₂| := by
                field_simp [abs_ne_zero.mpr ha2R_ne]
            _ ≤ |(P.coeff 2 : ℝ)| * |x - α₁| * |x - α₂| := by gcongr
        dsimp [r]; linarith
      refine Set.mem_biUnion (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hPr_ne).mpr hroot₂)) (abs_sub_le_iff.mp hdist |> fun h =>
        ⟨by linarith, by linarith⟩)
  have hS_card : (S.card : ℝ) ≤ K * (Q : ℝ) * Real.sqrt (Q : ℝ) := by
    have hcnt := card_quad_bounded_disc' Q M hQ_ge1 hM_ge1 hMQ
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hQ_ge1
    have h2Q1 : 2 * (Q : ℝ) + 1 ≤ 3 * (Q : ℝ) := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
      linarith
    have hterm1 : 4 * (M : ℝ) * (Q : ℝ) ≤ 4 * (M : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) :=
      le_mul_of_one_le_right (by positivity) h1_le_sqrt
    have hterm2 :
        4 * (M : ℝ) * (2 * (Q : ℝ) + 1) * (41 : ℝ) ^ (3 / 2 : ℝ) * 2 * Real.sqrt (Q : ℝ) ≤
        4 * (M : ℝ) * (3 * (Q : ℝ)) * (41 : ℝ) ^ (3 / 2 : ℝ) * 2 * Real.sqrt (Q : ℝ) := by
      gcongr
    calc (S.card : ℝ)
        ≤ 4 * (M : ℝ) * (Q : ℝ) +
          4 * (M : ℝ) * (2 * (Q : ℝ) + 1) * (41 : ℝ) ^ (3 / 2 : ℝ) * 2 * Real.sqrt (Q : ℝ) := hcnt
      _ ≤ 4 * (M : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) +
          4 * (M : ℝ) * (3 * (Q : ℝ)) * (41 : ℝ) ^ (3 / 2 : ℝ) * 2 * Real.sqrt (Q : ℝ) :=
          add_le_add hterm1 hterm2
      _ = K * (Q : ℝ) * Real.sqrt (Q : ℝ) := by dsimp [K]; ring
  have hsqrt_large : K * (8 * Cε) / η ≤ Real.sqrt (Q : ℝ) := by
    have h1 : (K * (8 * Cε) / η) ^ 2 ≤ (Q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil _ ≤ Q by omega))
    rw [Real.le_sqrt (by positivity) (by positivity)]; exact h1
  have hfinal : K * (Q : ℝ) * Real.sqrt (Q : ℝ) * (4 * r) ≤ η := by
    have hQeq : (Q : ℝ) * (Q : ℝ)⁻¹ ^ 2 = (Q : ℝ)⁻¹ := by field_simp
    have hsqrt_inv : Real.sqrt (Q : ℝ) * (Q : ℝ)⁻¹ = (Real.sqrt (Q : ℝ))⁻¹ := by
      have hspos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ_pos
      have hmul : (Q : ℝ) = Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ) := (Real.mul_self_sqrt hQ_pos.le).symm
      calc Real.sqrt (Q : ℝ) * (Q : ℝ)⁻¹
          = Real.sqrt (Q : ℝ) * (Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ))⁻¹ := by rw [← hmul]
        _ = (Real.sqrt (Q : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
    calc K * (Q : ℝ) * Real.sqrt (Q : ℝ) * (4 * r)
        = K * (8 * Cε) * (Real.sqrt (Q : ℝ) * ((Q : ℝ) * (Q : ℝ)⁻¹ ^ 2)) := by dsimp [r]; ring
      _ = K * (8 * Cε) / Real.sqrt (Q : ℝ) := by rw [hQeq, hsqrt_inv, div_eq_mul_inv]
      _ ≤ η := by
          have hspos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ_pos
          rw [div_le_iff₀ hspos]
          have := (div_le_iff₀ hη).mp hsqrt_large
          linarith
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
          P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 ≠ 0 ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
      ≤ ∑ P ∈ S, volume (⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset,
          Set.Icc (α - r) (α + r)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le S _)
    _ ≤ ∑ P ∈ S, ∑ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset,
          volume (Set.Icc (α - r) (α + r)) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ = ∑ P ∈ S, ((P.map (Int.castRingHom ℝ)).roots.toFinset.card : ℝ≥0∞) *
          ENNReal.ofReal (2 * r) := by
        refine Finset.sum_congr rfl fun P _ => ?_
        have : ∀ α : ℝ, volume (Set.Icc (α - r) (α + r)) = ENNReal.ofReal (2 * r) := fun α => by
          rw [Real.volume_Icc]; congr 1; ring
        simp [this]
    _ ≤ ∑ _P ∈ S, (2 : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
        refine Finset.sum_le_sum fun P hP => ?_
        gcongr
        have hd := (Finset.mem_filter.mp hP).2.1
        have hcard : (P.map (Int.castRingHom ℝ)).roots.toFinset.card ≤ 2 :=
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (by rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hd]))
        exact_mod_cast hcard
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * r) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring
    _ = ENNReal.ofReal ((S.card : ℝ) * (4 * r)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_right hS_card (by positivity)).trans hfinal

/-- **Unconditional very-small-derivative measure bound for `n = 2`** (all nonzero polynomials
in `boundedPolys 2 Q`, with NO irreducibility or exact-degree restriction). Directly satisfies the
`hvsd` hypothesis of `beresnevich_regular_system_of_very_small_deriv 2 le_rfl` and
`corollary_2_3_of_very_small_deriv 2 le_rfl`. -/
theorem measure_very_small_deriv_two_full
    {a b Cε m₀ : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
        ≤ ENNReal.ofReal ((b - a) / 8) := by
  have hη : 0 < (b - a) / 24 := by linarith
  obtain ⟨Q₀, h0⟩ := measure_very_small_deriv_deg_zero 2 (by norm_num) (a := a) (b := b) (m₀ := m₀) hCε
  obtain ⟨Q₁, h1⟩ := measure_very_small_deriv_deg_one 2 le_rfl hab hCε hm₀ hη
  obtain ⟨Q₂, h2⟩ := measure_very_small_deriv_two_disc_zero hab hCε hη
  obtain ⟨Q₃, h3⟩ := measure_very_small_deriv_two_disc_ne_zero hab hCε hm₀ hη
  refine ⟨max (max Q₀ Q₁) (max Q₂ Q₃), fun Q hQ => ?_⟩
  have hQ₀ : Q₀ ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hQ₁ : Q₁ ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ)
  have hQ₂ : Q₂ ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQ₃ : Q₃ ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  let E0 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 0 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
  let E1 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
  let E2z := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0 ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2}
  let E2n := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
    P.natDegree = 2 ∧ P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 ≠ 0 ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀} ⊆ E0 ∪ E1 ∪ E2z ∪ E2n := by
    intro x ⟨hx, P, hPmem, hPx, hPdx⟩
    have hdeg_le : P.natDegree ≤ 2 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hPmem).2).1
    have hd : P.natDegree = 0 ∨ P.natDegree = 1 ∨ P.natDegree = 2 := by omega
    rcases hd with h | h | h
    · left; left; left; exact ⟨hx, P, hPmem, h, hPx, hPdx⟩
    · left; left; right; exact ⟨hx, P, hPmem, h, hPx, hPdx⟩
    · by_cases hΔ : P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = 0
      · left; right; exact ⟨hx, P, hPmem, h, hΔ, hPx⟩
      · right; exact ⟨hx, P, hPmem, h, hΔ, hPx, hPdx⟩
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
      ≤ volume (E0 ∪ E1 ∪ E2z ∪ E2n) := measure_mono hsub
    _ ≤ volume E0 + volume E1 + volume E2z + volume E2n := by
        calc _ ≤ volume (E0 ∪ E1 ∪ E2z) + volume E2n := measure_union_le _ _
          _ ≤ volume (E0 ∪ E1) + volume E2z + volume E2n := by gcongr; exact measure_union_le _ _
          _ ≤ volume E0 + volume E1 + volume E2z + volume E2n := by gcongr; exact measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal ((b - a) / 24) + ENNReal.ofReal ((b - a) / 24) +
        ENNReal.ofReal ((b - a) / 24) := by
        gcongr
        · exact (h0 Q hQ₀).le
        · exact h1 Q hQ₁
        · exact h2 Q hQ₂
        · exact h3 Q hQ₃
    _ = ENNReal.ofReal ((b - a) / 8) := by
        rw [zero_add, ← ENNReal.ofReal_add hη.le hη.le,
          ← ENNReal.ofReal_add (by positivity) hη.le]
        congr 1; ring

end ExactOrderAlgebraic.Beresnevich
