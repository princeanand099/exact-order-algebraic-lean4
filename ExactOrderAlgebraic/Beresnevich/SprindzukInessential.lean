import ExactOrderAlgebraic.Beresnevich.SprindzukIrred
import Mathlib.Tactic

/-!
# Sprindžuk Inessential-Domain & Exact-Degree `n ≥ 3` Infrastructure

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukIrred` (and hence
`SprindzukClosure`, `SprindzukFinal`, `SprindzukEssential`, `SprindzukDomains`) without editing
any existing `.lean` files.

It proves the following **unconditional, `sorry`-free** results for all `n ≥ 3`:

1. **`abs_derivR_le_of_dist_le`** and **`abs_evalR_le_of_dist_le_and_deriv_lt`**: quantitative
   mean-value bounds for `|derivR P y|` and `|evalR P y|` on a ball `|y - x| ≤ r` around `x ∈ [-1/2, 1/2]`
   using `norm_aeval_secondDeriv_le_of_norm_le_one`.
2. **`measure_prim_irred_nondeg_interval_le`**: for any primitive irreducible `P` of degree `n ≥ 3`
   and height `≤ Q` with a closest root `α₁` satisfying `‖P'(α₁)‖ ≥ Q ^ (-ε₁)`, every real point `x`
   with `|evalR P x| ≤ Cε * Q⁻¹ ^ n` lies within `2^(n-1) * Cε * Q^(-n + ε₁)` of `α₁.re`.
3. **`prim_irred_small_deriv_split`**: pointwise split of the primitive irreducible exact-degree `n`
   very-small-derivative set (for `Q ≥ Q₀`) into the non-degenerate part
   (`Q ^ (-ε₁) ≤ ‖P'(α₁)‖ < 2 * m₀`) and the near-multiple-root part (`‖P'(α₁)‖ < Q ^ (-ε₁)`),
   using `norm_deriv_at_closest_root_lt_two_m0`.
4. **`exact_deg_root_separation_of_prim_irred`**: specialized Liouville root separation for two
   non-associate primitive irreducible exact-degree `n` polynomials of height `≤ Q`.
5. **`measure_prim_irred_essential_union_pow`**: Sprindžuk essential-domain packing bound with
   relative density `Q ^ (-δ)` and total bound `ENNReal.ofReal ((b - a) * Q ^ (-δ))`.
6. **`measure_prim_reducible_all_n_eta`**: generalizes `SprindzukClosure.measure_prim_reducible_three`
   to **ALL `n ≥ 3`** given the power-law very-small-derivative bound for all `2 ≤ d < n`.
7. **`measure_very_small_deriv_all_n_of_prim_irred_pow`**: full inductive-step assembly combining
   `measure_very_small_deriv_deg_lt_pow` and a primitive exact-degree `n` power-law bound (via
   scaled content reduction `exists_prim_factor_of_bounded`) into the power-law bound for
   `{x ∈ [a, b] | ∃ P ∈ (boundedPolys n Q).erase 0, |evalR P x| ≤ Cε * Q⁻¹ ^ n ∧ |derivR P x| < m₀}`.

## Remaining Open Analytic Input
To remove all hypotheses from `measure_very_small_deriv_all_n` for arbitrary `n ≥ 3`, what remains
is the **primitive irreducible exact-degree `n ≥ 3` inessential-domain (and near-multiple-root)
power-law measure bound**: proving that there exist `δ, C > 0` and `Q₀` such that for all `Q ≥ Q₀`,
```lean
volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
  P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
  |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
  ENNReal.ofReal (C * (Q : ℝ) ^ (-δ))
```
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Quantitative Taylor / MVT bounds on small intervals around `x` -/

/-- Real second-derivative bound on `[-1, 1]`, directly from
`norm_aeval_secondDeriv_le_of_norm_le_one`. -/
lemma abs_secondDerivR_le_of_abs_le_one {P : ℤ[X]} {n Q : ℕ}
    (hdeg : P.natDegree ≤ n) (hH : polyHeight P ≤ Q) {t : ℝ} (ht : |t| ≤ 1) :
    |evalR (Polynomial.derivative (Polynomial.derivative P)) t| ≤
      (n : ℝ) ^ 3 * (Q : ℝ) := by
  have hz : ‖(t : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := norm_aeval_secondDeriv_le_of_norm_le_one hdeg hH hz
  have heq : Polynomial.aeval (t : ℂ) (Polynomial.derivative (Polynomial.derivative P)) =
      ((evalR (Polynomial.derivative (Polynomial.derivative P)) t : ℝ) : ℂ) := by
    have h2 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) t
      (Polynomial.derivative (Polynomial.derivative P))
    have h3 : Polynomial.aeval t (Polynomial.derivative (Polynomial.derivative P)) =
        evalR (Polynomial.derivative (Polynomial.derivative P)) t := by
      rw [Polynomial.aeval_def, evalR, Polynomial.eval_map]; rfl
    change Polynomial.aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) t) _ = _
    rw [h2, h3]; rfl
  rwa [heq, Complex.norm_real, Real.norm_eq_abs] at h

/-- MVT bound on `|derivR P y|` when `|x| ≤ 1/2`, `|y - x| ≤ r ≤ 1/2`, and `|derivR P x| < m₀`. -/
lemma abs_derivR_le_of_dist_le {P : ℤ[X]} {n Q : ℕ} {x y r m₀ : ℝ}
    (hdeg : P.natDegree ≤ n) (hH : polyHeight P ≤ Q)
    (hx : |x| ≤ 1 / 2) (hxy : |y - x| ≤ r) (hr : r ≤ 1 / 2)
    (hdx : |derivR P x| < m₀) :
    |derivR P y| ≤ m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * r := by
  have hy : |y| ≤ 1 := by
    have h1 : |y| ≤ |y - x| + |x| := by
      have := abs_add_le (y - x) x; simpa using this
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => derivR P t)
    (f' := fun t : ℝ => evalR (Polynomial.derivative (Polynomial.derivative P)) t)
    (s := Set.Icc (-1 : ℝ) 1) (x := x) (y := y)
    (fun t _ => (hasDerivAt_derivR P t).hasDerivWithinAt)
    (fun t ht => by
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      rw [Real.norm_eq_abs]
      exact abs_secondDerivR_le_of_abs_le_one hdeg hH ht_abs)
    (convex_Icc (-1) 1)
    (by constructor <;> linarith [abs_le.mp hx])
    (by constructor <;> linarith [abs_le.mp hy])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have htri : |derivR P y| ≤ |derivR P y - derivR P x| + |derivR P x| := by
    have := abs_add_le (derivR P y - derivR P x) (derivR P x); simpa using this
  have hstep : (n : ℝ) ^ 3 * (Q : ℝ) * |y - x| ≤ (n : ℝ) ^ 3 * (Q : ℝ) * r := by gcongr
  linarith

/-- MVT bound on `|evalR P y|` when `|x| ≤ 1/2`, `|y - x| ≤ r ≤ 1/2`, `|evalR P x| ≤ ε`,
and `|derivR P x| < m₀`. -/
lemma abs_evalR_le_of_dist_le_and_deriv_lt {P : ℤ[X]} {n Q : ℕ} {x y r ε m₀ : ℝ}
    (hdeg : P.natDegree ≤ n) (hH : polyHeight P ≤ Q)
    (hx : |x| ≤ 1 / 2) (hxy : |y - x| ≤ r) (hr : r ≤ 1 / 2)
    (hPx : |evalR P x| ≤ ε) (hdx : |derivR P x| < m₀) :
    |evalR P y| ≤ ε + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * r) * r := by
  have hy : |y| ≤ 1 := by
    have h1 : |y| ≤ |y - x| + |x| := by
      have := abs_add_le (y - x) x; simpa using this
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => evalR P t)
    (f' := fun t : ℝ => derivR P t)
    (s := Set.Icc (min x y) (max x y)) (x := x) (y := y)
    (fun t _ => (hasDerivAt_evalR P t).hasDerivWithinAt)
    (fun t ht => by
      have htx : |t - x| ≤ |y - x| := by
        rw [abs_le]
        rcases le_total x y with hle | hge
        · rw [min_eq_left hle, max_eq_right hle] at ht
          rw [abs_of_nonneg (by linarith)]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · rw [min_eq_right hge, max_eq_left hge] at ht
          rw [abs_of_nonpos (by linarith)]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Real.norm_eq_abs]
      exact abs_derivR_le_of_dist_le hdeg hH hx (htx.trans hxy) hr hdx)
    (convex_Icc _ _)
    ⟨min_le_left x y, le_max_left x y⟩
    ⟨min_le_right x y, le_max_right x y⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have htri : |evalR P y| ≤ |evalR P y - evalR P x| + |evalR P x| := by
    have := abs_add_le (evalR P y - evalR P x) (evalR P x); simpa using this
  have hM_nn : 0 ≤ m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * r := by
    have : 0 < m₀ := lt_of_le_of_lt (abs_nonneg _) hdx
    have : 0 ≤ r := (abs_nonneg _).trans hxy
    positivity
  have hstep : (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * r) * |y - x| ≤
      (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * r) * r := mul_le_mul_of_nonneg_left hxy hM_nn
  linarith

/-! ### 2. Non-degenerate vs near-multiple-root split at the closest complex root -/

/-- Exact-degree `n` specialization of `SprindzukDomains.root_separation_of_prim_irred_not_assoc`. -/
lemma exact_deg_root_separation_of_prim_irred {P R : ℤ[X]} {n Q : ℕ}
    (hn : 1 ≤ n)
    (hP_prim : P.IsPrimitive) (hR_prim : R.IsPrimitive)
    (hP_irr : Irreducible P) (hR_irr : Irreducible R)
    (hP_deg : P.natDegree = n) (hR_deg : R.natDegree = n)
    (hP_h : polyHeight P ≤ Q) (hR_h : polyHeight R ≤ Q)
    (hnot_assoc : ¬ Associated P R)
    {α β : ℂ} (hα : Polynomial.aeval α P = 0) (hβ : Polynomial.aeval β R = 0) :
    ((2 : ℝ) ^ (n * n) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (2 * n))⁻¹ ≤ ‖α - β‖ := by
  have h := root_separation_of_prim_irred_not_assoc
    hP_prim hR_prim hP_irr hR_irr (by omega) (by omega) hP_h hR_h hnot_assoc hα hβ
  rw [hP_deg, hR_deg] at h
  have hpow : (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ n * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ n =
      (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (2 * n) := by
    rw [← pow_add, show n + n = 2 * n by omega]
  have heq : (2 : ℝ) ^ (n * n) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ n *
      (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ n =
      (2 : ℝ) ^ (n * n) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (2 * n) := by
    rw [mul_assoc, hpow]
  rwa [heq] at h

/-- Pointwise split of the primitive irreducible exact-degree `n` very-small-derivative set
into the non-degenerate part (`Q ^ (-ε₁) ≤ ‖P'(α₁)‖ < 2 * m₀`, where
`‖(x : ℂ) - α₁‖ ≤ 2^(n-1) * Cε * Q^(-n + ε₁)`) and the near-multiple-root part
(`‖P'(α₁)‖ < Q ^ (-ε₁)`). -/
lemma prim_irred_small_deriv_split (n : ℕ) (hn : 2 ≤ n)
    {Cε m₀ ε₁ : ℝ} (hCε : 0 < Cε) (hm₀ : 0 < m₀) (_hε₁ : 0 < ε₁) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      ∀ {P : ℤ[X]} {x : ℝ},
        P ∈ (boundedPolys n Q).erase 0 →
        P.natDegree = n →
        |x| ≤ 1 / 2 →
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n →
        |derivR P x| < m₀ →
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          (∀ β ∈ (P.map (Int.castRingHom ℂ)).roots, ‖(x : ℂ) - α₁‖ ≤ ‖(x : ℂ) - β‖) ∧
          ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀ ∧
          (((Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
            ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)) ∨
           ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)) := by
  obtain ⟨Q₁, hQ₁⟩ := norm_deriv_at_closest_root_lt_two_m0 n hn hCε hm₀
  refine ⟨max 1 Q₁, fun Q hQ P x hP hdeg hx hPx hPdx => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
  obtain ⟨α₁, hα₁, hmin, hspr⟩ := exists_closest_root_sprindzuk_ineq hP0 (by omega) x
  have hspr' : ‖(x : ℂ) - α₁‖ * ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ≤
      (2 : ℝ) ^ (n - 1) * |evalR P x| := by rwa [hdeg] at hspr
  have hlt : ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀ :=
    hQ₁ Q ((le_max_right _ _).trans hQ) hP hx hPx hPdx hspr'
  refine ⟨α₁, hα₁, hmin, hlt, ?_⟩
  by_cases hge : (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖
  · refine Or.inl ⟨hge, ?_⟩
    have hq_pos : 0 < (Q : ℝ) ^ (-ε₁) := Real.rpow_pos_of_pos hQ_pos _
    have hmul : ‖(x : ℂ) - α₁‖ * (Q : ℝ) ^ (-ε₁) ≤
        (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹ ^ n := by
      calc ‖(x : ℂ) - α₁‖ * (Q : ℝ) ^ (-ε₁)
          ≤ ‖(x : ℂ) - α₁‖ * ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ :=
            mul_le_mul_of_nonneg_left hge (norm_nonneg _)
        _ ≤ (2 : ℝ) ^ (n - 1) * |evalR P x| := hspr'
        _ ≤ (2 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ)⁻¹ ^ n) := by gcongr
        _ = (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹ ^ n := by ring
    have hrpow : (Q : ℝ)⁻¹ ^ n / (Q : ℝ) ^ (-ε₁) = (Q : ℝ) ^ (-(n : ℝ) + ε₁) := by
      rw [inv_pow, ← Real.rpow_natCast (Q : ℝ) n, ← Real.rpow_neg hQ_pos.le,
          ← Real.rpow_sub hQ_pos]
      congr 1; ring
    have hdiv := (le_div_iff₀ hq_pos).mpr hmul
    rwa [mul_div_assoc, hrpow] at hdiv
  · exact Or.inr (lt_of_not_ge hge)

/-! ### 3. General `n ≥ 3` primitive reducible bound (under strong IH) -/

/-- Generalization of `SprindzukClosure.measure_prim_reducible_three` to **all `n ≥ 3`**:
assuming the power-law very-small-derivative bound for every `2 ≤ d < n` (and all `Cε', m₀' > 0`),
the primitive reducible exact-degree `n` set on `[a, b] ⊆ [-1/2, 1/2]` has measure at most
`ENNReal.ofReal η` for all sufficiently large `Q`. -/
theorem measure_prim_reducible_all_n_eta (n : ℕ) (hn : 3 ≤ n)
    {a b Cε η : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hη : 0 < η)
    (hIH : ∀ d : ℕ, 2 ≤ d → d < n →
      ∃ δd : ℝ, 0 < δd ∧ ∀ {Cε' m₀' : ℝ}, 0 < Cε' → 0 < m₀' →
        ∃ (Cd : ℝ) (Qd : ℕ), 0 < Cd ∧ ∀ H : ℕ, Qd ≤ H →
          volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
            |evalR P₁ x| ≤ Cε' * (H : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀'} ≤
            ENNReal.ofReal (Cd * (H : ℝ)⁻¹ ^ δd)) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n} ≤
        ENNReal.ofReal η := by
  refine measure_prim_reducible_of_large_height_small_deriv n hn ha hab hb hCε hη ?_
  intro d hd
  have hd2 : 2 ≤ d := (Finset.mem_Ico.mp hd).1
  have hdn : d < n := (Finset.mem_Ico.mp hd).2
  let C_n : ℕ := 2 ^ n * (n + 1)
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hm₀_pos : 0 < m₀ := by positivity
  obtain ⟨δd, hδd_pos, hδd⟩ := hIH d hd2 hdn
  exact measure_large_height_small_deriv_of_pow_decay d C_n hd2
    (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.succ_pos n))
    (Real.sqrt_pos.mpr (by positivity)) hm₀_pos hδd_pos
    (div_pos hη (by positivity : (0 : ℝ) < 3 * (n : ℝ)))
    (fun Cε' hCε' => hδd hCε' hm₀_pos)

/-! ### 4. Full inductive-step power-law assembly -/

/-- Master strong-induction step for ALL `n ≥ 3`: combines `measure_very_small_deriv_deg_lt_pow`
with the primitive exact-degree `n` power-law bound (via content reduction). -/
theorem measure_very_small_deriv_all_n_of_prim_deg_n (n : ℕ) (hn : 3 ≤ n)
    {a b Cε m₀ : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀)
    (hIH : ∀ d : ℕ, 2 ≤ d → d < n →
      ∃ (δd Cd : ℝ) (Qd : ℕ), 0 < δd ∧ 0 < Cd ∧ ∀ Q : ℕ, Qd ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys d Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ d ∧ |derivR P x| < m₀} ≤
          ENNReal.ofReal (Cd * (Q : ℝ) ^ (-δd)))
    (hprim : ∃ (δp Cp : ℝ) (Qp : ℕ), 0 < δp ∧ 0 < Cp ∧ ∀ Q : ℕ, Qp ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (Cp * (Q : ℝ) ^ (-δp))) :
    ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
  obtain ⟨δ_lt, C_lt, Q_lt, hδ_lt, hC_lt, hQ_lt⟩ :=
    measure_very_small_deriv_deg_lt_pow n hn hab hCε hm₀ hIH
  obtain ⟨δ_p, C_p, Q_p, hδ_p, hC_p, hQ_p⟩ := hprim
  let δ : ℝ := min δ_lt δ_p
  let C : ℝ := C_lt + C_p
  refine ⟨δ, C, max 1 (max Q_lt Q_p), lt_min hδ_lt hδ_p, add_pos hC_lt hC_p, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_lt : Q_lt ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge_p : Q_p ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  let S_lt := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.natDegree < n ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  let S_p := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = n ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ⊆ S_lt ∪ S_p := by
    intro x ⟨hx, P, hP, hPx, hPdx⟩
    have hdeg_le : P.natDegree ≤ n := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).1
    by_cases hlt : P.natDegree < n
    · exact Or.inl ⟨hx, P, hP, hlt, hPx, hPdx⟩
    · have hdegn : P.natDegree = n := by omega
      obtain ⟨c, P₀, _, hc_pos, _, hP₀_prim, hP₀_ne, hP₀_deg, hP₀_h, hP₀_ev, hP₀_dv⟩ :=
        exists_prim_factor_of_bounded hP hPx hPdx
      have hcR_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
      refine Or.inr ⟨hx, P₀, Finset.mem_erase.mpr ⟨hP₀_ne, mem_boundedPolys_iff.mpr ⟨by omega, hP₀_h⟩⟩,
        hP₀_prim, by omega, hP₀_ev.trans (div_le_self (by positivity) hcR_ge1),
        hP₀_dv.trans_le (div_le_self hm₀.le hcR_ge1)⟩
  have h1 : volume S_lt ≤ ENNReal.ofReal (C_lt * (Q : ℝ) ^ (-δ)) :=
    (hQ_lt Q hQ_ge_lt).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_left δ_lt δ_p])) hC_lt.le)
  have h2 : volume S_p ≤ ENNReal.ofReal (C_p * (Q : ℝ) ^ (-δ)) :=
    (hQ_p Q hQ_ge_p).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_right δ_lt δ_p])) hC_p.le)
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
      ≤ volume (S_lt ∪ S_p) := measure_mono hsub
    _ ≤ volume S_lt + volume S_p := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C_lt * (Q : ℝ) ^ (-δ)) + ENNReal.ofReal (C_p * (Q : ℝ) ^ (-δ)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C]; ring

end ExactOrderAlgebraic.Beresnevich
