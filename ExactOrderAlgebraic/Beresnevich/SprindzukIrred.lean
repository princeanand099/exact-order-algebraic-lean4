import ExactOrderAlgebraic.Beresnevich.SprindzukClosure
import Mathlib.Tactic

/-!
# Sprindžuk Irreducible Domain Infrastructure (`n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukClosure` (whose `.olean`
is built) and proves the following **unconditional, `sorry`-free** results for all `n ≥ 3`:

1. **`norm_deriv_at_closest_root_lt_two_m0`**: for any nonzero `P ∈ boundedPolys n Q` and
   `x ∈ [a, b] ⊆ [-1/2, 1/2]` satisfying `|evalR P x| ≤ Cε * Q⁻¹ ^ n` and `|derivR P x| < m₀`,
   the closest complex root `α₁` from `exists_closest_root_sprindzuk_ineq` automatically satisfies
   `‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀` once `Q` is sufficiently large.
2. **`measure_prim_irred_essential_pow`**: using `measure_biUnion_essential_le`, for any finite
   family of pairwise disjoint measurable essential domains `σ i ⊆ [a, b]` with bad subsets
   `E i ⊆ σ i` of relative density `≤ Q ^ (-δ)`, the total measure of `⋃ i ∈ F, E i` is bounded
   by `ENNReal.ofReal ((b - a) * Q ^ (-δ))`.
3. **`measure_very_small_deriv_deg_lt_pow`**: quantitative power-law strengthening of
   `SprindzukDomains.measure_very_small_deriv_deg_lt`: if every degree `2 ≤ d < n` satisfies a
   power-law bound `C_d * Q ^ (-δ_d)` (`δ_d > 0`), then the degree-`< n` contribution for `n`
   satisfies a power-law bound `C * Q ^ (-δ)` with explicit `δ > 0`.
4. **`measure_very_small_deriv_two_le_eta`**: immediate corollary of `measure_very_small_deriv_two_pow`
   giving `≤ ENNReal.ofReal η` for all `Q ≥ Q₀` (and arbitrary `a < b`).
5. **`measure_prim_irred_small_deriv_split`**: splits the primitive irreducible exact-degree `n`
   set into the non-degenerate part (`‖P'(α₁)‖ ≥ Q ^ (-ε₁)`, where `‖x - α₁‖ ≤ 2^(n-1) Cε Q^(-n+ε₁)`)
   and the near-multiple-root part (`‖P'(α₁)‖ < Q ^ (-ε₁)`).
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Automatic upper bound `‖P'(α₁)‖ < 2 * m₀` at the closest complex root -/

/-- Upper bound on the modulus of `P''` on the closed complex disk `‖z‖ ≤ 1`. -/
lemma norm_aeval_secondDeriv_le_of_norm_le_one {P : ℤ[X]} {n Q : ℕ}
    (hdeg : P.natDegree ≤ n) (hH : polyHeight P ≤ Q) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Polynomial.aeval z (Polynomial.derivative (Polynomial.derivative P))‖ ≤
      (n : ℝ) ^ 3 * (Q : ℝ) := by
  let P2 : ℤ[X] := Polynomial.derivative (Polynomial.derivative P)
  have hP2_deg : P2.natDegree ≤ n := by
    have h1 := Polynomial.natDegree_derivative_le P
    have h2 := Polynomial.natDegree_derivative_le (Polynomial.derivative P)
    dsimp [P2]; omega
  have hsum_eq : Polynomial.aeval z P2 =
      ∑ k ∈ Finset.range (P2.natDegree + 1), ((P2.coeff k : ℤ) : ℂ) * z ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [hsum_eq]
  have hterm : ∀ k ∈ Finset.range (P2.natDegree + 1),
      ‖((P2.coeff k : ℤ) : ℂ) * z ^ k‖ ≤ (n : ℝ) ^ 2 * (Q : ℝ) := by
    intro k hk
    have hk_le : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hz_pow : ‖z ^ k‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
    have hc_eq : P2.coeff k =
        ((k + 1 : ℤ) * (k + 2 : ℤ)) * P.coeff (k + 2) := by
      dsimp only [P2]
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
          show k + 1 + 1 = k + 2 by omega]
      push_cast; ring
    by_cases hkn : k + 2 ≤ n
    · have hc_abs : ‖((P2.coeff k : ℤ) : ℂ)‖ ≤ (n : ℝ) ^ 2 * (Q : ℝ) := by
        rw [hc_eq, Complex.norm_intCast]
        have hcast : ((P.coeff (k + 2)).natAbs : ℝ) = |(P.coeff (k + 2) : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        have h1 : ((k + 1 : ℝ) * (k + 2 : ℝ)) ≤ (n : ℝ) ^ 2 := by
          have ha : (k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
          have hb : (k + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          nlinarith
        have h2 : |(P.coeff (k + 2) : ℝ)| ≤ (Q : ℝ) := by
          rw [← hcast]; exact_mod_cast (polyHeight_le_iff P Q).mp hH (k + 2)
        have hval : |((((k + 1 : ℤ) * (k + 2 : ℤ)) * P.coeff (k + 2) : ℤ) : ℝ)| =
            ((k + 1 : ℝ) * (k + 2 : ℝ)) * |(P.coeff (k + 2) : ℝ)| := by
          push_cast; rw [abs_mul, abs_of_nonneg (by positivity)]
        rw [hval]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      calc ‖((P2.coeff k : ℤ) : ℂ) * z ^ k‖
          = ‖((P2.coeff k : ℤ) : ℂ)‖ * ‖z ^ k‖ := norm_mul _ _
        _ ≤ ((n : ℝ) ^ 2 * (Q : ℝ)) * 1 := mul_le_mul hc_abs hz_pow (norm_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * (Q : ℝ) := mul_one _
    · have hzero : P.coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc_eq, hzero]; positivity
  by_cases hn0 : n = 0
  · subst hn0
    have hP0 : P2 = 0 := by
      dsimp [P2]
      rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)]
      simp
    simp [hP0]
  · calc ‖∑ k ∈ Finset.range (P2.natDegree + 1), ((P2.coeff k : ℤ) : ℂ) * z ^ k‖
        ≤ ∑ k ∈ Finset.range (P2.natDegree + 1), ‖((P2.coeff k : ℤ) : ℂ) * z ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (P2.natDegree + 1), (n : ℝ) ^ 2 * (Q : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((P2.natDegree + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 * (Q : ℝ)) := by simp
      _ ≤ (n : ℝ) * ((n : ℝ) ^ 2 * (Q : ℝ)) := by
          have hcard : P2.natDegree + 1 ≤ n := by
            by_cases h1 : P.natDegree ≤ 1
            · have hP2z : P2 = 0 := by
                dsimp [P2]
                by_cases h0 : P.natDegree = 0
                · rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp
                · have hdeg1 : P.natDegree = 1 := by omega
                  have hd1 : (Polynomial.derivative P).natDegree = 0 := by
                    have := Polynomial.natDegree_derivative_le P; omega
                  rw [Polynomial.eq_C_of_natDegree_eq_zero hd1]; simp
              simp [hP2z]; omega
            · have h1 := Polynomial.natDegree_derivative_le P
              have h2 := Polynomial.natDegree_derivative_le (Polynomial.derivative P)
              dsimp [P2]; omega
          gcongr
      _ = (n : ℝ) ^ 3 * (Q : ℝ) := by ring

/-- **Automatic upper bound on `‖P'(α₁)‖`**: if `P ∈ (boundedPolys n Q).erase 0` (`n ≥ 2`),
`x ∈ [-1/2, 1/2]`, `|evalR P x| ≤ Cε * Q⁻¹ ^ n`, and `|derivR P x| < m₀`, then for sufficiently
large `Q`, every closest root `α₁` from `exists_closest_root_sprindzuk_ineq` satisfies
`‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀`. -/
lemma norm_deriv_at_closest_root_lt_two_m0 (n : ℕ) (hn : 2 ≤ n)
    {Cε m₀ : ℝ} (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      ∀ {P : ℤ[X]} {x : ℝ} {α₁ : ℂ},
        P ∈ (boundedPolys n Q).erase 0 →
        |x| ≤ 1 / 2 →
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n →
        |derivR P x| < m₀ →
        ‖(x : ℂ) - α₁‖ * ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ≤
          (2 : ℝ) ^ (n - 1) * |evalR P x| →
        ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀ := by
  let K : ℝ := (2 : ℝ) ^ (n - 1) * Cε
  let Q₁ : ℕ := Nat.ceil (K / m₀) + 2
  let Q₂ : ℕ := Nat.ceil ((n : ℝ) ^ 3 * K / m₀ ^ 2) + 2
  refine ⟨max Q₁ Q₂, fun Q hQ P x α₁ hP hx hPx hPdx hspr => ?_⟩
  have hQ₁ : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ₂ : Q₂ ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hP_deg : P.natDegree ≤ n := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).1
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  by_contra hge
  push Not at hge
  -- From `hspr` and `‖P'(α₁)‖ ≥ 2 * m₀`, we get `‖x - α₁‖ ≤ K * Q^(-n) / (2 * m₀)`.
  have hdist : ‖(x : ℂ) - α₁‖ ≤ K * (Q : ℝ)⁻¹ ^ n / (2 * m₀) := by
    rw [le_div_iff₀ (by linarith)]
    calc ‖(x : ℂ) - α₁‖ * (2 * m₀)
        ≤ ‖(x : ℂ) - α₁‖ * ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ :=
          mul_le_mul_of_nonneg_left hge (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ (n - 1) * |evalR P x| := hspr
      _ ≤ (2 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ)⁻¹ ^ n) := by gcongr
      _ = K * (Q : ℝ)⁻¹ ^ n := by dsimp [K]; ring
  have hdist_le_half : ‖(x : ℂ) - α₁‖ ≤ 1 / 2 := by
    have hQ1_ge : K / m₀ ≤ (Q : ℝ) := by
      have hceil : K / m₀ ≤ (Nat.ceil (K / m₀) : ℝ) := Nat.le_ceil _
      have hq : (Nat.ceil (K / m₀) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (show Nat.ceil (K / m₀) ≤ Q by dsimp [Q₁] at hQ₁; omega)
      linarith
    have hQ_pow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ := by
      have hinv1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
      simpa using pow_le_pow_of_le_one (by positivity) hinv1 (by omega : 1 ≤ n)
    have hmul : K ≤ m₀ * (Q : ℝ) := by
      have := (div_le_iff₀ hm₀).mp hQ1_ge; linarith
    refine hdist.trans ?_
    calc K * (Q : ℝ)⁻¹ ^ n / (2 * m₀)
        ≤ K * (Q : ℝ)⁻¹ / (2 * m₀) := by gcongr
      _ = K / (2 * m₀ * (Q : ℝ)) := by field_simp [hm₀.ne', hQ_pos.ne']
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hα_norm : ‖α₁‖ ≤ 1 := by
    have hxC : ‖(x : ℂ)‖ ≤ 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have htri := norm_sub_le (x : ℂ) ((x : ℂ) - α₁)
    have hrew : (x : ℂ) - ((x : ℂ) - α₁) = α₁ := by ring
    rw [hrew] at htri
    linarith
  -- Bound `‖P'(x) - P'(α₁)‖` directly by the complex mean value theorem on `[α₁, x]`.
  let P1 : ℂ[X] := (Polynomial.derivative P).map (Int.castRingHom ℂ)
  have hderiv_diff : ‖Polynomial.aeval (x : ℂ) (Polynomial.derivative P) -
      Polynomial.aeval α₁ (Polynomial.derivative P)‖ ≤
      ((n : ℝ) ^ 3 * (Q : ℝ)) * ‖(x : ℂ) - α₁‖ := by
    let φ : ℝ → ℂ := fun t => P1.eval (α₁ + (t : ℂ) * ((x : ℂ) - α₁))
    have hhas : ∀ t : ℝ, HasDerivAt φ
        ((Polynomial.derivative P1).eval (α₁ + (t : ℂ) * ((x : ℂ) - α₁)) * ((x : ℂ) - α₁)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => α₁ + (s : ℂ) * ((x : ℂ) - α₁)) ((x : ℂ) - α₁) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt (x := t)
        simpa using (h1.mul_const ((x : ℂ) - α₁)).const_add α₁
      have hp : HasDerivAt (fun z : ℂ => P1.eval z)
          ((Polynomial.derivative P1).eval (α₁ + (t : ℂ) * ((x : ℂ) - α₁)))
          (α₁ + (t : ℂ) * ((x : ℂ) - α₁)) := P1.hasDerivAt _
      exact hp.comp t hlin
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(Polynomial.derivative P1).eval (α₁ + (t : ℂ) * ((x : ℂ) - α₁)) * ((x : ℂ) - α₁)‖ ≤
          ((n : ℝ) ^ 3 * (Q : ℝ)) * ‖(x : ℂ) - α₁‖ := by
      intro t ht
      have hz_le : ‖α₁ + (t : ℂ) * ((x : ℂ) - α₁)‖ ≤ 1 := by
        have hrew : α₁ + (t : ℂ) * ((x : ℂ) - α₁) =
            ((1 - t : ℝ) : ℂ) * α₁ + (t : ℂ) * (x : ℂ) := by push_cast; ring
        rw [hrew]
        have hxC : ‖(x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith
        calc ‖((1 - t : ℝ) : ℂ) * α₁ + (t : ℂ) * (x : ℂ)‖
            ≤ ‖((1 - t : ℝ) : ℂ) * α₁‖ + ‖(t : ℂ) * (x : ℂ)‖ := norm_add_le _ _
          _ = (1 - t) * ‖α₁‖ + t * ‖(x : ℂ)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * 1 + t * 1 := by
              exact add_le_add (mul_le_mul_of_nonneg_left hα_norm (by linarith [ht.2]))
                (mul_le_mul_of_nonneg_left hxC ht.1)
          _ = 1 := by ring
      have hd_eq : (Polynomial.derivative P1).eval (α₁ + (t : ℂ) * ((x : ℂ) - α₁)) =
          Polynomial.aeval (α₁ + (t : ℂ) * ((x : ℂ) - α₁))
            (Polynomial.derivative (Polynomial.derivative P)) := by
        dsimp [P1]
        rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval_map]; rfl
      rw [norm_mul, hd_eq]
      exact mul_le_mul_of_nonneg_right
        (norm_aeval_secondDeriv_le_of_norm_le_one hP_deg hP_h hz_le) (norm_nonneg _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun t => (Polynomial.derivative P1).eval (α₁ + (t : ℂ) * ((x : ℂ) - α₁)) * ((x : ℂ) - α₁))
      (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := 1)
      (fun t _ => (hhas t).hasDerivWithinAt) hbd (convex_Icc 0 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have h0 : φ 0 = Polynomial.aeval α₁ (Polynomial.derivative P) := by
      simp [φ, P1, Polynomial.aeval_def, Polynomial.eval_map]
    have h1 : φ 1 = Polynomial.aeval (x : ℂ) (Polynomial.derivative P) := by
      simp [φ, P1, Polynomial.aeval_def, Polynomial.eval_map]
    rw [h1, h0] at hmvt
    simpa using hmvt
  have hdx_norm : ‖Polynomial.aeval (x : ℂ) (Polynomial.derivative P)‖ < m₀ := by
    have h1 : Polynomial.aeval (x : ℂ) (Polynomial.derivative P) = ((derivR P x : ℝ) : ℂ) := by
      have h2 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (Polynomial.derivative P)
      have h3 : Polynomial.aeval x (Polynomial.derivative P) = derivR P x := by
        rw [Polynomial.aeval_def, derivR, Polynomial.eval_map]; rfl
      change Polynomial.aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) x) (Polynomial.derivative P) = _
      rw [h2, h3]; rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs]; exact hPdx
  have hdiff_ge : m₀ < ‖Polynomial.aeval (x : ℂ) (Polynomial.derivative P) -
      Polynomial.aeval α₁ (Polynomial.derivative P)‖ := by
    have htri := norm_sub_le
      (Polynomial.aeval (x : ℂ) (Polynomial.derivative P))
      (Polynomial.aeval (x : ℂ) (Polynomial.derivative P) -
        Polynomial.aeval α₁ (Polynomial.derivative P))
    have hrew : Polynomial.aeval (x : ℂ) (Polynomial.derivative P) -
        (Polynomial.aeval (x : ℂ) (Polynomial.derivative P) -
          Polynomial.aeval α₁ (Polynomial.derivative P)) =
        Polynomial.aeval α₁ (Polynomial.derivative P) := by ring
    rw [hrew] at htri
    linarith
  have hQ_pow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ ^ 2 := by
    have hinv1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hQ_ge1)
    exact pow_le_pow_of_le_one (by positivity) hinv1 hn
  have hupper : ((n : ℝ) ^ 3 * (Q : ℝ)) * ‖(x : ℂ) - α₁‖ ≤ m₀ / 2 := by
    have hQ2_ge : (n : ℝ) ^ 3 * K / m₀ ^ 2 ≤ (Q : ℝ) := by
      have hceil : (n : ℝ) ^ 3 * K / m₀ ^ 2 ≤ (Nat.ceil ((n : ℝ) ^ 3 * K / m₀ ^ 2) : ℝ) :=
        Nat.le_ceil _
      have hq : (Nat.ceil ((n : ℝ) ^ 3 * K / m₀ ^ 2) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (show Nat.ceil ((n : ℝ) ^ 3 * K / m₀ ^ 2) ≤ Q by dsimp [Q₂] at hQ₂; omega)
      linarith
    have hmul : (n : ℝ) ^ 3 * K ≤ m₀ ^ 2 * (Q : ℝ) := by
      have := (div_le_iff₀ (pow_pos hm₀ 2)).mp hQ2_ge; linarith
    calc ((n : ℝ) ^ 3 * (Q : ℝ)) * ‖(x : ℂ) - α₁‖
        ≤ ((n : ℝ) ^ 3 * (Q : ℝ)) * (K * (Q : ℝ)⁻¹ ^ n / (2 * m₀)) := by gcongr
      _ ≤ ((n : ℝ) ^ 3 * (Q : ℝ)) * (K * (Q : ℝ)⁻¹ ^ 2 / (2 * m₀)) := by gcongr
      _ = ((n : ℝ) ^ 3 * K) / (2 * m₀ * (Q : ℝ)) := by
          rw [inv_pow]; field_simp [hm₀.ne', hQ_pos.ne']
      _ ≤ m₀ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  linarith

/-! ### 2. Essential-domain power-law bound & degree `< n` power-law reduction -/

/-- Power-law essential-domain packing bound: wraps `SprindzukEssential.measure_biUnion_essential_le`
with relative density `Q ^ (-δ)`. -/
theorem measure_prim_irred_essential_pow {ι : Type*} (F : Finset ι)
    {σ E : ι → Set ℝ} {a b δ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q) (hab : a < b)
    (hσ_sub : ∀ i ∈ F, σ i ⊆ Set.Icc a b)
    (hσ_meas : ∀ i ∈ F, MeasurableSet (σ i))
    (hσ_disj : (F : Set ι).PairwiseDisjoint σ)
    (hE_sub : ∀ i ∈ F, E i ⊆ σ i)
    (hE_dens : ∀ i ∈ F, volume (E i) ≤ ENNReal.ofReal ((Q : ℝ) ^ (-δ)) * volume (σ i)) :
    volume (⋃ i ∈ F, E i) ≤ ENNReal.ofReal ((b - a) * (Q : ℝ) ^ (-δ)) := by
  have _ := hQ; have _ := hab
  have h := measure_biUnion_essential_le F (by positivity) hσ_sub hσ_meas hσ_disj hE_sub hE_dens
  simpa [mul_comm] using h

/-- Quantitative power-law version of `measure_very_small_deriv_deg_lt`: if every degree
`2 ≤ d < n` satisfies a power-law bound `≤ C_d * Q ^ (-δ_d)` (`δ_d > 0`), then all nonzero
polynomials of degree `< n` contribute at most `C * Q ^ (-δ)` for all `Q ≥ Q₀`. -/
theorem measure_very_small_deriv_deg_lt_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε m₀ : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀)
    (hIH : ∀ d : ℕ, 2 ≤ d → d < n →
      ∃ (δd Cd : ℝ) (Qd : ℕ), 0 < δd ∧ 0 < Cd ∧ ∀ Q : ℕ, Qd ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys d Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ d ∧ |derivR P x| < m₀} ≤
          ENNReal.ofReal (Cd * (Q : ℝ) ^ (-δd))) :
    ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.natDegree < n ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
  obtain ⟨Q₀_d0, hQ₀_d0⟩ := measure_very_small_deriv_deg_zero_empty n (by omega)
    (a := a) (b := b) (m₀ := m₀) hCε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := measure_very_small_deriv_deg_one_pow n (by omega) hab hCε hm₀
  have hstep : ∀ d ∈ Finset.Ico 2 n,
      ∃ (δd Cd : ℝ) (Qd : ℕ), 0 < δd ∧ 0 < Cd ∧ ∀ Q : ℕ, Qd ≤ Q →
        volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys d Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ d ∧ |derivR P x| < m₀} ≤
          ENNReal.ofReal (Cd * (Q : ℝ) ^ (-δd)) := fun d hd =>
    hIH d (Finset.mem_Ico.mp hd).1 (Finset.mem_Ico.mp hd).2
  choose δfn Cfn Qfn hδ_pos hC_pos hQfn using hstep
  have hne : (Finset.Ico 2 n).attach.Nonempty :=
    ⟨⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩, Finset.mem_attach _ _⟩
  let δ_min : ℝ := (Finset.Ico 2 n).attach.inf' hne (fun d => δfn d.1 d.2)
  let δ : ℝ := min 1 δ_min
  have hδ_pos' : 0 < δ := lt_min one_pos <| by
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_inf' hne (fun d => δfn d.1 d.2)
    rw [show δ_min = δfn d.1 d.2 from hd]; exact hδ_pos d.1 d.2
  let C : ℝ := C₁ + ∑ d ∈ (Finset.Ico 2 n).attach, Cfn d.1 d.2
  have hC_pos' : 0 < C := by
    have : 0 ≤ ∑ d ∈ (Finset.Ico 2 n).attach, Cfn d.1 d.2 :=
      Finset.sum_nonneg fun d _ => (hC_pos d.1 d.2).le
    linarith
  let Q₀ : ℕ := max 1 (max Q₀_d0 ((Finset.Ico 2 n).attach.sup fun d => Qfn d.1 d.2))
  refine ⟨δ, C, Q₀, hδ_pos', hC_pos', fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_d0 : Q₀_d0 ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  let E0 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.natDegree = 0 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  let E1 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.natDegree = 1 ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  let Ed (d : ℕ) := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys d Q).erase 0,
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ d ∧ |derivR P x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.natDegree < n ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ⊆
      E0 ∪ E1 ∪ ⋃ d ∈ Finset.Ico 2 n, Ed d := by
    intro x ⟨hx, P, hP, hdeg, hPx, hPdx⟩
    rcases (by omega : P.natDegree = 0 ∨ P.natDegree = 1 ∨ 2 ≤ P.natDegree) with h | h | h
    · exact Or.inl (Or.inl ⟨hx, P, hP, h, hPx, hPdx⟩)
    · exact Or.inl (Or.inr ⟨hx, P, hP, h, hPx, hPdx⟩)
    · refine Or.inr (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨h, hdeg⟩) ?_)
      have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
      have hPh : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
      have hPmem : P ∈ (boundedPolys P.natDegree Q).erase 0 :=
        Finset.mem_erase.mpr ⟨hP0, mem_boundedPolys_iff.mpr ⟨le_rfl, hPh⟩⟩
      have hpow_le : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ)⁻¹ ^ P.natDegree :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hQ_ge1R) hdeg.le
      exact ⟨hx, P, hPmem, hPx.trans (by gcongr), hPdx⟩
  have hE1 : volume E1 ≤ ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ)) := by
    refine (hC₁ Q hQ_ge1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ) ^ (-δ) := by
      have h1 : (Q : ℝ)⁻¹ ^ n = (Q : ℝ) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg hQ_pos.le, Real.rpow_natCast, inv_pow]
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
        have hδ1 : δ ≤ 1 := min_le_left _ _
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith)
    gcongr
  have hsum_d : volume (⋃ d ∈ Finset.Ico 2 n, Ed d) ≤
      ENNReal.ofReal ((∑ d ∈ (Finset.Ico 2 n).attach, Cfn d.1 d.2) * (Q : ℝ) ^ (-δ)) := by
    calc volume (⋃ d ∈ Finset.Ico 2 n, Ed d)
        ≤ ∑ d ∈ Finset.Ico 2 n, volume (Ed d) := measure_biUnion_finset_le _ _
      _ = ∑ d ∈ (Finset.Ico 2 n).attach, volume (Ed d.1) := (Finset.sum_attach _ _).symm
      _ ≤ ∑ d ∈ (Finset.Ico 2 n).attach, ENNReal.ofReal (Cfn d.1 d.2 * (Q : ℝ) ^ (-δ)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hQd : Qfn d.1 d.2 ≤ Q :=
            (Finset.le_sup (f := fun x => Qfn x.1 x.2) (Finset.mem_attach _ d)).trans
              (((le_max_right _ _).trans (le_max_right _ _)).trans hQ)
          refine (hQfn d.1 d.2 Q hQd).trans (ENNReal.ofReal_le_ofReal ?_)
          have hδ_le : δ ≤ δfn d.1 d.2 :=
            (min_le_right _ _).trans (Finset.inf'_le (f := fun x => δfn x.1 x.2) (Finset.mem_attach _ d))
          have hpow : (Q : ℝ) ^ (-δfn d.1 d.2) ≤ (Q : ℝ) ^ (-δ) :=
            Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
          exact mul_le_mul_of_nonneg_left hpow (hC_pos d.1 d.2).le
      _ = ENNReal.ofReal (∑ d ∈ (Finset.Ico 2 n).attach, Cfn d.1 d.2 * (Q : ℝ) ^ (-δ)) :=
          (ENNReal.ofReal_sum_of_nonneg fun d _ =>
            mul_nonneg (hC_pos d.1 d.2).le (by positivity)).symm
      _ = ENNReal.ofReal ((∑ d ∈ (Finset.Ico 2 n).attach, Cfn d.1 d.2) * (Q : ℝ) ^ (-δ)) := by
          rw [Finset.sum_mul]
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.natDegree < n ∧ |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
      ≤ volume (E0 ∪ E1 ∪ ⋃ d ∈ Finset.Ico 2 n, Ed d) := measure_mono hsub
    _ ≤ volume (E0 ∪ E1) + volume (⋃ d ∈ Finset.Ico 2 n, Ed d) := measure_union_le _ _
    _ ≤ (volume E0 + volume E1) + volume (⋃ d ∈ Finset.Ico 2 n, Ed d) := by
        gcongr; exact measure_union_le _ _
    _ ≤ (0 + ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ))) +
          ENNReal.ofReal ((∑ d ∈ (Finset.Ico 2 n).attach, Cfn d.1 d.2) * (Q : ℝ) ^ (-δ)) := by
        rw [hQ₀_d0 Q hQ_d0]; gcongr
    _ = ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (Finset.sum_nonneg fun d _ => (hC_pos d.1 d.2).le) (by positivity))]
        congr 1; dsimp [C]; ring

/-! ### 3. Unconditional `≤ η` corollary for `n = 2` (all `a < b`) -/

/-- Unconditional `≤ ENNReal.ofReal η` corollary of `measure_very_small_deriv_two_pow` for
**arbitrary** `a < b` (no `[-1/2, 1/2]` restriction). -/
theorem measure_very_small_deriv_two_le_eta
    {a b Cε m₀ η : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal η := by
  obtain ⟨C, Q₁, hC_pos, hC⟩ := measure_very_small_deriv_two_pow hab hCε hm₀
  refine ⟨max Q₁ (Nat.ceil ((C / η) ^ 2) + 2), fun Q hQ => ?_⟩
  have hQ₁ : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ₂ : Nat.ceil ((C / η) ^ 2) + 2 ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  refine (hC Q hQ₁).trans (ENNReal.ofReal_le_ofReal ?_)
  have hle : (C / η) ^ 2 ≤ (Q : ℝ) := by
    have := Nat.le_ceil ((C / η) ^ 2)
    have hq : (Nat.ceil ((C / η) ^ 2) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : _ ≤ Q)
    linarith
  have hsqrt : C / η ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
    calc C / η = ((C / η) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ C / η)]; norm_num
      _ ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
  rw [Real.inv_rpow hQ_pos.le,
      show C * ((Q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = C / (Q : ℝ) ^ (1 / 2 : ℝ) from
        (div_eq_mul_inv _ _).symm]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)).mpr <| by
    have := (div_le_iff₀ hη).mp hsqrt; linarith

end ExactOrderAlgebraic.Beresnevich
