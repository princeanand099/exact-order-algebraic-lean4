import ExactOrderAlgebraic.Beresnevich.MinkowskiAndProp1
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Very Small Derivative Measure Bound

For `n = 2`, this module gives a completely elementary, self-contained proof that the measure of
```
{x ∈ [a, b] | ∃ P ∈ (boundedPolys 2 Q).erase 0,
  P.natDegree = 2 ∧ Irreducible P ∧
  |evalR P x| ≤ Cε * Q⁻¹ ^ 2 ∧ |derivR P x| < m₀}
```
is at most `(b - a) / 8` for all sufficiently large `Q`, using the discriminant identity
`P'(x)^2 - 4 a_2 P(x) = a_1^2 - 4 a_2 a_0` and the elementary divisor bound `d(N)^4 ≤ 41^6 * N`.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Elementary divisor bound `d(N)^4 ≤ 41^6 * N` -/

private lemma succ_pow_four_le_16_pow (e : ℕ) : (e + 1) ^ 4 ≤ 16 ^ e := by
  have h2 : e + 1 ≤ 2 ^ e := by
    induction e with
    | zero => norm_num
    | succ k ih =>
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
  calc (e + 1) ^ 4 ≤ (2 ^ e) ^ 4 := Nat.pow_le_pow_left h2 4
    _ = 2 ^ (e * 4) := (pow_mul 2 e 4).symm
    _ = 2 ^ (4 * e) := by rw [mul_comm]
    _ = (2 ^ 4) ^ e := pow_mul 2 4 e
    _ = 16 ^ e := by norm_num

private lemma succ_pow_four_le_41_mul_2_pow (e : ℕ) : (e + 1) ^ 4 ≤ 41 * 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 6
    · interval_cases k <;> norm_num
    · have hk6 : 6 ≤ k := by omega
      have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
        have h1 : (k + 2) ^ 4 = k ^ 4 + 8 * k ^ 3 + 24 * k ^ 2 + 32 * k + 16 := by ring
        have h2 : 2 * (k + 1) ^ 4 = 2 * k ^ 4 + 8 * k ^ 3 + 12 * k ^ 2 + 8 * k + 2 := by ring
        rw [h1, h2]
        have hsq : 12 * k ^ 2 + 24 * k + 14 ≤ k ^ 4 := by
          have hk2 : 36 ≤ k ^ 2 := by nlinarith
          nlinarith
        omega
      rw [pow_succ]
      calc (k + 1 + 1) ^ 4 = (k + 2) ^ 4 := by ring
        _ ≤ 2 * (k + 1) ^ 4 := hstep
        _ ≤ 2 * (41 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 41 * (2 ^ k * 2) := by ring

/-- Elementary divisor bound: `d(N)^4 ≤ 41^6 * N` for every positive integer `N`. -/
lemma card_divisors_pow_four_le {N : ℕ} (hN : 0 < N) :
    (Nat.divisors N).card ^ 4 ≤ 41 ^ 6 * N := by
  have hcard : (Nat.divisors N).card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
    Nat.card_divisors hN.ne'
  rw [hcard, ← Finset.prod_pow]
  have hfactor : ∀ p ∈ N.primeFactors,
      (N.factorization p + 1) ^ 4 ≤ (if p < 16 then 41 else 1) * p ^ N.factorization p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    split_ifs with hlt
    · calc (N.factorization p + 1) ^ 4
          ≤ 41 * 2 ^ N.factorization p := succ_pow_four_le_41_mul_2_pow _
        _ ≤ 41 * p ^ N.factorization p :=
            Nat.mul_le_mul_left 41 (Nat.pow_le_pow_left hp_ge2 _)
    · rw [one_mul]
      calc (N.factorization p + 1) ^ 4
          ≤ 16 ^ N.factorization p := succ_pow_four_le_16_pow _
        _ ≤ p ^ N.factorization p := Nat.pow_le_pow_left (by omega) _
  have hprod_le :
      ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ 4 ≤
        (∏ p ∈ N.primeFactors, if p < 16 then (41 : ℕ) else 1) *
          ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    rw [← Finset.prod_mul_distrib]
    gcongr with p hp
    exact hfactor p hp
  have hprod_eq : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hN.ne'
  have hconst_le : (∏ p ∈ N.primeFactors, if p < 16 then (41 : ℕ) else 1) ≤ 41 ^ 6 := by
    let small : Finset ℕ := (Finset.range 16).filter Nat.Prime
    have hsmall_card : small.card = 6 := by decide
    have hsub : N.primeFactors.filter (fun p => p < 16) ⊆ small := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, small] at hp ⊢
      exact ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    calc (∏ p ∈ N.primeFactors, if p < 16 then (41 : ℕ) else 1)
        = ∏ _p ∈ N.primeFactors.filter (fun p => p < 16), (41 : ℕ) := by
          rw [Finset.prod_filter]
      _ = 41 ^ (N.primeFactors.filter (fun p => p < 16)).card := by
          simp
      _ ≤ 41 ^ small.card := Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card hsub)
      _ = 41 ^ 6 := by rw [hsmall_card]
  rw [hprod_eq] at hprod_le
  exact hprod_le.trans (Nat.mul_le_mul_right N hconst_le)

/-! ### 2. Counting quadratic polynomials with bounded positive discriminant -/

private lemma card_quad_bounded_disc (Q M : ℕ) (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hMQ : M ≤ Q ^ 2) :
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
      have ha0_1 : P₁.coeff 0 = 0 := by
        have hmul : P₁.coeff 2 * P₁.coeff 0 = 0 := by linarith [h1.2]
        exact (mul_eq_zero.mp hmul).resolve_left ha2_1
      have ha0_2 : P₂.coeff 0 = 0 := by
        have hmul : P₂.coeff 2 * P₂.coeff 0 = 0 := by linarith [h2.2]
        exact (mul_eq_zero.mp hmul).resolve_left ha2_2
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
        have hnat : (P.coeff 1).natAbs ^ 2 ≤ M ^ 2 := by
          zify; simpa [sq_abs] using this
        nlinarith
      rw [Finset.mem_product]
      refine ⟨Finset.mem_erase.mpr ⟨ha1_ne, Finset.mem_Icc.mpr (by omega)⟩,
        Finset.mem_erase.mpr ⟨ha2_ne, Finset.mem_Icc.mpr (by omega)⟩⟩
    calc S_zero.card
        = (S_zero.image (fun P : ℤ[X] => (P.coeff 1, P.coeff 2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (a1s ×ˢ a2s).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = a1s.card * a2s.card := Finset.card_product _ _
      _ = 4 * M * Q := by rw [hcard_a1s, hcard_a2s]; ring
  -- Bound `S_nz` by fiberwise over `(a_1, Δ)` using `Nat.divisors |a_1^2 - Δ|`.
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
      have hnat := (card_divisors_pow_four_le hN).trans (Nat.mul_le_mul_left (41 ^ 6) hNle)
      exact_mod_cast hnat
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
      rw [← Real.rpow_natCast ((41 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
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
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        have h1 := Finset.mem_filter.mp hP
        have hnz := (Finset.mem_filter.mp h1.1).2
        have hkey := h1.2
        have ha1_eq : P.coeff 1 = a1 := congr_arg Prod.fst hkey
        have hΔ_eq : P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = Δ := congr_arg Prod.snd hkey
        have hsub0 : a1 ^ 2 - Δ = 0 := Int.natAbs_eq_zero.mp hN0
        exact hnz (by rw [hΔ_eq, ha1_eq]; linarith)
      rw [hemp]; simp [Dbound]; positivity
    · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
      have hN_le : N ≤ 2 * Q ^ 2 := by
        have hp' := hp
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp'
        dsimp only at hp'
        have ha1_sq : a1 ^ 2 ≤ (Q : ℤ) ^ 2 := by nlinarith
        have hΔ_bd : 1 ≤ Δ ∧ Δ ≤ (M : ℤ) := hp'.2
        have habs : |a1 ^ 2 - Δ| ≤ (Q : ℤ) ^ 2 + (M : ℤ) := abs_le.mpr ⟨by linarith [sq_nonneg a1], by linarith⟩
        have hnat : (a1 ^ 2 - Δ).natAbs ≤ Q ^ 2 + M := by
          zify; simpa [Int.natCast_natAbs] using habs
        omega
      have hinj_F : Set.InjOn (fun P : ℤ[X] => P.coeff 2) F := by
        intro P₁ hP₁ P₂ hP₂ ha2_eq
        dsimp only at ha2_eq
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
          have : 4 * P₁.coeff 2 * (P₁.coeff 0 - P₂.coeff 0) = 0 := by
            rw [ha1_1] at hΔ_1; rw [ha1_2, ← ha2_eq] at hΔ_2; linarith
          have hmul : P₁.coeff 2 * (P₁.coeff 0 - P₂.coeff 0) = 0 := by linarith
          have := (mul_eq_zero.mp hmul).resolve_left ha2_ne
          linarith
        ext j
        match j with
        | 0 => exact ha0_eq
        | 1 => rw [ha1_1, ha1_2]
        | 2 => exact ha2_eq
        | k + 3 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      let signedDivs : Finset ℤ :=
        (Nat.divisors N).image (fun d : ℕ => (d : ℤ)) ∪
        (Nat.divisors N).image (fun d : ℕ => -(d : ℤ))
      have hmaps_F : ∀ P ∈ F, P.coeff 2 ∈ signedDivs := by
        intro P hP
        have h1 := Finset.mem_filter.mp hP
        have hd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).2.1
        have ha1_1 : P.coeff 1 = a1 := congr_arg Prod.fst h1.2
        have hΔ_1 : P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 = Δ := congr_arg Prod.snd h1.2
        have hdvd_nat : (P.coeff 2).natAbs ∣ N := by
          have hz : P.coeff 2 ∣ a1 ^ 2 - Δ := ⟨4 * P.coeff 0, by rw [ha1_1] at hΔ_1; linarith⟩
          exact Int.natAbs_dvd_natAbs.mpr hz
        have hmem_div : (P.coeff 2).natAbs ∈ Nat.divisors N :=
          Nat.mem_divisors.mpr ⟨hdvd_nat, hN_pos.ne'⟩
        by_cases hnn : 0 ≤ P.coeff 2
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(P.coeff 2).natAbs, hmem_div, by
            rw [Int.natCast_natAbs, abs_of_nonneg hnn]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(P.coeff 2).natAbs, hmem_div, by
            rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hnn), neg_neg]⟩)
      have hcard_F : F.card ≤ 2 * (Nat.divisors N).card := by
        calc F.card = (F.image (fun P : ℤ[X] => P.coeff 2)).card :=
              (Finset.card_image_of_injOn hinj_F).symm
          _ ≤ signedDivs.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_F)
          _ ≤ ((Nat.divisors N).image (fun d : ℕ => (d : ℤ))).card +
              ((Nat.divisors N).image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
          _ ≤ (Nat.divisors N).card + (Nat.divisors N).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (Nat.divisors N).card := by ring
      exact (Nat.cast_le.mpr hcard_F).trans (by
        push_cast; exact hDbound_ge N hN_pos hN_le)
  have hS_nz : (S_nz.card : ℝ) ≤ (base.card : ℝ) * Dbound := by
    have hsum : (S_nz.card : ℝ) = ∑ p ∈ base, ((S_nz.filter (fun P => key P = p)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps_nz
    rw [hsum]
    calc ∑ p ∈ base, ((S_nz.filter (fun P => key P = p)).card : ℝ)
        ≤ ∑ _p ∈ base, Dbound := Finset.sum_le_sum hfiber
      _ = (base.card : ℝ) * Dbound := by simp
  have hbase_card : (base.card : ℝ) = (2 * (Q : ℝ) + 1) * (M : ℝ) := by
    have h1 : (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).card = 2 * Q + 1 := by rw [Int.card_Icc]; omega
    have h2 : (Finset.Icc (1 : ℤ) (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
    have : base.card = (2 * Q + 1) * M := by rw [Finset.card_product, h1, h2]
    exact_mod_cast this
  rw [hS_split, Nat.cast_add]
  have h0R : (S_zero.card : ℝ) ≤ 4 * (M : ℝ) * (Q : ℝ) := by exact_mod_cast hS_zero
  rw [hbase_card] at hS_nz
  dsimp [Dbound] at hS_nz
  linarith

/-! ### 3. Very small derivative bound for `n = 2` -/

/-- For `n = 2`, the measure of `{x ∈ [a, b] | ∃ P ∈ boundedPolys 2 Q, deg P = 2,
Irreducible P, |P(x)| ≤ Cε * Q⁻², |P'(x)| < m₀}` is at most `(b - a) / 8` for all
sufficiently large `Q`. -/
theorem measure_very_small_deriv_le_two
    {a b Cε m₀ : ℝ} (hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
        P.natDegree = 2 ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀}
        ≤ ENNReal.ofReal ((b - a) / 8) := by
  let M : ℕ := ⌈m₀ ^ 2⌉₊ + 1
  have hM_ge1 : 1 ≤ M := by omega
  let K : ℝ := 4 * (M : ℝ) + 12 * (M : ℝ) * (41 : ℝ) ^ (3 / 2 : ℝ) * 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let Q₁ : ℕ := max 1 (max (Nat.ceil (4 * Cε) + 1) (Nat.ceil (Real.sqrt M) + 1))
  let Q₂ : ℕ := Nat.ceil ((8 * K * (8 * Cε) / (b - a)) ^ 2) + 1
  refine ⟨max Q₁ Q₂, fun Q hQ => ?_⟩
  have hQ_ge_Q₁ : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_Q₂ : Q₂ ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ_ge_Q₁
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ_gt_4Cε : 4 * Cε < (Q : ℝ) := by
    have : Nat.ceil (4 * Cε) + 1 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hQ_ge_Q₁)
    have h1 : 4 * Cε ≤ (Nat.ceil (4 * Cε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * Cε) : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast this
    linarith
  have hMQ : M ≤ Q ^ 2 := by
    have : Nat.ceil (Real.sqrt M) + 1 ≤ Q :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hQ_ge_Q₁)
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
  -- For any `P` in the target set, `P ∈ S` and `x` lies within `2 * Cε * Q⁻²` of a root of `P`.
  let r : ℝ := 2 * Cε * (Q : ℝ)⁻¹ ^ 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
      P.natDegree = 2 ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ 2 ∧ |derivR P x| < m₀} ⊆
      ⋃ P ∈ S, ⋃ α ∈ (P.map (Int.castRingHom ℝ)).roots.toFinset, Set.Icc (α - r) (α + r) := by
    intro x ⟨_, P, hPmem, hPdeg, hPirr, hPx, hPdx⟩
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
    have ha2_abs_ge1 : (1 : ℝ) ≤ |(P.coeff 2 : ℝ)| := by
      exact_mod_cast Int.one_le_abs ha2_ne
    have ha2_abs_leQ : |(P.coeff 2 : ℝ)| ≤ (Q : ℝ) := by
      have hc := (polyHeight_le_iff P Q).mp (mem_boundedPolys_iff.mp hPbd).2 2
      have : ((P.coeff 2).natAbs : ℝ) = |(P.coeff 2 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← this]; exact_mod_cast hc
    have hΔ_le : Δ ≤ (M : ℤ) := by
      have hupper : (Δ : ℝ) ≤ m₀ ^ 2 + 4 * Cε * (Q : ℝ)⁻¹ := by
        rw [← hdisc_id]
        have h1 : derivR P x ^ 2 ≤ m₀ ^ 2 := by
          have := abs_le.mp hPdx.le
          nlinarith
        have h2 : |4 * (P.coeff 2 : ℝ) * evalR P x| ≤ 4 * Cε * (Q : ℝ)⁻¹ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          calc 4 * |(P.coeff 2 : ℝ)| * |evalR P x|
              ≤ 4 * (Q : ℝ) * (Cε * (Q : ℝ)⁻¹ ^ 2) := by
                gcongr
            _ = 4 * Cε * (Q : ℝ)⁻¹ := by field_simp
        linarith [(abs_le.mp h2).1]
      have h4Cε_inv : 4 * Cε * (Q : ℝ)⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ hQ_pos]; linarith
      have hΔ_leR : (Δ : ℝ) ≤ (M : ℝ) := by
        dsimp [M]; push_cast
        linarith [Nat.le_ceil (m₀ ^ 2)]
      exact_mod_cast hΔ_leR
    have hΔ_ge1 : 1 ≤ Δ := by
      by_contra hlt; push Not at hlt
      by_cases hΔ0 : Δ = 0
      · -- Discriminant 0 means `P` has a repeated root over `ℚ`, contradicting `Irreducible P` of degree 2.
        have hΔ0R : (Δ : ℝ) = 0 := by exact_mod_cast hΔ0
        let Qp : ℚ[X] := P.map (Int.castRingHom ℚ)
        have hQ_sq : (2 * (P.coeff 2 : ℚ) * (-(P.coeff 1 : ℚ) / (2 * (P.coeff 2 : ℚ))) + (P.coeff 1 : ℚ)) = 0 := by
          have ha2q : (P.coeff 2 : ℚ) ≠ 0 := by exact_mod_cast ha2_ne
          field_simp [ha2q]; ring
        have hroot_q : Qp.eval (-(P.coeff 1 : ℚ) / (2 * (P.coeff 2 : ℚ))) = 0 := by
          have ha2q : (P.coeff 2 : ℚ) ≠ 0 := by exact_mod_cast ha2_ne
          rw [Polynomial.eval_eq_sum_range,
            Polynomial.natDegree_map_eq_of_injective Int.cast_injective P, hPdeg]
          simp [Finset.sum_range_succ, Qp]
          have h0q : (P.coeff 1 : ℚ) ^ 2 - 4 * (P.coeff 2 : ℚ) * (P.coeff 0 : ℚ) = 0 := by
            exact_mod_cast hΔ0
          field_simp [ha2q]; linear_combination -h0q
        have hlin_dvd : Polynomial.X - Polynomial.C (-(P.coeff 1 : ℚ) / (2 * (P.coeff 2 : ℚ))) ∣ Qp :=
          Polynomial.dvd_iff_isRoot.mpr hroot_q
        have hP_prim : P.IsPrimitive := by
          rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
          intro c hc
          rcases hc with ⟨Q, hQ⟩
          rcases hPirr.isUnit_or_isUnit hQ with hu | hu
          · exact Polynomial.isUnit_C.mp hu
          · have hdQ := Polynomial.natDegree_eq_zero_of_isUnit hu
            have hc0 : c ≠ 0 := fun h0 => by
              rw [h0, map_zero, zero_mul] at hQ; exact hP0 hQ
            have hQ0 : Q ≠ 0 := fun h0 => by
              rw [h0, mul_zero] at hQ; exact hP0 hQ
            have hd := congr_arg Polynomial.natDegree hQ
            rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc0) hQ0,
              Polynomial.natDegree_C, hdQ, hPdeg] at hd
            omega
        have hQp_irr : Irreducible Qp :=
          (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_prim).mp hPirr
        have hQp_deg : Qp.natDegree = 2 := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective P, hPdeg]
        rcases hlin_dvd with ⟨R, hR⟩
        have hunit := hQp_irr.isUnit_or_isUnit hR
        rcases hunit with hu | hu
        · have := Polynomial.natDegree_eq_zero_of_isUnit hu
          rw [Polynomial.natDegree_X_sub_C] at this; omega
        · have := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hRne : R ≠ 0 := fun h0 => by rw [h0, mul_zero] at hR; exact (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP0 hR
          have hdeg_sum := congr_arg Polynomial.natDegree hR
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hRne,
            Polynomial.natDegree_X_sub_C, this, hQp_deg] at hdeg_sum
          omega
      · have hΔ_neg : Δ ≤ -1 := by omega
        have hnegR : (Δ : ℝ) ≤ -1 := by exact_mod_cast hΔ_neg
        have h4 : 1 ≤ 4 * (P.coeff 2 : ℝ) * evalR P x := by
          linarith [sq_nonneg (derivR P x), hdisc_id]
        have hbound : 4 * (P.coeff 2 : ℝ) * evalR P x ≤ 4 * Cε * (Q : ℝ)⁻¹ := by
          calc 4 * (P.coeff 2 : ℝ) * evalR P x
              ≤ |4 * (P.coeff 2 : ℝ) * evalR P x| := le_abs_self _
            _ = 4 * |(P.coeff 2 : ℝ)| * |evalR P x| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            _ ≤ 4 * (Q : ℝ) * (Cε * (Q : ℝ)⁻¹ ^ 2) := by gcongr
            _ = 4 * Cε * (Q : ℝ)⁻¹ := by field_simp
        have hlt1 : 4 * Cε * (Q : ℝ)⁻¹ < 1 := by
          rw [mul_inv_lt_iff₀ hQ_pos]; linarith
        linarith
    have hP_in_S : P ∈ S := Finset.mem_filter.mpr ⟨hPbd, hPdeg, hΔ_ge1, hΔ_le⟩
    -- Find the two real roots `α₁, α₂` of `P`.
    have ha2R_ne : (P.coeff 2 : ℝ) ≠ 0 := by exact_mod_cast ha2_ne
    have hΔR_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge1
    let s : ℝ := Real.sqrt (Δ : ℝ)
    have hs_ge1 : 1 ≤ s := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    let α₁ : ℝ := (-(P.coeff 1 : ℝ) + s) / (2 * (P.coeff 2 : ℝ))
    let α₂ : ℝ := (-(P.coeff 1 : ℝ) - s) / (2 * (P.coeff 2 : ℝ))
    have hquad_fact : ∀ t : ℝ, (P.coeff 2 : ℝ) * t ^ 2 + (P.coeff 1 : ℝ) * t + (P.coeff 0 : ℝ) =
        (P.coeff 2 : ℝ) * (t - α₁) * (t - α₂) := by
      intro t; dsimp [α₁, α₂]
      have hs2 : s ^ 2 = (Δ : ℝ) := Real.sq_sqrt (by linarith)
      have hΔ_cast : (Δ : ℝ) = (P.coeff 1 : ℝ) ^ 2 - 4 * (P.coeff 2 : ℝ) * (P.coeff 0 : ℝ) := by
        dsimp [Δ]; push_cast; rfl
      field_simp [ha2R_ne]
      linear_combination hs2.trans hΔ_cast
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
        have : (1 : ℝ) / |(P.coeff 2 : ℝ)| ≤ 2 * |x - α₂| := by linarith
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
        have : (1 : ℝ) / |(P.coeff 2 : ℝ)| ≤ 2 * |x - α₁| := by linarith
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
  -- Sum measures over `S`.
  have hS_card : (S.card : ℝ) ≤ K * (Q : ℝ) * Real.sqrt (Q : ℝ) := by
    have hcnt := card_quad_bounded_disc Q M hQ_ge1 hM_ge1 hMQ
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
  have hsqrt_large : 8 * K * (8 * Cε) / (b - a) ≤ Real.sqrt (Q : ℝ) := by
    have h1 : (8 * K * (8 * Cε) / (b - a)) ^ 2 ≤ (Q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil _ ≤ Q by omega))
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact h1
  have hfinal : K * (Q : ℝ) * Real.sqrt (Q : ℝ) * (4 * r) ≤ (b - a) / 8 := by
    have hQeq : (Q : ℝ) * (Q : ℝ)⁻¹ ^ 2 = (Q : ℝ)⁻¹ := by field_simp
    have hsqrt_inv : Real.sqrt (Q : ℝ) * (Q : ℝ)⁻¹ = (Real.sqrt (Q : ℝ))⁻¹ := by
      have hspos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ_pos
      have hmul : (Q : ℝ) = Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ) := (Real.mul_self_sqrt hQ_pos.le).symm
      calc Real.sqrt (Q : ℝ) * (Q : ℝ)⁻¹
          = Real.sqrt (Q : ℝ) * (Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ))⁻¹ := by
            rw [← hmul]
        _ = (Real.sqrt (Q : ℝ))⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
    calc K * (Q : ℝ) * Real.sqrt (Q : ℝ) * (4 * r)
        = K * (8 * Cε) * (Real.sqrt (Q : ℝ) * ((Q : ℝ) * (Q : ℝ)⁻¹ ^ 2)) := by dsimp [r]; ring
      _ = K * (8 * Cε) / Real.sqrt (Q : ℝ) := by rw [hQeq, hsqrt_inv, div_eq_mul_inv]
      _ ≤ (b - a) / 8 := by
          have hspos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ_pos
          have hba_pos : 0 < b - a := sub_pos.mpr hab
          rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℝ) < 8)]
          have := (div_le_iff₀ hba_pos).mp hsqrt_large
          linarith
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
          P.natDegree = 2 ∧ Irreducible P ∧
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
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring
    _ = ENNReal.ofReal ((S.card : ℝ) * (4 * r)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((b - a) / 8) := by
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_right hS_card (by positivity)).trans hfinal

end ExactOrderAlgebraic.Beresnevich
