import ExactOrderAlgebraic.Beresnevich.HeightAndPoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Mahler Measure and Gelfond's Inequality (via Finite Roots of Unity)

Completely elementary proof of Landau's inequality `M(P) ≤ √(∑ |a_j|²)` and Gelfond's
factor-height bound: if `P₁ ∣ P` in `ℤ[X]` with `P ≠ 0`, then
`polyHeight P₁ ≤ 2 ^ P₁.natDegree * (P.natDegree + 1) * polyHeight P`.

No integration or Jensen's formula is needed: we evaluate at `N = P.natDegree + 1`
roots of unity and apply the finite geometric sum identity + Cauchy–Schwarz.
-/

open scoped Polynomial BigOperators ComplexConjugate

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Complex Mahler measure -/

/-- The Mahler measure of a complex polynomial `P`:
`M(P) = ‖P.leadingCoeff‖ * ∏ α ∈ P.roots, max 1 ‖α‖`. -/
noncomputable def mahlerMeasure (P : ℂ[X]) : ℝ :=
  ‖P.leadingCoeff‖ * (P.roots.map (fun α => max 1 ‖α‖)).prod

lemma mahlerMeasure_zero : mahlerMeasure 0 = 0 := by
  simp [mahlerMeasure]

lemma mahlerMeasure_C (c : ℂ) : mahlerMeasure (Polynomial.C c) = ‖c‖ := by
  simp [mahlerMeasure]

lemma mahlerMeasure_nonneg (P : ℂ[X]) : 0 ≤ mahlerMeasure P := by
  unfold mahlerMeasure
  refine mul_nonneg (norm_nonneg _) ?_
  exact Multiset.prod_nonneg (fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩
    exact le_trans zero_le_one (le_max_left _ _))

lemma mahlerMeasure_mul {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    mahlerMeasure (P * Q) = mahlerMeasure P * mahlerMeasure Q := by
  unfold mahlerMeasure
  rw [Polynomial.leadingCoeff_mul, norm_mul, Polynomial.roots_mul (mul_ne_zero hP hQ),
    Multiset.map_add, Multiset.prod_add]
  ring

lemma mahlerMeasure_ge_norm_leadingCoeff (P : ℂ[X]) :
    ‖P.leadingCoeff‖ ≤ mahlerMeasure P := by
  unfold mahlerMeasure
  have hprod : 1 ≤ (P.roots.map (fun α => max 1 ‖α‖)).prod := by
    have : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → (1 : ℝ) ≤ s.prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro h
        rw [Multiset.prod_cons]
        have ha : 1 ≤ a := h a (Multiset.mem_cons_self _ _)
        have hs : 1 ≤ s.prod := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
        nlinarith
    exact this _ (fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩
      exact le_max_left _ _)
  exact le_mul_of_one_le_right (norm_nonneg _) hprod

/-! ### 2. Coefficient bound from Mahler measure (Vieta / induction on roots) -/

private lemma sum_norm_coeff_mul_linear (Q : ℂ[X]) (α : ℂ) :
    (∑ j ∈ Finset.range ((Q * (Polynomial.X - Polynomial.C α)).natDegree + 1),
      ‖(Q * (Polynomial.X - Polynomial.C α)).coeff j‖) ≤
    (1 + ‖α‖) * ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ := by
  have hQ_sub : ∀ j, (Q * (Polynomial.X - Polynomial.C α)).coeff j =
      (Q * Polynomial.X).coeff j - α * Q.coeff j := by
    intro j
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]; ring
  have hdeg : (Q * (Polynomial.X - Polynomial.C α)).natDegree ≤ Q.natDegree + 1 := by
    calc (Q * (Polynomial.X - Polynomial.C α)).natDegree
        ≤ Q.natDegree + (Polynomial.X - Polynomial.C α).natDegree := Polynomial.natDegree_mul_le
      _ = Q.natDegree + 1 := by rw [Polynomial.natDegree_X_sub_C]
  have h1 : ∑ j ∈ Finset.range ((Q * (Polynomial.X - Polynomial.C α)).natDegree + 1),
      ‖(Q * (Polynomial.X - Polynomial.C α)).coeff j‖ ≤
      ∑ j ∈ Finset.range (Q.natDegree + 2),
        ‖(Q * (Polynomial.X - Polynomial.C α)).coeff j‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => norm_nonneg _)
  have h2 : ∑ j ∈ Finset.range (Q.natDegree + 2),
      ‖(Q * (Polynomial.X - Polynomial.C α)).coeff j‖ ≤
      ∑ j ∈ Finset.range (Q.natDegree + 2), ‖(Q * Polynomial.X).coeff j‖ +
      ‖α‖ * ∑ j ∈ Finset.range (Q.natDegree + 2), ‖Q.coeff j‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hQ_sub j]
    exact (norm_sub_le _ _).trans (by rw [norm_mul])
  have hX : ∑ j ∈ Finset.range (Q.natDegree + 2), ‖(Q * Polynomial.X).coeff j‖ =
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ := by
    rw [Finset.sum_range_succ']
    simp [Polynomial.coeff_mul_X]
  have hQsum : ∑ j ∈ Finset.range (Q.natDegree + 2), ‖Q.coeff j‖ =
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ := by
    rw [Finset.sum_range_succ]
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = (1 + ‖α‖) * ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ := by
        rw [hX, hQsum]; ring

private lemma sum_norm_coeff_le_two_pow_mahlerMeasure (P : ℂ[X]) :
    ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖ ≤
      (2 : ℝ) ^ P.natDegree * mahlerMeasure P := by
  have hprod : ∀ (s : Multiset ℂ) (c : ℂ),
      ∑ j ∈ Finset.range ((Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).natDegree + 1),
        ‖(Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).coeff j‖ ≤
      (2 : ℝ) ^ s.card * ‖c‖ * (s.map (fun α => max 1 ‖α‖)).prod := by
    intro s c
    induction s using Multiset.induction_on with
    | empty =>
      simp [Polynomial.natDegree_C]
    | cons α s ih =>
      set Q := Polynomial.C c * (s.map (fun β => Polynomial.X - Polynomial.C β)).prod
      have heq : Polynomial.C c * ((α ::ₘ s).map (fun β => Polynomial.X - Polynomial.C β)).prod =
          Q * (Polynomial.X - Polynomial.C α) := by
        simp [Q, Multiset.map_cons, Multiset.prod_cons]; ring
      rw [heq]
      have h1a : 1 + ‖α‖ ≤ 2 * max 1 ‖α‖ := by
        linarith [le_max_left (1 : ℝ) ‖α‖, le_max_right (1 : ℝ) ‖α‖]
      calc ∑ j ∈ Finset.range ((Q * (Polynomial.X - Polynomial.C α)).natDegree + 1),
            ‖(Q * (Polynomial.X - Polynomial.C α)).coeff j‖
          ≤ (1 + ‖α‖) * ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ :=
            sum_norm_coeff_mul_linear Q α
        _ ≤ (2 * max 1 ‖α‖) * ((2 : ℝ) ^ s.card * ‖c‖ * (s.map (fun β => max 1 ‖β‖)).prod) :=
            mul_le_mul h1a ih (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (α ::ₘ s).card * ‖c‖ * ((α ::ₘ s).map (fun β => max 1 ‖β‖)).prod := by
            simp [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]; ring
  by_cases hP : P = 0
  · subst hP; simp [mahlerMeasure]
  · have hsplit := IsAlgClosed.splits P
    have hfac : Polynomial.C P.leadingCoeff *
        (P.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod = P :=
      hsplit.eq_prod_roots.symm
    have hcard : P.roots.card = P.natDegree := hsplit.natDegree_eq_card_roots.symm
    have h := hprod P.roots P.leadingCoeff
    rw [hfac, hcard] at h
    simpa [mahlerMeasure, mul_assoc] using h

lemma norm_coeff_le_two_pow_mahlerMeasure (P : ℂ[X]) (j : ℕ) :
    ‖P.coeff j‖ ≤ (2 : ℝ) ^ P.natDegree * mahlerMeasure P := by
  by_cases hj : j ≤ P.natDegree
  · have hmem : j ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    calc ‖P.coeff j‖
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) hmem
      _ ≤ (2 : ℝ) ^ P.natDegree * mahlerMeasure P :=
          sum_norm_coeff_le_two_pow_mahlerMeasure P
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact mul_nonneg (by positivity) (mahlerMeasure_nonneg P)

/-! ### 3. Landau's inequality via finite roots of unity -/

private noncomputable def primRootC (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

private lemma norm_primRootC (N : ℕ) : ‖primRootC N‖ = 1 := by
  unfold primRootC
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)).re = 0 := by
    have : 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) =
        ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; simp
  rw [hre, Real.exp_zero]

private lemma primRootC_pow_eq_one (N : ℕ) (hN : 0 < N) : primRootC N ^ N = 1 := by
  unfold primRootC
  rw [← Complex.exp_nat_mul]
  have hne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [mul_div_cancel₀ _ hne, Complex.exp_two_pi_mul_I]

private lemma primRootC_pow_ne_one {N d : ℕ} (hN : 0 < N) (hd0 : 0 < d) (hdN : d < N) :
    primRootC N ^ d ≠ 1 := by
  unfold primRootC
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have him := congr_arg Complex.im hk
  have hlhs : ((d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))).im =
      (d : ℝ) * (2 * Real.pi / (N : ℝ)) := by
    have : (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
        (((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; simp
  have hrhs : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
    have : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; simp
  rw [hlhs, hrhs] at him
  have heq : (d : ℝ) = (k : ℝ) * (N : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : (d : ℝ) / (N : ℝ) = (k : ℝ) := by
      field_simp [hne, h2pi] at him ⊢; linarith
    field_simp [hne] at h1; linarith
  have heqZ : (d : ℤ) = k * (N : ℤ) := by exact_mod_cast heq
  have hdvd : (N : ℤ) ∣ (d : ℤ) := ⟨k, by linarith⟩
  have := Int.le_of_dvd (by exact_mod_cast hd0) hdvd
  omega

private lemma sum_primRootC_pow {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm : - (N : ℤ) < m) (hm' : m < (N : ℤ)) :
    ∑ k ∈ Finset.range N, (primRootC N ^ k) ^ m = if m = 0 then (N : ℂ) else 0 := by
  by_cases h0 : m = 0
  · subst h0; simp
  · rw [ite_eq_right h0]
    have h_eq : ∀ k : ℕ, (primRootC N ^ k) ^ m = (primRootC N ^ m) ^ k := by
      intro k
      rw [← zpow_natCast (primRootC N) k, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    simp_rw [h_eq]
    have hω_pow_N : (primRootC N ^ m) ^ N = 1 := by
      rw [← zpow_natCast (primRootC N ^ m) N, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, primRootC_pow_eq_one N hN, one_zpow]
    have hω_ne_one : primRootC N ^ m ≠ 1 := by
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · intro h
        have hpos' : 0 < (-m).toNat := by omega
        have hlt' : (-m).toNat < N := by omega
        have : primRootC N ^ (-m).toNat = 1 := by
          have hz : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
          rw [← zpow_natCast, hz, zpow_neg, h, inv_one]
        exact primRootC_pow_ne_one hN hpos' hlt' this
      · have hpos' : 0 < m.toNat := by omega
        have hlt' : m.toNat < N := by omega
        intro h
        have : primRootC N ^ m.toNat = 1 := by
          have hz : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
          rw [← zpow_natCast, hz, h]
        exact primRootC_pow_ne_one hN hpos' hlt' this
    rw [geom_sum_eq hω_ne_one, hω_pow_N, sub_self, zero_div]

private lemma sum_eval_norm_sq_eq {N : ℕ} (P : ℂ[X]) (hdeg : P.natDegree < N) :
    ∑ k ∈ Finset.range N, ‖P.eval (primRootC N ^ k)‖ ^ 2 =
      (N : ℝ) * ∑ j ∈ Finset.range N, ‖P.coeff j‖ ^ 2 := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hdeg
  have hcomplex :
      (∑ k ∈ Finset.range N, ((‖P.eval (primRootC N ^ k)‖ ^ 2 : ℝ) : ℂ)) =
        (N : ℂ) * ∑ j ∈ Finset.range N, ((‖P.coeff j‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hnorm]
    have heval : ∀ z : ℂ, P.eval z = ∑ j ∈ Finset.range N, P.coeff j * z ^ j := by
      intro z
      rw [Polynomial.eval_eq_sum_range' hdeg]
    simp_rw [heval, map_sum, map_mul, map_pow]
    calc ∑ k ∈ Finset.range N,
          (∑ i ∈ Finset.range N, P.coeff i * (primRootC N ^ k) ^ i) *
          (∑ j ∈ Finset.range N, conj (P.coeff j) * (conj (primRootC N) ^ k) ^ j)
        = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            P.coeff i * conj (P.coeff j) *
            ((primRootC N ^ k) ^ ((i : ℤ) - (j : ℤ))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hconj : conj (primRootC N) ^ k = (primRootC N ^ k)⁻¹ := by
            rw [← map_pow]
            apply eq_inv_of_mul_eq_one_left
            rw [Complex.conj_mul', norm_pow, norm_primRootC, one_pow]
            norm_num
          rw [hconj, zpow_sub₀ (by
            have : ‖primRootC N ^ k‖ = 1 := by rw [norm_pow, norm_primRootC, one_pow]
            exact norm_ne_zero_iff.mp (by linarith)), zpow_natCast, zpow_natCast, inv_pow]
          ring
      _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            P.coeff i * conj (P.coeff j) *
            ∑ k ∈ Finset.range N, (primRootC N ^ k) ^ ((i : ℤ) - (j : ℤ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            P.coeff i * conj (P.coeff j) *
            (if (i : ℤ) - (j : ℤ) = 0 then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          congr 1
          have hi' : i < N := Finset.mem_range.mp hi
          have hj' : j < N := Finset.mem_range.mp hj
          exact sum_primRootC_pow hN (by omega) (by omega)
      _ = (N : ℂ) * ∑ j ∈ Finset.range N, P.coeff j * conj (P.coeff j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [sub_eq_zero, Int.ofNat_inj, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq (Finset.range N) i]
          simp [hi, mul_comm]
  exact_mod_cast hcomplex

private lemma sum_eval_eq_N_mul_coeff_zero {N : ℕ} (Q : ℂ[X]) (hdeg : Q.natDegree < N) :
    ∑ k ∈ Finset.range N, Q.eval (primRootC N ^ k) = (N : ℂ) * Q.coeff 0 := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hdeg
  have heval : ∀ z : ℂ, Q.eval z = ∑ j ∈ Finset.range N, Q.coeff j * z ^ j := fun z =>
    Polynomial.eval_eq_sum_range' hdeg z
  simp_rw [heval]
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range N,
      ∑ k ∈ Finset.range N, Q.coeff j * (primRootC N ^ k) ^ j =
        if j = 0 then (N : ℂ) * Q.coeff 0 else 0 := by
    intro j hj
    rw [← Finset.mul_sum]
    have hj' : j < N := Finset.mem_range.mp hj
    have hsum := sum_primRootC_pow hN (m := (j : ℤ)) (by omega) (by omega)
    simp only [zpow_natCast, Int.natCast_eq_zero] at hsum
    rw [hsum]
    split_ifs with h0
    · subst h0; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hN]

private lemma norm_blaschke_on_circle {z α : ℂ} (hz : ‖z‖ = 1) :
    ‖conj α * z - 1‖ = ‖z - α‖ := by
  have hsq : ‖conj α * z - 1‖ ^ 2 = ‖z - α‖ ^ 2 := by
    have hcomplex : ((‖conj α * z - 1‖ ^ 2 : ℝ) : ℂ) = ((‖z - α‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := fun w => by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hmul, hmul]
      simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_one]
      have hzconj : z * conj z = 1 := by
        rw [Complex.mul_conj', hz]; norm_num
      calc (conj α * z - 1) * (α * conj z - 1)
          = α * conj α * (z * conj z) - conj α * z - α * conj z + 1 := by ring
        _ = α * conj α - conj α * z - α * conj z + z * conj z := by rw [hzconj]; ring
        _ = (z - α) * (conj z - conj α) := by ring
    exact_mod_cast hcomplex
  nlinarith [norm_nonneg (conj α * z - 1), norm_nonneg (z - α)]

/-- **Landau's inequality**: for any complex polynomial `P`,
`M(P) ≤ √(∑_{j ≤ deg P} ‖P.coeff j‖²)`. -/
lemma mahlerMeasure_le_sqrt_sum_sq (P : ℂ[X]) :
    mahlerMeasure P ≤ Real.sqrt (∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖ ^ 2) := by
  by_cases hP : P = 0
  · subst hP; simp [mahlerMeasure]
  · set N : ℕ := P.natDegree + 1
    have hN : 0 < N := Nat.succ_pos _
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let f : ℂ → ℂ[X] := fun α =>
      if 1 < ‖α‖ then Polynomial.X - Polynomial.C α
      else Polynomial.C (conj α) * Polynomial.X - 1
    have hf_deg : ∀ α, (f α).natDegree ≤ 1 := by
      intro α
      dsimp [f]
      split_ifs with h
      · exact (Polynomial.natDegree_X_sub_C α).le
      · rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_sub_C]
        exact Polynomial.natDegree_mul_le.trans (by simp)
    have hf_norm : ∀ α z, ‖z‖ = 1 → ‖(f α).eval z‖ = ‖z - α‖ := by
      intro α z hz
      dsimp [f]
      split_ifs with h
      · simp
      · simpa using norm_blaschke_on_circle hz
    have hf_zero : ∀ α, ‖(f α).eval 0‖ = max 1 ‖α‖ := by
      intro α
      dsimp [f]
      split_ifs with h
      · simp [max_eq_right h.le]
      · simp [max_eq_left (le_of_not_gt h)]
    let Q : ℂ[X] := Polynomial.C P.leadingCoeff * (P.roots.map f).prod
    have hQ_deg : Q.natDegree ≤ P.natDegree := by
      have hsplit := IsAlgClosed.splits P
      have hcard : P.roots.card = P.natDegree := hsplit.natDegree_eq_card_roots.symm
      have hdeg_prod : ∀ s : Multiset ℂ, (s.map f).prod.natDegree ≤ s.card := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons α s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          exact Polynomial.natDegree_mul_le.trans (by have := hf_deg α; omega)
      calc Q.natDegree
          ≤ (Polynomial.C P.leadingCoeff).natDegree + (P.roots.map f).prod.natDegree :=
            Polynomial.natDegree_mul_le
        _ = (P.roots.map f).prod.natDegree := by simp
        _ ≤ P.roots.card := hdeg_prod P.roots
        _ = P.natDegree := hcard
    have hQ_deg_lt : Q.natDegree < N := Nat.lt_succ_of_le hQ_deg
    have hQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ = ‖P.eval z‖ := by
      intro z hz
      have hsplit := IsAlgClosed.splits P
      have hfac : P = Polynomial.C P.leadingCoeff *
          (P.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod := hsplit.eq_prod_roots
      conv_rhs => rw [hfac]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
      congr 1
      have hprod_eq : ∀ s : Multiset ℂ,
          ‖(s.map f).prod.eval z‖ = ‖(s.map (fun α => Polynomial.X - Polynomial.C α)).prod.eval z‖ := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons α s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul]
          rw [hf_norm α z hz, ih]
          simp
      exact hprod_eq P.roots
    have hQ_zero : ‖Q.coeff 0‖ = mahlerMeasure P := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, mahlerMeasure]
      congr 1
      have hprod_eq : ∀ s : Multiset ℂ,
          ‖(s.map f).prod.eval 0‖ = (s.map (fun α => max 1 ‖α‖)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons α s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul]
          rw [hf_zero α, ih]
      exact hprod_eq P.roots
    have hsq : mahlerMeasure P ^ 2 ≤ ∑ j ∈ Finset.range N, ‖P.coeff j‖ ^ 2 := by
      have h1 : (N : ℝ) * mahlerMeasure P ≤
          ∑ k ∈ Finset.range N, ‖Q.eval (primRootC N ^ k)‖ := by
        rw [← hQ_zero]
        have hsum := sum_eval_eq_N_mul_coeff_zero Q hQ_deg_lt
        calc (N : ℝ) * ‖Q.coeff 0‖
            = ‖(N : ℂ) * Q.coeff 0‖ := by rw [norm_mul, Complex.norm_natCast]
          _ = ‖∑ k ∈ Finset.range N, Q.eval (primRootC N ^ k)‖ := by rw [← hsum]
          _ ≤ ∑ k ∈ Finset.range N, ‖Q.eval (primRootC N ^ k)‖ := norm_sum_le _ _
      have hcs : (∑ k ∈ Finset.range N, ‖Q.eval (primRootC N ^ k)‖) ^ 2 ≤
          (N : ℝ) * ∑ k ∈ Finset.range N, ‖Q.eval (primRootC N ^ k)‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
          (fun _ => (1 : ℝ)) (fun k => ‖Q.eval (primRootC N ^ k)‖)
        simpa using h
      have hQ_eq_P : ∑ k ∈ Finset.range N, ‖Q.eval (primRootC N ^ k)‖ ^ 2 =
          ∑ k ∈ Finset.range N, ‖P.eval (primRootC N ^ k)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hQ_norm _ (by rw [norm_pow, norm_primRootC, one_pow])]
      have hpars := sum_eval_norm_sq_eq P (Nat.lt_succ_self _)
      have hchain : (N : ℝ) ^ 2 * mahlerMeasure P ^ 2 ≤
          (N : ℝ) ^ 2 * ∑ j ∈ Finset.range N, ‖P.coeff j‖ ^ 2 := by
        calc (N : ℝ) ^ 2 * mahlerMeasure P ^ 2
            = ((N : ℝ) * mahlerMeasure P) ^ 2 := by ring
          _ ≤ (∑ k ∈ Finset.range N, ‖Q.eval (primRootC N ^ k)‖) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hN_pos.le (mahlerMeasure_nonneg P)) h1 2
          _ ≤ (N : ℝ) * ∑ k ∈ Finset.range N, ‖Q.eval (primRootC N ^ k)‖ ^ 2 := hcs
          _ = (N : ℝ) * ∑ k ∈ Finset.range N, ‖P.eval (primRootC N ^ k)‖ ^ 2 := by rw [hQ_eq_P]
          _ = (N : ℝ) ^ 2 * ∑ j ∈ Finset.range N, ‖P.coeff j‖ ^ 2 := by rw [hpars]; ring
      exact le_of_mul_le_mul_left hchain (by positivity)
    exact (Real.le_sqrt (mahlerMeasure_nonneg P)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr hsq

/-! ### 4. Gelfond's inequality for integer polynomial factors -/

/-- **Gelfond's factor-height bound**: if `P₁ ∣ P` in `ℤ[X]` with `P ≠ 0`, then
`polyHeight P₁ ≤ 2 ^ P₁.natDegree * (P.natDegree + 1) * polyHeight P`. -/
theorem polyHeight_dvd_le {P₁ P : ℤ[X]} (hP : P ≠ 0) (hdvd : P₁ ∣ P) :
    polyHeight P₁ ≤ 2 ^ P₁.natDegree * (P.natDegree + 1) * polyHeight P := by
  rcases hdvd with ⟨P₂, rfl⟩
  have hP₁ : P₁ ≠ 0 := left_ne_zero_of_mul hP
  have hP₂ : P₂ ≠ 0 := right_ne_zero_of_mul hP
  let Q₁ : ℂ[X] := P₁.map (Int.castRingHom ℂ)
  let Q₂ : ℂ[X] := P₂.map (Int.castRingHom ℂ)
  have hQ₁ : Q₁ ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective)).mpr hP₁
  have hQ₂ : Q₂ ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective)).mpr hP₂
  have hQ₁_deg : Q₁.natDegree = P₁.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P₁
  have hM2_ge1 : (1 : ℝ) ≤ mahlerMeasure Q₂ := by
    have hlc : Q₂.leadingCoeff = ((P₂.leadingCoeff : ℤ) : ℂ) := by
      dsimp [Q₂]
      exact Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective P₂
    have hne : P₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₂
    have h1 : (1 : ℝ) ≤ ‖Q₂.leadingCoeff‖ := by
      rw [hlc, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hne
    exact h1.trans (mahlerMeasure_ge_norm_leadingCoeff Q₂)
  have hM_le : mahlerMeasure Q₁ ≤ mahlerMeasure (Q₁ * Q₂) := by
    rw [mahlerMeasure_mul hQ₁ hQ₂]
    exact le_mul_of_one_le_right (mahlerMeasure_nonneg Q₁) hM2_ge1
  have hlandau : mahlerMeasure (Q₁ * Q₂) ≤
      ((P₁ * P₂).natDegree + 1 : ℝ) * (polyHeight (P₁ * P₂) : ℝ) := by
    have hmap : Q₁ * Q₂ = (P₁ * P₂).map (Int.castRingHom ℂ) := by
      simp [Q₁, Q₂, Polynomial.map_mul]
    rw [hmap]
    have hdeg_eq : ((P₁ * P₂).map (Int.castRingHom ℂ)).natDegree = (P₁ * P₂).natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective (P₁ * P₂)
    calc mahlerMeasure ((P₁ * P₂).map (Int.castRingHom ℂ))
        ≤ Real.sqrt (∑ j ∈ Finset.range (((P₁ * P₂).map (Int.castRingHom ℂ)).natDegree + 1),
            ‖((P₁ * P₂).map (Int.castRingHom ℂ)).coeff j‖ ^ 2) :=
          mahlerMeasure_le_sqrt_sum_sq _
      _ ≤ ((P₁ * P₂).natDegree + 1 : ℝ) * (polyHeight (P₁ * P₂) : ℝ) := by
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, ?_⟩
          rw [hdeg_eq]
          calc ∑ j ∈ Finset.range ((P₁ * P₂).natDegree + 1),
                ‖((P₁ * P₂).map (Int.castRingHom ℂ)).coeff j‖ ^ 2
              ≤ ∑ _j ∈ Finset.range ((P₁ * P₂).natDegree + 1),
                  (polyHeight (P₁ * P₂) : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hcoeff : ‖((P₁ * P₂).map (Int.castRingHom ℂ)).coeff j‖ =
                    (((P₁ * P₂).coeff j).natAbs : ℝ) := by
                  rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast,
                    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                rw [hcoeff]
                exact pow_le_pow_left₀ (by positivity)
                  (by exact_mod_cast coeff_natAbs_le_polyHeight (P₁ * P₂) j) 2
            _ = ((P₁ * P₂).natDegree + 1 : ℝ) * (polyHeight (P₁ * P₂) : ℝ) ^ 2 := by
                simp [Finset.sum_const, Finset.card_range, Nat.cast_add, Nat.cast_one]
            _ ≤ (((P₁ * P₂).natDegree + 1 : ℝ) * (polyHeight (P₁ * P₂) : ℝ)) ^ 2 := by
                have h1 : (1 : ℝ) ≤ ((P₁ * P₂).natDegree + 1 : ℝ) := by
                  linarith [Nat.cast_nonneg (α := ℝ) (P₁ * P₂).natDegree]
                have hle : ((P₁ * P₂).natDegree + 1 : ℝ) ≤
                    ((P₁ * P₂).natDegree + 1 : ℝ) ^ 2 := by nlinarith
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  rw [polyHeight_le_iff]
  intro j
  have hreal : ((P₁.coeff j).natAbs : ℝ) ≤
      (2 ^ P₁.natDegree * ((P₁ * P₂).natDegree + 1) * polyHeight (P₁ * P₂) : ℕ) := by
    have hcoeff : ‖Q₁.coeff j‖ = ((P₁.coeff j).natAbs : ℝ) := by
      dsimp [Q₁]
      rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast,
        ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    calc ((P₁.coeff j).natAbs : ℝ)
        = ‖Q₁.coeff j‖ := hcoeff.symm
      _ ≤ (2 : ℝ) ^ Q₁.natDegree * mahlerMeasure Q₁ := norm_coeff_le_two_pow_mahlerMeasure Q₁ j
      _ ≤ (2 : ℝ) ^ P₁.natDegree * (((P₁ * P₂).natDegree + 1 : ℝ) * (polyHeight (P₁ * P₂) : ℝ)) := by
          rw [hQ₁_deg]
          exact mul_le_mul_of_nonneg_left (hM_le.trans hlandau) (by positivity)
      _ = ((2 ^ P₁.natDegree * ((P₁ * P₂).natDegree + 1) * polyHeight (P₁ * P₂) : ℕ) : ℝ) := by
          push_cast; ring
  exact_mod_cast hreal

end ExactOrderAlgebraic.Beresnevich
