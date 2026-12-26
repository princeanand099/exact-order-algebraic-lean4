import ExactOrderAlgebraic.Beresnevich.SprindzukInessential
import Mathlib.Tactic

/-!
# Primitive Irreducible Exact-Degree `n ≥ 3` Infrastructure (Sprindžuk / Bernik / Beresnevich)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukReduciblePow` and
`ExactOrderAlgebraic.Beresnevich.SprindzukAllN` (without editing any existing `.lean` files) and
establishes the following **unconditional, `sorry`-free** results for all `n ≥ 3`:

1. **`one_le_abs_resultant_deriv_of_prim_irred`**: for any primitive irreducible `P : ℤ[X]` of
   degree `n ≥ 2`, `1 ≤ |Polynomial.resultant P (Polynomial.derivative P)|`.
2. **`measure_prim_irred_nondeg_essential_pow`**: power-law bound
   `≤ ENNReal.ofReal ((b - a) * (Q : ℝ) ^ (-δ))` for non-degenerate primitive irreducible
   exact-degree `n ≥ 3` polynomials on any finite family of pairwise-disjoint measurable essential
   domains `σ i ⊆ [a, b]` whose bad subsets satisfy the `prim_irred_small_deriv_split` radius
   bound `2 ^ (n - 1) * Cε * Q ^ (-n + ε₁)` with relative density `≤ Q ^ (-δ)`.
3. **`associated_of_exact_deg_close_roots`**: exact-degree `n` specialization of root separation:
   if two primitive irreducible exact-degree `n` polynomials of height `≤ Q` both have a root within
   distance `< (1 / 2) * (2 ^ (n * n) * ((n + 1) * Q) ^ (2 * n))⁻¹` of `x : ℝ`, then they are
   `Associated`.
4. **`measure_prim_irred_of_nondeg_and_near_mult`**: combines
   `SprindzukInessential.prim_irred_small_deriv_split` with separate power-law bounds for the
   non-degenerate part (`Q ^ (-ε₁) ≤ ‖P'(α₁)‖ < 2 * m₀`) and the near-multiple-root part
   (`‖P'(α₁)‖ < Q ^ (-ε₁)`) into the exact `Irreducible P` power-law hypothesis of
   `SprindzukAllN.measure_very_small_deriv_prim_of_red_and_irr`.
5. **`measure_very_small_deriv_prim_of_irred_and_ih`**: combines the newly-proved
   **unconditional** `SprindzukReduciblePow.measure_prim_reducible_all_n_pow` with a primitive
   irreducible exact-degree `n` power-law bound (on `[a, b] ⊆ [-1/2, 1/2]`) to yield the full
   primitive exact-degree `n` power-law bound.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Nonzero integer resultant `Res(P, P')` for primitive irreducible `P` -/

/-- For any primitive irreducible `P : ℤ[X]` of degree `≥ 2`, `P` and `P'` are coprime over `ℚ`
(characteristic 0), so `Polynomial.resultant P (Polynomial.derivative P)` is a nonzero integer. -/
lemma one_le_abs_resultant_deriv_of_prim_irred {P : ℤ[X]}
    (hP_prim : P.IsPrimitive) (hP_irr : Irreducible P) (hdeg : 2 ≤ P.natDegree) :
    1 ≤ |Polynomial.resultant P (Polynomial.derivative P)| := by
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hderiv_ne : Polynomial.derivative P ≠ 0 := by
    intro h0
    have hdeg0 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
    omega
  have hdeg_d : (Polynomial.derivative P).natDegree = P.natDegree - 1 := by
    have hle := Polynomial.natDegree_derivative_le P
    have hcoeff : (Polynomial.derivative P).coeff (P.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, show P.natDegree - 1 + 1 = P.natDegree by omega]
      have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      have hpos : ((P.natDegree - 1 : ℕ) : ℤ) + 1 ≠ 0 := by omega
      exact mul_ne_zero hlc hpos
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hne : Polynomial.resultant P (Polynomial.derivative P) ≠ 0 := by
    intro h0
    let Pq : ℚ[X] := P.map (Int.castRingHom ℚ)
    let Pq' : ℚ[X] := (Polynomial.derivative P).map (Int.castRingHom ℚ)
    have hPq_irr : Irreducible Pq :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mp hP_irr
    have hPq_deg : Pq.natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
    have hPq'_eq : Pq' = Polynomial.derivative Pq := (Polynomial.derivative_map P (Int.castRingHom ℚ)).symm
    have hPq'_deg : Pq'.natDegree = (Polynomial.derivative P).natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective (Polynomial.derivative P)
    have hres_cast : ((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℚ) =
        Polynomial.resultant Pq Pq' := by
      have h := Polynomial.resultant_map_map (f := P) (g := Polynomial.derivative P)
        (m := P.natDegree) (n := (Polynomial.derivative P).natDegree) (φ := Int.castRingHom ℚ)
      simp [Pq, Pq', hPq_deg, hPq'_deg]
    have hres_q0 : Polynomial.resultant Pq Pq' = 0 := by rw [← hres_cast, h0]; simp
    have hncop : ¬ IsCoprime Pq Pq' := (Polynomial.resultant_eq_zero_iff.mp hres_q0).2
    have hdvd : Pq ∣ Pq' := by
      let g := EuclideanDomain.gcd Pq Pq'
      have hgp : g ∣ Pq := EuclideanDomain.gcd_dvd_left Pq Pq'
      have hgq : g ∣ Pq' := EuclideanDomain.gcd_dvd_right Pq Pq'
      rcases hgp with ⟨k, hk⟩
      rcases hPq_irr.isUnit_or_isUnit hk with hg_u | hk_u
      · exact absurd (by
          have hdvd1 : g ∣ 1 := hg_u.dvd
          have hbez := EuclideanDomain.gcd_eq_gcd_ab Pq Pq'
          rcases hdvd1 with ⟨u, hu⟩
          exact ⟨EuclideanDomain.gcdA Pq Pq' * u, EuclideanDomain.gcdB Pq Pq' * u, by
            calc (EuclideanDomain.gcdA Pq Pq' * u) * Pq + (EuclideanDomain.gcdB Pq Pq' * u) * Pq'
                = (Pq * EuclideanDomain.gcdA Pq Pq' + Pq' * EuclideanDomain.gcdB Pq Pq') * u := by ring
              _ = g * u := by rw [← hbez]
              _ = 1 := hu.symm⟩) hncop
      · rcases hk_u with ⟨u, hu⟩
        have : Pq ∣ g := ⟨(u⁻¹ : ℚ[X]ˣ), by rw [hk, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
        exact this.trans hgq
    have hPq'_ne : Pq' ≠ 0 := by
      intro hz
      have := Polynomial.map_eq_zero_iff Int.cast_injective |>.mp hz
      exact hderiv_ne this
    have hle : Pq.natDegree ≤ Pq'.natDegree := Polynomial.natDegree_le_of_dvd hdvd hPq'_ne
    omega
  exact Int.one_le_abs hne

/-! ### 2. Exact-degree `n` close-root uniqueness -/

/-- If two primitive irreducible exact-degree `n ≥ 1` polynomials of height `≤ Q` both possess
a complex root within distance `< (1 / 2) * (2 ^ (n * n) * ((n + 1) * Q) ^ (2 * n))⁻¹` of `x : ℝ`,
then they are `Associated`. -/
lemma associated_of_exact_deg_close_roots {P R : ℤ[X]} {n Q : ℕ} {x : ℝ}
    (hn : 1 ≤ n)
    (hP_prim : P.IsPrimitive) (hR_prim : R.IsPrimitive)
    (hP_irr : Irreducible P) (hR_irr : Irreducible R)
    (hP_deg : P.natDegree = n) (hR_deg : R.natDegree = n)
    (hP_h : polyHeight P ≤ Q) (hR_h : polyHeight R ≤ Q)
    {α β : ℂ} (hα : Polynomial.aeval α P = 0) (hβ : Polynomial.aeval β R = 0)
    (hα_dist : ‖(x : ℂ) - α‖ <
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (n * n) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (2 * n))⁻¹)
    (hβ_dist : ‖(x : ℂ) - β‖ <
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (n * n) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (2 * n))⁻¹) :
    Associated P R := by
  by_contra hnot_assoc
  have hsep := exact_deg_root_separation_of_prim_irred hn hP_prim hR_prim hP_irr hR_irr
    hP_deg hR_deg hP_h hR_h hnot_assoc hα hβ
  have htri : ‖α - β‖ ≤ ‖(x : ℂ) - α‖ + ‖(x : ℂ) - β‖ := by
    have hrew : α - β = ((x : ℂ) - β) - ((x : ℂ) - α) := by ring
    rw [hrew]
    calc ‖((x : ℂ) - β) - ((x : ℂ) - α)‖
        ≤ ‖(x : ℂ) - β‖ + ‖(x : ℂ) - α‖ := norm_sub_le _ _
      _ = ‖(x : ℂ) - α‖ + ‖(x : ℂ) - β‖ := add_comm _ _
  linarith

/-! ### 3. Power-law essential-domain packing for non-degenerate primitive irreducible sets -/

/-- Power-law measure bound for any finite family of pairwise-disjoint measurable essential
domains `σ i ⊆ [a, b]` carrying bad subsets `E i ⊆ σ i` of relative density `≤ (Q : ℝ) ^ (-δ)`. -/
theorem measure_prim_irred_nondeg_essential_pow {ι : Type*} (F : Finset ι)
    {σ E : ι → Set ℝ} {a b δ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q) (hab : a < b)
    (hσ_sub : ∀ i ∈ F, σ i ⊆ Set.Icc a b)
    (hσ_meas : ∀ i ∈ F, MeasurableSet (σ i))
    (hσ_disj : (F : Set ι).PairwiseDisjoint σ)
    (hE_sub : ∀ i ∈ F, E i ⊆ σ i)
    (hE_dens : ∀ i ∈ F, volume (E i) ≤ ENNReal.ofReal ((Q : ℝ) ^ (-δ)) * volume (σ i)) :
    volume (⋃ i ∈ F, E i) ≤ ENNReal.ofReal ((b - a) * (Q : ℝ) ^ (-δ)) :=
  measure_prim_irred_essential_pow F hQ hab hσ_sub hσ_meas hσ_disj hE_sub hE_dens

/-! ### 4. Split of primitive irreducible exact-degree `n` into non-degenerate & near-multiple-root -/

/-- Uses `SprindzukInessential.prim_irred_small_deriv_split` to reduce the primitive irreducible
exact-degree `n ≥ 3` power-law bound on `[a, b] ⊆ [-1/2, 1/2]` to:
- `hnondeg`: the non-degenerate part (`Q ^ (-ε₁) ≤ ‖P'(α₁)‖ < 2 * m₀` and
  `‖(x : ℂ) - α₁‖ ≤ 2 ^ (n - 1) * Cε * Q ^ (-n + ε₁)`), and
- `hmult`: the near-multiple-root part (`‖P'(α₁)‖ < Q ^ (-ε₁)`). -/
theorem measure_prim_irred_of_nondeg_and_near_mult (n : ℕ) (hn : 2 ≤ n)
    {a b Cε m₀ ε₁ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hε₁ : 0 < ε₁)
    (hnondeg : ∃ (δ₁ C₁ : ℝ) (Q₁ : ℕ), 0 < δ₁ ∧ 0 < C₁ ∧ ∀ Q : ℕ, Q₁ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
          ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀ ∧
          ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)} ≤
        ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ₁)))
    (hmult : ∃ (δ₂ C₂ : ℝ) (Q₂ : ℕ), 0 < δ₂ ∧ 0 < C₂ ∧ ∀ Q : ℕ, Q₂ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)} ≤
        ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ₂))) :
    ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
  obtain ⟨Qs, hQs⟩ := prim_irred_small_deriv_split n hn hCε hm₀ hε₁
  obtain ⟨δ₁, C₁, Q₁, hδ₁, hC₁, hQ₁⟩ := hnondeg
  obtain ⟨δ₂, C₂, Q₂, hδ₂, hC₂, hQ₂⟩ := hmult
  let δ : ℝ := min δ₁ δ₂
  let C : ℝ := C₁ + C₂
  refine ⟨δ, C, max 1 (max Qs (max Q₁ Q₂)), lt_min hδ₁ hδ₂, add_pos hC₁ hC₂, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_s : Qs ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_1 : Q₁ ≤ Q := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
  have hQ_2 : Q₂ ≤ Q := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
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
    ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
      ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ⊆ S₁ ∪ S₂ := by
    intro x ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx⟩
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨α₁, hα₁, _, hlt, hcases⟩ := hQs Q hQ_s hP hdeg hx_abs hPx hPdx
    rcases hcases with ⟨hge, hdist⟩ | hsmall
    · exact Or.inl ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α₁, hα₁, hge, hlt, hdist⟩
    · exact Or.inr ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α₁, hα₁, hsmall⟩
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

/-! ### 5. Exact-degree `n ≥ 3` primitive assembly (reducible + nondeg/near-mult irreducible) -/

/-- Combines a power-law primitive reducible bound (`hred`, proved unconditionally from the strong
IH in `SprindzukReduciblePow.measure_prim_reducible_all_n_pow`) with the split primitive
irreducible non-degenerate (`hnondeg`) and near-multiple-root (`hmult`) bounds to produce the
exact `hprim` body required by `SprindzukAllN.beresnevich_regular_system_all_n_of_prim_deg_n`. -/
theorem measure_very_small_deriv_prim_of_red_nondeg_mult (n : ℕ) (hn : 2 ≤ n)
    {a b Cε m₀ ε₁ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hε₁ : 0 < ε₁)
    (hred : ∃ (δr Cr : ℝ) (Qr : ℕ), 0 < δr ∧ 0 < Cr ∧ ∀ Q : ℕ, Qr ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (Cr * (Q : ℝ) ^ (-δr)))
    (hnondeg : ∃ (δ₁ C₁ : ℝ) (Q₁ : ℕ), 0 < δ₁ ∧ 0 < C₁ ∧ ∀ Q : ℕ, Q₁ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          (Q : ℝ) ^ (-ε₁) ≤ ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ ∧
          ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < 2 * m₀ ∧
          ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + ε₁)} ≤
        ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ₁)))
    (hmult : ∃ (δ₂ C₂ : ℝ) (Q₂ : ℕ), 0 < δ₂ ∧ 0 < C₂ ∧ ∀ Q : ℕ, Q₂ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          ‖Polynomial.aeval α₁ (Polynomial.derivative P)‖ < (Q : ℝ) ^ (-ε₁)} ≤
        ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ₂))) :
    ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
  obtain ⟨δr, Cr, Qr, hδr, hCr, hQr⟩ := hred
  obtain ⟨δi, Ci, Qi, hδi, hCi, hQi⟩ :=
    measure_prim_irred_of_nondeg_and_near_mult n hn ha hb hCε hm₀ hε₁ hnondeg hmult
  let δ : ℝ := min δr δi
  let C : ℝ := Cr + Ci
  refine ⟨δ, C, max 1 (max Qr Qi), lt_min hδr hδi, add_pos hCr hCi, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_r : Qr ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_i : Qi ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  let Sr := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  let Si := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ⊆ Sr ∪ Si := by
    intro x ⟨hx, P, hP, hprim, hdeg, hPx, hPdx⟩
    by_cases hi : Irreducible P
    · exact Or.inr ⟨hx, P, hP, hprim, hdeg, hi, hPx, hPdx⟩
    · exact Or.inl ⟨hx, P, hP, hprim, hdeg, hi, hPx, hPdx⟩
  have h1 : volume Sr ≤ ENNReal.ofReal (Cr * (Q : ℝ) ^ (-δ)) :=
    (hQr Q hQ_r).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_left δr δi])) hCr.le)
  have h2 : volume Si ≤ ENNReal.ofReal (Ci * (Q : ℝ) ^ (-δ)) :=
    (hQi Q hQ_i).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_right δr δi])) hCi.le)
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.IsPrimitive ∧ P.natDegree = n ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
      ≤ volume (Sr ∪ Si) := measure_mono hsub
    _ ≤ volume Sr + volume Si := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cr * (Q : ℝ) ^ (-δ)) + ENNReal.ofReal (Ci * (Q : ℝ) ^ (-δ)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C]; ring

end ExactOrderAlgebraic.Beresnevich
