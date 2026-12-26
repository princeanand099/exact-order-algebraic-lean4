import ExactOrderAlgebraic.Beresnevich.SprindzukAllNResultant
import ExactOrderAlgebraic.Beresnevich.SprindzukReduciblePow
import ExactOrderAlgebraic.Beresnevich.VerySmallDerivUnconditional
import Mathlib.Tactic

/-!
# Unconditional Proof of Beresnevich (1999) Theorem 2.1 & Corollary 2.3 for ALL `n ≥ 1`

This module closes **Beresnevich (1999) Theorem 2.1** and **Corollary 2.3** unconditionally for
**every degree `n ≥ 1`**, by strong induction on `n ≥ 2` using the slackened power-law
very-small-derivative predicate `HasSlackPowBound n`:

```lean
def HasSlackPowBound (n : ℕ) : Prop :=
  ∀ {a b Cε m₀ δ₀ : ℝ}, -(1 / 2 : ℝ) ≤ a → a < b → b ≤ 1 / 2 →
    0 < Cε → 0 < m₀ → 0 < δ₀ → δ₀ < 1 / 20 →
    ∃ (γ C : ℝ) (Q₀ : ℕ), 0 < γ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-γ))
```

## Proof structure
1. **Base case `n = 2` (`hasSlackPowBound_two`)**: direct application of
   `SprindzukNondeg.measure_deg_two_small_eval_bounded_deriv_pow` at `δ = 1 - δ₀ > 0`.
2. **Inductive step (`n ≥ 3`)**: given `∀ d, 2 ≤ d < n → HasSlackPowBound d`, set
   `δ₁ = (δ₀ + 1 / 20) / 2`, `δ₂ = (δ₁ + 1 / 20) / 2` (so `0 < δ₀ < δ₁ < δ₂ < 1 / 20`), and split
   `P ∈ (boundedPolys n Q).erase 0` into:
   - **(a) `P.natDegree < n` or `¬ P.IsPrimitive`**: divide by `P.content ≥ 1`; degree `< n` is
     closed by `IH (n - 1)`.
   - **(b) Primitive reducible `P.natDegree = n`**: Gelfond factorization + dyadic heights
     (`measure_prim_reducible_slack_pow`), closed by `IH d` (`2 ≤ d < n`) and the degree-1/small-height/
     large-derivative estimates.
   - **(c) Primitive irreducible `P.natDegree = n`**: split into 4 exhaustive pieces:
     1. **Non-degenerate** (`Λ ≥ Q^(-1/4)`): interval partition + top-`(n-2)` bucketing +
        `measure_deg_two_small_eval_bounded_deriv_pow`.
     2. **Very-tight cluster** (`Λ₂ * d₁^2 < Q^(-(n-1) - δ₂)`): directly closed by
        `SprindzukAllNResultant.measure_deg_n_very_tight_cluster_pow` (also absorbs `d₁ ≤ 4 * d₀`).
     3. **Moderate & intermediate bands** (`Q^(-(k - δ₂)) ≤ lam * Δ₁` for `k = 2, ..., n - 1`):
        `measure_union_intervals_by_pointwise_mult` with `M = n * (2Q + 1)^(n - k)`, closed by
        `measure_deg_two_small_eval_bounded_deriv_pow` (`k = 2`) and `IH k` (`3 ≤ k ≤ n - 1`).
     4. **Thin band** (`Q^(-(n-1) - δ₂) ≤ Λ₂ * d₁^2` and `lam * Δ₁ < Q^(-(n-1) + δ₂)`):
        asymmetric `k = 2` resultant separation (`deg_n_resultant_upper_bound`) + `M = 2` Vitali.
3. **Final assembly**:
   - `hasSlackPowBound_all_n`
   - `measure_very_small_deriv_all_n_unconditional` (arbitrary `[a, b] ⊆ ℝ`)
   - **`beresnevich_regular_system_unconditional`** (all `n ≥ 1`)
   - **`corollary_2_3_unconditional`** (all `n ≥ 1`)
-/

open scoped BigOperators Polynomial ENNReal
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 0. Definition of `HasSlackPowBound` and basic helpers -/

/-- Slackened power-law very-small-derivative bound on `[a, b] ⊆ [-1/2, 1/2]` for all
`0 < δ₀ < 1 / 20`. -/
def HasSlackPowBound (n : ℕ) : Prop :=
  ∀ {a b Cε m₀ δ₀ : ℝ}, -(1 / 2 : ℝ) ≤ a → a < b → b ≤ 1 / 2 →
    0 < Cε → 0 < m₀ → 0 < δ₀ → δ₀ < 1 / 20 →
    ∃ (γ C : ℝ) (Q₀ : ℕ), 0 < γ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-γ))

private lemma rpow_thr_le {Q : ℕ} {K p : ℝ} (hQ_pos : (0 : ℝ) < (Q : ℝ))
    (hK : 0 < K) (hp : 0 < p) (hN : Nat.ceil (K ^ (1 / p)) + 2 ≤ Q) :
    K * (Q : ℝ) ^ (-p) ≤ 1 := by
  have h1 : K ^ (1 / p) ≤ (Q : ℝ) := by
    have hc := Nat.le_ceil (K ^ (1 / p))
    have hle : (Nat.ceil (K ^ (1 / p)) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (K ^ (1 / p)) ≤ Q)
    linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 hp.le
  have hcancel : (K ^ (1 / p)) ^ p = K := by
    rw [← Real.rpow_mul hK.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hcancel] at h2
  have hmul : (Q : ℝ) ^ p * (Q : ℝ) ^ (-p) = 1 := by rw [← Real.rpow_add hQ_pos]; simp
  calc K * (Q : ℝ) ^ (-p) ≤ (Q : ℝ) ^ p * (Q : ℝ) ^ (-p) := by gcongr
    _ = 1 := hmul

private lemma rpow_thr_lt {Q : ℕ} {K p : ℝ} (hQ_pos : (0 : ℝ) < (Q : ℝ))
    (hK : 0 < K) (hp : 0 < p) (hN : Nat.ceil (K ^ (1 / p)) + 2 ≤ Q) :
    K * (Q : ℝ) ^ (-p) < 1 := by
  have h1 : K ^ (1 / p) < (Q : ℝ) := by
    have hc := Nat.le_ceil (K ^ (1 / p))
    have hlt : (Nat.ceil (K ^ (1 / p)) : ℝ) < (Q : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (K ^ (1 / p)) < Q)
    linarith
  have h2 := Real.rpow_lt_rpow (by positivity) h1 hp
  have hcancel : (K ^ (1 / p)) ^ p = K := by
    rw [← Real.rpow_mul hK.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hcancel] at h2
  have hmul : (Q : ℝ) ^ p * (Q : ℝ) ^ (-p) = 1 := by rw [← Real.rpow_add hQ_pos]; simp
  have hpos_q : 0 < (Q : ℝ) ^ (-p) := Real.rpow_pos_of_pos hQ_pos _
  calc K * (Q : ℝ) ^ (-p) < (Q : ℝ) ^ p * (Q : ℝ) ^ (-p) :=
        mul_lt_mul_of_pos_right h2 hpos_q
    _ = 1 := hmul

private lemma roots_eq_of_fac_fin' {P : ℤ[X]} {n : ℕ} (hP_ne : P ≠ 0) {α : Fin n → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    (P.map (Int.castRingHom ℂ)).roots = (List.ofFn α : Multiset ℂ) := by
  have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hprod_eq : ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) =
      ((List.ofFn α).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
  rw [hfac, Polynomial.roots_C_mul _ hlc_ne, hprod_eq]
  exact Polynomial.roots_multiset_prod_X_sub_C (List.ofFn α : Multiset ℂ)

private lemma norm_eval_of_fac_fin' {P : ℤ[X]} {n : ℕ} {α : Fin n → ℂ} (z : ℂ)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    ‖Polynomial.eval z (P.map (Int.castRingHom ℂ))‖ =
      |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖z - α j‖ := by
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul,
      Complex.norm_intCast, norm_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private lemma abs_evalR_of_fac_fin' {P : ℤ[X]} {n : ℕ} {α : Fin n → ℂ} (x : ℝ)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    |evalR P x| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(x : ℂ) - α j‖ := by
  have hcx : (P.map (Int.castRingHom ℂ)).eval (x : ℂ) = ((evalR P x : ℝ) : ℂ) := by
    have h1 : Polynomial.aeval (x : ℂ) P = ((Polynomial.aeval x P : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x P)
    simpa [evalR, Polynomial.aeval_def, Polynomial.eval_map] using h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcx]
  exact norm_eval_of_fac_fin' (x : ℂ) hfac

private lemma exists_ordered_roots_fin {P : ℤ[X]} {n : ℕ} (_hP_ne : P ≠ 0) (hdeg : P.natDegree = n)
    (x : ℝ) :
    ∃ α : Fin n → ℂ,
      P.map (Int.castRingHom ℂ) =
        Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
      (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_deg : Pc.natDegree = n := by
    dsimp [Pc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hsplit : Pc.Splits := IsAlgClosed.splits Pc
  have hroots_card : Pc.roots.card = n := by
    rw [← hPc_deg, ← Polynomial.Splits.natDegree_eq_card_roots hsplit]
  let le_rel : ℂ → ℂ → Bool := fun u v => decide (‖(x : ℂ) - u‖ ≤ ‖(x : ℂ) - v‖)
  let sorted : List ℂ := Pc.roots.toList.mergeSort le_rel
  have hperm : sorted.Perm Pc.roots.toList := List.mergeSort_perm _ _
  have hsorted_len : sorted.length = n := by
    rw [hperm.length_eq, Multiset.length_toList, hroots_card]
  have hsorted_pairwise : sorted.Pairwise (fun u v => ‖(x : ℂ) - u‖ ≤ ‖(x : ℂ) - v‖) := by
    have hpw := List.pairwise_mergeSort (le := le_rel)
      (fun a b c hab hbc => by
        simp only [le_rel, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b => by
        simp only [le_rel, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (‖(x : ℂ) - a‖) (‖(x : ℂ) - b‖))
      Pc.roots.toList
    exact hpw.imp (by intro a b h; simpa [le_rel] using h)
  let α : Fin n → ℂ := fun i => sorted.get (i.cast hsorted_len.symm)
  have hcoe : (List.ofFn α : Multiset ℂ) = Pc.roots := by
    have hofFn : List.ofFn α = sorted := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hsorted_len]
      · intro i hi1 hi2; simp [α]
    rw [hofFn]
    exact (Multiset.coe_eq_coe.mpr hperm).trans (Multiset.coe_toList Pc.roots)
  have hlc : Pc.leadingCoeff = (P.leadingCoeff : ℂ) := by
    dsimp [Pc]
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.coeff_map]; rfl
  have hfac : Pc = Polynomial.C (P.leadingCoeff : ℂ) *
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) := by
    have hprod_eq : (Pc.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod =
        ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) := by
      rw [← hcoe, show ((List.ofFn α : Multiset ℂ).map _).prod =
        ((List.ofFn α).map _).prod from rfl, List.map_ofFn, ← Fin.prod_ofFn]; rfl
    rw [← hprod_eq, ← hlc]
    exact Polynomial.Splits.eq_prod_roots hsplit
  refine ⟨α, hfac, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsorted_pairwise i.val j.val
      (by omega) (by omega) hlt

private lemma normalize_poly_pos_lc' {P : ℤ[X]} {n Q : ℕ}
    (hP_mem : P ∈ (boundedPolys n Q).erase 0) (hP_prim : P.IsPrimitive)
    (hP_deg : P.natDegree = n) (hP_irr : Irreducible P) :
    let P' : ℤ[X] := if 0 < P.leadingCoeff then P else -P
    P' ∈ (boundedPolys n Q).erase 0 ∧ P'.IsPrimitive ∧ P'.natDegree = n ∧ Irreducible P' ∧
      0 < P'.leadingCoeff ∧ |(P'.leadingCoeff : ℝ)| = |(P.leadingCoeff : ℝ)| ∧
      (∀ x : ℝ, |evalR P' x| = |evalR P x|) ∧
      (∀ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) →
        P'.map (Int.castRingHom ℂ) =
          Polynomial.C (P'.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) := by
  dsimp only
  by_cases h : 0 < P.leadingCoeff
  · simp only [ite_eq_left h]
    exact ⟨hP_mem, hP_prim, hP_deg, hP_irr, h, trivial, fun _ => trivial, fun _ hf => hf⟩
  · simp only [ite_eq_right h]
    have hP_ne : P ≠ 0 := hP_irr.ne_zero
    have hmem : -P ∈ (boundedPolys n Q).erase 0 := by
      refine Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hP_ne, ?_⟩
      rw [mem_boundedPolys_iff]
      have hm := mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2
      exact ⟨by rw [Polynomial.natDegree_neg]; exact hm.1,
        by simpa [polyHeight_neg] using hm.2⟩
    have hlc_pos : 0 < (-P).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      have := Polynomial.leadingCoeff_ne_zero.mpr hP_ne; omega
    have hprim : (-P).IsPrimitive := fun r hr =>
      hP_prim r (by simpa using dvd_neg.mpr hr)
    have hirr : Irreducible (-P) := (Associated.neg_right (Associated.refl P)).irreducible hP_irr
    refine ⟨hmem, hprim, by rw [Polynomial.natDegree_neg]; exact hP_deg, hirr, hlc_pos, ?_, ?_, ?_⟩
    · rw [Polynomial.leadingCoeff_neg, Int.cast_neg, abs_neg]
    · intro x; simp [evalR, abs_neg]
    · intro α hfac
      rw [Polynomial.map_neg, hfac, Polynomial.leadingCoeff_neg, Int.cast_neg, map_neg, neg_mul]

/-! ### 1. Base case `n = 2` -/

/-- **Base case `n = 2`**: `HasSlackPowBound 2` follows immediately from
`SprindzukNondeg.measure_deg_two_small_eval_bounded_deriv_pow`. -/
theorem hasSlackPowBound_two : HasSlackPowBound 2 := by
  intro a b Cε m₀ δ₀ ha _hab hb hCε hm₀ hδ₀ hδ₀_lt
  let δ : ℝ := 1 - δ₀
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C', Q₀, hC'_pos, hQ₀⟩ :=
    measure_deg_two_small_eval_bounded_deriv_pow hδ_pos hCε hm₀
  refine ⟨δ / 2, C', max 1 Q₀, by positivity, hC'_pos, fun Q hQ => ?_⟩
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys 2 Q).erase 0,
      |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(2 : ℝ) + δ₀) ∧ |derivR P x| < m₀} ⊆
      {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) | ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
        |evalR D y| ≤ Cε * (Q : ℝ) ^ (-(1 + δ)) ∧ |derivR D y| < m₀} := by
    intro x ⟨hx, P, hP, hPx, hPdx⟩
    have hm := mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2
    have hP2 : P ∈ (boundedPolys 2 (2 * Q)).erase 0 :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hP).1,
        mem_boundedPolys_iff.mpr ⟨hm.1, hm.2.trans (by omega)⟩⟩
    refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, P, hP2, ?_, hPdx⟩
    have hexp : -(2 : ℝ) + δ₀ = -(1 + δ) := by dsimp [δ]; ring
    rwa [← hexp]
  exact (measure_mono hsub).trans (hQ₀ Q ((le_max_right _ _).trans hQ))

/-! ### 2. Primitive reducible exact-degree `n ≥ 3` with slack `δ₀ < 1 / 20` -/

private lemma exists_small_factor_of_prim_not_irred_slack {n Q : ℕ} {P : ℤ[X]} {x Cε δ₀ : ℝ}
    (hn : 3 ≤ n) (hQ : 1 ≤ Q) (hCε : 0 < Cε) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 20)
    (hP_prim : P.IsPrimitive) (hP_deg : P.natDegree = n) (hP_ni : ¬ Irreducible P)
    (hP_h : polyHeight P ≤ Q)
    (hPx : |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)) :
    ∃ P₁ : ℤ[X],
      P₁.IsPrimitive ∧
      1 ≤ P₁.natDegree ∧
      P₁.natDegree ≤ n - 1 ∧
      1 ≤ polyHeight P₁ ∧
      polyHeight P₁ ≤ 2 ^ n * (n + 1) * Q ∧
      |evalR P₁ x| ≤
        Real.sqrt (Cε * ((2 ^ n * (n + 1) : ℕ) : ℝ) ^ (n - 1)) *
          (polyHeight P₁ : ℝ)⁻¹ ^ P₁.natDegree * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
  let C_n : ℕ := 2 ^ n * (n + 1)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  obtain ⟨P₁, P₂, hmul, h1_prim, h2_prim, h1_deg, h2_deg, hdeg_sum, _, _⟩ :=
    exists_prim_factor_of_not_irred hP_prim (by omega) hP_ni
  have h1_ne : P₁ ≠ 0 := fun h0 => by rw [h0] at h1_deg; simp at h1_deg
  have h2_ne : P₂ ≠ 0 := fun h0 => by rw [h0] at h2_deg; simp at h2_deg
  have hH1_pos : 1 ≤ polyHeight P₁ :=
    Nat.le_trans (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr h1_ne))
      (coeff_natAbs_le_polyHeight P₁ P₁.natDegree)
  have hH2_pos : 1 ≤ polyHeight P₂ :=
    Nat.le_trans (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr h2_ne))
      (coeff_natAbs_le_polyHeight P₂ P₂.natDegree)
  have hH_prod : polyHeight P₁ * polyHeight P₂ ≤ C_n * Q := by
    have h := polyHeight_mul_le h1_ne h2_ne
    rw [hdeg_sum, hP_deg, ← hmul] at h
    exact h.trans (Nat.mul_le_mul_left C_n hP_h)
  have hH1_le : polyHeight P₁ ≤ C_n * Q := by
    calc polyHeight P₁ = polyHeight P₁ * 1 := by ring
      _ ≤ polyHeight P₁ * polyHeight P₂ := Nat.mul_le_mul_left _ hH2_pos
      _ ≤ C_n * Q := hH_prod
  have hH2_le : polyHeight P₂ ≤ C_n * Q := by
    calc polyHeight P₂ = 1 * polyHeight P₂ := by ring
      _ ≤ polyHeight P₁ * polyHeight P₂ := Nat.mul_le_mul_right _ hH1_pos
      _ ≤ C_n * Q := hH_prod
  have hHpow_le : (polyHeight P₁ : ℝ) ^ P₁.natDegree * (polyHeight P₂ : ℝ) ^ P₂.natDegree ≤
      ((C_n : ℝ) ^ (n - 1)) * (Q : ℝ) ^ (n - 1) := by
    have h1 : (polyHeight P₁ : ℝ) ^ P₁.natDegree ≤ (polyHeight P₁ : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hH1_pos) (by omega)
    have h2 : (polyHeight P₂ : ℝ) ^ P₂.natDegree ≤ (polyHeight P₂ : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hH2_pos) (by omega)
    calc (polyHeight P₁ : ℝ) ^ P₁.natDegree * (polyHeight P₂ : ℝ) ^ P₂.natDegree
        ≤ (polyHeight P₁ : ℝ) ^ (n - 1) * (polyHeight P₂ : ℝ) ^ (n - 1) := by gcongr
      _ = ((polyHeight P₁ : ℝ) * (polyHeight P₂ : ℝ)) ^ (n - 1) := (mul_pow _ _ _).symm
      _ ≤ ((C_n : ℝ) * (Q : ℝ)) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hH_prod) (n - 1)
      _ = (C_n : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1) := mul_pow _ _ _
  have heval_mul : |evalR P₁ x| * |evalR P₂ x| = |evalR P x| := by
    rw [← abs_mul, hmul]; simp [evalR, Polynomial.eval_mul]
  have hprod_bound :
      (|evalR P₁ x| * (polyHeight P₁ : ℝ) ^ P₁.natDegree) *
      (|evalR P₂ x| * (polyHeight P₂ : ℝ) ^ P₂.natDegree) ≤
      (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hQ_cancel : (Q : ℝ) ^ (-(n : ℝ) + δ₀) * (Q : ℝ) ^ (n - 1) ≤ (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (Q : ℝ) (n - 1), ← Real.rpow_add hQ_pos]
      apply Real.rpow_le_rpow_of_exponent_le hQ_ge1R
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
    calc (|evalR P₁ x| * (polyHeight P₁ : ℝ) ^ P₁.natDegree) *
          (|evalR P₂ x| * (polyHeight P₂ : ℝ) ^ P₂.natDegree)
        = (|evalR P₁ x| * |evalR P₂ x|) *
            ((polyHeight P₁ : ℝ) ^ P₁.natDegree * (polyHeight P₂ : ℝ) ^ P₂.natDegree) := by ring
      _ = |evalR P x| *
            ((polyHeight P₁ : ℝ) ^ P₁.natDegree * (polyHeight P₂ : ℝ) ^ P₂.natDegree) := by
          rw [heval_mul]
      _ ≤ (Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)) * ((C_n : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1)) := by gcongr
      _ = (Cε * (C_n : ℝ) ^ (n - 1)) * ((Q : ℝ) ^ (-(n : ℝ) + δ₀) * (Q : ℝ) ^ (n - 1)) := by ring
      _ ≤ (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
  let K : ℝ := Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1))
  have hK_sq : K ^ 2 = Cε * (C_n : ℝ) ^ (n - 1) := Real.sq_sqrt (by positivity)
  have hQ_sq : ((Q : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring
  have hmin : |evalR P₁ x| * (polyHeight P₁ : ℝ) ^ P₁.natDegree ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∨
              |evalR P₂ x| * (polyHeight P₂ : ℝ) ^ P₂.natDegree ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
    by_contra hboth; push Not at hboth
    have := mul_lt_mul'' hboth.1 hboth.2 (by positivity) (by positivity)
    have hrhs : (K * (Q : ℝ) ^ (-(1 / 4 : ℝ))) * (K * (Q : ℝ) ^ (-(1 / 4 : ℝ))) =
        (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc _ = K ^ 2 * ((Q : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
        _ = (Cε * (C_n : ℝ) ^ (n - 1)) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hK_sq, hQ_sq]
    linarith
  have finish : ∀ {F : ℤ[X]}, F.IsPrimitive → 1 ≤ F.natDegree → F.natDegree ≤ n - 1 →
      1 ≤ polyHeight F → polyHeight F ≤ C_n * Q →
      |evalR F x| * (polyHeight F : ℝ) ^ F.natDegree ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) →
      |evalR F x| ≤ K * (polyHeight F : ℝ)⁻¹ ^ F.natDegree * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro F _ _ _ hHF _ hle
    have hHF_pos : (0 : ℝ) < (polyHeight F : ℝ) := by exact_mod_cast (by omega : 0 < polyHeight F)
    have hpow_pos : 0 < (polyHeight F : ℝ) ^ F.natDegree := pow_pos hHF_pos _
    calc |evalR F x|
        = (|evalR F x| * (polyHeight F : ℝ) ^ F.natDegree) * ((polyHeight F : ℝ) ^ F.natDegree)⁻¹ := by
          field_simp [hpow_pos.ne']
      _ ≤ (K * (Q : ℝ) ^ (-(1 / 4 : ℝ))) * ((polyHeight F : ℝ) ^ F.natDegree)⁻¹ := by gcongr
      _ = K * (polyHeight F : ℝ)⁻¹ ^ F.natDegree * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [inv_pow]; ring
  rcases hmin with h1 | h2
  · exact ⟨P₁, h1_prim, h1_deg, by omega, hH1_pos, hH1_le,
      finish h1_prim h1_deg (by omega) hH1_pos hH1_le h1⟩
  · exact ⟨P₂, h2_prim, h2_deg, by omega, hH2_pos, hH2_le,
      finish h2_prim h2_deg (by omega) hH2_pos hH2_le h2⟩

private lemma measure_small_height_factor_pow_quarter (d : ℕ) (hd : 1 ≤ d)
    {K : ℝ} (hK : 0 < K) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
        (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(1 / (8 * (d : ℝ))))) := by
  let K_tot : ℝ := (3 : ℝ) ^ (d + 1) * (2 * (d : ℝ) * K ^ (1 / (d : ℝ)))
  let Q_deg0 : ℕ := Nat.ceil (K ^ 4) + 2
  refine ⟨K_tot, max 1 Q_deg0, by positivity, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_deg0 : Q_deg0 ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let α : ℝ := 1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))
  let H_s : ℕ := Nat.floor ((Q : ℝ) ^ α)
  have hH_s_ge1 : 1 ≤ H_s := Nat.le_floor <| by
    exact_mod_cast Real.one_le_rpow (by exact_mod_cast hQ_ge1) (by positivity)
  let r : ℝ := K ^ (1 / (d : ℝ)) * (Q : ℝ) ^ (-(1 / (4 * (d : ℝ))))
  have hr_pos : 0 < r := by positivity
  have hK_lt : K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    rpow_thr_lt hQ_pos hK (by norm_num) (by
      have heq : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
      rw [heq]; exact_mod_cast hQ_deg0)
  have hsub : {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
      (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ α ∧
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))} ⊆
      ⋃ P₁ ∈ (boundedPolys d H_s).erase 0,
        {x : ℝ | ∃ αc : ℂ, Polynomial.aeval αc P₁ = 0 ∧ ‖(x : ℂ) - αc‖ ≤ r} := by
    intro x ⟨P₁, hP₁, hHs_le, hPx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hP₁_deg : P₁.natDegree ≤ d := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
    have hP₁_mem : P₁ ∈ (boundedPolys d H_s).erase 0 :=
      Finset.mem_erase.mpr ⟨hP₁_ne, mem_boundedPolys_iff.mpr ⟨hP₁_deg, Nat.le_floor hHs_le⟩⟩
    have hH1_ge1 : (1 : ℝ) ≤ (polyHeight P₁ : ℝ) := by
      exact_mod_cast (Nat.le_trans (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne))
        (coeff_natAbs_le_polyHeight P₁ P₁.natDegree))
    have hPx_simple : |evalR P₁ x| ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hinv1 : (polyHeight P₁ : ℝ)⁻¹ ^ d ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hH1_ge1)
      have hK_le : K * (polyHeight P₁ : ℝ)⁻¹ ^ d ≤ K := by
        simpa using mul_le_mul_of_nonneg_left hinv1 hK.le
      exact hPx.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
    have hdeg_ge1 : 1 ≤ P₁.natDegree := by
      by_contra h0
      have hd0 : P₁.natDegree = 0 := by omega
      have hC : P₁ = Polynomial.C (P₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc_ne : P₁.coeff 0 ≠ 0 := fun h => hP₁_ne (by rw [hC, h, map_zero])
      have hev1 : (1 : ℝ) ≤ |evalR P₁ x| := by
        have : evalR P₁ x = (P₁.coeff 0 : ℝ) := by rw [hC]; simp [evalR]
        rw [this]; exact_mod_cast Int.one_le_abs hc_ne
      linarith
    obtain ⟨αc, hα_root, hα_dist⟩ := exists_close_complex_root hP₁_ne hdeg_ge1 x
    have hlc_ge1 : (1 : ℝ) ≤ |(P₁.leadingCoeff : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne)
    have hpow_le : ‖(x : ℂ) - αc‖ ^ P₁.natDegree ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) :=
      hα_dist.trans <| (div_le_self (abs_nonneg _) hlc_ge1).trans hPx_simple
    have hdist_r : ‖(x : ℂ) - αc‖ ≤ r := by
      have hmin_le : ‖(x : ℂ) - αc‖ ^ d ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
        by_cases hlt1 : ‖(x : ℂ) - αc‖ ≤ 1
        · exact (pow_le_pow_of_le_one (norm_nonneg _) hlt1 hP₁_deg).trans hpow_le
        · have h1 : 1 ≤ ‖(x : ℂ) - αc‖ ^ P₁.natDegree := one_le_pow₀ (le_of_not_ge hlt1)
          linarith
      have hr_pow : r ^ d = K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
        dsimp [r]
        rw [mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK.le,
            one_div_mul_cancel hd_pos.ne', Real.rpow_one,
            ← Real.rpow_natCast ((Q : ℝ) ^ _), ← Real.rpow_mul hQ_pos.le]
        congr 2; field_simp [hd_pos.ne']
      exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) hr_pos.le (by rw [hr_pow]; exact hmin_le)
    exact Set.mem_biUnion hP₁_mem ⟨αc, hα_root, hdist_r⟩
  calc volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
          (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ α ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))}
      ≤ volume (⋃ P₁ ∈ (boundedPolys d H_s).erase 0,
          {x : ℝ | ∃ αc : ℂ, Polynomial.aeval αc P₁ = 0 ∧ ‖(x : ℂ) - αc‖ ≤ r}) :=
        measure_mono hsub
    _ ≤ ∑ P₁ ∈ (boundedPolys d H_s).erase 0,
          volume {x : ℝ | ∃ αc : ℂ, Polynomial.aeval αc P₁ = 0 ∧ ‖(x : ℂ) - αc‖ ≤ r} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _P₁ ∈ (boundedPolys d H_s).erase 0, ENNReal.ofReal (2 * (d : ℝ) * r) := by
        refine Finset.sum_le_sum fun P₁ hP₁ => ?_
        have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
        have hP₁_deg : P₁.natDegree ≤ d := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
        exact (measure_close_complex_roots_le hP₁_ne hr_pos).trans
          (ENNReal.ofReal_le_ofReal (by gcongr))
    _ = (((boundedPolys d H_s).erase 0).card : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * r) := by simp
    _ ≤ ((boundedPolys d H_s).card : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * r) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) zero_le
    _ = ENNReal.ofReal (((boundedPolys d H_s).card : ℝ) * (2 * (d : ℝ) * r)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (K_tot * (Q : ℝ) ^ (-(1 / (8 * (d : ℝ))))) := by
        apply ENNReal.ofReal_le_ofReal
        have hcard : ((boundedPolys d H_s).card : ℝ) ≤
            (3 : ℝ) ^ (d + 1) * (Q : ℝ) ^ (1 / (8 * (d : ℝ))) := by
          have hc := card_boundedPolys_le d H_s
          have h2H1 : ((2 * H_s + 1 : ℕ) : ℝ) ≤ 3 * (H_s : ℝ) := by
            have : (1 : ℝ) ≤ (H_s : ℝ) := by exact_mod_cast hH_s_ge1
            push_cast; linarith
          have hHs_r : (H_s : ℝ) ≤ (Q : ℝ) ^ α := Nat.floor_le (by positivity)
          have hpow : ((Q : ℝ) ^ α) ^ (d + 1) = (Q : ℝ) ^ (1 / (8 * (d : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]
            congr 1; dsimp [α]
            have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hd_pos.ne', hd1_ne]
          calc ((boundedPolys d H_s).card : ℝ)
              ≤ ((2 * H_s + 1 : ℕ) : ℝ) ^ (d + 1) := by exact_mod_cast hc
            _ ≤ (3 * (H_s : ℝ)) ^ (d + 1) := pow_le_pow_left₀ (by positivity) h2H1 (d + 1)
            _ = (3 : ℝ) ^ (d + 1) * (H_s : ℝ) ^ (d + 1) := mul_pow _ _ _
            _ ≤ (3 : ℝ) ^ (d + 1) * ((Q : ℝ) ^ α) ^ (d + 1) := by gcongr
            _ = (3 : ℝ) ^ (d + 1) * (Q : ℝ) ^ (1 / (8 * (d : ℝ))) := by rw [hpow]
        have hQ_cancel : (Q : ℝ) ^ (1 / (8 * (d : ℝ))) * (Q : ℝ) ^ (-(1 / (4 * (d : ℝ)))) =
            (Q : ℝ) ^ (-(1 / (8 * (d : ℝ)))) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; field_simp [hd_pos.ne']; ring
        calc ((boundedPolys d H_s).card : ℝ) * (2 * (d : ℝ) * r)
            ≤ ((3 : ℝ) ^ (d + 1) * (Q : ℝ) ^ (1 / (8 * (d : ℝ)))) * (2 * (d : ℝ) * r) := by gcongr
          _ = K_tot * ((Q : ℝ) ^ (1 / (8 * (d : ℝ))) * (Q : ℝ) ^ (-(1 / (4 * (d : ℝ))))) := by
              dsimp [K_tot, r]; ring
          _ = K_tot * (Q : ℝ) ^ (-(1 / (8 * (d : ℝ)))) := by rw [hQ_cancel]

private lemma measure_dyadic_large_deriv_factor_pow_quarter (d C_n : ℕ) (hd : 1 ≤ d) (hCn : 1 ≤ C_n)
    {a b K : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hK : 0 < K) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        2 * (b - a)⁻¹ ≤ |derivR P₁ x|} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(1 / 8 : ℝ))) := by
  let K_shell : ℝ := (4 + 32 * (d : ℝ) * (3 : ℝ) ^ d) * (b - a) * (2 : ℝ) ^ d * K
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let K_small : ℝ := 4 * (d : ℝ) ^ 4 * (b - a) ^ 2 * (2 : ℝ) ^ d * K
  let Q_small : ℕ := Nat.ceil (K_small ^ 4) + 2
  let K_tot : ℝ := 16 * (C_n : ℝ) ^ (1 / 8 : ℝ) * K_shell
  have hlog_le : ∀ m : ℕ, 1 ≤ m →
      ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 16 * (m : ℝ) ^ (1 / 8 : ℝ) := by
    intro m hm
    let k : ℕ := Nat.log 2 m
    have hpow : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hk_nat : (k + 1) ^ 8 ≤ 16 ^ 8 * 2 ^ k := by
      have hlin : k + 1 ≤ 16 * 2 ^ (k / 8) := by
        have hlt : k / 8 + 1 ≤ 2 ^ (k / 8 + 1) := (Nat.lt_two_pow_self).le
        have hdiv : k + 1 ≤ 8 * (k / 8 + 1) := by omega
        calc k + 1 ≤ 8 * (k / 8 + 1) := hdiv
          _ ≤ 8 * 2 ^ (k / 8 + 1) := Nat.mul_le_mul_left 8 hlt
          _ = 16 * 2 ^ (k / 8) := by rw [pow_succ]; ring
      calc (k + 1) ^ 8 ≤ (16 * 2 ^ (k / 8)) ^ 8 := Nat.pow_le_pow_left hlin 8
        _ = 16 ^ 8 * 2 ^ (k / 8 * 8) := by rw [mul_pow, ← pow_mul]
        _ ≤ 16 ^ 8 * 2 ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self k 8))
    have h1 : ((k + 1 : ℕ) : ℝ) ^ 8 ≤ (16 : ℝ) ^ 8 * (2 : ℝ) ^ k := by exact_mod_cast hk_nat
    have h2 : (((k + 1 : ℕ) : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤
        ((16 : ℝ) ^ (8 : ℕ) * (2 : ℝ) ^ k) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hl : (((k + 1 : ℕ) : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = (k + 1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      norm_num
    have hr : ((16 : ℝ) ^ (8 : ℕ) * (2 : ℝ) ^ k) ^ (1 / 8 : ℝ) =
        16 * ((2 : ℝ) ^ k) ^ (1 / 8 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (16 : ℝ) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
      norm_num
    have hmono : ((2 : ℝ) ^ k) ^ (1 / 8 : ℝ) ≤ (m : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) (by norm_num)
    have hstep : (k + 1 : ℝ) ≤ 16 * ((2 : ℝ) ^ k) ^ (1 / 8 : ℝ) := by linarith
    exact (by exact_mod_cast hstep : ((k + 1 : ℕ) : ℝ) ≤ 16 * ((2 : ℝ) ^ k) ^ (1 / 8 : ℝ)).trans
      (by gcongr)
  refine ⟨K_tot, max 1 Q_small, by positivity, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_small : Q_small ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let S_shell (k : ℕ) : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (2 ^ (k + 1))).erase 0,
      |evalR P₁ x| ≤ (2 : ℝ) ^ d * K * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      2 * (b - a)⁻¹ ≤ |derivR P₁ x|}
  have hsub : {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      2 * (b - a)⁻¹ ≤ |derivR P₁ x|} ⊆
      ⋃ k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1), S_shell k := by
    intro x ⟨hx, P₁, hP₁, hPx, hPdx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hP₁_deg : P₁.natDegree ≤ d := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
    have hP₁_h : polyHeight P₁ ≤ C_n * Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).2
    have hH1_pos : 1 ≤ polyHeight P₁ :=
      Nat.le_trans (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne))
        (coeff_natAbs_le_polyHeight P₁ P₁.natDegree)
    let k : ℕ := Nat.log 2 (polyHeight P₁)
    have hk_mem : k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hP₁_h))
    have hk_le : 2 ^ k ≤ polyHeight P₁ := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : polyHeight P₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Set.mem_biUnion hk_mem ⟨hx, P₁,
      Finset.mem_erase.mpr ⟨hP₁_ne, mem_boundedPolys_iff.mpr ⟨hP₁_deg, hk_lt.le⟩⟩, ?_, hPdx⟩
    have hinv : (polyHeight P₁ : ℝ)⁻¹ ≤ (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
      have h1 : (polyHeight P₁ : ℝ)⁻¹ ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast hk_le)
      have h2 : ((2 ^ k : ℕ) : ℝ)⁻¹ = (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
        push_cast; rw [pow_succ']; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      linarith
    have hpow_d : (polyHeight P₁ : ℝ)⁻¹ ^ d ≤
        (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := by
      calc (polyHeight P₁ : ℝ)⁻¹ ^ d
          ≤ ((2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) ^ d := pow_le_pow_left₀ (by positivity) hinv d
        _ = (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := mul_pow _ _ _
    calc |evalR P₁ x|
        ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := hPx
      _ ≤ K * ((2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ d * K * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  have hshell_le : ∀ k : ℕ,
      volume (S_shell k) ≤ ENNReal.ofReal (K_shell * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
    intro k
    let H : ℕ := 2 ^ (k + 1)
    have hH_ge1 : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    let ε : ℝ := (2 : ℝ) ^ d * K * (H : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))
    have hε_pos : 0 < ε := by positivity
    have hsmall_B1 : 4 * (d : ℝ) ^ 4 * (H : ℝ) * (b - a) ^ 2 * ε ≤ 1 := by
      have hH_cancel : (H : ℝ) * (H : ℝ)⁻¹ ^ d = (H : ℝ)⁻¹ ^ (d - 1) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd_eq, pow_succ']
        rw [← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
      have hH_inv_le1 : (H : ℝ)⁻¹ ^ (d - 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hH_ge1))
      have hK_le : K_small * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        rpow_thr_le hQ_pos (by positivity) (by norm_num) (by
          have heq : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
          rw [heq]; exact_mod_cast hQ_small)
      calc 4 * (d : ℝ) ^ 4 * (H : ℝ) * (b - a) ^ 2 * ε
          = K_small * ((H : ℝ) * (H : ℝ)⁻¹ ^ d) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
              dsimp [K_small, ε]; ring
        _ = K_small * (H : ℝ)⁻¹ ^ (d - 1) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hH_cancel]
        _ ≤ K_small * 1 * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
        _ = K_small * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
        _ ≤ 1 := hK_le
    refine (measure_B1_le hd ha hab hb hε_pos hsmall_B1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2H1 : ((2 * H + 1 : ℕ) : ℝ) ≤ 3 * (H : ℝ) := by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
      push_cast; linarith
    have hpow_cancel : ((2 * H + 1 : ℕ) : ℝ) ^ d * (H : ℝ)⁻¹ ^ d ≤ (3 : ℝ) ^ d := by
      calc ((2 * H + 1 : ℕ) : ℝ) ^ d * (H : ℝ)⁻¹ ^ d
          ≤ (3 * (H : ℝ)) ^ d * (H : ℝ)⁻¹ ^ d := by gcongr
        _ = (3 : ℝ) ^ d * ((H : ℝ) * (H : ℝ)⁻¹) ^ d := by rw [mul_pow, mul_pow]; ring
        _ = (3 : ℝ) ^ d := by rw [mul_inv_cancel₀ hH_pos.ne', one_pow, mul_one]
    have hinv_d : (H : ℝ)⁻¹ ^ d ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hH_ge1))
    calc (4 + 32 * (d : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ d) * ε * (b - a)
        = (4 * (H : ℝ)⁻¹ ^ d + 32 * (d : ℝ) * (((2 * H + 1 : ℕ) : ℝ) ^ d * (H : ℝ)⁻¹ ^ d)) *
            (b - a) * (2 : ℝ) ^ d * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by dsimp [ε]; ring
      _ ≤ (4 * 1 + 32 * (d : ℝ) * (3 : ℝ) ^ d) *
            (b - a) * (2 : ℝ) ^ d * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
      _ = K_shell * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by dsimp [K_shell]; ring
  calc volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          2 * (b - a)⁻¹ ≤ |derivR P₁ x|}
      ≤ volume (⋃ k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1), S_shell k) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1), volume (S_shell k) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (Nat.log 2 (C_n * Q) + 1),
          ENNReal.ofReal (K_shell * (Q : ℝ) ^ (-(1 / 4 : ℝ))) :=
        Finset.sum_le_sum fun k _ => hshell_le k
    _ = ((Nat.log 2 (C_n * Q) + 1 : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (K_shell * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by simp
    _ = ENNReal.ofReal (((Nat.log 2 (C_n * Q) + 1 : ℕ) : ℝ) *
          (K_shell * (Q : ℝ) ^ (-(1 / 4 : ℝ)))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (K_tot * (Q : ℝ) ^ (-(1 / 8 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have hm1 : 1 ≤ C_n * Q := Nat.mul_pos hCn hQ_ge1
        have hlg := hlog_le (C_n * Q) hm1
        have hrp_mul : ((C_n * Q : ℕ) : ℝ) ^ (1 / 8 : ℝ) =
            (C_n : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 8 : ℝ) := by
          push_cast; exact Real.mul_rpow (by positivity) (by positivity)
        have hQ_cancel : (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) =
            (Q : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        calc ((Nat.log 2 (C_n * Q) + 1 : ℕ) : ℝ) * (K_shell * (Q : ℝ) ^ (-(1 / 4 : ℝ)))
            ≤ (16 * ((C_n * Q : ℕ) : ℝ) ^ (1 / 8 : ℝ)) * (K_shell * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
              gcongr
          _ = K_tot * ((Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
              rw [hrp_mul]; dsimp [K_tot]; ring
          _ = K_tot * (Q : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [hQ_cancel]

private lemma measure_small_factor_deg_one_pow_quarter (C_n : ℕ) (hCn : 1 ≤ C_n)
    {a b K : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hK : 0 < K) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ) ^ (-(1 / 4 : ℝ))} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(1 / 8 : ℝ))) := by
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hm₀ : 0 < m₀ := by have : 0 < b - a := sub_pos.mpr hab; positivity
  obtain ⟨C_lg, Q_lg, hClg_pos, hQ_lg⟩ :=
    measure_dyadic_large_deriv_factor_pow_quarter 1 C_n le_rfl hCn ha hab hb hK
  let A₁ : Finset ℤ := (Finset.Icc (-(Nat.floor m₀ : ℤ)) (Nat.floor m₀ : ℤ)).erase 0
  let M_const : ℝ := (A₁.card : ℝ) * (2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K)
  let Q_sm : ℕ := Nat.ceil (K ^ 4) + 2
  refine ⟨C_lg + M_const, max 1 (max Q_lg Q_sm), by linarith [show 0 ≤ M_const by positivity], fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_lg : Q_lg ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge_sm : Q_sm ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  have hQinv_q : (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  let S_lg := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ 1 * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
    m₀ ≤ |derivR P₁ x|}
  let S_sm0 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    P₁.natDegree = 0 ∧ |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ) ^ (-(1 / 4 : ℝ))}
  let S_sm1 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    P₁.natDegree = 1 ∧ |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
    |derivR P₁ x| < m₀}
  have hsub : {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ) ^ (-(1 / 4 : ℝ))} ⊆
      S_lg ∪ (S_sm0 ∪ S_sm1) := by
    intro x ⟨hx, P₁, hP₁, hPx⟩
    by_cases hdv : m₀ ≤ |derivR P₁ x|
    · exact Or.inl ⟨hx, P₁, hP₁, by simpa using hPx, hdv⟩
    · have hdeg : P₁.natDegree ≤ 1 := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
      rcases (by omega : P₁.natDegree = 0 ∨ P₁.natDegree = 1) with hd0 | hd1
      · exact Or.inr (Or.inl ⟨hx, P₁, hP₁, hd0, hPx⟩)
      · exact Or.inr (Or.inr ⟨hx, P₁, hP₁, hd1, hPx, lt_of_not_ge hdv⟩)
  have hS_sm0 : S_sm0 = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, P₁, hP₁, hd0, hPx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hC : P₁ = Polynomial.C (P₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc_ne : P₁.coeff 0 ≠ 0 := fun h0 => hP₁_ne (by rw [hC, h0, map_zero])
    have hev : (1 : ℝ) ≤ |evalR P₁ x| := by
      have : evalR P₁ x = (P₁.coeff 0 : ℝ) := by rw [hC]; simp [evalR]
      rw [this]; exact_mod_cast Int.one_le_abs hc_ne
    have hH1 : (1 : ℝ) ≤ (polyHeight P₁ : ℝ) := by
      exact_mod_cast (Nat.le_trans (Int.natAbs_pos.mpr hc_ne) (coeff_natAbs_le_polyHeight P₁ 0))
    have hK_lt : K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
      rpow_thr_lt hQ_pos hK (by norm_num) (by
        have heq : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
        rw [heq]; exact_mod_cast hQ_ge_sm)
    have hle1 : |evalR P₁ x| ≤ K * 1 * (Q : ℝ) ^ (-(1 / 4 : ℝ)) :=
      hPx.trans (by gcongr; exact inv_le_one_of_one_le₀ hH1)
    linarith
  have hS_sm1 : volume S_sm1 ≤ ENNReal.ofReal (M_const * (Q : ℝ) ^ (-(1 / 8 : ℝ))) := by
    let A₀ (a₁ : ℤ) : Finset ℤ :=
      Finset.Icc (-(Nat.ceil (2 * (|a₁| : ℝ) + K) : ℤ))
                 (Nat.ceil (2 * (|a₁| : ℝ) + K) : ℤ)
    have hsub1 : S_sm1 ⊆ ⋃ a₁ ∈ A₁, ⋃ a₀ ∈ A₀ a₁,
        Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|)
                (-(a₀ : ℝ) / (a₁ : ℝ) + K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|) := by
      intro x ⟨hx, P₁, hP₁, hdeg1, hPx, hPdx⟩
      have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
      let a₁ : ℤ := P₁.coeff 1
      let a₀ : ℤ := P₁.coeff 0
      have ha₁_ne : a₁ ≠ 0 := by
        simpa [Polynomial.leadingCoeff, hdeg1, a₁] using Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
      have hP₁_eq : P₁ = Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
        ext k; match k with
        | 0 => simp [a₀]
        | 1 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one, Polynomial.coeff_C_succ, add_zero, a₁]
        | k + 2 =>
          have := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₁.natDegree < k + 2)
          simp only [this, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            show 1 ≠ k + 2 by omega, ↓reduceIte, mul_zero, Polynomial.coeff_C_succ, add_zero]
      have hev : evalR P₁ x = (a₁ : ℝ) * x + (a₀ : ℝ) := by
        simp [evalR, hP₁_eq, Polynomial.eval_add, Polynomial.eval_mul]
      have hdv : derivR P₁ x = (a₁ : ℝ) := by
        simp [derivR, hP₁_eq, Polynomial.derivative_add, Polynomial.derivative_mul]
      have ha₁_lt : |(a₁ : ℝ)| < m₀ := by rwa [hdv] at hPdx
      have ha₁_mem : a₁ ∈ A₁ := by
        refine Finset.mem_erase.mpr ⟨ha₁_ne, Finset.mem_Icc.mpr ?_⟩
        have hna : a₁.natAbs ≤ Nat.floor m₀ := Nat.le_floor <| by
          have : ((a₁.natAbs : ℕ) : ℝ) = |(a₁ : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
          rw [this]; exact ha₁_lt.le
        omega
      have hx_abs : |x| ≤ 1 := by rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hH1 : (1 : ℝ) ≤ (polyHeight P₁ : ℝ) := by
        exact_mod_cast (Nat.le_trans (Int.natAbs_pos.mpr ha₁_ne) (coeff_natAbs_le_polyHeight P₁ 1))
      have hPx' : |(a₁ : ℝ) * x + (a₀ : ℝ)| ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [hev] at hPx
        exact hPx.trans (by
          calc K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ) ^ (-(1 / 4 : ℝ))
              ≤ K * 1 * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
                gcongr; exact inv_le_one_of_one_le₀ hH1
            _ = K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by ring)
      have ha₀_mem : a₀ ∈ A₀ a₁ := by
        refine Finset.mem_Icc.mpr ?_
        have hpxK : |(a₁ : ℝ) * x + (a₀ : ℝ)| ≤ K :=
          hPx'.trans (mul_le_of_le_one_right hK.le hQinv_q)
        have ha₀_abs : |(a₀ : ℝ)| ≤ 2 * |(a₁ : ℝ)| + K := by
          have h1 : |(a₀ : ℝ)| ≤ |(a₁ : ℝ) * x + (a₀ : ℝ)| + |(a₁ : ℝ) * x| := by
            simpa using abs_add_le ((a₁ : ℝ) * x + (a₀ : ℝ)) (-((a₁ : ℝ) * x))
          have h2 : |(a₁ : ℝ) * x| ≤ |(a₁ : ℝ)| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx_abs
          linarith [abs_nonneg (a₁ : ℝ)]
        have hna : a₀.natAbs ≤ Nat.ceil (2 * (|a₁| : ℝ) + K) := by
          have hcast : ((a₀.natAbs : ℕ) : ℝ) ≤ 2 * (|a₁| : ℝ) + K := by
            have : ((a₀.natAbs : ℕ) : ℝ) = |(a₀ : ℝ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
            rw [this]; exact_mod_cast ha₀_abs
          exact_mod_cast (hcast.trans (Nat.le_ceil _))
        omega
      have ha₁_pos : 0 < |(a₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast ha₁_ne)
      have hdist : |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)| := by
        have : (a₁ : ℝ) * (x - (-(a₀ : ℝ) / (a₁ : ℝ))) = (a₁ : ℝ) * x + (a₀ : ℝ) := by
          field_simp [show (a₁ : ℝ) ≠ 0 by exact_mod_cast ha₁_ne]; ring
        have hmul : |(a₁ : ℝ)| * |x - (-(a₀ : ℝ) / (a₁ : ℝ))| ≤ K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← abs_mul, this]; exact hPx'
        exact (le_div_iff₀' ha₁_pos).mpr hmul
      refine Set.mem_biUnion ha₁_mem (Set.mem_biUnion ha₀_mem ?_)
      rw [abs_le] at hdist; exact ⟨by linarith, by linarith⟩
    have hstep : ∀ a₁ ∈ A₁,
        ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|) ≤
          ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
            (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
      intro a₁ ha₁
      have ha₁_ne : a₁ ≠ 0 := (Finset.mem_erase.mp ha₁).1
      have ha₁_ge1 : (1 : ℝ) ≤ |(a₁ : ℝ)| := by exact_mod_cast Int.one_le_abs ha₁_ne
      have ha₁_le_m0 : (|a₁| : ℝ) ≤ m₀ := by
        have hmem := Finset.mem_Icc.mp (Finset.mem_erase.mp ha₁).2
        have hna : a₁.natAbs ≤ Nat.floor m₀ := by omega
        have hcast : ((a₁.natAbs : ℕ) : ℝ) = (|a₁| : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [← hcast]
        exact (by exact_mod_cast hna : ((a₁.natAbs : ℕ) : ℝ) ≤ (Nat.floor m₀ : ℝ)).trans
          (Nat.floor_le hm₀.le)
      have hcard_le : ((A₀ a₁).card : ℝ) ≤ 2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1 := by
        have hceil_le : Nat.ceil (2 * (|a₁| : ℝ) + K) ≤ Nat.ceil (2 * m₀ + K) :=
          Nat.ceil_mono (by linarith)
        have hcard : (A₀ a₁).card = 2 * Nat.ceil (2 * (|a₁| : ℝ) + K) + 1 := by
          dsimp [A₀]; rw [Int.card_Icc]; omega
        rw [hcard]; exact_mod_cast (by omega : 2 * Nat.ceil (2 * (|a₁| : ℝ) + K) + 1 ≤
          2 * Nat.ceil (2 * m₀ + K) + 1)
      have hdiv_le : 2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)| ≤
          2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := div_le_self (by positivity) ha₁_ge1
      calc ∑ _a₀ ∈ A₀ a₁, ENNReal.ofReal (2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|)
          = ((A₀ a₁).card : ℝ≥0∞) * ENNReal.ofReal (2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|) := by simp
        _ = ENNReal.ofReal (((A₀ a₁).card : ℝ) * (2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
              (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            calc ((A₀ a₁).card : ℝ) * (2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|)
                ≤ (2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by gcongr
              _ = _ := by ring
    have hpow_le : (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (Q : ℝ) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by norm_num)
    calc volume S_sm1
        ≤ ∑ a₁ ∈ A₁, ∑ a₀ ∈ A₀ a₁,
            volume (Set.Icc (-(a₀ : ℝ) / (a₁ : ℝ) - K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|)
                            (-(a₀ : ℝ) / (a₁ : ℝ) + K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|)) :=
          (measure_mono hsub1).trans ((measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _))
      _ = ∑ a₁ ∈ A₁, ∑ _a₀ ∈ A₀ a₁,
            ENNReal.ofReal (2 * K * (Q : ℝ) ^ (-(1 / 4 : ℝ)) / |(a₁ : ℝ)|) := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₀ _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ ≤ ∑ _a₁ ∈ A₁, ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
            (Q : ℝ) ^ (-(1 / 4 : ℝ))) := Finset.sum_le_sum hstep
      _ = (A₁.card : ℝ≥0∞) * ENNReal.ofReal ((2 * (Nat.ceil (2 * m₀ + K) : ℝ) + 1) * (2 * K) *
            (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by simp
      _ = ENNReal.ofReal (M_const * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [M_const]; ring
      _ ≤ ENNReal.ofReal (M_const * (Q : ℝ) ^ (-(1 / 8 : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  calc volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ) ^ (-(1 / 4 : ℝ))}
      ≤ volume S_lg + (volume S_sm0 + volume S_sm1) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
    _ = volume S_lg + volume S_sm1 := by rw [hS_sm0, measure_empty, zero_add]
    _ ≤ ENNReal.ofReal (C_lg * (Q : ℝ) ^ (-(1 / 8 : ℝ))) +
          ENNReal.ofReal (M_const * (Q : ℝ) ^ (-(1 / 8 : ℝ))) :=
        add_le_add (hQ_lg Q hQ_ge_lg) hS_sm1
    _ = ENNReal.ofReal ((C_lg + M_const) * (Q : ℝ) ^ (-(1 / 8 : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma measure_large_height_small_deriv_pow_slack (d C_n : ℕ) (hd : 2 ≤ d)
    {a b K m₀ γ C_d : ℝ} {H₀ : ℕ} (hK : 0 < K) (_hm₀ : 0 < m₀) (hγ : 0 < γ)
    (hCd_pos : 0 < C_d)
    (hCd : ∀ H : ℕ, H₀ ≤ H →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
        |evalR P₁ x| ≤ (K * (2 : ℝ) ^ d) * (H : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀} ≤
        ENNReal.ofReal (C_d * (H : ℝ)⁻¹ ^ γ)) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b |
        ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
          (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          |derivR P₁ x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-(γ / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))))) := by
  let Cε' : ℝ := K * (2 : ℝ) ^ d
  let α : ℝ := 1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))
  have hα_pos : 0 < α := by positivity
  have h2γ_gt1 : 1 < (2 : ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγ
  let r : ℝ := ((2 : ℝ) ^ γ)⁻¹
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ h2γ_gt1
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  let K_geo : ℝ := C_d / (1 - r)
  have hKgeo_pos : 0 < K_geo := div_pos hCd_pos (by linarith)
  let Q₁ : ℕ := Nat.ceil ((H₀ : ℝ) ^ (1 / α)) + 2
  refine ⟨K_geo, max 1 Q₁, hKgeo_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_Q₁ : Q₁ ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  have hQ_alpha_ge_H₀ : (H₀ : ℝ) ≤ (Q : ℝ) ^ α := by
    have hle : (H₀ : ℝ) ^ (1 / α) ≤ (Q : ℝ) := by
      have := Nat.le_ceil ((H₀ : ℝ) ^ (1 / α))
      have hq : (Nat.ceil ((H₀ : ℝ) ^ (1 / α)) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (by dsimp [Q₁] at hQ_Q₁; omega : Nat.ceil ((H₀ : ℝ) ^ (1 / α)) ≤ Q)
      linarith
    calc (H₀ : ℝ) = ((H₀ : ℝ) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity : 0 ≤ (H₀ : ℝ)), one_div_mul_cancel hα_pos.ne',
                Real.rpow_one]
      _ ≤ (Q : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hle hα_pos.le
  let k_min : ℕ := Nat.log 2 (Nat.floor ((Q : ℝ) ^ α))
  let k_max : ℕ := Nat.log 2 (C_n * Q) + 1
  let shells := Finset.Ico k_min k_max
  let S_shell (k : ℕ) : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (2 ^ (k + 1))).erase 0,
      |evalR P₁ x| ≤ Cε' * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀}
  have hsub : {x ∈ Set.Icc a b |
      ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        (Q : ℝ) ^ α < (polyHeight P₁ : ℝ) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        |derivR P₁ x| < m₀} ⊆ ⋃ k ∈ shells, S_shell k := by
    intro x ⟨hx, P₁, hP₁, hH_gt, hPx, hPdx⟩
    have hP₁_ne : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁).1
    have hP₁_deg : P₁.natDegree ≤ d := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).1
    have hP₁_h : polyHeight P₁ ≤ C_n * Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₁).2).2
    have hH1_pos : 1 ≤ polyHeight P₁ :=
      Nat.le_trans (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne))
        (coeff_natAbs_le_polyHeight P₁ P₁.natDegree)
    let k : ℕ := Nat.log 2 (polyHeight P₁)
    have hk_mem : k ∈ shells := Finset.mem_Ico.mpr
      ⟨Nat.log_mono_right (Nat.floor_le_of_le hH_gt.le),
       Nat.lt_succ_of_le (Nat.log_mono_right hP₁_h)⟩
    have hk_le : 2 ^ k ≤ polyHeight P₁ := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : polyHeight P₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Set.mem_biUnion hk_mem ⟨hx, P₁,
      Finset.mem_erase.mpr ⟨hP₁_ne, mem_boundedPolys_iff.mpr ⟨hP₁_deg, hk_lt.le⟩⟩, ?_, hPdx⟩
    have hQinv_q : (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    have hinv : (polyHeight P₁ : ℝ)⁻¹ ≤ (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
      have h1 : (polyHeight P₁ : ℝ)⁻¹ ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast hk_le)
      have h2 : ((2 ^ k : ℕ) : ℝ)⁻¹ = (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
        push_cast; rw [pow_succ']; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      linarith
    have hpow_d : (polyHeight P₁ : ℝ)⁻¹ ^ d ≤
        (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := by
      calc (polyHeight P₁ : ℝ)⁻¹ ^ d
          ≤ ((2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) ^ d := pow_le_pow_left₀ (by positivity) hinv d
        _ = (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := mul_pow _ _ _
    calc |evalR P₁ x|
        ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := hPx
      _ ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * 1 := by gcongr
      _ = K * (polyHeight P₁ : ℝ)⁻¹ ^ d := by ring
      _ ≤ K * ((2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d) := by gcongr
      _ = Cε' * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ d := by dsimp [Cε']; ring
  have hshell : ∀ k ∈ shells,
      volume (S_shell k) ≤ ENNReal.ofReal (C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ) := by
    intro k hk
    have h2k1_gt : (Q : ℝ) ^ α < ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have hk_ge : k_min ≤ k := (Finset.mem_Ico.mp hk).1
      have h1 : Nat.floor ((Q : ℝ) ^ α) < 2 ^ (k_min + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : 2 ^ (k_min + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (Q : ℝ) ^ α < ((Nat.floor ((Q : ℝ) ^ α) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_floor_add_one ((Q : ℝ) ^ α))
      exact h3.trans_le (by exact_mod_cast (by omega : Nat.floor ((Q : ℝ) ^ α) + 1 ≤ 2 ^ (k + 1)))
    exact hCd (2 ^ (k + 1)) (by exact_mod_cast (hQ_alpha_ge_H₀.trans h2k1_gt.le))
  have hgeo : ∑ k ∈ shells, C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ ≤ K_geo * r ^ (k_min + 1) := by
    have heq_r : ∀ k : ℕ, ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ = r ^ (k + 1) := fun k => by
      dsimp [r]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (k + 1),
          Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    have hsum_le : ∑ k ∈ shells, r ^ (k + 1) ≤ r ^ (k_min + 1) / (1 - r) := by
      have h1 : ∑ k ∈ shells, r ^ (k + 1) ≤
          r ^ (k_min + 1) * ∑ j ∈ Finset.range (k_max - k_min), r ^ j := by
        by_cases hle : k_min ≤ k_max
        · have hbij : ∑ k ∈ shells, r ^ (k + 1) =
              ∑ j ∈ Finset.range (k_max - k_min), r ^ (k_min + 1 + j) := by
            refine Finset.sum_bij (fun k _ => k - k_min) ?_ ?_ ?_ ?_
            · intro k hk; have := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega)
            · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
            · intro j hj; have := Finset.mem_range.mp hj
              exact ⟨k_min + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; have := Finset.mem_Ico.mp hk; congr 1; omega
          rw [hbij, Finset.mul_sum]
          exact le_of_eq (Finset.sum_congr rfl fun j _ => pow_add r (k_min + 1) j)
        · have : shells = ∅ := Finset.Ico_eq_empty (by omega)
          rw [this, Finset.sum_empty]; positivity
      have hgeom : ∑ j ∈ Finset.range (k_max - k_min), r ^ j ≤ (1 - r)⁻¹ := by
        rw [geom_sum_eq hr_lt1.ne]
        have hden : 0 < 1 - r := by linarith
        have h1' : (r ^ (k_max - k_min) - 1) / (r - 1) = (1 - r ^ (k_max - k_min)) / (1 - r) := by
          field_simp [show r - 1 ≠ 0 by linarith, hden.ne']; ring
        rw [h1', ← one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (k_max - k_min)]) hden.le
      calc ∑ k ∈ shells, r ^ (k + 1)
          ≤ r ^ (k_min + 1) * (1 - r)⁻¹ := h1.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
        _ = r ^ (k_min + 1) / (1 - r) := (div_eq_mul_inv _ _).symm
    calc ∑ k ∈ shells, C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ
        = C_d * ∑ k ∈ shells, r ^ (k + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [heq_r]
      _ ≤ C_d * (r ^ (k_min + 1) / (1 - r)) := mul_le_mul_of_nonneg_left hsum_le hCd_pos.le
      _ = K_geo * r ^ (k_min + 1) := by dsimp [K_geo]; ring
  have hr_le : r ^ (k_min + 1) ≤ (Q : ℝ) ^ (-(γ / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)))) := by
    have h2k_gt : (Q : ℝ) ^ α ≤ ((2 ^ (k_min + 1) : ℕ) : ℝ) := by
      have h1 : Nat.floor ((Q : ℝ) ^ α) + 1 ≤ 2 ^ (k_min + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      exact (Nat.lt_floor_add_one ((Q : ℝ) ^ α)).le.trans (by exact_mod_cast h1)
    have h1 : r ^ (k_min + 1) = (((2 ^ (k_min + 1) : ℕ) : ℝ) ^ γ)⁻¹ := by
      dsimp [r]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (k_min + 1),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    have hexp : α * γ = γ / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by dsimp [α]; ring
    rw [h1, Real.rpow_neg hQ_pos.le, ← hexp]
    apply inv_anti₀ (Real.rpow_pos_of_pos hQ_pos _)
    calc (Q : ℝ) ^ (α * γ) = ((Q : ℝ) ^ α) ^ γ := Real.rpow_mul hQ_pos.le α γ
      _ ≤ ((2 ^ (k_min + 1) : ℕ) : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) h2k_gt hγ.le
  calc volume {x ∈ Set.Icc a b |
          ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
            (Q : ℝ) ^ α < (polyHeight P₁ : ℝ) ∧
            |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
            |derivR P₁ x| < m₀}
      ≤ volume (⋃ k ∈ shells, S_shell k) := measure_mono hsub
    _ ≤ ∑ k ∈ shells, volume (S_shell k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ shells, ENNReal.ofReal (C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ) :=
        Finset.sum_le_sum hshell
    _ = ENNReal.ofReal (∑ k ∈ shells, C_d * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ^ γ) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
    _ ≤ ENNReal.ofReal (K_geo * (Q : ℝ) ^ (-(γ / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))))) :=
        ENNReal.ofReal_le_ofReal (hgeo.trans (mul_le_mul_of_nonneg_left hr_le hKgeo_pos.le))

private lemma measure_prim_reducible_deg_d_slack_pow (d C_n : ℕ) (hd2 : 2 ≤ d) (hCn_ge1 : 1 ≤ C_n)
    {a b K : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hK : 0 < K) (hIHd : HasSlackPowBound d) :
    let m₀ : ℝ := 2 * (b - a)⁻¹
    ∃ (δd Cd : ℝ) (Qd : ℕ), 0 < δd ∧ 0 < Cd ∧ ∀ Q : ℕ, Qd ≤ Q →
      volume ({x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        m₀ ≤ |derivR P₁ x|} ∪
        ({x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
          (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))} ∪
        {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
          (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          |derivR P₁ x| < m₀})) ≤
        ENNReal.ofReal (Cd * (Q : ℝ) ^ (-δd)) := by
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hm₀_pos : 0 < m₀ := by have : 0 < b - a := sub_pos.mpr hab; positivity
  obtain ⟨Clg, Qlg, hClg_pos, hQlg⟩ :=
    measure_dyadic_large_deriv_factor_pow_quarter d C_n (by omega : 1 ≤ d) hCn_ge1 ha hab hb hK
  obtain ⟨Csh, Qsh, hCsh_pos, hQsh⟩ :=
    measure_small_height_factor_pow_quarter d (by omega : 1 ≤ d) hK
  obtain ⟨γ, C0, H0, hγ_pos, hC0_pos, hH0⟩ :=
    hIHd ha hab hb (Cε := K * (2 : ℝ) ^ d) (m₀ := m₀) (δ₀ := 1 / 40)
      (by positivity) hm₀_pos (by norm_num) (by norm_num)
  have hCd : ∀ H : ℕ, max 1 H0 ≤ H →
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
        |evalR P₁ x| ≤ (K * (2 : ℝ) ^ d) * (H : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀} ≤
        ENNReal.ofReal (C0 * (H : ℝ)⁻¹ ^ γ) := by
    intro H hH
    have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH_ge1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    have hsub : {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
        |evalR P₁ x| ≤ (K * (2 : ℝ) ^ d) * (H : ℝ)⁻¹ ^ d ∧ |derivR P₁ x| < m₀} ⊆
        {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d H).erase 0,
          |evalR P₁ x| ≤ (K * (2 : ℝ) ^ d) * (H : ℝ) ^ (-(d : ℝ) + 1 / 40) ∧
          |derivR P₁ x| < m₀} := by
      intro x ⟨hx, P₁, hP₁, hPx, hPdx⟩
      refine ⟨hx, P₁, hP₁, hPx.trans ?_, hPdx⟩
      have hinv : (H : ℝ)⁻¹ ^ d = (H : ℝ) ^ (-(d : ℝ)) := by
        rw [inv_pow, Real.rpow_neg hH_pos.le, Real.rpow_natCast]
      rw [hinv]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH_ge1R (by linarith)) (by positivity)
    have hrhs : (H : ℝ) ^ (-γ) = (H : ℝ)⁻¹ ^ γ := by
      rw [Real.rpow_neg hH_pos.le, Real.inv_rpow hH_pos.le]
    rw [← hrhs]
    exact (measure_mono hsub).trans (hH0 H ((le_max_right _ _).trans hH))
  obtain ⟨Cls, Qls, hCls_pos, hQls⟩ :=
    measure_large_height_small_deriv_pow_slack d C_n hd2 hK hm₀_pos hγ_pos hC0_pos hCd
  let δls : ℝ := γ / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))
  let δd : ℝ := min (1 / 8 : ℝ) (min (1 / (8 * (d : ℝ))) δls)
  have hδd_pos : 0 < δd := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨δd, Clg + Csh + Cls, max 1 (max Qlg (max Qsh Qls)), hδd_pos, by linarith, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  have h1 : Qlg ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have h2 : Qsh ≤ Q := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
  have h3 : Qls ≤ Q := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
  have hblg : volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        m₀ ≤ |derivR P₁ x|} ≤ ENNReal.ofReal (Clg * (Q : ℝ) ^ (-δd)) :=
    (hQlg Q h1).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_left (1 / 8 : ℝ) (min (1 / (8 * (d : ℝ))) δls)]))
        hClg_pos.le)
  have hbsh : volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
        (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))} ≤
      ENNReal.ofReal (Csh * (Q : ℝ) ^ (-δd)) :=
    (hQsh Q h2).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R
          (by linarith [(min_le_right (1 / 8 : ℝ) (min (1 / (8 * (d : ℝ))) δls)).trans (min_le_left _ _)]))
        hCsh_pos.le)
  have hbls : volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        |derivR P₁ x| < m₀} ≤ ENNReal.ofReal (Cls * (Q : ℝ) ^ (-δd)) :=
    (hQls Q h3).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R
          (by linarith [(min_le_right (1 / 8 : ℝ) (min (1 / (8 * (d : ℝ))) δls)).trans (min_le_right _ _)]))
        hCls_pos.le)
  have h_u1 : volume ({x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        m₀ ≤ |derivR P₁ x|} ∪
        ({x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
          (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))} ∪
        {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
          (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          |derivR P₁ x| < m₀})) ≤
      volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
        |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        m₀ ≤ |derivR P₁ x|} +
      (volume {x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
          (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))} +
        volume {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
          (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
          |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          |derivR P₁ x| < m₀}) :=
    (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
  refine h_u1.trans ?_
  refine (add_le_add hblg (add_le_add hbsh hbls)).trans ?_
  have hnn : ∀ c : ℝ, 0 < c → 0 ≤ c * (Q : ℝ) ^ (-δd) := fun c hc => mul_nonneg hc.le (by positivity)
  rw [← ENNReal.ofReal_add (hnn Csh hCsh_pos) (hnn Cls hCls_pos),
      ← ENNReal.ofReal_add (hnn Clg hClg_pos) (add_nonneg (hnn Csh hCsh_pos) (hnn Cls hCls_pos))]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

private lemma measure_prim_reducible_slack_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε δ₀ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 20)
    (hIH : ∀ d : ℕ, 2 ≤ d → d < n → HasSlackPowBound d) :
    ∃ (γ C : ℝ) (Q₀ : ℕ), 0 < γ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-γ)) := by
  let C_n : ℕ := 2 ^ n * (n + 1)
  have hCn_ge1 : 1 ≤ C_n := Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.succ_pos n)
  let K : ℝ := Real.sqrt (Cε * (C_n : ℝ) ^ (n - 1))
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  let m₀ : ℝ := 2 * (b - a)⁻¹
  have hm₀_pos : 0 < m₀ := by have : 0 < b - a := sub_pos.mpr hab; positivity
  obtain ⟨C_d1, Q_d1, hCd1_pos, hQ_d1⟩ :=
    measure_small_factor_deg_one_pow_quarter C_n hCn_ge1 ha hab hb hK
  let BadD (d Q : ℕ) : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      m₀ ≤ |derivR P₁ x|} ∪
    ({x : ℝ | ∃ P₁ ∈ (boundedPolys d Q).erase 0,
      (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ∧
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ))} ∪
    {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys d (C_n * Q)).erase 0,
      (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) < (polyHeight P₁ : ℝ) ∧
      |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ ^ d * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      |derivR P₁ x| < m₀})
  have hstep : ∀ d : ℕ, ∃ (δd Cd : ℝ) (Qd : ℕ), 0 < δd ∧ 0 < Cd ∧ ∀ Q : ℕ, Qd ≤ Q →
      2 ≤ d → d < n → volume (BadD d Q) ≤ ENNReal.ofReal (Cd * (Q : ℝ) ^ (-δd)) := by
    intro d
    by_cases hd : 2 ≤ d ∧ d < n
    · obtain ⟨δd, Cd, Qd, hδd, hCd, hQd⟩ :=
        measure_prim_reducible_deg_d_slack_pow d C_n hd.1 hCn_ge1 ha hab hb hK (hIH d hd.1 hd.2)
      exact ⟨δd, Cd, Qd, hδd, hCd, fun Q hQ _ _ => hQd Q hQ⟩
    · exact ⟨1, 1, 0, one_pos, one_pos, fun _ _ h2 hlt => absurd ⟨h2, hlt⟩ hd⟩
  choose δd Cd Qd hδd_pos hCd_pos hQd using hstep
  have hne : (Finset.Ico 2 n).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let δ : ℝ := min (1 / 8 : ℝ) ((Finset.Ico 2 n).inf' hne δd)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_inf' hne δd
    rw [hd]; exact hδd_pos d)
  let C : ℝ := C_d1 + ∑ d ∈ Finset.Ico 2 n, Cd d
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ d ∈ Finset.Ico 2 n, Cd d := Finset.sum_nonneg fun d _ => (hCd_pos d).le
    linarith
  let Q₀ : ℕ := max 1 (max Q_d1 ((Finset.Ico 2 n).sup Qd))
  refine ⟨δ, C, Q₀, hδ_pos, hC_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  have hQ_ge_d1 : Q_d1 ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_ge_sup : (Finset.Ico 2 n).sup Qd ≤ Q :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  let S1 := {x ∈ Set.Icc a b | ∃ P₁ ∈ (boundedPolys 1 (C_n * Q)).erase 0,
    |evalR P₁ x| ≤ K * (polyHeight P₁ : ℝ)⁻¹ * (Q : ℝ) ^ (-(1 / 4 : ℝ))}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)} ⊆
      S1 ∪ ⋃ d ∈ Finset.Ico 2 n, BadD d Q := by
    intro x ⟨hx, P, hP, hP_prim, hP_deg, hP_ni, hPx⟩
    have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
    obtain ⟨P₁, _, h1_deg1, h1_degn, _, h1_h, h1_ev⟩ :=
      exists_small_factor_of_prim_not_irred_slack hn hQ_ge1 hCε hδ₀ hδ₀_lt hP_prim hP_deg hP_ni hP_h hPx
    have h1_ne : P₁ ≠ 0 := fun h0 => by rw [h0] at h1_deg1; simp at h1_deg1
    by_cases hd1 : P₁.natDegree = 1
    · refine Or.inl ⟨hx, P₁,
        Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨hd1.le, h1_h⟩⟩, ?_⟩
      simpa [hd1, K, C_n] using h1_ev
    · let d : ℕ := P₁.natDegree
      have hd_mem : d ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hP1_mem : P₁ ∈ (boundedPolys d (C_n * Q)).erase 0 :=
        Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨le_rfl, h1_h⟩⟩
      refine Or.inr (Set.mem_biUnion hd_mem ?_)
      by_cases hdv : m₀ ≤ |derivR P₁ x|
      · exact Or.inl ⟨hx, P₁, hP1_mem, h1_ev, hdv⟩
      · by_cases hsm : (polyHeight P₁ : ℝ) ≤ (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)))
        · have hleQ : polyHeight P₁ ≤ Q := by
            have h1 : (Q : ℝ) ^ (1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ))) ≤ (Q : ℝ) := by
              have hexp : 1 / (8 * (d : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤ 1 :=
                div_le_one_of_le₀ (by
                  have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
                  push_cast; nlinarith) (by positivity)
              simpa using Real.rpow_le_rpow_of_exponent_le hQ_ge1R hexp
            exact_mod_cast hsm.trans h1
          exact Or.inr (Or.inl ⟨P₁,
            Finset.mem_erase.mpr ⟨h1_ne, mem_boundedPolys_iff.mpr ⟨le_rfl, hleQ⟩⟩, hsm, h1_ev⟩)
        · exact Or.inr (Or.inr ⟨hx, P₁, hP1_mem, lt_of_not_ge hsm, h1_ev, lt_of_not_ge hdv⟩)
  have hS1 : volume S1 ≤ ENNReal.ofReal (C_d1 * (Q : ℝ) ^ (-δ)) :=
    (hQ_d1 Q hQ_ge_d1).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_left (1 / 8 : ℝ) ((Finset.Ico 2 n).inf' hne δd)]))
        hCd1_pos.le)
  have hsum_d : volume (⋃ d ∈ Finset.Ico 2 n, BadD d Q) ≤
      ENNReal.ofReal ((∑ d ∈ Finset.Ico 2 n, Cd d) * (Q : ℝ) ^ (-δ)) := by
    calc volume (⋃ d ∈ Finset.Ico 2 n, BadD d Q)
        ≤ ∑ d ∈ Finset.Ico 2 n, volume (BadD d Q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ d ∈ Finset.Ico 2 n, ENNReal.ofReal (Cd d * (Q : ℝ) ^ (-δ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hQd_le : Qd d ≤ Q := (Finset.le_sup hd).trans hQ_ge_sup
          have hδ_le : δ ≤ δd d := (min_le_right _ _).trans (Finset.inf'_le δd hd)
          have hdm := Finset.mem_Ico.mp hd
          exact (hQd d Q hQd_le hdm.1 hdm.2).trans (ENNReal.ofReal_le_ofReal <|
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)) (hCd_pos d).le)
      _ = ENNReal.ofReal (∑ d ∈ Finset.Ico 2 n, Cd d * (Q : ℝ) ^ (-δ)) :=
          (ENNReal.ofReal_sum_of_nonneg fun d _ => mul_nonneg (hCd_pos d).le (by positivity)).symm
      _ = ENNReal.ofReal ((∑ d ∈ Finset.Ico 2 n, Cd d) * (Q : ℝ) ^ (-δ)) := by
          rw [Finset.sum_mul]
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.IsPrimitive ∧ P.natDegree = n ∧ ¬ Irreducible P ∧
          |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)}
      ≤ volume S1 + volume (⋃ d ∈ Finset.Ico 2 n, BadD d Q) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C_d1 * (Q : ℝ) ^ (-δ)) +
          ENNReal.ofReal ((∑ d ∈ Finset.Ico 2 n, Cd d) * (Q : ℝ) ^ (-δ)) :=
        add_le_add hS1 hsum_d
    _ = ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hCd1_pos.le (by positivity))
              (mul_nonneg (Finset.sum_nonneg fun d _ => (hCd_pos d).le) (by positivity))]
        congr 1; dsimp [C]; ring

private lemma roots_eq_of_fac_fin {P : ℤ[X]} {n : ℕ} (hP_ne : P ≠ 0) {α : Fin n → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    (P.map (Int.castRingHom ℂ)).roots = (List.ofFn α : Multiset ℂ) := by
  have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hprod_eq : ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) =
      ((List.ofFn α).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
  rw [hfac, Polynomial.roots_C_mul _ hlc_ne, hprod_eq]
  exact Polynomial.roots_multiset_prod_X_sub_C (List.ofFn α : Multiset ℂ)

private lemma norm_eval_of_fac_fin {P : ℤ[X]} {n : ℕ} {α : Fin n → ℂ} (z : ℂ)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    ‖Polynomial.eval z (P.map (Int.castRingHom ℂ))‖ =
      |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖z - α j‖ := by
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul,
      Complex.norm_intCast, norm_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private lemma abs_evalR_of_fac_fin {P : ℤ[X]} {n : ℕ} {α : Fin n → ℂ} (x : ℝ)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    |evalR P x| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(x : ℂ) - α j‖ := by
  have hcx : (P.map (Int.castRingHom ℂ)).eval (x : ℂ) = ((evalR P x : ℝ) : ℂ) := by
    have h1 : Polynomial.aeval (x : ℂ) P = ((Polynomial.aeval x P : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x P)
    simpa [evalR, Polynomial.aeval_def, Polynomial.eval_map] using h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcx]
  exact norm_eval_of_fac_fin (x : ℂ) hfac

private lemma norm_deriv_at_root0_fin {P : ℤ[X]} {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    ‖Polynomial.eval (α ⟨0, by omega⟩) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ =
      |(P.leadingCoeff : ℝ)| *
        ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let Qp : ℂ[X] := Polynomial.C (P.leadingCoeff : ℂ) *
    ∏ j ∈ Finset.univ.erase z0, (Polynomial.X - Polynomial.C (α j))
  have hfac' : P.map (Int.castRingHom ℂ) = (Polynomial.X - Polynomial.C (α z0)) * Qp := by
    rw [hfac, ← Finset.mul_prod_erase Finset.univ
      (fun j : Fin n => Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ z0)]
    dsimp [Qp]; ring
  have hev : Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ))) =
      Polynomial.eval (α z0) Qp := by
    rw [hfac']; simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
  change ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ = _
  rw [hev]; dsimp [Qp]
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
    Complex.norm_intCast]
  left; rfl

private lemma mahlerMeasure_eq_of_fac_fin {P : ℤ[X]} {n : ℕ} (hP_ne : P ≠ 0) {α : Fin n → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    mahlerMeasure (P.map (Int.castRingHom ℂ)) =
      |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, max 1 ‖α j‖ := by
  unfold mahlerMeasure
  have hlc : (P.map (Int.castRingHom ℂ)).leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.coeff_map]; rfl
  rw [hlc, Complex.norm_intCast, roots_eq_of_fac_fin hP_ne hfac]
  congr 1
  change ((List.ofFn α).map (fun a => max 1 ‖a‖)).prod = _
  rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl

private lemma pair_norm_sub_le_max (u v : ℂ) :
    ‖u - v‖ ≤ 2 * max 1 ‖u‖ * max 1 ‖v‖ := by
  have hu1 : ‖u‖ ≤ max 1 ‖u‖ := le_max_right _ _
  have hv1 : ‖v‖ ≤ max 1 ‖v‖ := le_max_right _ _
  have hm1 : 1 ≤ max 1 ‖u‖ := le_max_left _ _
  have hm2 : 1 ≤ max 1 ‖v‖ := le_max_left _ _
  calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ max 1 ‖u‖ + max 1 ‖v‖ := add_le_add hu1 hv1
    _ ≤ max 1 ‖u‖ * max 1 ‖v‖ + max 1 ‖u‖ * max 1 ‖v‖ := by nlinarith
    _ = 2 * max 1 ‖u‖ * max 1 ‖v‖ := by ring

private lemma leadingCoeff_abs_le_of_mem {P : ℤ[X]} {n Q : ℕ}
    (hP_mem : P ∈ (boundedPolys n Q).erase 0) : |(P.leadingCoeff : ℝ)| ≤ (Q : ℝ) := by
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2).2
  have h1 : P.leadingCoeff.natAbs ≤ Q := (polyHeight_le_iff P Q).mp hP_h P.natDegree
  have h2 : |(P.leadingCoeff : ℝ)| = (P.leadingCoeff.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [h2]; exact_mod_cast h1

private lemma prod_max_subset_le_mahler {P : ℤ[X]} {n Q : ℕ} {α : Fin n → ℂ}
    (hP_ne : P ≠ 0) (hP_deg : P.natDegree = n) (hP_h : polyHeight P ≤ Q)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (S : Finset (Fin n)) :
    |(P.leadingCoeff : ℝ)| * ∏ j ∈ S, max 1 ‖α j‖ ≤ ((n + 1 : ℕ) : ℝ) * (Q : ℝ) := by
  have hmah : mahlerMeasure (P.map (Int.castRingHom ℂ)) ≤ ((n + 1 : ℕ) : ℝ) * (Q : ℝ) :=
    mahlerMeasure_map_int_le hP_deg.le hP_h
  have hsub : ∏ j ∈ S, max 1 ‖α j‖ ≤ ∏ j : Fin n, max 1 ‖α j‖ := by
    have hsplit : (∏ j ∈ S, max 1 ‖α j‖) * (∏ j ∈ Finset.univ \ S, max 1 ‖α j‖) =
        ∏ j : Fin n, max 1 ‖α j‖ := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    rw [← hsplit]
    have h1 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ \ S, max (1 : ℝ) ‖α j‖ := by
      calc (1 : ℝ) = ∏ _j ∈ Finset.univ \ S, (1 : ℝ) := by simp
        _ ≤ ∏ j ∈ Finset.univ \ S, max (1 : ℝ) ‖α j‖ := by
          gcongr with j _; exact le_max_left _ _
    have h2 : (0 : ℝ) ≤ ∏ j ∈ S, max (1 : ℝ) ‖α j‖ :=
      Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 h2
  rw [mahlerMeasure_eq_of_fac_fin hP_ne hfac] at hmah
  exact (mul_le_mul_of_nonneg_left hsub (abs_nonneg _)).trans hmah

private lemma card_filter_ge_fin {n k : ℕ} :
    (Finset.univ.filter (fun i : Fin n => k ≤ i.val)).card = n - k := by
  have heq : Finset.univ.filter (fun i : Fin n => k ≤ i.val) =
      (Finset.Ico k n).attach.image (fun m => ⟨m.1, (Finset.mem_Ico.mp m.2).2⟩) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and]
    constructor
    · intro hj; exact ⟨⟨j.val, Finset.mem_Ico.mpr ⟨hj, j.isLt⟩⟩, Fin.ext rfl⟩
    · rintro ⟨⟨m, hm⟩, rfl⟩; exact (Finset.mem_Ico.mp hm).1
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]

private lemma tail_prod_le_d2_mahler {P : ℤ[X]} {n Q : ℕ} {x : ℝ} {α : Fin n → ℂ}
    (hn : 3 ≤ n) (hx : |x| ≤ 1)
    (hP_ne : P ≠ 0) (hP_deg : P.natDegree = n) (hP_h : polyHeight P ≤ Q)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    |(P.leadingCoeff : ℝ)| *
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val), ‖(x : ℂ) - α j‖ ≤
      (2 : ℝ) ^ (n - 3) * ((n + 1 : ℕ) : ℝ) * (Q : ℝ) * ‖(x : ℂ) - α ⟨2, by omega⟩‖ := by
  let z2 : Fin n := ⟨2, by omega⟩
  let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)
  let tail3 : Finset (Fin n) := tail.erase z2
  have hz2_mem : z2 ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hcard3 : tail3.card = n - 3 := by
    rw [Finset.card_erase_of_mem hz2_mem, card_filter_ge_fin]; omega
  have hprod3 : ∏ j ∈ tail3, ‖(x : ℂ) - α j‖ ≤
      (2 : ℝ) ^ (n - 3) * ∏ j ∈ tail3, max 1 ‖α j‖ := by
    calc ∏ j ∈ tail3, ‖(x : ℂ) - α j‖
        ≤ ∏ j ∈ tail3, (2 * max 1 ‖α j‖) := by
          gcongr with j _
          calc ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ)‖ + ‖α j‖ := norm_sub_le _ _
            _ = |x| + ‖α j‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 + ‖α j‖ := by linarith
            _ ≤ max 1 ‖α j‖ + max 1 ‖α j‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
            _ = 2 * max 1 ‖α j‖ := by ring
      _ = (2 : ℝ) ^ tail3.card * ∏ j ∈ tail3, max 1 ‖α j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (2 : ℝ) ^ (n - 3) * ∏ j ∈ tail3, max 1 ‖α j‖ := by rw [hcard3]
  have hmah3 := prod_max_subset_le_mahler hP_ne hP_deg hP_h hfac tail3
  rw [← Finset.mul_prod_erase tail (fun j => ‖(x : ℂ) - α j‖) hz2_mem]
  calc |(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α z2‖ * ∏ j ∈ tail3, ‖(x : ℂ) - α j‖)
      ≤ |(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α z2‖ * ((2 : ℝ) ^ (n - 3) * ∏ j ∈ tail3, max 1 ‖α j‖)) := by
        gcongr
    _ = (2 : ℝ) ^ (n - 3) * (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail3, max 1 ‖α j‖) * ‖(x : ℂ) - α z2‖ := by
        ring
    _ ≤ (2 : ℝ) ^ (n - 3) * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) * ‖(x : ℂ) - α z2‖ := by
        gcongr
    _ = (2 : ℝ) ^ (n - 3) * ((n + 1 : ℕ) : ℝ) * (Q : ℝ) * ‖(x : ℂ) - α z2‖ := by ring

private lemma norm_list_prod_map_ofFn {n : ℕ} (α : Fin n → ℂ) (f : ℂ → ℂ) :
    ‖((List.ofFn α).map f).prod‖ = ∏ i : Fin n, ‖f (α i)‖ := by
  have h : (List.ofFn α).map f = List.ofFn (fun i => f (α i)) := by
    rw [List.map_ofFn]; rfl
  rw [h]
  have h1 : (List.ofFn (fun i => f (α i))).prod = ∏ i : Fin n, f (α i) := by
    rw [Fin.prod_ofFn]
  rw [h1, norm_prod]

private lemma prod_filter_split_fin {n k : ℕ} (f : Fin n → ℝ) :
    ∏ i : Fin n, f i =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), f i) := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => i.val < k))
      (Finset.univ.filter (fun i : Fin n => k ≤ i.val)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : Finset.univ.filter (fun i : Fin n => i.val < k) ∪
      Finset.univ.filter (fun i : Fin n => k ≤ i.val) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [← Finset.prod_union hdisj, hunion]

private lemma norm_prod_fin_split_two {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) :
    ∏ j : Fin n, f j =
      f ⟨0, by omega⟩ * (f ⟨1, by omega⟩ *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val), f j) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)
  have hz0_u : z0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hz1_u : z1 ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr
    ⟨by intro h; have := congr_arg Fin.val h; simp [z0, z1] at this, Finset.mem_univ _⟩
  have herase : (Finset.univ.erase z0).erase z1 = tail := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, tail, Finset.mem_filter]
    constructor
    · intro ⟨h1, h0⟩
      have h1v : j.val ≠ 1 := fun h => h1 (Fin.ext (by simpa [z1] using h))
      have h0v : j.val ≠ 0 := fun h => h0 (Fin.ext (by simpa [z0] using h))
      cases hv : j.val with
      | zero => exact absurd hv h0v
      | succ m =>
        cases m with
        | zero => exact absurd hv h1v
        | succ k => exact ⟨trivial, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))⟩
    · intro h2; exact ⟨fun h => by have := congr_arg Fin.val h; dsimp [z1] at this; omega,
        fun h => by have := congr_arg Fin.val h; dsimp [z0] at this; omega⟩
  rw [← Finset.mul_prod_erase Finset.univ f hz0_u,
      ← Finset.mul_prod_erase (Finset.univ.erase z0) f hz1_u, herase]

private lemma card_filter_lt_two {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < 2)).card = 2 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have heq : Finset.univ.filter (fun i : Fin n => i.val < 2) = {z0, z1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h; have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    · rintro (rfl | rfl) <;> simp [z0, z1]
  rw [heq, Finset.card_pair (by intro h; have := congr_arg Fin.val h; simp [z0, z1] at this)]

private lemma normalize_poly_pos_lc {P : ℤ[X]} {n Q : ℕ}
    (hP_mem : P ∈ (boundedPolys n Q).erase 0) (hP_prim : P.IsPrimitive)
    (hP_deg : P.natDegree = n) (hP_irr : Irreducible P) :
    let P' : ℤ[X] := if 0 < P.leadingCoeff then P else -P
    P' ∈ (boundedPolys n Q).erase 0 ∧ P'.IsPrimitive ∧ P'.natDegree = n ∧ Irreducible P' ∧
      0 < P'.leadingCoeff ∧ |(P'.leadingCoeff : ℝ)| = |(P.leadingCoeff : ℝ)| ∧
      ∀ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) →
        P'.map (Int.castRingHom ℂ) =
          Polynomial.C (P'.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) := by
  dsimp only
  by_cases h : 0 < P.leadingCoeff
  · simp only [ite_eq_left h]
    exact ⟨hP_mem, hP_prim, hP_deg, hP_irr, h, trivial, fun _ hf => hf⟩
  · simp only [ite_eq_right h]
    have hP_ne : P ≠ 0 := hP_irr.ne_zero
    have hmem : -P ∈ (boundedPolys n Q).erase 0 := by
      refine Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hP_ne, ?_⟩
      rw [mem_boundedPolys_iff]
      have hm := mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2
      exact ⟨by rw [Polynomial.natDegree_neg]; exact hm.1,
        by simpa [polyHeight_neg] using hm.2⟩
    have hlc_pos : 0 < (-P).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      have := Polynomial.leadingCoeff_ne_zero.mpr hP_ne; omega
    have hprim : (-P).IsPrimitive := fun r hr => by
      have hr' : Polynomial.C r ∣ P := by
        simpa using dvd_neg.mpr hr
      exact hP_prim r hr'
    have hirr : Irreducible (-P) := (Associated.neg_right (Associated.refl P)).irreducible hP_irr
    refine ⟨hmem, hprim, by rw [Polynomial.natDegree_neg]; exact hP_deg, hirr, hlc_pos, ?_, ?_⟩
    · rw [Polynomial.leadingCoeff_neg, Int.cast_neg, abs_neg]
    · intro α hfac
      rw [Polynomial.map_neg, hfac, Polynomial.leadingCoeff_neg, Int.cast_neg, map_neg, neg_mul]

private lemma card_filter_le_two_of_pairwise_tail {n : ℕ} (hn : 3 ≤ n)
    {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (polyOf : ι → ℤ[X]) (rootOf : ι → ℂ) (αOf : ι → Fin n → ℂ) (R0Of : ι → ℝ)
    (_hpoly_unique : ∀ p ∈ T, ∀ q ∈ T, polyOf p ≠ polyOf q → False)
    (hroot_inj : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → rootOf p ≠ rootOf q)
    (hroot_mem : ∀ p ∈ T, ∃ j : Fin n, αOf p j = rootOf p)
    (hroot_of_eq : ∀ p ∈ T, ∀ q ∈ T, (List.ofFn (αOf p) : Multiset ℂ) = (List.ofFn (αOf q) : Multiset ℂ))
    (hα0 : ∀ p ∈ T, αOf p ⟨0, by omega⟩ = rootOf p)
    (hsep : ∀ p ∈ T, ∀ j : Fin n, 2 ≤ j.val → 12 * R0Of p ≤ ‖rootOf p - αOf p j‖)
    (hclose : ∀ p ∈ T, ∀ q ∈ T, ‖rootOf p - rootOf q‖ ≤ 2 * R0Of p + 2 * R0Of q) :
    T.card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  -- Pick the element p_max ∈ T maximizing R0Of
  obtain ⟨pm, hpm, hpm_max⟩ := Finset.exists_max_image T R0Of ⟨p, hp⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let pair : Finset ℂ := {αOf pm z0, αOf pm z1}
  have hpair_card : pair.card ≤ 2 := Finset.card_le_two
  have hcard_lt : (T.image rootOf).card = T.card :=
    Finset.card_image_of_injOn (fun a ha b hb h => by
      by_contra hne; exact hroot_inj a ha b hb hne h)
  have hnot_sub : ¬ (T.image rootOf ⊆ pair) := fun hsub => by
    have := Finset.card_le_card hsub; omega
  obtain ⟨w, hw_in, hw_notin⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw_in
  have hm_eq : (List.ofFn (αOf q) : Multiset ℂ) = (List.ofFn (αOf pm) : Multiset ℂ) :=
    hroot_of_eq q hq pm hpm
  have hq_mem : rootOf q ∈ (List.ofFn (αOf pm) : Multiset ℂ) := by
    rw [← hm_eq]
    obtain ⟨j, hj⟩ := hroot_mem q hq
    rw [← hj]; change αOf q j ∈ List.ofFn (αOf q); exact List.mem_ofFn.mpr ⟨j, rfl⟩
  change rootOf q ∈ List.ofFn (αOf pm) at hq_mem
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hq_mem
  have hj2 : 2 ≤ j.val := by
    by_contra hlt; push Not at hlt
    have : j.val = 0 ∨ j.val = 1 := by omega
    rcases this with h0 | h1
    · exact hw_notin (Finset.mem_insert.mpr (Or.inl (hj.symm.trans (by congr 1; exact Fin.ext h0))))
    · exact hw_notin (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (hj.symm.trans (by congr 1; exact Fin.ext h1)))))
  have h12 : 12 * R0Of pm ≤ ‖rootOf pm - rootOf q‖ := by rw [← hj]; exact hsep pm hpm j hj2
  have h4 : ‖rootOf pm - rootOf q‖ ≤ 4 * R0Of pm := by
    have := hclose pm hpm q hq
    linarith [hpm_max q hq]
  have hpos_R0 : 0 < R0Of pm ∨ R0Of pm ≤ 0 := lt_or_ge 0 _
  rcases hpos_R0 with hpos | hle
  · linarith
  · have hne : rootOf pm ≠ rootOf q := fun heq => by
      have : rootOf q = αOf pm z0 := heq.symm.trans (hα0 pm hpm).symm
      exact hw_notin (Finset.mem_insert.mpr (Or.inl this))
    have : 0 < ‖rootOf pm - rootOf q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith

/-! ### 2. General degree-`n` pairwise resultant upper bound -/


set_option maxHeartbeats 2000000 in
/-- General degree-`n` (`n ≥ 3`) `k = 2` thin-band measure bound:
on the band `Q^(-(n - 1) - 1/10) ≤ Λ_2 * d_1^2 < 2^n * Q^(-(n - 1) + 1/10)` with
`|evalR P x| ≤ Cε * Q^(-n)`, the measure decays as `O(Q^(-3/5))` unconditionally. -/
private theorem measure_deg_n_thin_band_slack_pow {n : ℕ} (hn : 3 ≤ n) (a b Cε δ₀ η : ℝ)
    (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) (hCε : 0 < Cε)
    (hδ₀ : 0 < δ₀) (hη : 0 < η) (hδ₀_lt : δ₀ < 1 / 20) (hη_lt : η < 1 / 20) :
    ∃ (C' : ℝ) (Q₀ : ℕ), 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ≤
            (|(P.leadingCoeff : ℝ)| *
              ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val), ‖(x : ℂ) - α j‖) *
              ‖(x : ℂ) - α ⟨1, by omega⟩‖ ^ 2 ∧
          (|(P.leadingCoeff : ℝ)| *
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val), ‖(x : ℂ) - α j‖) *
            ‖(x : ℂ) - α ⟨1, by omega⟩‖ ^ 2 <
            (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η))} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-(1 - δ₀ - 4 * η))) := by
  by_cases hab : a < b
  · have hba_pos : 0 < b - a := sub_pos.mpr hab
    let D_n : ℝ := (2 : ℝ) ^ (n * n) * (n + 1 : ℝ) ^ (2 * n - 6)
    have hDn_pos : 0 < D_n := by positivity
    let M_n : ℝ := (2 : ℝ) ^ (n - 3) * (n + 1 : ℝ)
    have hMn_pos : 0 < M_n := by positivity
    let C_d2 : ℝ := (2 : ℝ) ^ n * M_n * D_n ^ (1 / 2 : ℝ)
    have hCd2_pos : 0 < C_d2 := by positivity
    let C_d1 : ℝ := (2 : ℝ) ^ n * D_n
    have hCd1_pos : 0 < C_d1 := by positivity
    let K_res : ℝ := (2 : ℝ) ^ (n * (n - 2)) * (n + 1 : ℝ) ^ (2 * n - 2) *
      (48 * (2 : ℝ) ^ (2 * (n - 2)) * (4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n) ^ 2)
    have hKres_pos : 0 < K_res := by positivity
    let C_ratio : ℝ := 4 * Cε
    let C' : ℝ := 8 * (b - a) * C_ratio
    have hC'_pos : 0 < C' := by positivity
    -- Thresholds on Q
    let Q₀ : ℕ := max 4 <| max (Nat.ceil ((8 * Cε) ^ (1 / (1 - δ₀ - η))) + 2) <|
      max (Nat.ceil ((16 * C_d2) ^ (1 / (1 / 2 - η))) + 2) <|
      max (Nat.ceil ((4 : ℝ) ^ (1 / (3 * η))) + 2) <|
      max (Nat.ceil ((2 * C_ratio) ^ (1 / (1 - δ₀ - 4 * η))) + 2) <|
      max (Nat.ceil (4 * C_d1 / (b - a)) + 2) <|
      Nat.ceil ((2 * K_res) ^ (1 / η)) + 2
    refine ⟨C', Q₀, hC'_pos, fun Q hQ => ?_⟩
    have hQ_ge4 : 4 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_d0 : Nat.ceil ((8 * Cε) ^ (1 / (1 - δ₀ - η))) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
    have hQ_d2 : Nat.ceil ((16 * C_d2) ^ (1 / (1 / 2 - η))) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
    have hQ_s : Nat.ceil ((4 : ℝ) ^ (1 / (3 * η))) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hQ)))
    have hQ_ratio : Nat.ceil ((2 * C_ratio) ^ (1 / (1 - δ₀ - 4 * η))) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))))
    have hQ_ba : Nat.ceil (4 * C_d1 / (b - a)) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))))
    have hQ_res : Nat.ceil ((2 * K_res) ^ (1 / η)) + 2 ≤ Q :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))))
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    have hthr_le : ∀ {K p : ℝ}, 0 < K → 0 < p → Nat.ceil (K ^ (1 / p)) + 2 ≤ Q →
        K * (Q : ℝ) ^ (-p) ≤ 1 := by
      intro K p hK hp hceil
      have h1 : K ^ (1 / p) ≤ (Q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (K ^ (1 / p)) ≤ Q))
      have h2 : K ≤ (Q : ℝ) ^ p := by
        have := Real.rpow_le_rpow (by positivity) h1 hp.le
        rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hp.ne', Real.rpow_one] at this
      calc K * (Q : ℝ) ^ (-p) ≤ (Q : ℝ) ^ p * (Q : ℝ) ^ (-p) := by gcongr
        _ = (Q : ℝ) ^ (p + (-p)) := (Real.rpow_add hQ_pos _ _).symm
        _ = 1 := by simp
    have hd0_thr : 8 * Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) ≤ 1 :=
      hthr_le (by positivity) (by linarith) (by simpa [one_div_one_div] using hQ_d0)
    have hd2_thr : 16 * C_d2 * (Q : ℝ) ^ (-(1 / 2 - η)) ≤ 1 :=
      hthr_le (by positivity) (by linarith) (by simpa [one_div_one_div] using hQ_d2)
    have hs_thr : (4 : ℝ) * (Q : ℝ) ^ (-((3 * η))) ≤ 1 :=
      hthr_le (by norm_num) (by linarith) (by simpa [one_div_one_div] using hQ_s)
    have hratio_thr : 2 * C_ratio * (Q : ℝ) ^ (-(1 - δ₀ - 4 * η)) ≤ 1 :=
      hthr_le (by positivity) (by linarith) (by simpa [one_div_one_div] using hQ_ratio)
    have hba_thr : 4 * C_d1 * (Q : ℝ) ^ (-(1 : ℝ)) ≤ b - a := by
      have h1 : 4 * C_d1 / (b - a) ≤ (Q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * C_d1 / (b - a)) ≤ Q))
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have h2 : 4 * C_d1 ≤ (b - a) * (Q : ℝ) := by
        rw [div_le_iff₀ hba_pos] at h1; linarith
      have hQinv : (Q : ℝ) ^ (-(1 : ℝ)) = (Q : ℝ)⁻¹ := Real.rpow_neg_one _
      rw [hQinv]
      calc 4 * C_d1 * (Q : ℝ)⁻¹ ≤ ((b - a) * (Q : ℝ)) * (Q : ℝ)⁻¹ := by gcongr
        _ = b - a := by field_simp
    have hres_thr : 2 * K_res * (Q : ℝ) ^ (-(η)) ≤ 1 :=
      hthr_le (by positivity) (by linarith) (by simpa [one_div_one_div] using hQ_res)
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨1, by omega⟩
    let z2 : Fin n := ⟨2, by omega⟩
    let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)
    let s : ℝ := (Q : ℝ) ^ (-((3 * η)))
    have hs_pos : 0 < s := by positivity
    let Target : Set ℝ :=
      {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ≤
            (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 ∧
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
            (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η))}
    -- Geometric consequences on the thin band
    have hband_geom : ∀ {P : ℤ[X]} {x : ℝ} {α : Fin n → ℂ},
        x ∈ Set.Icc a b → P ∈ (boundedPolys n Q).erase 0 →
        P.IsPrimitive → P.natDegree = n → Irreducible P →
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) →
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) →
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) →
        (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ≤
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 →
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
          (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) →
        let Λ2 := |(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖
        ‖(x : ℂ) - α z0‖ ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ‖(x : ℂ) - α z1‖ ∧
        ‖(x : ℂ) - α z0‖ ≤ (1 / 8 : ℝ) * ‖(x : ℂ) - α z1‖ ∧
        ‖(x : ℂ) - α z1‖ ≤ (1 / 16 : ℝ) * ‖(x : ℂ) - α z2‖ ∧
        0 < Λ2 ∧ 0 < ‖(x : ℂ) - α z1‖ ∧ ‖(x : ℂ) - α z1‖ ≤ C_d1 * (Q : ℝ) ^ (-(1 : ℝ)) := by
      intro P x α hx_ab hPm hPp hPd hPi heval hfac hord hlb hub Λ2
      have hdisc := deg_n_discriminant_k2_lower_bound hn hPm hPp hPi hPd hfac hord
      have hlc_le : |(P.leadingCoeff : ℝ)| ≤ (Q : ℝ) := leadingCoeff_abs_le_of_mem hPm
      have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hPm).2).2
      have hx1 : |x| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith [ha, hx_ab.1], by linarith [hb, hx_ab.2]⟩
      have hΛd1_pos : 0 < Λ2 * ‖(x : ℂ) - α z1‖ ^ 2 :=
        lt_of_lt_of_le (by positivity) hlb
      have hΛ_pos : 0 < Λ2 := by
        by_contra hnp; push Not at hnp
        have hΛ0 : Λ2 = 0 := le_antisymm hnp (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        rw [hΛ0, zero_mul] at hΛd1_pos; linarith
      have hd1_pos : 0 < ‖(x : ℂ) - α z1‖ := by
        by_contra hnp; push Not at hnp
        have hd0 : ‖(x : ℂ) - α z1‖ = 0 := le_antisymm hnp (norm_nonneg _)
        rw [hd0] at hΛd1_pos; norm_num at hΛd1_pos
      have heval_eq : |evalR P x| = Λ2 * ‖(x : ℂ) - α z0‖ * ‖(x : ℂ) - α z1‖ := by
        have h1 : (evalR P x : ℂ) = Polynomial.eval (x : ℂ) (P.map (Int.castRingHom ℂ)) := by
          rw [evalR, Polynomial.eval_map]
          change (Complex.ofRealHom (Polynomial.eval₂ (Int.castRingHom ℝ) x P)) = _
          rw [Polynomial.hom_eval₂]
          have hhom : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
            RingHom.ext fun m => by simp
          rw [hhom, Polynomial.eval_map]; rfl
        have h2 : |evalR P x| = ‖Polynomial.eval (x : ℂ) (P.map (Int.castRingHom ℂ))‖ := by
          rw [← h1, Complex.norm_real, Real.norm_eq_abs]
        rw [h2, hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            norm_mul, norm_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.norm_intCast]
        rw [norm_prod_fin_split_two hn]
        dsimp [Λ2, z0, z1, tail]; ring
      have hd0_bound : ‖(x : ℂ) - α z0‖ ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ‖(x : ℂ) - α z1‖ := by
        have h1 : (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z0‖ ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) := by
          linarith [heval, heval_eq]
        have h2 : (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ≤ (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z1‖ := by
          linarith [hlb]
        have hpow : (Q : ℝ) ^ (-(n : ℝ) + δ₀) = (Q : ℝ) ^ (-((1 - δ₀ - η))) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        have h3 : (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z0‖ ≤
            (Λ2 * ‖(x : ℂ) - α z1‖) * (Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ‖(x : ℂ) - α z1‖) := by
          calc (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z0‖
              ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) := h1
            _ = Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by rw [hpow]; ring
            _ ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ((Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z1‖) := by gcongr
            _ = (Λ2 * ‖(x : ℂ) - α z1‖) * (Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ‖(x : ℂ) - α z1‖) := by ring
        exact le_of_mul_le_mul_left h3 (mul_pos hΛ_pos hd1_pos)
      have hd0_eighth : ‖(x : ℂ) - α z0‖ ≤ (1 / 8 : ℝ) * ‖(x : ℂ) - α z1‖ := by
        calc ‖(x : ℂ) - α z0‖
            ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ‖(x : ℂ) - α z1‖ := hd0_bound
          _ ≤ (1 / 8 : ℝ) * ‖(x : ℂ) - α z1‖ := by gcongr; linarith [hd0_thr]
      have hpow_disc : (Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) * (Q : ℝ) =
          (Q : ℝ) ^ ((n : ℝ) - 4 + η) := by
        have h1 : (Q : ℝ) ^ (2 * n - 6) = (Q : ℝ) ^ ((2 * n - 6 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        have h2 : (Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) * (Q : ℝ) =
            (Q : ℝ) ^ ((2 * n - 6 : ℕ) : ℝ) * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) * (Q : ℝ) ^ (1 : ℝ) := by
          rw [h1, Real.rpow_one]
        rw [h2, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
        congr 1
        have h26 : ((2 * n - 6 : ℕ) : ℝ) = 2 * (n : ℝ) - 6 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h26]; ring
      have hΛ3 : (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) ≤ Λ2 ^ 3 := by
        have h1 : 1 ≤ D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + η) * Λ2 ^ 3 := by
          calc (1 : ℝ)
              ≤ (2 : ℝ) ^ (n * n) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 6) *
                  (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) * Λ2 ^ 3 * |(P.leadingCoeff : ℝ)| := hdisc
            _ ≤ (2 : ℝ) ^ (n * n) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 6) *
                  ((2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η))) * Λ2 ^ 3 * (Q : ℝ) := by gcongr
            _ = D_n * (2 : ℝ) ^ n * ((Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) * (Q : ℝ)) * Λ2 ^ 3 := by
                dsimp [D_n]; rw [mul_pow]; ring
            _ = D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + η) * Λ2 ^ 3 := by rw [hpow_disc]
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)))
        have hcancel : (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) *
            (D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + η)) = 1 := by
          have : (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) * (Q : ℝ) ^ ((n : ℝ) - 4 + η) = 1 := by
            rw [← Real.rpow_add hQ_pos, neg_add_cancel, Real.rpow_zero]
          calc (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) *
                (D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + η))
              = ((D_n * (2 : ℝ) ^ n)⁻¹ * (D_n * (2 : ℝ) ^ n)) *
                ((Q : ℝ) ^ (-((n : ℝ) - 4 + η)) * (Q : ℝ) ^ ((n : ℝ) - 4 + η)) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ (by positivity), this, one_mul]
        calc (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η))
            ≤ (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) *
                (D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + η)) * Λ2 ^ 3 := by linarith
          _ = Λ2 ^ 3 := by rw [hcancel, one_mul]
      have hd2_bound : Λ2 ≤ M_n * (Q : ℝ) * ‖(x : ℂ) - α z2‖ := by
        simpa [M_n, tail, z2, Nat.cast_add, Nat.cast_one] using
          tail_prod_le_d2_mahler hn hx1 hPi.ne_zero hPd hP_h hfac
      have hd1_d2_sq : ‖(x : ℂ) - α z1‖ ^ 2 ≤ C_d2 ^ 2 * (Q : ℝ) ^ (-(1 - 2 * η)) * ‖(x : ℂ) - α z2‖ ^ 2 := by
        have hΛd2_lb : (M_n ^ 2 * D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n - 2 : ℝ) + η)) ≤
            Λ2 * ‖(x : ℂ) - α z2‖ ^ 2 := by
          have h1 : Λ2 ^ 3 ≤ Λ2 * (M_n * (Q : ℝ) * ‖(x : ℂ) - α z2‖) ^ 2 := by
            calc Λ2 ^ 3 = Λ2 * Λ2 ^ 2 := by ring
              _ ≤ Λ2 * (M_n * (Q : ℝ) * ‖(x : ℂ) - α z2‖) ^ 2 := by gcongr
          have h2 : (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) ≤
              (M_n ^ 2 * (Q : ℝ) ^ 2) * (Λ2 * ‖(x : ℂ) - α z2‖ ^ 2) := by
            linarith [hΛ3, h1]
          have hpow2 : (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) * (Q : ℝ) ^ (-(2 : ℝ)) =
              (Q : ℝ) ^ (-((n - 2 : ℝ) + η)) := by
            rw [← Real.rpow_add hQ_pos]; congr 1; ring
          have hQ2 : (Q : ℝ) ^ (-(2 : ℝ)) * (Q : ℝ) ^ 2 = 1 := by
            rw [show (Q : ℝ) ^ 2 = (Q : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hQ_pos]; simp
          have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (M_n ^ 2)⁻¹ * (Q : ℝ) ^ (-(2 : ℝ)))
          calc (M_n ^ 2 * D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n - 2 : ℝ) + η))
              = (M_n ^ 2)⁻¹ * (Q : ℝ) ^ (-(2 : ℝ)) *
                ((D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η))) := by
                  rw [← hpow2]; field_simp
            _ ≤ (M_n ^ 2)⁻¹ * (Q : ℝ) ^ (-(2 : ℝ)) *
                ((M_n ^ 2 * (Q : ℝ) ^ 2) * (Λ2 * ‖(x : ℂ) - α z2‖ ^ 2)) := hmul
            _ = ((M_n ^ 2)⁻¹ * M_n ^ 2) * ((Q : ℝ) ^ (-(2 : ℝ)) * (Q : ℝ) ^ 2) *
                (Λ2 * ‖(x : ℂ) - α z2‖ ^ 2) := by ring
            _ = Λ2 * ‖(x : ℂ) - α z2‖ ^ 2 := by rw [inv_mul_cancel₀ (by positivity), hQ2]; ring
        have hCd2_sq : C_d2 ^ 2 = (2 : ℝ) ^ n * (M_n ^ 2 * D_n * (2 : ℝ) ^ n) := by
          dsimp [C_d2]
          rw [mul_pow, mul_pow, show (D_n ^ (1 / 2 : ℝ)) ^ 2 = D_n by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hDn_pos.le]; norm_num]
          ring
        have hpow_d : (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) =
            (Q : ℝ) ^ (-(1 - 2 * η)) * (Q : ℝ) ^ (-((n - 2 : ℝ) + η)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        have hmul : Λ2 * ‖(x : ℂ) - α z1‖ ^ 2 ≤ Λ2 * (C_d2 ^ 2 * (Q : ℝ) ^ (-(1 - 2 * η)) * ‖(x : ℂ) - α z2‖ ^ 2) := by
          calc Λ2 * ‖(x : ℂ) - α z1‖ ^ 2
              ≤ (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) := hub.le
            _ = (2 : ℝ) ^ n * (Q : ℝ) ^ (-(1 - 2 * η)) * (Q : ℝ) ^ (-((n - 2 : ℝ) + η)) := by
                rw [hpow_d]; ring
            _ = C_d2 ^ 2 * (Q : ℝ) ^ (-(1 - 2 * η)) *
                ((M_n ^ 2 * D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n - 2 : ℝ) + η))) := by
                  rw [hCd2_sq]; field_simp
            _ ≤ C_d2 ^ 2 * (Q : ℝ) ^ (-(1 - 2 * η)) * (Λ2 * ‖(x : ℂ) - α z2‖ ^ 2) := by gcongr
            _ = Λ2 * (C_d2 ^ 2 * (Q : ℝ) ^ (-(1 - 2 * η)) * ‖(x : ℂ) - α z2‖ ^ 2) := by ring
        exact le_of_mul_le_mul_left hmul hΛ_pos
      have hd1_sixteenth : ‖(x : ℂ) - α z1‖ ≤ (1 / 16 : ℝ) * ‖(x : ℂ) - α z2‖ := by
        have hpow_sq : ((Q : ℝ) ^ (-(1 / 2 - η))) ^ 2 = (Q : ℝ) ^ (-(1 - 2 * η)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; ring
        have h1 : ‖(x : ℂ) - α z1‖ ^ 2 ≤ ((1 / 16 : ℝ) * ‖(x : ℂ) - α z2‖) ^ 2 := by
          calc ‖(x : ℂ) - α z1‖ ^ 2
              ≤ C_d2 ^ 2 * (Q : ℝ) ^ (-(1 - 2 * η)) * ‖(x : ℂ) - α z2‖ ^ 2 := hd1_d2_sq
            _ = (C_d2 * (Q : ℝ) ^ (-(1 / 2 - η))) ^ 2 * ‖(x : ℂ) - α z2‖ ^ 2 := by
                have heq : (C_d2 * (Q : ℝ) ^ (-(1 / 2 - η))) ^ 2 = C_d2 ^ 2 * (Q : ℝ) ^ (-(1 - 2 * η)) := by
                  rw [mul_pow, hpow_sq]
                rw [heq]
            _ ≤ (1 / 16 : ℝ) ^ 2 * ‖(x : ℂ) - α z2‖ ^ 2 := by gcongr; linarith [hd2_thr]
            _ = ((1 / 16 : ℝ) * ‖(x : ℂ) - α z2‖) ^ 2 := by ring
        have hsq := sq_le_sq.mp h1
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at hsq
      have hd1_ub : ‖(x : ℂ) - α z1‖ ≤ C_d1 * (Q : ℝ) ^ (-(1 : ℝ)) := by
        have hDn_ge1 : (1 : ℝ) ≤ D_n := by
          dsimp [D_n]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n * n) := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (2 * n - 6) := one_le_pow₀ (by linarith)
          exact one_le_mul_of_one_le_of_one_le h1 h2
        have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hpow_6 : ‖(x : ℂ) - α z1‖ ^ 6 ≤ (C_d1 * (Q : ℝ) ^ (-(1 : ℝ))) ^ 6 := by
          have hmul_lb : (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) *
              ‖(x : ℂ) - α z1‖ ^ 6 ≤ (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) ^ 3 := by
            calc (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) *
                  ‖(x : ℂ) - α z1‖ ^ 6
                ≤ Λ2 ^ 3 * ‖(x : ℂ) - α z1‖ ^ 6 := by gcongr
              _ = (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) ^ 3 := by ring
          have hmul_ub : (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) ^ 3 ≤
              ((2 : ℝ) ^ n) ^ 3 * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - η)) := by
            calc (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) ^ 3
                ≤ ((2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η))) ^ 3 := by gcongr
              _ = ((2 : ℝ) ^ n) ^ 3 * ((Q : ℝ) ^ (-((n - 1 : ℝ) - η))) ^ 3 := mul_pow _ _ _
              _ = ((2 : ℝ) ^ n) ^ 3 * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - η)) := by
                  congr 1
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring
          have hstep1 := hmul_lb.trans hmul_ub
          have hcancel : (D_n * (2 : ℝ) ^ n) * (Q : ℝ) ^ ((n : ℝ) - 4 + η) *
              ((D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η))) = 1 := by
            have hq : (Q : ℝ) ^ ((n : ℝ) - 4 + η) * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) = 1 := by
              rw [← Real.rpow_add hQ_pos, add_neg_cancel, Real.rpow_zero]
            calc (D_n * (2 : ℝ) ^ n) * (Q : ℝ) ^ ((n : ℝ) - 4 + η) *
                  ((D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)))
                = ((D_n * (2 : ℝ) ^ n) * (D_n * (2 : ℝ) ^ n)⁻¹) *
                  ((Q : ℝ) ^ ((n : ℝ) - 4 + η) * (Q : ℝ) ^ (-((n : ℝ) - 4 + η))) := by ring
              _ = 1 := by rw [mul_inv_cancel₀ (by positivity), hq, one_mul]
          have hpow_comb : (Q : ℝ) ^ ((n : ℝ) - 4 + η) * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - η)) ≤
              (Q : ℝ) ^ (-(6 : ℝ)) := by
            rw [← Real.rpow_add hQ_pos]
            apply Real.rpow_le_rpow_of_exponent_le hQ_ge1R
            have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hcoeff : ((2 : ℝ) ^ n) ^ 4 * D_n ≤ C_d1 ^ 6 := by
            dsimp [C_d1]
            rw [mul_pow]
            have h1 : ((2 : ℝ) ^ n) ^ 4 ≤ ((2 : ℝ) ^ n) ^ 6 := pow_le_pow_right₀ h2n_ge1 (by norm_num)
            have h2 : D_n ≤ D_n ^ 6 := by
              simpa using pow_le_pow_right₀ hDn_ge1 (by norm_num : 1 ≤ 6)
            gcongr
          calc ‖(x : ℂ) - α z1‖ ^ 6
              = (D_n * (2 : ℝ) ^ n) * (Q : ℝ) ^ ((n : ℝ) - 4 + η) *
                  ((D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + η)) * ‖(x : ℂ) - α z1‖ ^ 6) := by
                rw [← mul_assoc, hcancel, one_mul]
            _ ≤ (D_n * (2 : ℝ) ^ n) * (Q : ℝ) ^ ((n : ℝ) - 4 + η) *
                  (((2 : ℝ) ^ n) ^ 3 * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - η))) := by gcongr
            _ = (((2 : ℝ) ^ n) ^ 4 * D_n) *
                  ((Q : ℝ) ^ ((n : ℝ) - 4 + η) * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - η))) := by ring
            _ ≤ C_d1 ^ 6 * (Q : ℝ) ^ (-(6 : ℝ)) := by gcongr
            _ = (C_d1 * (Q : ℝ) ^ (-(1 : ℝ))) ^ 6 := by
                symm; rw [mul_pow]; congr 1
                rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; ring
        by_contra hgt
        push Not at hgt
        have hlt : (C_d1 * (Q : ℝ) ^ (-(1 : ℝ))) ^ 6 < ‖(x : ℂ) - α z1‖ ^ 6 :=
          pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
        linarith
      exact ⟨hd0_bound, hd0_eighth, hd1_sixteenth, hΛ_pos, hd1_pos, hd1_ub⟩
    -- Valid normalized pairs (P', α0)
    let IsValidP : ℤ[X] → ℂ → Prop := fun P α0 =>
      P ∈ (boundedPolys n Q).erase 0 ∧ P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      0 < P.leadingCoeff ∧
      ∃ x ∈ Target, |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ≤
            (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 ∧
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
            (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) ∧
          α z0 = α0
    classical
    let S : Finset (ℤ[X] × ℂ) :=
      ((boundedPolys n Q).erase 0).biUnion fun P =>
        ((P.map (Int.castRingHom ℂ)).roots.toFinset.filter (fun α0 => IsValidP P α0)).image
          (fun α0 => (P, α0))
    have hp_valid : ∀ p ∈ S, IsValidP p.1 p.2 := by
      intro p hp
      obtain ⟨P, _, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨α0, hα0, rfl⟩ := Finset.mem_image.mp hp'
      exact (Finset.mem_filter.mp hα0).2
    let xOf : ℤ[X] × ℂ → ℝ := fun p =>
      if h : IsValidP p.1 p.2 then h.2.2.2.2.2.choose else a
    let αOf : ℤ[X] × ℂ → Fin n → ℂ := fun p =>
      if h : IsValidP p.1 p.2 then h.2.2.2.2.2.choose_spec.2.2.choose else fun _ => 0
    let ΛOf : ℤ[X] × ℂ → ℝ := fun p =>
      |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖
    let δOf : ℤ[X] × ℂ → ℝ := fun p => ‖αOf p z0 - αOf p z1‖
    let rOf : ℤ[X] × ℂ → ℝ := fun p => 2 * Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * δOf p
    let R0Of : ℤ[X] × ℂ → ℝ := fun p => s * δOf p
    let leftOf : ℤ[X] × ℂ → ℝ := fun p => max a ((αOf p z0).re - R0Of p)
    let rightOf : ℤ[X] × ℂ → ℝ := fun p => min b ((αOf p z0).re + R0Of p)
    let cOf : ℤ[X] × ℂ → ℝ := fun p => (leftOf p + rightOf p) / 2
    let ROf : ℤ[X] × ℂ → ℝ := fun p => (rightOf p - leftOf p) / 2
    let τ : ℤ[X] × ℂ → Set ℝ := fun p => Set.Icc (cOf p - ROf p) (cOf p + ROf p)
    let σ : ℤ[X] × ℂ → Set ℝ := fun p =>
      Set.Icc ((αOf p z0).re - rOf p) ((αOf p z0).re + rOf p) ∩ τ p
    have hτ_eq : ∀ p, τ p = Set.Icc (leftOf p) (rightOf p) := by
      intro p; dsimp [τ, cOf, ROf]; congr 1 <;> ring
    have hp_rep : ∀ p ∈ S,
        p.1 ∈ (boundedPolys n Q).erase 0 ∧ p.1.IsPrimitive ∧ p.1.natDegree = n ∧ Irreducible p.1 ∧
        0 < p.1.leadingCoeff ∧ xOf p ∈ Target ∧ |evalR p.1 (xOf p)| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
        p.1.map (Int.castRingHom ℂ) =
          Polynomial.C (p.1.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (αOf p j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(xOf p : ℂ) - αOf p i‖ ≤ ‖(xOf p : ℂ) - αOf p j‖) ∧
        (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ≤
          (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 ∧
        (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 <
          (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) ∧
        αOf p z0 = p.2 := by
      intro p hp
      have hv := hp_valid p hp
      have hx_s := hv.2.2.2.2.2.choose_spec
      have hα_s := hx_s.2.2.choose_spec
      refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [xOf, αOf, dite_eq_left hv]
      · exact hx_s.1
      · exact hx_s.2.1
      · exact hα_s.1
      · exact hα_s.2.1
      · exact hα_s.2.2.1
      · exact hα_s.2.2.2.1
      · exact hα_s.2.2.2.2
    have hp_geom : ∀ p ∈ S,
        0 < ΛOf p ∧ 0 < δOf p ∧
        rOf p ≤ (2 * Cε * (Q : ℝ) ^ (-(1 - δ₀ - 4 * η))) * R0Of p ∧
        rOf p ≤ R0Of p / 2 ∧
        (∀ j ∈ tail, 12 * R0Of p ≤ ‖αOf p z0 - αOf p j‖) ∧
        (∀ j ∈ tail, 4 * δOf p ≤ ‖αOf p z0 - αOf p j‖) ∧
        |(αOf p z0).im| ≤ rOf p ∧
        ΛOf p * (δOf p) ^ 2 ≤ 4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) := by
      intro p hp
      obtain ⟨hPm, hPp, hPd, hPi, _, hxT, hev, hfac, hord, hlb, hub, _⟩ := hp_rep p hp
      obtain ⟨hd0_b, hd0_8, hd1_16, hΛx_pos, hd1_pos, _⟩ :=
        hband_geom hxT.1 hPm hPp hPd hPi hev hfac hord hlb hub
      have hδ_lb : (1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p z1‖ ≤ δOf p := by
        have htri : ‖(xOf p : ℂ) - αOf p z1‖ ≤ ‖(xOf p : ℂ) - αOf p z0‖ + δOf p := by
          calc ‖(xOf p : ℂ) - αOf p z1‖ = ‖((xOf p : ℂ) - αOf p z0) + (αOf p z0 - αOf p z1)‖ := by congr 1; ring
            _ ≤ ‖(xOf p : ℂ) - αOf p z0‖ + ‖αOf p z0 - αOf p z1‖ := norm_add_le _ _
        linarith
      have hδ_ub : δOf p ≤ 2 * ‖(xOf p : ℂ) - αOf p z1‖ := by
        have htri : δOf p ≤ ‖(xOf p : ℂ) - αOf p z1‖ + ‖(xOf p : ℂ) - αOf p z0‖ := by
          calc ‖αOf p z0 - αOf p z1‖ = ‖((xOf p : ℂ) - αOf p z1) - ((xOf p : ℂ) - αOf p z0)‖ := by congr 1; ring
            _ ≤ ‖(xOf p : ℂ) - αOf p z1‖ + ‖(xOf p : ℂ) - αOf p z0‖ := norm_sub_le _ _
        linarith
      have hδ_pos : 0 < δOf p := by linarith
      have htail_ge : ∀ j ∈ tail, (1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p j‖ ≤ ‖αOf p z0 - αOf p j‖ := by
        intro j hj
        have h1j : z1 ≤ j := Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        have htri : ‖(xOf p : ℂ) - αOf p j‖ ≤ ‖(xOf p : ℂ) - αOf p z0‖ + ‖αOf p z0 - αOf p j‖ := by
          calc ‖(xOf p : ℂ) - αOf p j‖ = ‖((xOf p : ℂ) - αOf p z0) + (αOf p z0 - αOf p j)‖ := by congr 1; ring
            _ ≤ ‖(xOf p : ℂ) - αOf p z0‖ + ‖αOf p z0 - αOf p j‖ := norm_add_le _ _
        linarith [hord z1 j h1j]
      have htail_le : ∀ j ∈ tail, ‖αOf p z0 - αOf p j‖ ≤ 2 * ‖(xOf p : ℂ) - αOf p j‖ := by
        intro j hj
        have h0j : z0 ≤ j := Fin.mk_le_mk.mpr (by omega)
        have htri : ‖αOf p z0 - αOf p j‖ ≤ ‖(xOf p : ℂ) - αOf p j‖ + ‖(xOf p : ℂ) - αOf p z0‖ := by
          calc ‖αOf p z0 - αOf p j‖ = ‖((xOf p : ℂ) - αOf p j) - ((xOf p : ℂ) - αOf p z0)‖ := by congr 1; ring
            _ ≤ ‖(xOf p : ℂ) - αOf p j‖ + ‖(xOf p : ℂ) - αOf p z0‖ := norm_sub_le _ _
        linarith [hord z0 j h0j]
      have hΛ_pos : 0 < ΛOf p := by
        have hcard : tail.card = n - 2 := card_filter_ge_fin
        have hprod_lb : (1 / 2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖ ≤
            ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖ := by
          calc (1 / 2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖
              = ∏ j ∈ tail, ((1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p j‖) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
            _ ≤ ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖ := by gcongr with j hj; exact htail_ge j hj
        have hpos_mul : 0 < (1 / 2 : ℝ) ^ (n - 2) * (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) := by
          positivity
        dsimp [ΛOf]
        calc (0 : ℝ) < (1 / 2 : ℝ) ^ (n - 2) * (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) := hpos_mul
          _ = |(p.1.leadingCoeff : ℝ)| * ((1 / 2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) := by ring
          _ ≤ |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖ := by gcongr
      have hratio_eq : rOf p = (2 * Cε * (Q : ℝ) ^ (-(1 - δ₀ - 4 * η))) * R0Of p := by
        dsimp [rOf, R0Of, s]
        have hpow : (Q : ℝ) ^ (-((1 - δ₀ - η))) = (Q : ℝ) ^ (-(1 - δ₀ - 4 * η)) * (Q : ℝ) ^ (-((3 * η))) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        rw [hpow]; ring
      have hr_half : rOf p ≤ R0Of p / 2 := by
        rw [hratio_eq]
        have h1 : 2 * Cε * (Q : ℝ) ^ (-(1 - δ₀ - 4 * η)) ≤ 1 / 2 := by
          dsimp [C_ratio] at hratio_thr; linarith
        have hR0_nn : 0 ≤ R0Of p := (mul_pos hs_pos hδ_pos).le
        linarith [mul_le_mul_of_nonneg_right h1 hR0_nn]
      have hsep4 : ∀ j ∈ tail, 4 * δOf p ≤ ‖αOf p z0 - αOf p j‖ := by
        intro j hj
        have h2j : z2 ≤ j := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
        calc 4 * δOf p ≤ 8 * ‖(xOf p : ℂ) - αOf p z1‖ := by linarith
          _ ≤ (1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p z2‖ := by linarith
          _ ≤ (1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p j‖ := by gcongr; exact hord z2 j h2j
          _ ≤ ‖αOf p z0 - αOf p j‖ := htail_ge j hj
      have hsep : ∀ j ∈ tail, 12 * R0Of p ≤ ‖αOf p z0 - αOf p j‖ := by
        intro j hj
        have h12s : 12 * s ≤ 4 := by dsimp [s]; linarith [hs_thr]
        calc 12 * R0Of p = (12 * s) * δOf p := by dsimp [R0Of]; ring
          _ ≤ 4 * δOf p := by gcongr
          _ ≤ ‖αOf p z0 - αOf p j‖ := hsep4 j hj
      have him : |(αOf p z0).im| ≤ rOf p := by
        have h1 : |(αOf p z0).im| = |((xOf p : ℂ) - αOf p z0).im| := by simp [abs_neg]
        rw [h1]
        calc |((xOf p : ℂ) - αOf p z0).im| ≤ ‖(xOf p : ℂ) - αOf p z0‖ := Complex.abs_im_le_norm _
          _ ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ‖(xOf p : ℂ) - αOf p z1‖ := hd0_b
          _ ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * (2 * δOf p) := by gcongr; linarith
          _ = rOf p := by dsimp [rOf]; ring
      have hΛδ_ub : ΛOf p * (δOf p) ^ 2 ≤
          4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) := by
        have hcard : tail.card = n - 2 := card_filter_ge_fin
        have hΛ_ub : ΛOf p ≤ (2 : ℝ) ^ (n - 2) * (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) := by
          dsimp [ΛOf]
          calc |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖
              ≤ |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, (2 * ‖(xOf p : ℂ) - αOf p j‖) := by
                gcongr with j hj; exact htail_le j hj
            _ = (2 : ℝ) ^ (n - 2) * (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]; ring
        calc ΛOf p * (δOf p) ^ 2
            ≤ ((2 : ℝ) ^ (n - 2) * (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖)) *
                (2 * ‖(xOf p : ℂ) - αOf p z1‖) ^ 2 := by gcongr
          _ = 4 * (2 : ℝ) ^ (n - 2) * ((|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) *
                ‖(xOf p : ℂ) - αOf p z1‖ ^ 2) := by ring
          _ ≤ 4 * (2 : ℝ) ^ (n - 2) * ((2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η))) := by gcongr
          _ = 4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) := by ring
      exact ⟨hΛ_pos, hδ_pos, hratio_eq.le, hr_half, hsep, hsep4, him, hΛδ_ub⟩
    -- Inclusion Target ⊆ ⋃ p ∈ S, σ p
    have hTarget_sub : Target ⊆ ⋃ p ∈ S, σ p := by
      intro x hxT
      obtain ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hP_irr, hev, α, hfac, hord, hlb, hub⟩ := hxT
      let P' : ℤ[X] := if 0 < P.leadingCoeff then P else -P
      obtain ⟨hP'_mem, hP'_prim, hP'_deg, hP'_irr, hP'_lc, hP'_abs, hP'_fac_fn⟩ :=
        normalize_poly_pos_lc hP_mem hP_prim hP_deg hP_irr
      have hP'_fac := hP'_fac_fn α hfac
      have hP'_ev : |evalR P' x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) := by
        dsimp [P']; split_ifs
        · exact hev
        · rw [show evalR (-P) x = -evalR P x by simp [evalR], abs_neg]; exact hev
      have hP'_lb : (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ≤
          (|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 := by
        rwa [hP'_abs]
      have hP'_ub : (|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
          (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η)) := by
        rwa [hP'_abs]
      have hv : IsValidP P' (α z0) :=
        ⟨hP'_mem, hP'_prim, hP'_deg, hP'_irr, hP'_lc, x,
          ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hP_irr, hev, α, hfac, hord, hlb, hub⟩,
          hP'_ev, α, hP'_fac, hord, hP'_lb, hP'_ub, rfl⟩
      have hroot_mem : α z0 ∈ (P'.map (Int.castRingHom ℂ)).roots.toFinset := by
        refine Multiset.mem_toFinset.mpr ?_
        rw [roots_eq_of_fac_fin hP'_irr.ne_zero hP'_fac]
        change α z0 ∈ List.ofFn α; exact List.mem_ofFn.mpr ⟨z0, rfl⟩
      have hp_S : (P', α z0) ∈ S :=
        Finset.mem_biUnion.mpr ⟨P', hP'_mem,
          Finset.mem_image.mpr ⟨α z0, Finset.mem_filter.mpr ⟨hroot_mem, hv⟩, rfl⟩⟩
      obtain ⟨_, _, _, _, _, hx_rep, hev_rep, hfac_rep, hord_rep, hlb_rep, hub_rep, hα0_rep⟩ :=
        hp_rep (P', α z0) hp_S
      obtain ⟨_, _, _, hr_half, _, _, _, _⟩ := hp_geom (P', α z0) hp_S
      obtain ⟨hd0_b, hd0_8, hd1_16, _, _, _⟩ :=
        hband_geom hx_ab hP'_mem hP'_prim hP'_deg hP'_irr hP'_ev hP'_fac hord hP'_lb hP'_ub
      obtain ⟨_, hd0_8_rep, hd1_16_rep, _, _, _⟩ :=
        hband_geom hx_rep.1 hP'_mem hP'_prim hP'_deg hP'_irr hev_rep hfac_rep hord_rep hlb_rep hub_rep
      -- Uniqueness of closest root α z1 = αOf (P', α z0) z1
      set β := αOf (P', α z0)
      have hm_eq : (List.ofFn α : Multiset ℂ) = (List.ofFn β : Multiset ℂ) := by
        rw [← roots_eq_of_fac_fin hP'_irr.ne_zero hP'_fac,
            ← roots_eq_of_fac_fin hP'_irr.ne_zero hfac_rep]
      have hα0_eq : β z0 = α z0 := hα0_rep
      have hstrict_α : ∀ j ∈ tail, ‖α z0 - α z1‖ < ‖α z0 - α j‖ := by
        intro j hj
        have h2j : z2 ≤ j := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
        have h01_ub : ‖α z0 - α z1‖ ≤ 2 * ‖(x : ℂ) - α z1‖ := by
          calc ‖α z0 - α z1‖ = ‖((x : ℂ) - α z1) - ((x : ℂ) - α z0)‖ := by congr 1; ring
            _ ≤ ‖(x : ℂ) - α z1‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
            _ ≤ 2 * ‖(x : ℂ) - α z1‖ := by linarith [hord z0 z1 (Fin.mk_le_mk.mpr (by omega))]
        have h0j_lb : ‖(x : ℂ) - α j‖ - ‖(x : ℂ) - α z0‖ ≤ ‖α z0 - α j‖ := by
          have htri : ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := by
            calc ‖(x : ℂ) - α j‖ = ‖((x : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
              _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _
          linarith
        have hpos_z2 : 0 < ‖(x : ℂ) - α z2‖ := by
          by_contra hnp; push Not at hnp
          have h0 : ‖(x : ℂ) - α z2‖ = 0 := le_antisymm hnp (norm_nonneg _)
          have h1 : ‖(x : ℂ) - α z1‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
          have hdisc0 := deg_n_discriminant_k2_lower_bound hn hP'_mem hP'_prim hP'_irr hP'_deg hP'_fac hord
          rw [h1] at hdisc0; norm_num at hdisc0
        linarith [hord z2 j h2j, hord z0 z1 (Fin.mk_le_mk.mpr (by omega))]
      have hstrict_β : ∀ j ∈ tail, ‖β z0 - β z1‖ < ‖β z0 - β j‖ := by
        intro j hj
        have h2j : z2 ≤ j := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
        have h01_ub : ‖β z0 - β z1‖ ≤ 2 * ‖(xOf (P', α z0) : ℂ) - β z1‖ := by
          calc ‖β z0 - β z1‖ = ‖((xOf (P', α z0) : ℂ) - β z1) - ((xOf (P', α z0) : ℂ) - β z0)‖ := by congr 1; ring
            _ ≤ ‖(xOf (P', α z0) : ℂ) - β z1‖ + ‖(xOf (P', α z0) : ℂ) - β z0‖ := norm_sub_le _ _
            _ ≤ 2 * ‖(xOf (P', α z0) : ℂ) - β z1‖ := by linarith [hord_rep z0 z1 (Fin.mk_le_mk.mpr (by omega))]
        have h0j_lb : ‖(xOf (P', α z0) : ℂ) - β j‖ - ‖(xOf (P', α z0) : ℂ) - β z0‖ ≤ ‖β z0 - β j‖ := by
          have htri : ‖(xOf (P', α z0) : ℂ) - β j‖ ≤ ‖(xOf (P', α z0) : ℂ) - β z0‖ + ‖β z0 - β j‖ := by
            calc ‖(xOf (P', α z0) : ℂ) - β j‖ = ‖((xOf (P', α z0) : ℂ) - β z0) + (β z0 - β j)‖ := by congr 1; ring
              _ ≤ ‖(xOf (P', α z0) : ℂ) - β z0‖ + ‖β z0 - β j‖ := norm_add_le _ _
          linarith
        have hpos_z2 : 0 < ‖(xOf (P', α z0) : ℂ) - β z2‖ := by
          by_contra hnp; push Not at hnp
          have h0 : ‖(xOf (P', α z0) : ℂ) - β z2‖ = 0 := le_antisymm hnp (norm_nonneg _)
          have h1 : ‖(xOf (P', α z0) : ℂ) - β z1‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
          have hdisc0 := deg_n_discriminant_k2_lower_bound hn hP'_mem hP'_prim hP'_irr hP'_deg hfac_rep hord_rep
          rw [h1] at hdisc0; norm_num at hdisc0
        linarith [hord_rep z2 j h2j, hord_rep z0 z1 (Fin.mk_le_mk.mpr (by omega))]
      have hsplit_m : ∀ (γ : Fin n → ℂ),
          (List.ofFn γ : Multiset ℂ) = γ z0 ::ₘ γ z1 ::ₘ (tail.val.map γ) := by
        intro γ
        have h1 : (List.ofFn γ : Multiset ℂ) = (Finset.univ : Finset (Fin n)).val.map γ := by
          have hcoe : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
          rw [hcoe, Multiset.map_coe, List.ofFn_eq_map]
        rw [h1]
        have hz0u : z0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        have hz1u : z1 ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr
          ⟨fun h => by have := congr_arg Fin.val h; dsimp [z0, z1] at this; omega, Finset.mem_univ _⟩
        have her : (Finset.univ.erase z0).erase z1 = tail := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, tail, Finset.mem_filter]
          constructor
          · intro ⟨h1', h0'⟩
            have h1v : j.val ≠ 1 := fun h => h1' (Fin.ext (by simpa [z1] using h))
            have h0v : j.val ≠ 0 := fun h => h0' (Fin.ext (by simpa [z0] using h))
            cases hv : j.val with
            | zero => exact absurd hv h0v
            | succ m =>
              cases m with
              | zero => exact absurd hv h1v
              | succ k => exact ⟨trivial, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))⟩
          · intro h2; exact ⟨fun h => by have := congr_arg Fin.val h; dsimp [z1] at this; omega,
              fun h => by have := congr_arg Fin.val h; dsimp [z0] at this; omega⟩
        have hu : (Finset.univ : Finset (Fin n)).val = z0 ::ₘ z1 ::ₘ tail.val := by
          have hval : (Finset.univ : Finset (Fin n)) = insert z0 (insert z1 tail) := by
            rw [← her, Finset.insert_erase hz1u, Finset.insert_erase hz0u]
          rw [hval, Finset.insert_val_of_notMem, Finset.insert_val_of_notMem]
          · rw [← her]; exact Finset.notMem_erase _ _
          · rw [← her, Finset.insert_erase hz1u]; exact Finset.notMem_erase _ _
        rw [hu, Multiset.map_cons, Multiset.map_cons]
      have hm2 : α z1 ::ₘ (tail.val.map α) = β z1 ::ₘ (tail.val.map β) := by
        have h := hm_eq
        rw [hsplit_m α, hsplit_m β, hα0_eq] at h
        exact Multiset.cons_inj_right _ |>.mp h
      have hα1_eq_β1 : α z1 = β z1 := by
        by_contra hne
        have hβ1_in : β z1 ∈ tail.val.map α := by
          have hmem : β z1 ∈ β z1 ::ₘ (tail.val.map β) := Multiset.mem_cons_self _ _
          rw [← hm2, Multiset.mem_cons] at hmem
          exact hmem.resolve_left (Ne.symm hne)
        have hα1_in : α z1 ∈ tail.val.map β := by
          have hmem : α z1 ∈ α z1 ::ₘ (tail.val.map α) := Multiset.mem_cons_self _ _
          rw [hm2, Multiset.mem_cons] at hmem
          exact hmem.resolve_left hne
        obtain ⟨j1, hj1, hj1_eq⟩ := Multiset.mem_map.mp hβ1_in
        obtain ⟨j2, hj2, hj2_eq⟩ := Multiset.mem_map.mp hα1_in
        have hlt1 : ‖α z0 - α z1‖ < ‖α z0 - β z1‖ := by rw [← hj1_eq]; exact hstrict_α j1 hj1
        have hlt2 : ‖β z0 - β z1‖ < ‖β z0 - α z1‖ := by rw [← hj2_eq]; exact hstrict_β j2 hj2
        rw [hα0_eq] at hlt2; linarith
      have hd1_le_2δ : ‖(x : ℂ) - α z1‖ ≤ 2 * δOf (P', α z0) := by
        have htri : ‖(x : ℂ) - α z1‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α z1‖ := by
          calc ‖(x : ℂ) - α z1‖ = ‖((x : ℂ) - α z0) + (α z0 - α z1)‖ := by congr 1; ring
            _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α z1‖ := norm_add_le _ _
        have hδ_eq : ‖α z0 - α z1‖ = δOf (P', α z0) := by
          change ‖α z0 - α z1‖ = ‖β z0 - β z1‖
          rw [hα0_eq, hα1_eq_β1]
        linarith
      have hre : |x - (αOf (P', α z0) z0).re| ≤ rOf (P', α z0) := by
        change |x - (β z0).re| ≤ rOf (P', α z0)
        rw [hα0_eq]
        have h1 : |x - (α z0).re| = |((x : ℂ) - α z0).re| := by simp
        rw [h1]
        calc |((x : ℂ) - α z0).re| ≤ ‖(x : ℂ) - α z0‖ := Complex.abs_re_le_norm _
          _ ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ‖(x : ℂ) - α z1‖ := hd0_b
          _ ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * (2 * δOf (P', α z0)) := by gcongr
          _ = rOf (P', α z0) := by dsimp [rOf]; ring
      refine Set.mem_biUnion hp_S ⟨?_, ?_⟩
      · rw [abs_le] at hre; exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
      · rw [hτ_eq]
        have hre' : |x - (αOf (P', α z0) z0).re| ≤ R0Of (P', α z0) := hre.trans (by
          have hδ_pos := (hp_geom (P', α z0) hp_S).2.1
          have : 0 < R0Of (P', α z0) := by dsimp [R0Of]; positivity
          linarith)
        rw [abs_le] at hre'
        exact ⟨max_le hx_ab.1 (by linarith [hre'.2]), le_min hx_ab.2 (by linarith [hre'.1])⟩
    -- Pointwise multiplicity M = 2 via asymmetric k = 2 resultant bound
    have hE_high_empty : {y ∈ Set.Icc a b | 2 < (S.filter (fun p => y ∈ τ p)).card} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨_, hcard⟩
      let T := S.filter (fun p => y ∈ τ p)
      have hno_diff : ∀ p ∈ T, ∀ q ∈ T, p.1 ≠ q.1 → False := by
        intro p hp q hq hne
        have hpS := (Finset.mem_filter.mp hp).1
        have hqS := (Finset.mem_filter.mp hq).1
        have hyp := (Finset.mem_filter.mp hp).2
        have hyq := (Finset.mem_filter.mp hq).2
        have hstep : ∀ {A B : ℤ[X] × ℂ}, A ∈ S → B ∈ S → A.1 ≠ B.1 →
            y ∈ τ A → y ∈ τ B → δOf A ≤ δOf B → False := by
          intro A B hA hB hAB hyA hyB hδ_le
          obtain ⟨hAm, hAp, hAd, hAi, hAlc, _, _, hfacA, _, _, _, _⟩ := hp_rep A hA
          obtain ⟨hBm, hBp, hBd, hBi, hBlc, _, _, hfacB, _, _, _, _⟩ := hp_rep B hB
          obtain ⟨_, hδA_pos, _, hAr_half, _, _, hAim, _⟩ := hp_geom A hA
          obtain ⟨hΛB_pos, hδB_pos, _, hBr_half, hB12, hBsep4, hBim, hB_Λδ⟩ := hp_geom B hB
          have hR0A_pos : 0 < R0Of A := by dsimp [R0Of]; positivity
          have hR0B_pos : 0 < R0Of B := by dsimp [R0Of]; positivity
          have hyA_re : |y - (αOf A z0).re| ≤ R0Of A := by
            rw [hτ_eq] at hyA; rw [abs_le]
            exact ⟨by linarith [(le_max_right _ _).trans hyA.1], by linarith [hyA.2.trans (min_le_right _ _)]⟩
          have hyB_re : |y - (αOf B z0).re| ≤ R0Of B := by
            rw [hτ_eq] at hyB; rw [abs_le]
            exact ⟨by linarith [(le_max_right _ _).trans hyB.1], by linarith [hyB.2.trans (min_le_right _ _)]⟩
          have hdistA : ‖(y : ℂ) - αOf A z0‖ ≤ 2 * R0Of A := by
            have hre : |((y : ℂ) - αOf A z0).re| ≤ R0Of A := by simpa using hyA_re
            have hi : |((y : ℂ) - αOf A z0).im| ≤ R0Of A := by simpa [abs_neg] using hAim.trans (by linarith)
            exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
          have hdistB : ‖(y : ℂ) - αOf B z0‖ ≤ 2 * R0Of B := by
            have hre : |((y : ℂ) - αOf B z0).re| ≤ R0Of B := by simpa using hyB_re
            have hi : |((y : ℂ) - αOf B z0).im| ≤ R0Of B := by simpa [abs_neg] using hBim.trans (by linarith)
            exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
          have h00 : ‖αOf A z0 - αOf B z0‖ ≤ 4 * s * δOf B := by
            have htri : ‖αOf A z0 - αOf B z0‖ ≤ ‖(y : ℂ) - αOf B z0‖ + ‖(y : ℂ) - αOf A z0‖ := by
              calc ‖αOf A z0 - αOf B z0‖ = ‖((y : ℂ) - αOf B z0) - ((y : ℂ) - αOf A z0)‖ := by congr 1; ring
                _ ≤ ‖(y : ℂ) - αOf B z0‖ + ‖(y : ℂ) - αOf A z0‖ := norm_sub_le _ _
            have hR0_le : R0Of A ≤ R0Of B := by dsimp [R0Of]; gcongr
            dsimp [R0Of] at hR0_le hdistB ⊢; linarith
          have hnot_assoc : ¬ Associated A.1 B.1 := not_associated_of_ne_of_pos_leadingCoeff hAlc hBlc hAB
          have hcard : tail.card = n - 2 := card_filter_ge_fin
          let B0 : ℝ := 8 * (2 : ℝ) ^ (n - 2) * s * ΛOf B * (δOf B) ^ 2
          let B1 : ℝ := 6 * (2 : ℝ) ^ (n - 2) * ΛOf B * (δOf B) ^ 2
          have hB_ev0 : ‖Polynomial.eval (αOf A z0) (B.1.map (Int.castRingHom ℂ))‖ ≤ B0 := by
            have hα0_β1 : ‖αOf A z0 - αOf B z1‖ ≤ 2 * δOf B := by
              have htri : ‖αOf A z0 - αOf B z1‖ ≤ ‖αOf A z0 - αOf B z0‖ + δOf B := by
                calc ‖αOf A z0 - αOf B z1‖ = ‖(αOf A z0 - αOf B z0) + (αOf B z0 - αOf B z1)‖ := by congr 1; ring
                  _ ≤ ‖αOf A z0 - αOf B z0‖ + ‖αOf B z0 - αOf B z1‖ := norm_add_le _ _
              have h4s : 4 * s * δOf B ≤ δOf B := by dsimp [s]; nlinarith [hs_thr]
              linarith
            have hprod_t : ∏ j ∈ tail, ‖αOf A z0 - αOf B j‖ ≤
                (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖ := by
              calc ∏ j ∈ tail, ‖αOf A z0 - αOf B j‖
                  ≤ ∏ j ∈ tail, (2 * ‖αOf B z0 - αOf B j‖) := by
                    gcongr with j hj
                    have h12 := hB12 j hj
                    have htri : ‖αOf A z0 - αOf B j‖ ≤ ‖αOf A z0 - αOf B z0‖ + ‖αOf B z0 - αOf B j‖ := by
                      calc ‖αOf A z0 - αOf B j‖ = ‖(αOf A z0 - αOf B z0) + (αOf B z0 - αOf B j)‖ := by congr 1; ring
                        _ ≤ ‖αOf A z0 - αOf B z0‖ + ‖αOf B z0 - αOf B j‖ := norm_add_le _ _
                    dsimp [R0Of] at h12; linarith
                _ = (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖ := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
            rw [hfacB, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_prod]
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.norm_intCast]
            rw [norm_prod_fin_split_two hn]
            calc |(B.1.leadingCoeff : ℝ)| * (‖αOf A z0 - αOf B z0‖ *
                  (‖αOf A z0 - αOf B z1‖ * ∏ j ∈ tail, ‖αOf A z0 - αOf B j‖))
                ≤ |(B.1.leadingCoeff : ℝ)| * ((4 * s * δOf B) *
                  ((2 * δOf B) * ((2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖))) := by gcongr
              _ = B0 := by dsimp [B0, ΛOf]; ring
          have hB_ev1 : ‖Polynomial.eval (αOf A z1) (B.1.map (Int.castRingHom ℂ))‖ ≤ B1 := by
            have hα1_β0 : ‖αOf A z1 - αOf B z0‖ ≤ 2 * δOf B := by
              have htri : ‖αOf A z1 - αOf B z0‖ ≤ δOf A + ‖αOf A z0 - αOf B z0‖ := by
                calc ‖αOf A z1 - αOf B z0‖ = ‖(αOf A z1 - αOf A z0) + (αOf A z0 - αOf B z0)‖ := by congr 1; ring
                  _ ≤ ‖αOf A z1 - αOf A z0‖ + ‖αOf A z0 - αOf B z0‖ := norm_add_le _ _
                  _ = δOf A + ‖αOf A z0 - αOf B z0‖ := by dsimp [δOf]; rw [norm_sub_rev]
              have h4s : 4 * s * δOf B ≤ δOf B := by dsimp [s]; nlinarith [hs_thr]
              linarith
            have hα1_β1 : ‖αOf A z1 - αOf B z1‖ ≤ 3 * δOf B := by
              have htri : ‖αOf A z1 - αOf B z1‖ ≤ ‖αOf A z1 - αOf B z0‖ + δOf B := by
                calc ‖αOf A z1 - αOf B z1‖ = ‖(αOf A z1 - αOf B z0) + (αOf B z0 - αOf B z1)‖ := by congr 1; ring
                  _ ≤ ‖αOf A z1 - αOf B z0‖ + ‖αOf B z0 - αOf B z1‖ := norm_add_le _ _
              linarith
            have hprod_t : ∏ j ∈ tail, ‖αOf A z1 - αOf B j‖ ≤
                (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖ := by
              calc ∏ j ∈ tail, ‖αOf A z1 - αOf B j‖
                  ≤ ∏ j ∈ tail, (2 * ‖αOf B z0 - αOf B j‖) := by
                    gcongr with j hj
                    have h4 := hBsep4 j hj
                    have htri : ‖αOf A z1 - αOf B j‖ ≤ ‖αOf A z1 - αOf B z0‖ + ‖αOf B z0 - αOf B j‖ := by
                      calc ‖αOf A z1 - αOf B j‖ = ‖(αOf A z1 - αOf B z0) + (αOf B z0 - αOf B j)‖ := by congr 1; ring
                        _ ≤ ‖αOf A z1 - αOf B z0‖ + ‖αOf B z0 - αOf B j‖ := norm_add_le _ _
                    linarith
                _ = (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖ := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
            rw [hfacB, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_prod]
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.norm_intCast]
            rw [norm_prod_fin_split_two hn]
            calc |(B.1.leadingCoeff : ℝ)| * (‖αOf A z1 - αOf B z0‖ *
                  (‖αOf A z1 - αOf B z1‖ * ∏ j ∈ tail, ‖αOf A z1 - αOf B j‖))
                ≤ |(B.1.leadingCoeff : ℝ)| * ((2 * δOf B) *
                  ((3 * δOf B) * ((2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖))) := by gcongr
              _ = B1 := by dsimp [B1, ΛOf]; ring
          let Bfn : Fin n → ℝ := fun i => if i = z0 then B0 else B1
          have hB_ev : ∀ i : Fin n, i.val < 2 →
              ‖Polynomial.eval (αOf A i) (B.1.map (Int.castRingHom ℂ))‖ ≤ Bfn i := by
            intro i hi
            have hi01 : i = z0 ∨ i = z1 := by
              have : i.val = 0 ∨ i.val = 1 := by omega
              rcases this with h0 | h1
              · exact Or.inl (Fin.ext (by simpa [z0] using h0))
              · exact Or.inr (Fin.ext (by simpa [z1] using h1))
            rcases hi01 with rfl | rfl
            · simpa [Bfn] using hB_ev0
            · have hne01 : z1 ≠ z0 := fun h => by have := congr_arg Fin.val h; dsimp [z0, z1] at this; omega
              simpa [Bfn, hne01] using hB_ev1
          have hres := (deg_n_resultant_upper_bound hn (k := 2) (by omega) (by omega)
            hAm hBm hAp hBp hAi hBi hAd hBd hnot_assoc hfacA hfacB
            (B := Bfn) (fun i _ => by dsimp [Bfn, B0, B1]; split_ifs <;> positivity) hB_ev).2.2
          have hprod_B : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 2), Bfn i = B0 * B1 := by
            have heq : Finset.univ.filter (fun i : Fin n => i.val < 2) = {z0, z1} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro h; have : i.val = 0 ∨ i.val = 1 := by omega
                rcases this with h0 | h1
                · exact Or.inl (Fin.ext (by simpa [z0] using h0))
                · exact Or.inr (Fin.ext (by simpa [z1] using h1))
              · rintro (rfl | rfl) <;> dsimp [z0, z1] <;> omega
            have hne01 : z0 ≠ z1 := fun h => by have := congr_arg Fin.val h; dsimp [z0, z1] at this; omega
            rw [heq, Finset.prod_pair hne01]
            simp [Bfn, hne01.symm]
          rw [hprod_B] at hres
          have hpow_cancel : (Q : ℝ) ^ (2 * n - 2) * s * ((Q : ℝ) ^ (-((n - 1 : ℝ) - η))) ^ 2 =
              (Q : ℝ) ^ (-(η)) := by
            dsimp [s]
            rw [show (Q : ℝ) ^ (2 * n - 2) = (Q : ℝ) ^ ((2 * n - 2 : ℕ) : ℝ) from (Real.rpow_natCast _ _).symm,
                ← Real.rpow_add hQ_pos,
                ← Real.rpow_natCast ((Q : ℝ) ^ _) 2, ← Real.rpow_mul hQ_pos.le,
                ← Real.rpow_add hQ_pos]
            congr 1
            have h22 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [h22]; push_cast; ring
          have hcontra : (1 : ℝ) ≤ K_res * (Q : ℝ) ^ (-(η)) := by
            calc (1 : ℝ)
                ≤ (2 : ℝ) ^ (n * (n - 2)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 2) * (B0 * B1) := hres
              _ = (2 : ℝ) ^ (n * (n - 2)) * (n + 1 : ℝ) ^ (2 * n - 2) *
                  (48 * (2 : ℝ) ^ (2 * (n - 2))) * ((Q : ℝ) ^ (2 * n - 2) * s) * (ΛOf B * (δOf B) ^ 2) ^ 2 := by
                    dsimp [B0, B1]; rw [mul_pow, show (2 : ℝ) ^ (2 * (n - 2)) = ((2 : ℝ) ^ (n - 2)) ^ 2 by
                      rw [← pow_mul, mul_comm]]; ring
              _ ≤ (2 : ℝ) ^ (n * (n - 2)) * (n + 1 : ℝ) ^ (2 * n - 2) *
                  (48 * (2 : ℝ) ^ (2 * (n - 2))) * ((Q : ℝ) ^ (2 * n - 2) * s) *
                  (4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - η))) ^ 2 := by gcongr
              _ = K_res * ((Q : ℝ) ^ (2 * n - 2) * s * ((Q : ℝ) ^ (-((n - 1 : ℝ) - η))) ^ 2) := by
                    dsimp [K_res]; rw [mul_pow]; ring
              _ = K_res * (Q : ℝ) ^ (-(η)) := by rw [hpow_cancel]
          linarith [hres_thr]
        rcases le_total (δOf p) (δOf q) with hle | hle
        · exact hstep hpS hqS hne hyp hyq hle
        · exact hstep hqS hpS hne.symm hyq hyp hle
      have hcard_le2 : T.card ≤ 2 :=
        card_filter_le_two_of_pairwise_tail hn T Prod.fst Prod.snd αOf R0Of hno_diff
          (fun p hp q hq hpq heq => by
            have hpeq : p.1 = q.1 := by
              by_contra hne; exact hno_diff p hp q hq hne
            exact hpq (Prod.ext hpeq heq))
          (fun p hp => ⟨z0, (hp_rep p (Finset.mem_filter.mp hp).1).2.2.2.2.2.2.2.2.2.2.2⟩)
          (fun p hp q hq => by
            have hpS := (Finset.mem_filter.mp hp).1
            have hqS := (Finset.mem_filter.mp hq).1
            have heqP : p.1 = q.1 := by
              by_contra hne; exact hno_diff p hp q hq hne
            have hfp := (hp_rep p hpS).2.2.2.2.2.2.2.1
            have hfq := (hp_rep q hqS).2.2.2.2.2.2.2.1
            have hp_ne := (hp_rep p hpS).2.2.2.1.ne_zero
            rw [← roots_eq_of_fac_fin hp_ne hfp, ← roots_eq_of_fac_fin hp_ne (heqP ▸ hfq)])
          (fun p hp => (hp_rep p (Finset.mem_filter.mp hp).1).2.2.2.2.2.2.2.2.2.2.2)
          (fun p hp j hj => by
            have hpS := (Finset.mem_filter.mp hp).1
            rw [← (hp_rep p hpS).2.2.2.2.2.2.2.2.2.2.2]
            exact (hp_geom p hpS).2.2.2.2.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
          (fun p hp q hq => by
            have hpS := (Finset.mem_filter.mp hp).1
            have hqS := (Finset.mem_filter.mp hq).1
            have hyp := (Finset.mem_filter.mp hp).2
            have hyq := (Finset.mem_filter.mp hq).2
            have hr_p := (hp_geom p hpS).2.2.2.1
            have hr_q := (hp_geom q hqS).2.2.2.1
            have him_p := (hp_geom p hpS).2.2.2.2.2.2.1
            have him_q := (hp_geom q hqS).2.2.2.2.2.2.1
            have hR0p_pos : 0 < R0Of p := mul_pos hs_pos (hp_geom p hpS).2.1
            have hR0q_pos : 0 < R0Of q := mul_pos hs_pos (hp_geom q hqS).2.1
            have hre_p : |y - (αOf p z0).re| ≤ R0Of p := by
              rw [hτ_eq] at hyp; rw [abs_le]
              exact ⟨by linarith [(le_max_right _ _).trans hyp.1], by linarith [hyp.2.trans (min_le_right _ _)]⟩
            have hre_q : |y - (αOf q z0).re| ≤ R0Of q := by
              rw [hτ_eq] at hyq; rw [abs_le]
              exact ⟨by linarith [(le_max_right _ _).trans hyq.1], by linarith [hyq.2.trans (min_le_right _ _)]⟩
            have hd_p : ‖(y : ℂ) - p.2‖ ≤ 2 * R0Of p := by
              rw [← (hp_rep p hpS).2.2.2.2.2.2.2.2.2.2.2]
              exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
                have h1 : |((y : ℂ) - αOf p z0).re| ≤ R0Of p := by simpa using hre_p
                have h2 : |((y : ℂ) - αOf p z0).im| ≤ R0Of p := by simpa [abs_neg] using him_p.trans (by linarith)
                linarith)
            have hd_q : ‖(y : ℂ) - q.2‖ ≤ 2 * R0Of q := by
              rw [← (hp_rep q hqS).2.2.2.2.2.2.2.2.2.2.2]
              exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
                have h1 : |((y : ℂ) - αOf q z0).re| ≤ R0Of q := by simpa using hre_q
                have h2 : |((y : ℂ) - αOf q z0).im| ≤ R0Of q := by simpa [abs_neg] using him_q.trans (by linarith)
                linarith)
            calc ‖p.2 - q.2‖ = ‖((y : ℂ) - q.2) - ((y : ℂ) - p.2)‖ := by congr 1; ring
              _ ≤ ‖(y : ℂ) - q.2‖ + ‖(y : ℂ) - p.2‖ := norm_sub_le _ _
              _ ≤ 2 * R0Of p + 2 * R0Of q := by linarith)
      exact not_lt_of_ge hcard_le2 hcard
    -- Apply measure_union_intervals_by_pointwise_mult with M = 2
    let ρ : ℝ := 2 * C_ratio * (Q : ℝ) ^ (-(1 - δ₀ - 4 * η))
    have hρ_nn : 0 ≤ ρ := by positivity
    have hτ_len_ge : ∀ p ∈ S, ENNReal.ofReal (R0Of p / 2) ≤ volume (τ p) := by
      intro p hp
      obtain ⟨hPm, hPp, hPd, hPi, _, hxT, hev, hfac, hord, hlb, hub, _⟩ := hp_rep p hp
      obtain ⟨_, hδ_pos, _, hr_half, _, _, _, _⟩ := hp_geom p hp
      obtain ⟨hd0_b, hd0_8, _, _, _, hd1_ub⟩ :=
        hband_geom hxT.1 hPm hPp hPd hPi hev hfac hord hlb hub
      have hd1_2δ : ‖(xOf p : ℂ) - αOf p z1‖ ≤ 2 * δOf p := by
        have htri : ‖(xOf p : ℂ) - αOf p z1‖ ≤ ‖(xOf p : ℂ) - αOf p z0‖ + δOf p := by
          calc ‖(xOf p : ℂ) - αOf p z1‖ = ‖((xOf p : ℂ) - αOf p z0) + (αOf p z0 - αOf p z1)‖ := by congr 1; ring
            _ ≤ ‖(xOf p : ℂ) - αOf p z0‖ + ‖αOf p z0 - αOf p z1‖ := norm_add_le _ _
        linarith
      have hδ_2d1 : δOf p ≤ 2 * ‖(xOf p : ℂ) - αOf p z1‖ := by
        have htri : δOf p ≤ ‖(xOf p : ℂ) - αOf p z1‖ + ‖(xOf p : ℂ) - αOf p z0‖ := by
          calc ‖αOf p z0 - αOf p z1‖ = ‖((xOf p : ℂ) - αOf p z1) - ((xOf p : ℂ) - αOf p z0)‖ := by congr 1; ring
            _ ≤ ‖(xOf p : ℂ) - αOf p z1‖ + ‖(xOf p : ℂ) - αOf p z0‖ := norm_sub_le _ _
        linarith
      have hre : |xOf p - (αOf p z0).re| ≤ R0Of p / 2 := by
        have h1 : |xOf p - (αOf p z0).re| = |((xOf p : ℂ) - αOf p z0).re| := by simp
        rw [h1]
        have hle_r : ‖(xOf p : ℂ) - αOf p z0‖ ≤ rOf p := by
          calc ‖(xOf p : ℂ) - αOf p z0‖
              ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * ‖(xOf p : ℂ) - αOf p z1‖ := hd0_b
            _ ≤ Cε * (Q : ℝ) ^ (-((1 - δ₀ - η))) * (2 * δOf p) := by gcongr
            _ = rOf p := by dsimp [rOf]; ring
        exact (Complex.abs_re_le_norm _).trans (hle_r.trans hr_half)
      have hR0_ba : R0Of p ≤ (b - a) / 2 := by
        have hs_le1 : s ≤ 1 := by dsimp [s]; linarith [hs_thr]
        calc R0Of p = s * δOf p := rfl
          _ ≤ 1 * (2 * ‖(xOf p : ℂ) - αOf p z1‖) := by gcongr
          _ ≤ 2 * (C_d1 * (Q : ℝ) ^ (-(1 : ℝ))) := by linarith
          _ ≤ (b - a) / 2 := by linarith [hba_thr]
      have hlen : R0Of p / 2 ≤ rightOf p - leftOf p := by
        have hmin_ge : ∀ a' b' x' c' R' : ℝ, a' ≤ x' → x' ≤ b' → |x' - c'| ≤ R' / 2 →
            0 ≤ R' → R' ≤ (b' - a') / 2 → R' / 2 ≤ min b' (c' + R') - max a' (c' - R') := by
          intro a' b' x' c' R' hx1 hx2 hre' hR_nn hR_ba
          rw [abs_le] at hre'
          by_cases hL : a' ≤ c' - R'
          · by_cases hR : c' + R' ≤ b'
            · rw [max_eq_right hL, min_eq_right hR]; linarith
            · rw [max_eq_right hL, min_eq_left (le_of_not_ge hR)]; linarith
          · by_cases hR : c' + R' ≤ b'
            · rw [max_eq_left (le_of_not_ge hL), min_eq_right hR]; linarith
            · rw [max_eq_left (le_of_not_ge hL), min_eq_left (le_of_not_ge hR)]; linarith
        exact hmin_ge a b (xOf p) (αOf p z0).re (R0Of p) hxT.1.1 hxT.1.2 hre
          (mul_pos hs_pos hδ_pos).le hR0_ba
      rw [hτ_eq, Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal hlen
    have hROf_nn : ∀ p ∈ S, 0 ≤ ROf p := by
      intro p hp; have hlen := hτ_len_ge p hp; rw [hτ_eq, Real.volume_Icc] at hlen; dsimp [ROf]
      have hpos : 0 < R0Of p / 2 := by have := mul_pos hs_pos (hp_geom p hp).2.1; linarith
      by_contra hlt; push Not at hlt
      have hzero : ENNReal.ofReal (rightOf p - leftOf p) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
      rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlen; linarith
    have hdens : ∀ p ∈ S, volume (σ p) ≤ ENNReal.ofReal ρ * volume (τ p) := by
      intro p hp
      have hratio := (hp_geom p hp).2.2.1
      have hσ_le : volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) :=
        (measure_mono Set.inter_subset_left).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
      calc volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) := hσ_le
        _ ≤ ENNReal.ofReal (ρ * (R0Of p / 2)) := ENNReal.ofReal_le_ofReal (by dsimp [ρ, C_ratio]; linarith)
        _ = ENNReal.ofReal ρ * ENNReal.ofReal (R0Of p / 2) := ENNReal.ofReal_mul hρ_nn
        _ ≤ ENNReal.ofReal ρ * volume (τ p) := mul_le_mul_right (hτ_len_ge p hp) _
    have hvit := measure_union_intervals_by_pointwise_mult S 2 hab.le hρ_nn hROf_nn
      (fun _ _ => Set.inter_subset_right)
      (fun p _ => by
        show τ p ⊆ Set.Icc a b
        rw [hτ_eq]; intro y hy; exact ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩)
      hdens
    calc volume Target
        ≤ volume (⋃ p ∈ S, σ p) := measure_mono hTarget_sub
      _ ≤ ENNReal.ofReal (2 * (b - a) * (2 : ℝ) * ρ) + 6 * volume {y ∈ Set.Icc a b | 2 < (S.filter (fun p => y ∈ τ p)).card} := hvit
      _ = ENNReal.ofReal (2 * (b - a) * (2 : ℝ) * ρ) := by rw [hE_high_empty, measure_empty, mul_zero, add_zero]
      _ = ENNReal.ofReal (C' * (Q : ℝ) ^ (-(1 - δ₀ - 4 * η))) := by congr 1; dsimp [C', ρ]; ring
  · refine ⟨1, 1, by norm_num, fun Q _ => ?_⟩
    by_cases heq : a = b
    · subst heq
      calc volume {x ∈ Set.Icc a a | _} ≤ volume (Set.Icc a a) := measure_mono (fun _ hx => hx.1)
        _ = volume ({a} : Set ℝ) := by rw [Set.Icc_self]
        _ = 0 := Real.volume_singleton
        _ ≤ _ := bot_le
    · have hlt : b < a := lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm heq)
      have : Set.Icc a b = ∅ := Set.Icc_eq_empty_of_lt hlt
      calc volume {x ∈ Set.Icc a b | _} ≤ volume (Set.Icc a b) := measure_mono (fun _ hx => hx.1)
        _ = 0 := by rw [this, measure_empty]
        _ ≤ _ := bot_le



/-- Slackened non-degenerate bound for all `n ≥ 3` and `0 < δ₀ < 1 / 20`, adapted from
`SprindzukNondeg.measure_prim_irred_nondeg_all_n_pow` with `ε₁ = 1 / 4`, `δ = 1 / 4`. -/
private theorem measure_deg_n_nondeg_slack_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε m₀ δ₀ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (_hab : a < b) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hm₀ : 0 < m₀) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 20) :
    ∃ (δ₁ C₁ : ℝ) (Q₁ : ℕ), 0 < δ₁ ∧ 0 < C₁ ∧ ∀ Q : ℕ, Q₁ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧ |derivR P x| < m₀ ∧
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀ + 1 / 4)} ≤
        ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ₁)) := by
  let δ : ℝ := 1 / 4
  have hδ_pos : 0 < δ := by norm_num [δ]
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
  let good (P : ℤ[X]) (x : ℝ) : Prop :=
    P ∈ (boundedPolys n Q).erase 0 ∧
    P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧ |derivR P x| < m₀ ∧
    ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
      ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀ + 1 / 4)
  let key (P : ℤ[X]) : Fin (n - 2) → ℤ := fun i => P.coeff (n - i.val)
  let B_all : Finset (Fin (n - 2) → ℤ) :=
    Fintype.piFinset fun _ : Fin (n - 2) => Finset.Icc (-(Q : ℤ)) (Q : ℤ)
  have hkey_mem : ∀ P ∈ (boundedPolys n Q).erase 0, key P ∈ B_all := by
    intro P hP
    have hH : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hle : (P.coeff (n - i.val)).natAbs ≤ Q := (polyHeight_le_iff P Q).mp hH (n - i.val)
    dsimp [key]; omega
  let E_coll : Set ℝ := {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
    ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0, |evalR D y| ≤ C₀ * L ∧ |derivR D y| < M₀}
  let hits (j : Fin M) (k : Fin (n - 2) → ℤ) : Finset ℤ[X] := by
    classical
    exact ((boundedPolys n Q).erase 0).filter
      (fun P => key P = k ∧ ∃ x ∈ I j ∩ Set.Icc a b, good P x)
  let singleSet (j : Fin M) (k : Fin (n - 2) → ℤ) : Set ℝ := by
    classical
    exact if h : (hits j k).card = 1 then
      let P := (Finset.card_eq_one.mp h).choose
      {x ∈ I j ∩ Set.Icc a b |
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))}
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
      obtain ⟨_, _, _, _, _, _, α₁, hα₁, hdist⟩ := hP_good
      refine ⟨⟨hx_j, hx_ab⟩, α₁, hP_eq ▸ hα₁, ?_⟩
      simpa [add_assoc] using hdist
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
        have hpow_le : (Q : ℝ) ^ (-(n : ℝ) + δ₀) ≤ L := by
          dsimp [L]
          exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
            have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            dsimp [δ]; linarith)
        calc |evalR (P - R) x|
            ≤ 2 * (Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) + (m₀ + (n : ℝ) ^ 3 * (Q : ℝ) * L) * L) := h1
          _ ≤ 2 * (Cε * L + (m₀ + m₀ / 2) * L) := by gcongr
          _ = C₀ * L := by dsimp [C₀]; ring
      · have h2 := (hD_bnd x hx_j).2
        dsimp [M₀]; linarith
  have hE_coll_vol : volume E_coll ≤ ENNReal.ofReal (C' * (Q : ℝ) ^ (-δ₁)) := hQ₂ Q hQ_2
  have hsingle_vol : ∀ j : Fin M, ∀ k ∈ B_all,
      volume (singleSet j k) ≤ ENNReal.ofReal ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))) := by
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
            ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))} ⊆
          ⋃ α₁ ∈ Rset,
            {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))} := by
        intro x ⟨_, α₁, hα₁, hdist⟩
        have hmem : α₁ ∈ Rset := Multiset.mem_toFinset.mpr <|
          (Polynomial.mem_roots hPc_ne).mpr <| by
            simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using hα₁
        exact Set.mem_biUnion hmem hdist
      calc volume {x ∈ I j ∩ Set.Icc a b |
              ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
                ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))}
          ≤ volume (⋃ α₁ ∈ Rset,
              {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))}) :=
            measure_mono hsubS
        _ ≤ ∑ α₁ ∈ Rset, volume
              {x : ℝ | ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _α₁ ∈ Rset, ENNReal.ofReal ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))) :=
            Finset.sum_le_sum fun _ _ => volume_nondeg_ball_le (by omega) hQ_ge1 hCε
        _ = (Rset.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))) := by
            simp
        _ = ENNReal.ofReal ((Rset.card : ℝ) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4)))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))) := by
            apply ENNReal.ofReal_le_ofReal
            calc (Rset.card : ℝ) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4)))
                ≤ (n : ℝ) * ((2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))) := by gcongr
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
    have hrpow_le : (Q : ℝ) ^ (1 + δ) * (Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4)) ≤
        (Q : ℝ) ^ (-δ₁) := by
      rw [← Real.rpow_natCast (Q : ℝ) (n - 2), ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
      apply Real.rpow_le_rpow_of_exponent_le hQ_ge1R
      rw [Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast; dsimp [δ, δ₁]; linarith
    calc volume (⋃ j : Fin M, ⋃ k ∈ B_all, singleSet j k)
        ≤ ∑ j : Fin M, ∑ k ∈ B_all, volume (singleSet j k) :=
          (measure_iUnion_fintype_le _ _).trans <|
            Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ _j : Fin M, ∑ _k ∈ B_all,
            ENNReal.ofReal ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k hk => hsingle_vol j k hk
      _ = ENNReal.ofReal (((M : ℝ) * (B_all.card : ℝ)) *
            ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4)))) := by
          simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (Csing * (Q : ℝ) ^ (-δ₁)) := by
          apply ENNReal.ofReal_le_ofReal
          calc ((M : ℝ) * (B_all.card : ℝ)) *
                ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4)))
              ≤ ((2 * (Q : ℝ) ^ (1 + δ)) * ((3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2))) *
                  ((n : ℝ) * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))) := by gcongr
            _ = Csing * ((Q : ℝ) ^ (1 + δ) * (Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-(n : ℝ) + (δ₀ + 1 / 4))) := by
                dsimp [Csing]; ring
            _ ≤ Csing * (Q : ℝ) ^ (-δ₁) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  calc volume {x ∈ Set.Icc a b | ∃ P, good P x}
      ≤ volume (E_coll ∪ ⋃ j : Fin M, ⋃ k ∈ B_all, singleSet j k) := measure_mono hsub
    _ ≤ volume E_coll + volume (⋃ j : Fin M, ⋃ k ∈ B_all, singleSet j k) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C' * (Q : ℝ) ^ (-δ₁)) + ENNReal.ofReal (Csing * (Q : ℝ) ^ (-δ₁)) :=
        add_le_add hE_coll_vol hsing_total
    _ = ENNReal.ofReal (C₁ * (Q : ℝ) ^ (-δ₁)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C₁]; ring

set_option maxHeartbeats 800000 in
/-- Moderate and intermediate band bound (`2 ≤ k < n`): given a power-law bound on degree-`k`
polynomials of height `≤ 2Q` with `|evalR D y| ≤ 2^(n+3) * Q^(-k + δ_lo)` and `|derivR D y| < 1`,
bounds the set of `x ∈ [a, b]` admitting a primitive irreducible degree-`n` polynomial `P` with
`5 * d₀ < d₁`, `lam < Q^(-1/4)`, and `Q^(-k + δ_hi) ≤ lam * Δ₁`. -/
private theorem measure_deg_n_band_slack_pow (n k : ℕ) (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hkn : k < n)
    {a b Cε δ₀ δ_lo δ_hi γ_k C_k : ℝ} {Q_k : ℕ}
    (_ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (_hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (_hδ₀ : 0 < δ₀) (hδ₀_lo : δ₀ < δ_lo) (hδ_lo_hi : δ_lo < δ_hi)
    (hγk_pos : 0 < γ_k) (hCk_pos : 0 < C_k)
    (hQ_k : ∀ Q : ℕ, Q_k ≤ Q →
      volume {y ∈ Set.Icc a b | ∃ D ∈ (boundedPolys k (2 * Q)).erase 0,
        |evalR D y| ≤ (2 : ℝ) ^ (n + 3) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) ∧ |derivR D y| < 1} ≤
        ENNReal.ofReal (C_k * (Q : ℝ) ^ (-γ_k))) :
    ∃ (γ' C' : ℝ) (Q₀ : ℕ), 0 < γ' ∧ 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          5 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ < ‖(x : ℂ) - α ⟨1, by omega⟩‖ ∧
          |(P.leadingCoeff : ℝ)| *
            ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ <
            (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          (Q : ℝ) ^ (-(k : ℝ) + δ_hi) ≤
            (|(P.leadingCoeff : ℝ)| *
              ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖) *
              ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-γ')) := by
  classical
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hgap_lo : 0 < δ_lo - δ₀ := sub_pos.mpr hδ₀_lo
  have hgap_hi : 0 < δ_hi - δ_lo := sub_pos.mpr hδ_lo_hi
  let γ' : ℝ := min (δ_lo - δ₀) γ_k
  have hγ'_pos : 0 < γ' := lt_min hgap_lo hγk_pos
  let C_main : ℝ := 32 * (b - a) * (n : ℝ) * (3 : ℝ) ^ (n - k) * (2 : ℝ) ^ n * Cε
  let C' : ℝ := C_main + 6 * C_k
  have hC'_pos : 0 < C' := by positivity
  let Q₀ : ℕ := max 4 <| max Q_k <|
    max (Nat.ceil (((5 / 4 : ℝ) ^ (n - 1)) ^ (4 : ℝ)) + 2) <|
    max (Nat.ceil ((2 : ℝ) ^ (1 / (δ_hi - δ_lo))) + 2) <|
    max (Nat.ceil ((2 / (b - a)) ^ (1 / (δ_hi - δ_lo))) + 2) <|
    max (Nat.ceil ((8 * (2 : ℝ) ^ n * Cε) ^ (1 / (δ_lo - δ₀))) + 2) <|
    Nat.ceil ((6 * (n : ℝ) * (2 : ℝ) ^ (n - 1)) ^ (4 : ℝ)) + 2
  refine ⟨γ', C', Q₀, hγ'_pos, hC'_pos, fun Q hQ => ?_⟩
  have hQ_ge4 : 4 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_k' : Q_k ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQ_d1 : Nat.ceil (((5 / 4 : ℝ) ^ (n - 1)) ^ (4 : ℝ)) + 2 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hQ_gap1 : Nat.ceil ((2 : ℝ) ^ (1 / (δ_hi - δ_lo))) + 2 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hQ)))
  have hQ_ba : Nat.ceil ((2 / (b - a)) ^ (1 / (δ_hi - δ_lo))) + 2 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))))
  have hQ_ratio : Nat.ceil ((8 * (2 : ℝ) ^ n * Cε) ^ (1 / (δ_lo - δ₀))) + 2 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))))
  have hQ_deriv : Nat.ceil ((6 * (n : ℝ) * (2 : ℝ) ^ (n - 1)) ^ (4 : ℝ)) + 2 ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hthr_d1 : (Q : ℝ) ^ (-(1 / 4 : ℝ)) < (4 / 5 : ℝ) ^ (n - 1) := by
    have h1 := rpow_thr_lt hQ_pos (by positivity : (0 : ℝ) < (5 / 4 : ℝ) ^ (n - 1))
      (by norm_num : (0 : ℝ) < 1 / 4) (by simpa [one_div_one_div] using hQ_d1)
    have hpos : (0 : ℝ) < (4 / 5 : ℝ) ^ (n - 1) := by positivity
    have hmul := mul_lt_mul_of_pos_left h1 hpos
    have hcancel : (4 / 5 : ℝ) ^ (n - 1) * (5 / 4 : ℝ) ^ (n - 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
    exact hmul
  have hthr_gap1 : (2 : ℝ) * (Q : ℝ) ^ (-(δ_hi - δ_lo)) ≤ 1 :=
    rpow_thr_le hQ_pos (by norm_num) hgap_hi hQ_gap1
  have hthr_ba : (2 / (b - a)) * (Q : ℝ) ^ (-(δ_hi - δ_lo)) ≤ 1 :=
    rpow_thr_le hQ_pos (by positivity) hgap_hi hQ_ba
  have hthr_ratio : 8 * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(δ_lo - δ₀)) ≤ 1 :=
    rpow_thr_le hQ_pos (by positivity) hgap_lo hQ_ratio
  have hthr_deriv : 3 * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 2 := by
    have h1 := rpow_thr_lt hQ_pos (by positivity : (0 : ℝ) < 6 * (n : ℝ) * (2 : ℝ) ^ (n - 1))
      (by norm_num : (0 : ℝ) < 1 / 4) (by simpa [one_div_one_div] using hQ_deriv)
    linarith
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let Target : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
      ∃ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        5 * ‖(x : ℂ) - α z0‖ < ‖(x : ℂ) - α z1‖ ∧
        |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ < (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        (Q : ℝ) ^ (-(k : ℝ) + δ_hi) ≤
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) * ‖α z0 - α z1‖}
  -- Predicate for valid (P, α0) pairs
  let IsValid (P : ℤ[X]) (α0 : ℂ) : Prop :=
    P ∈ (boundedPolys n Q).erase 0 ∧ P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
    ∃ x ∈ Set.Icc a b, |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
    ∃ α : Fin n → ℂ,
      P.map (Int.castRingHom ℂ) =
        Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
      (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
      5 * ‖(x : ℂ) - α z0‖ < ‖(x : ℂ) - α z1‖ ∧
      |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ < (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      (Q : ℝ) ^ (-(k : ℝ) + δ_hi) ≤
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) * ‖α z0 - α z1‖ ∧
      α z0 = α0
  let S : Finset (ℤ[X] × ℂ) :=
    ((boundedPolys n Q).erase 0).biUnion fun P =>
      ((P.map (Int.castRingHom ℂ)).roots.toFinset.filter (IsValid P)).image (fun α0 => (P, α0))
  have hp_valid : ∀ p ∈ S, IsValid p.1 p.2 := by
    intro p hp
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨P, _, α0, ⟨_, hv⟩, rfl⟩ := hp
    exact hv
  let xOf (p : ℤ[X] × ℂ) : ℝ := if h : IsValid p.1 p.2 then h.2.2.2.2.choose else a
  let αOf (p : ℤ[X] × ℂ) : Fin n → ℂ :=
    if h : IsValid p.1 p.2 then h.2.2.2.2.choose_spec.2.2.choose else fun _ => 0
  let lamOf (p : ℤ[X] × ℂ) : ℝ :=
    |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖αOf p z0 - αOf p j‖
  let ΔOf (p : ℤ[X] × ℂ) : ℝ := ‖αOf p z0 - αOf p z1‖
  let rOf (p : ℤ[X] × ℂ) : ℝ := (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) / lamOf p
  let R0Of (p : ℤ[X] × ℂ) : ℝ := (1 / 4 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) / lamOf p
  let leftOf (p : ℤ[X] × ℂ) : ℝ := max a ((αOf p z0).re - R0Of p)
  let rightOf (p : ℤ[X] × ℂ) : ℝ := min b ((αOf p z0).re + R0Of p)
  let cOf (p : ℤ[X] × ℂ) : ℝ := (leftOf p + rightOf p) / 2
  let ROf (p : ℤ[X] × ℂ) : ℝ := (rightOf p - leftOf p) / 2
  let τ (p : ℤ[X] × ℂ) : Set ℝ := Set.Icc (cOf p - ROf p) (cOf p + ROf p)
  let σ (p : ℤ[X] × ℂ) : Set ℝ :=
    Set.Icc ((αOf p z0).re - rOf p) ((αOf p z0).re + rOf p) ∩ τ p
  have hτ_eq : ∀ p : ℤ[X] × ℂ, τ p = Set.Icc (leftOf p) (rightOf p) := by
    intro p; dsimp [τ, cOf, ROf]; congr 1 <;> ring
  have hp_rep : ∀ p ∈ S,
      p.1 ∈ (boundedPolys n Q).erase 0 ∧ p.1.IsPrimitive ∧ p.1.natDegree = n ∧ Irreducible p.1 ∧
      xOf p ∈ Set.Icc a b ∧ |evalR p.1 (xOf p)| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
      p.1.map (Int.castRingHom ℂ) =
        Polynomial.C (p.1.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (αOf p j)) ∧
      (∀ i j : Fin n, i ≤ j → ‖(xOf p : ℂ) - αOf p i‖ ≤ ‖(xOf p : ℂ) - αOf p j‖) ∧
      5 * ‖(xOf p : ℂ) - αOf p z0‖ < ‖(xOf p : ℂ) - αOf p z1‖ ∧
      lamOf p < (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      (Q : ℝ) ^ (-(k : ℝ) + δ_hi) ≤ lamOf p * ΔOf p ∧
      αOf p z0 = p.2 := by
    intro p hp
    have hv := hp_valid p hp
    have hx_s := hv.2.2.2.2.choose_spec
    have hα_s := hx_s.2.2.choose_spec
    refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, ?_⟩
    dsimp only [xOf, αOf, lamOf, ΔOf]
    simp only [dite_eq_left hv]
    exact ⟨hx_s.1, hx_s.2.1, hα_s.1, hα_s.2.1, hα_s.2.2.1, hα_s.2.2.2.1, hα_s.2.2.2.2.1, hα_s.2.2.2.2.2⟩
  -- Geometry for any valid witness
  have hgeom : ∀ {P : ℤ[X]} {x : ℝ} {α : Fin n → ℂ},
      P ∈ (boundedPolys n Q).erase 0 →
      |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) →
      P.map (Int.castRingHom ℂ) =
        Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) →
      (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) →
      5 * ‖(x : ℂ) - α z0‖ < ‖(x : ℂ) - α z1‖ →
      |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ < (Q : ℝ) ^ (-(1 / 4 : ℝ)) →
      (Q : ℝ) ^ (-(k : ℝ) + δ_hi) ≤
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) * ‖α z0 - α z1‖ →
      let lam := |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
      let Δ := ‖α z0 - α z1‖
      0 < lam ∧ 0 < Δ ∧ Δ < 2 ∧
      ‖(x : ℂ) - α z0‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) / lam ∧
      (1 / 4 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) / lam ≤ (1 / 4 : ℝ) * Δ ∧
      (1 / 4 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) / lam ≤ (b - a) / 2 := by
    intro P x α hPm hev hfac hord hsep hlam_lt hlam_lo
    let lam := |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
    let Δ := ‖α z0 - α z1‖
    have hP_ne : P ≠ 0 := (Finset.mem_erase.mp hPm).1
    have hlc_ge1 : (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
    have hdist_ge : ∀ j ∈ Finset.univ.erase z0, (4 / 5 : ℝ) * ‖(x : ℂ) - α j‖ ≤ ‖α z0 - α j‖ := by
      intro j hj
      have hj1 : z1 ≤ j := by
        have hne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        change 1 ≤ j.val; omega
      have h0j : 5 * ‖(x : ℂ) - α z0‖ ≤ ‖(x : ℂ) - α j‖ := hsep.le.trans (hord z1 j hj1)
      have htri : ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := by
        calc ‖(x : ℂ) - α j‖ = ‖((x : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
          _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _
      linarith
    have hdist_le : ∀ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ ≤ (6 / 5 : ℝ) * ‖(x : ℂ) - α j‖ := by
      intro j hj
      have hj1 : z1 ≤ j := by
        have hne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        change 1 ≤ j.val; omega
      have h0j : 5 * ‖(x : ℂ) - α z0‖ ≤ ‖(x : ℂ) - α j‖ := hsep.le.trans (hord z1 j hj1)
      have htri : ‖α z0 - α j‖ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α z0‖ := by
        calc ‖α z0 - α j‖ = ‖((x : ℂ) - α j) - ((x : ℂ) - α z0)‖ := by congr 1; ring
          _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
      linarith
    have hlam_pos : 0 < lam := by
      have : (0 : ℝ) < (Q : ℝ) ^ (-(k : ℝ) + δ_hi) := by positivity
      by_contra h; push Not at h
      have hΔ_nn : 0 ≤ Δ := norm_nonneg _
      have : lam * Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hΔ_nn
      linarith
    have hΔ_pos : 0 < Δ := by
      have : (0 : ℝ) < (Q : ℝ) ^ (-(k : ℝ) + δ_hi) := by positivity
      by_contra h; push Not at h
      have : lam * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le h
      linarith
    have hd1_lt1 : ‖(x : ℂ) - α z1‖ < 1 := by
      by_contra hge; push Not at hge
      have hprod_ge : (4 / 5 : ℝ) ^ (n - 1) ≤ ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
        have hcard : (Finset.univ.erase z0).card = n - 1 := by simp [Finset.card_erase_of_mem]
        calc (4 / 5 : ℝ) ^ (n - 1) = ∏ _j ∈ Finset.univ.erase z0, (4 / 5 : ℝ) := by
              rw [Finset.prod_const, hcard]
          _ ≤ ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
              gcongr with j hj
              have hj1 : z1 ≤ j := by
                have hne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                change 1 ≤ j.val; omega
              have := hdist_ge j hj
              linarith [hord z1 j hj1]
      have hlam_ge : (4 / 5 : ℝ) ^ (n - 1) ≤ lam := by
        calc (4 / 5 : ℝ) ^ (n - 1) = 1 * (4 / 5 : ℝ) ^ (n - 1) := by ring
          _ ≤ |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ :=
              mul_le_mul hlc_ge1 hprod_ge (by positivity) (by linarith)
      linarith [hlam_lt, hthr_d1]
    have hz1_mem : z1 ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr
      ⟨fun h => by have := congr_arg Fin.val h; dsimp [z0, z1] at this; omega, Finset.mem_univ _⟩
    have hΔ_lt2 : Δ < 2 := by linarith [hdist_le z1 hz1_mem]
    have hd0_le : ‖(x : ℂ) - α z0‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) / lam := by
      have hev_eq := abs_evalR_of_fac_fin x hfac
      have hsplit : ∏ j : Fin n, ‖(x : ℂ) - α j‖ =
          ‖(x : ℂ) - α z0‖ * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ :=
        (Finset.mul_prod_erase Finset.univ (fun j : Fin n => ‖(x : ℂ) - α j‖) (Finset.mem_univ z0)).symm
      rw [hsplit] at hev_eq
      have hprod_le : ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ ≤
          (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
        have hcard : (Finset.univ.erase z0).card = n - 1 := by simp [Finset.card_erase_of_mem]
        calc ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
            ≤ ∏ j ∈ Finset.univ.erase z0, (2 * ‖(x : ℂ) - α j‖) := by
              gcongr with j hj
              linarith [hdist_le j hj, norm_nonneg ((x : ℂ) - α j)]
          _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [le_div_iff₀ hlam_pos]
      calc ‖(x : ℂ) - α z0‖ * lam
          = |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α z0‖ * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
            dsimp [lam]; ring
        _ ≤ |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α z0‖ *
            ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) := by gcongr
        _ = (2 : ℝ) ^ (n - 1) * |evalR P x| := by rw [hev_eq]; ring
        _ ≤ (2 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)) := by gcongr
        _ = (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) := by ring
    have hR0_Δ : (1 / 4 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) / lam ≤ (1 / 4 : ℝ) * Δ := by
      rw [div_le_iff₀ hlam_pos]
      have hpow_le : (Q : ℝ) ^ (-(k : ℝ) + δ_lo) ≤ (Q : ℝ) ^ (-(k : ℝ) + δ_hi) := by
        exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
      linarith [hlam_lo]
    have hR0_ba : (1 / 4 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) / lam ≤ (b - a) / 2 := by
      have hlam_ge : (1 / 2 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_hi) ≤ lam := by
        have h1 : lam * Δ ≤ lam * 2 := by gcongr
        linarith [hlam_lo]
      have hpow_eq : (Q : ℝ) ^ (-(k : ℝ) + δ_lo) = (Q : ℝ) ^ (-(k : ℝ) + δ_hi) * (Q : ℝ) ^ (-(δ_hi - δ_lo)) := by
        rw [← Real.rpow_add hQ_pos]; congr 1; ring
      rw [div_le_iff₀ hlam_pos]
      calc (1 / 4 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo)
          = (1 / 4 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_hi) * (Q : ℝ) ^ (-(δ_hi - δ_lo)) := by rw [hpow_eq]; ring
        _ ≤ lam * (Q : ℝ) ^ (-(δ_hi - δ_lo)) := by gcongr; linarith
        _ ≤ lam * ((b - a) / 2) := by
            gcongr
            have : (2 / (b - a)) * (Q : ℝ) ^ (-(δ_hi - δ_lo)) ≤ 1 := hthr_ba
            have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (b - a) / 2)
            field_simp [hba_pos.ne'] at hmul
            linarith
        _ = (b - a) / 2 * lam := by ring
    exact ⟨hlam_pos, hΔ_pos, hΔ_lt2, hd0_le, hR0_Δ, hR0_ba⟩
  have hr_le_R0_half : ∀ p ∈ S, rOf p ≤ R0Of p / 2 := by
    intro p hp
    have hlam_pos := (hgeom (hp_rep p hp).1 (hp_rep p hp).2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.1
      (hp_rep p hp).2.2.2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.2.2.1
      (hp_rep p hp).2.2.2.2.2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.2.2.2.2.1).1
    dsimp [rOf, R0Of]
    have hpow : (Q : ℝ) ^ (-(n : ℝ) + δ₀) ≤ (Q : ℝ) ^ (-(δ_lo - δ₀)) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by
      rw [← Real.rpow_add hQ_pos]
      exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
        linarith)
    have hnum : (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ≤ (1 / 8 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by
      calc (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)
          ≤ (2 : ℝ) ^ n * Cε * ((Q : ℝ) ^ (-(δ_lo - δ₀)) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo)) := by gcongr
        _ = (1 / 8 : ℝ) * (8 * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(δ_lo - δ₀))) *
            (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by ring
        _ ≤ (1 / 8 : ℝ) * 1 * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by gcongr
        _ = (1 / 8 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by ring
    calc (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) / lamOf p
        ≤ (1 / 8 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) / lamOf p := div_le_div_of_nonneg_right hnum hlam_pos.le
      _ = (1 / 4 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) / lamOf p / 2 := by ring
  have hTarget_sub : Target ⊆ ⋃ p ∈ S, σ p := by
    intro x ⟨hx_ab, P, hPm, hPp, hPd, hPi, hev, α, hfac, hord, hsep, hlam_lt, hlam_lo⟩
    have hg := hgeom hPm hev hfac hord hsep hlam_lt hlam_lo
    have hP_ne : P ≠ 0 := (Finset.mem_erase.mp hPm).1
    have hPc_ne : P.map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
    have hα0_root : α z0 ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset := by
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPc_ne).mpr ?_)
      rw [Polynomial.IsRoot.def, hfac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ z0) (by simp))
    have hval : IsValid P (α z0) :=
      ⟨hPm, hPp, hPd, hPi, x, hx_ab, hev, α, hfac, hord, hsep, hlam_lt, hlam_lo, rfl⟩
    have hp_mem : (P, α z0) ∈ S :=
      Finset.mem_biUnion.mpr ⟨P, hPm, Finset.mem_image.mpr
        ⟨α z0, Finset.mem_filter.mpr ⟨hα0_root, hval⟩, rfl⟩⟩
    have hα_eq : αOf (P, α z0) z0 = α z0 := (hp_rep (P, α z0) hp_mem).2.2.2.2.2.2.2.2.2.2.2
    -- Note lamOf depends on αOf which might pick a different x,α for same (P,α0); use direct bound on `σ`
    -- Actually, we bound `|x - (α0).re|` using `rOf` at `(P, α z0)`: since `P` is irreducible and
    -- `αOf (P, α0) z0 = α z0`, the multiset of roots of `P.map ℂ` is UNIQUE, so `lamOf` is IDENTICAL!
    have hlam_eq : lamOf (P, α z0) = |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by
      have h1 := norm_deriv_at_root0_fin (by omega : 1 ≤ n) (hp_rep (P, α z0) hp_mem).2.2.2.2.2.2.1
      have h2 := norm_deriv_at_root0_fin (by omega : 1 ≤ n) hfac
      dsimp [lamOf]
      rw [← h1, hα_eq, h2]
    have hd0_le_r : ‖(x : ℂ) - α z0‖ ≤ rOf (P, α z0) / 2 := by
      dsimp [rOf]; rw [hlam_eq]
      calc ‖(x : ℂ) - α z0‖
          ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) /
              (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) := hg.2.2.2.1
        _ = (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) /
              (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) / 2 := by
            have : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
              rw [← pow_succ', show n - 1 + 1 = n by omega]
            rw [this]; ring
    have hre : |x - (αOf (P, α z0) z0).re| ≤ rOf (P, α z0) := by
      rw [hα_eq]
      have h1 : |x - (α z0).re| = |((x : ℂ) - α z0).re| := by simp
      rw [h1]
      have hr_nn : 0 ≤ rOf (P, α z0) := by dsimp [rOf]; rw [hlam_eq]; positivity
      exact (Complex.abs_re_le_norm _).trans (hd0_le_r.trans (by linarith))
    have hR0_ge_r := hr_le_R0_half (P, α z0) hp_mem
    have hre_R0 : |x - (αOf (P, α z0) z0).re| ≤ R0Of (P, α z0) := by
      have : 0 ≤ R0Of (P, α z0) := by dsimp [R0Of]; rw [hlam_eq]; positivity
      linarith
    refine Set.mem_biUnion hp_mem ⟨by rw [abs_le] at hre; exact ⟨by linarith, by linarith⟩, ?_⟩
    rw [hτ_eq]; rw [abs_le] at hre_R0
    exact ⟨max_le hx_ab.1 (by linarith), le_min hx_ab.2 (by linarith)⟩
  -- Density & length bounds
  let ρ : ℝ := 16 * (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n - k : ℝ) - (δ_lo - δ₀))
  have hρ_nn : 0 ≤ ρ := by positivity
  have hτ_len_ge : ∀ p ∈ S, ENNReal.ofReal (R0Of p / 2) ≤ volume (τ p) := by
    intro p hp
    have hr := hp_rep p hp
    have hg := hgeom hr.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1
      hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1
    have hr_half := hr_le_R0_half p hp
    have hd0_le_r : ‖(xOf p : ℂ) - αOf p z0‖ ≤ rOf p / 2 := by
      dsimp [rOf]
      calc ‖(xOf p : ℂ) - αOf p z0‖
          ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) / lamOf p := hg.2.2.2.1
        _ = (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) / lamOf p / 2 := by
            have : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
              rw [← pow_succ', show n - 1 + 1 = n by omega]
            rw [this]; ring
    have hR0_pos : 0 < R0Of p := by dsimp [R0Of]; exact div_pos (by positivity) hg.1
    have hre : |xOf p - (αOf p z0).re| ≤ R0Of p / 2 := by
      have h1 : |xOf p - (αOf p z0).re| = |((xOf p : ℂ) - αOf p z0).re| := by simp
      rw [h1]
      exact (Complex.abs_re_le_norm _).trans (hd0_le_r.trans (by linarith [hr_half, hR0_pos]))
    have hlen : R0Of p / 2 ≤ rightOf p - leftOf p := by
      have hx1 := hr.2.2.2.2.1.1; have hx2 := hr.2.2.2.2.1.2
      rw [abs_le] at hre
      by_cases hL : a ≤ (αOf p z0).re - R0Of p
      · by_cases hR : (αOf p z0).re + R0Of p ≤ b
        · rw [show leftOf p = (αOf p z0).re - R0Of p from max_eq_right hL,
              show rightOf p = (αOf p z0).re + R0Of p from min_eq_right hR]; linarith
        · rw [show leftOf p = (αOf p z0).re - R0Of p from max_eq_right hL,
              show rightOf p = b from min_eq_left (le_of_not_ge hR)]; linarith
      · by_cases hR : (αOf p z0).re + R0Of p ≤ b
        · rw [show leftOf p = a from max_eq_left (le_of_not_ge hL),
              show rightOf p = (αOf p z0).re + R0Of p from min_eq_right hR]; linarith
        · rw [show leftOf p = a from max_eq_left (le_of_not_ge hL),
              show rightOf p = b from min_eq_left (le_of_not_ge hR)]; linarith [hg.2.2.2.2.2]
    rw [hτ_eq, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal hlen
  have hROf_nn : ∀ p ∈ S, 0 ≤ ROf p := by
    intro p hp
    have hlen := hτ_len_ge p hp; rw [hτ_eq, Real.volume_Icc] at hlen; dsimp [ROf]
    have hg := hgeom (hp_rep p hp).1 (hp_rep p hp).2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.1
      (hp_rep p hp).2.2.2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.2.2.1
      (hp_rep p hp).2.2.2.2.2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.2.2.2.2.1
    have hR0_pos : 0 < R0Of p := by dsimp [R0Of]; exact div_pos (by positivity) hg.1
    by_contra hlt; push Not at hlt
    have hzero : ENNReal.ofReal (rightOf p - leftOf p) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
    rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlen; linarith
  have hdens : ∀ p ∈ S, volume (σ p) ≤ ENNReal.ofReal ρ * volume (τ p) := by
    intro p hp
    have hg := hgeom (hp_rep p hp).1 (hp_rep p hp).2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.1
      (hp_rep p hp).2.2.2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.2.2.1
      (hp_rep p hp).2.2.2.2.2.2.2.2.2.1 (hp_rep p hp).2.2.2.2.2.2.2.2.2.2.1
    have hσ_le : volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) :=
      (measure_mono Set.inter_subset_left).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
    have hratio : 2 * rOf p ≤ ρ * (R0Of p / 2) := by
      dsimp [rOf, R0Of, ρ]
      have hpow : (Q : ℝ) ^ (-(n : ℝ) + δ₀) =
          (Q : ℝ) ^ (-(n - k : ℝ) - (δ_lo - δ₀)) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by
        rw [← Real.rpow_add hQ_pos]; congr 1; ring
      rw [hpow]; ring_nf; rfl
    calc volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) := hσ_le
      _ ≤ ENNReal.ofReal (ρ * (R0Of p / 2)) := ENNReal.ofReal_le_ofReal hratio
      _ = ENNReal.ofReal ρ * ENNReal.ofReal (R0Of p / 2) := ENNReal.ofReal_mul hρ_nn
      _ ≤ ENNReal.ofReal ρ * volume (τ p) := mul_le_mul_right (hτ_len_ge p hp) _
  -- Multiplicity M = n * (2Q+1)^(n-k)
  let M : ℕ := n * (2 * Q + 1) ^ (n - k)
  let key (p : ℤ[X] × ℂ) : Fin (n - k) → ℤ := fun i => p.1.coeff (n - i.val)
  let B_all : Finset (Fin (n - k) → ℤ) :=
    Fintype.piFinset fun _ : Fin (n - k) => Finset.Icc (-(Q : ℤ)) (Q : ℤ)
  have hB_card : B_all.card = (2 * Q + 1) ^ (n - k) := by
    dsimp [B_all]; rw [Fintype.card_piFinset]; simp [Int.card_Icc]; congr 1; omega
  let E_high : Set ℝ := {y ∈ Set.Icc a b | M < (S.filter (fun p => y ∈ τ p)).card}
  let E_k : Set ℝ := {y ∈ Set.Icc a b | ∃ D ∈ (boundedPolys k (2 * Q)).erase 0,
    |evalR D y| ≤ (2 : ℝ) ^ (n + 3) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) ∧ |derivR D y| < 1}
  have hE_high_sub : E_high ⊆ E_k := by
    intro y ⟨hy_ab, hcard⟩
    let T := S.filter (fun p => y ∈ τ p)
    have hkey_in : ∀ p ∈ T, key p ∈ B_all := by
      intro p hp
      have hH : polyHeight p.1 ≤ Q :=
        (mem_boundedPolys_iff.mp (Finset.mem_erase.mp (hp_rep (p) (Finset.mem_filter.mp hp).1).1).2).2
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have hle : (p.1.coeff (n - i.val)).natAbs ≤ Q := (polyHeight_le_iff p.1 Q).mp hH (n - i.val)
      dsimp [key]; omega
    -- Pigeonhole: since M = n * B_all.card < T.card, some key bucket has > n elements
    have hex_bucket : ∃ b0 ∈ B_all, n < (T.filter (fun p => key p = b0)).card := by
      by_contra hall; push Not at hall
      have hsum : T.card = ∑ b0 ∈ B_all, (T.filter (fun p => key p = b0)).card := by
        rw [Finset.card_eq_sum_card_fiberwise hkey_in]
      have hle : T.card ≤ B_all.card * n := by
        rw [hsum]
        calc ∑ b0 ∈ B_all, (T.filter (fun p => key p = b0)).card
            ≤ ∑ _b0 ∈ B_all, n := Finset.sum_le_sum hall
          _ = B_all.card * n := by simp
      rw [hB_card, mul_comm] at hle; exact absurd hle (not_le_of_gt hcard)
    obtain ⟨b0, _, hb0_card⟩ := hex_bucket
    let Tb := T.filter (fun p => key p = b0)
    -- At most n elements of Tb can share the same polynomial P
    have hex_diff : ∃ p ∈ Tb, ∃ q ∈ Tb, p.1 ≠ q.1 := by
      have hne_Tb : Tb.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le n) hb0_card)
      obtain ⟨p, hp⟩ := hne_Tb
      by_contra hall; push Not at hall
      have hsub_roots : Tb.image Prod.snd ⊆ (p.1.map (Int.castRingHom ℂ)).roots.toFinset := by
        intro α0 hα0
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hα0
        have hqp : q.1 = p.1 := (hall p hp q hq).symm
        have hqS : q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hrq := hp_rep q hqS
        have hp_ne : p.1 ≠ 0 := (Finset.mem_erase.mp (hp_rep p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1
        have hPc_ne : p.1.map (Int.castRingHom ℂ) ≠ 0 :=
          (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp_ne
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPc_ne).mpr ?_)
        rw [Polynomial.IsRoot.def, ← hqp, hrq.2.2.2.2.2.2.1, Polynomial.eval_mul, Polynomial.eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ z0) (by rw [hrq.2.2.2.2.2.2.2.2.2.2.2]; simp))
      have hinj : Set.InjOn Prod.snd (Tb : Set (ℤ[X] × ℂ)) := by
        intro q1 hq1 q2 hq2 heq
        exact Prod.ext (hall q1 hq1 q2 hq2) heq
      have hcard_le : Tb.card ≤ n := by
        calc Tb.card = (Tb.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (p.1.map (Int.castRingHom ℂ)).roots.toFinset.card := Finset.card_le_card hsub_roots
          _ ≤ (p.1.map (Int.castRingHom ℂ)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (p.1.map (Int.castRingHom ℂ)).natDegree := Polynomial.card_roots' _
          _ = p.1.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective p.1
          _ = n := (hp_rep p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.2.1
      exact absurd hcard_le (not_le_of_gt hb0_card)
    obtain ⟨p, hp_Tb, q, hq_Tb, hne⟩ := hex_diff
    have hp_T := (Finset.mem_filter.mp hp_Tb).1
    have hq_T := (Finset.mem_filter.mp hq_Tb).1
    have hpS := (Finset.mem_filter.mp hp_T).1
    have hqS := (Finset.mem_filter.mp hq_T).1
    have hyp : y ∈ τ p := (Finset.mem_filter.mp hp_T).2
    have hyq : y ∈ τ q := (Finset.mem_filter.mp hq_T).2
    have hkey_eq : key p = key q :=
      (Finset.mem_filter.mp hp_Tb).2.trans (Finset.mem_filter.mp hq_Tb).2.symm
    -- Bound |evalR p.1 y| and |derivR p.1 y| for any p ∈ S with y ∈ τ p
    have hbounds : ∀ r ∈ S, y ∈ τ r →
        |evalR r.1 y| ≤ (2 : ℝ) ^ (n + 2) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) ∧ |derivR r.1 y| < 1 / 2 := by
      intro r hrS hyr
      have hrr := hp_rep r hrS
      have hg := hgeom hrr.1 hrr.2.2.2.2.2.1 hrr.2.2.2.2.2.2.1 hrr.2.2.2.2.2.2.2.1
        hrr.2.2.2.2.2.2.2.2.1 hrr.2.2.2.2.2.2.2.2.2.1 hrr.2.2.2.2.2.2.2.2.2.2.1
      have hr_half := hr_le_R0_half r hrS
      have hd0_le_r : ‖(xOf r : ℂ) - αOf r z0‖ ≤ rOf r / 2 := by
        dsimp [rOf]
        calc ‖(xOf r : ℂ) - αOf r z0‖
            ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) / lamOf r := hg.2.2.2.1
          _ = (2 : ℝ) ^ n * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) / lamOf r / 2 := by
              have : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
                rw [← pow_succ', show n - 1 + 1 = n by omega]
              rw [this]; ring
      have hy_re : |y - (αOf r z0).re| ≤ R0Of r := by
        rw [hτ_eq] at hyr
        exact abs_le.mpr ⟨by linarith [hyr.1, le_max_right a ((αOf r z0).re - R0Of r)],
                          by linarith [hyr.2, min_le_right b ((αOf r z0).re + R0Of r)]⟩
      have him : |(αOf r z0).im| ≤ rOf r / 2 := by
        have h1 : |(αOf r z0).im| = |((xOf r : ℂ) - αOf r z0).im| := by simp
        rw [h1]; exact (Complex.abs_im_le_norm _).trans hd0_le_r
      have hR0_pos : 0 < R0Of r := by dsimp [R0Of]; exact div_pos (by positivity) hg.1
      have hdist_y : ‖(y : ℂ) - αOf r z0‖ ≤ 2 * R0Of r := by
        have htri : ‖(y : ℂ) - αOf r z0‖ ≤ |((y : ℂ) - αOf r z0).re| + |((y : ℂ) - αOf r z0).im| :=
          Complex.norm_le_abs_re_add_abs_im _
        have hre' : |((y : ℂ) - αOf r z0).re| = |y - (αOf r z0).re| := by simp
        have him' : |((y : ℂ) - αOf r z0).im| = |(αOf r z0).im| := by simp
        rw [hre', him'] at htri; linarith
      have hR0_Δ : 2 * R0Of r ≤ (1 / 2 : ℝ) * ΔOf r := by
        have := hg.2.2.2.2.1; dsimp [R0Of, ΔOf]; linarith
      have hΔ_le_α0j : ∀ j ∈ Finset.univ.erase z0, ΔOf r ≤ (3 / 2 : ℝ) * ‖αOf r z0 - αOf r j‖ := by
        intro j hj
        have hj1 : z1 ≤ j := by
          have hne' : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          change 1 ≤ j.val; omega
        have hΔ_le : ΔOf r ≤ ‖(xOf r : ℂ) - αOf r j‖ * (6 / 5 : ℝ) := by
          have htri : ΔOf r ≤ ‖(xOf r : ℂ) - αOf r z1‖ + ‖(xOf r : ℂ) - αOf r z0‖ := by
            calc ‖αOf r z0 - αOf r z1‖ = ‖((xOf r : ℂ) - αOf r z1) - ((xOf r : ℂ) - αOf r z0)‖ := by congr 1; ring
              _ ≤ ‖(xOf r : ℂ) - αOf r z1‖ + ‖(xOf r : ℂ) - αOf r z0‖ := norm_sub_le _ _
          linarith [hrr.2.2.2.2.2.2.2.2.1, hrr.2.2.2.2.2.2.2.1 z1 j hj1]
        have hα0j_ge : (4 / 5 : ℝ) * ‖(xOf r : ℂ) - αOf r j‖ ≤ ‖αOf r z0 - αOf r j‖ := by
          have htri : ‖(xOf r : ℂ) - αOf r j‖ ≤ ‖(xOf r : ℂ) - αOf r z0‖ + ‖αOf r z0 - αOf r j‖ := by
            calc ‖(xOf r : ℂ) - αOf r j‖ = ‖((xOf r : ℂ) - αOf r z0) + (αOf r z0 - αOf r j)‖ := by congr 1; ring
              _ ≤ ‖(xOf r : ℂ) - αOf r z0‖ + ‖αOf r z0 - αOf r j‖ := norm_add_le _ _
          linarith [hrr.2.2.2.2.2.2.2.2.1, hrr.2.2.2.2.2.2.2.1 z1 j hj1]
        linarith
      have hy_le_α : ∀ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r z0‖ ≤ (3 / 4 : ℝ) * ‖αOf r z0 - αOf r j‖ := by
        intro j hj; linarith [hΔ_le_α0j j hj]
      have hy_le_2 : ∀ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r j‖ ≤ 2 * ‖αOf r z0 - αOf r j‖ := by
        intro j hj
        have htri : ‖(y : ℂ) - αOf r j‖ ≤ ‖(y : ℂ) - αOf r z0‖ + ‖αOf r z0 - αOf r j‖ := by
          calc ‖(y : ℂ) - αOf r j‖ = ‖((y : ℂ) - αOf r z0) + (αOf r z0 - αOf r j)‖ := by congr 1; ring
            _ ≤ ‖(y : ℂ) - αOf r z0‖ + ‖αOf r z0 - αOf r j‖ := norm_add_le _ _
        linarith [hy_le_α j hj, norm_nonneg (αOf r z0 - αOf r j)]
      constructor
      · have hev_eq := abs_evalR_of_fac_fin y hrr.2.2.2.2.2.2.1
        rw [hev_eq, ← Finset.mul_prod_erase Finset.univ (fun j : Fin n => ‖(y : ℂ) - αOf r j‖) (Finset.mem_univ z0)]
        have hprod_le : ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r j‖ ≤
            (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖ := by
          have hcard : (Finset.univ.erase z0).card = n - 1 := by simp [Finset.card_erase_of_mem]
          calc ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r j‖
              ≤ ∏ j ∈ Finset.univ.erase z0, (2 * ‖αOf r z0 - αOf r j‖) := by
                gcongr with j hj; exact hy_le_2 j hj
            _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        calc |(r.1.leadingCoeff : ℝ)| * (‖(y : ℂ) - αOf r z0‖ * ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r j‖)
            ≤ |(r.1.leadingCoeff : ℝ)| * ((2 * R0Of r) *
              ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖)) := by gcongr
          _ = (2 : ℝ) ^ (n - 1) * (2 * R0Of r * lamOf r) := by dsimp [lamOf]; ring
          _ ≤ (2 : ℝ) ^ (n - 1) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by
              have heq : 2 * R0Of r * lamOf r = (1 / 2 : ℝ) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by
                dsimp [R0Of]; rw [mul_assoc, div_mul_cancel₀ _ hg.1.ne']; ring
              rw [heq]
              exact mul_le_mul_of_nonneg_left (by linarith [Real.rpow_pos_of_pos hQ_pos (-(k : ℝ) + δ_lo)]) (by positivity)
          _ ≤ (2 : ℝ) ^ (n + 2) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      · -- |derivR r.1 y| ≤ 3 * n * 2^(n-1) * lamOf r < 1/2
        have hderiv_eq : |derivR r.1 y| = |(r.1.leadingCoeff : ℝ)| *
            ‖∑ m : Fin n, ∏ j ∈ Finset.univ.erase m, ((y : ℂ) - αOf r j)‖ := by
          have hcy : ((Polynomial.derivative r.1).map (Int.castRingHom ℂ)).eval (y : ℂ) =
              ((derivR r.1 y : ℝ) : ℂ) := by
            have h1 : Polynomial.aeval (y : ℂ) (Polynomial.derivative r.1) =
                ((Polynomial.aeval y (Polynomial.derivative r.1) : ℝ) : ℂ) := by
              simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) y (Polynomial.derivative r.1))
            simpa [derivR, Polynomial.aeval_def, Polynomial.eval_map] using h1
          rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcy,
              (Polynomial.derivative_map r.1 (Int.castRingHom ℂ)).symm,
              hrr.2.2.2.2.2.2.1, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
              norm_mul, Complex.norm_intCast, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
          congr 1; refine congr_arg norm (Finset.sum_congr rfl fun m _ => ?_)
          have hd : Polynomial.derivative (Polynomial.X - Polynomial.C (αOf r m)) = (1 : ℂ[X]) := by simp
          rw [hd, mul_one, Polynomial.eval_prod]; simp
        rw [hderiv_eq]
        have hprod0 : ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r j‖ ≤
            (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖ := by
          have hcard : (Finset.univ.erase z0).card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          calc ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r j‖
              ≤ ∏ j ∈ Finset.univ.erase z0, (2 * ‖αOf r z0 - αOf r j‖) := by
                gcongr with j hj; exact hy_le_2 j hj
            _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        have hterm_le : ∀ m : Fin n,
            ∏ j ∈ Finset.univ.erase m, ‖(y : ℂ) - αOf r j‖ ≤
              3 * ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖) := by
          intro m
          by_cases hm : m = z0
          · subst hm
            have hnn : 0 ≤ (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖ :=
              mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            exact hprod0.trans (by linarith)
          · have hswap : ∏ j ∈ Finset.univ.erase m, ‖(y : ℂ) - αOf r j‖ =
                ‖(y : ℂ) - αOf r z0‖ * ∏ j ∈ (Finset.univ.erase m).erase z0, ‖(y : ℂ) - αOf r j‖ :=
              (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hm, Finset.mem_univ _⟩)).symm
            have hswap0 : ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r j‖ =
                ‖(y : ℂ) - αOf r m‖ * ∏ j ∈ (Finset.univ.erase z0).erase m, ‖(y : ℂ) - αOf r j‖ :=
              (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)).symm
            have heq_set : (Finset.univ.erase m).erase z0 = (Finset.univ.erase z0).erase m :=
              Finset.erase_right_comm
            have hle_m : ‖(y : ℂ) - αOf r z0‖ ≤ 3 * ‖(y : ℂ) - αOf r m‖ := by
              have htri : ‖αOf r z0 - αOf r m‖ ≤ ‖(y : ℂ) - αOf r m‖ + ‖(y : ℂ) - αOf r z0‖ := by
                calc ‖αOf r z0 - αOf r m‖ = ‖((y : ℂ) - αOf r m) - ((y : ℂ) - αOf r z0)‖ := by congr 1; ring
                  _ ≤ ‖(y : ℂ) - αOf r m‖ + ‖(y : ℂ) - αOf r z0‖ := norm_sub_le _ _
              linarith [hy_le_α m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)]
            calc ∏ j ∈ Finset.univ.erase m, ‖(y : ℂ) - αOf r j‖
                = ‖(y : ℂ) - αOf r z0‖ * ∏ j ∈ (Finset.univ.erase z0).erase m, ‖(y : ℂ) - αOf r j‖ := by
                  rw [hswap, heq_set]
              _ ≤ (3 * ‖(y : ℂ) - αOf r m‖) * ∏ j ∈ (Finset.univ.erase z0).erase m, ‖(y : ℂ) - αOf r j‖ :=
                  mul_le_mul_of_nonneg_right hle_m (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              _ = 3 * ∏ j ∈ Finset.univ.erase z0, ‖(y : ℂ) - αOf r j‖ := by rw [hswap0]; ring
              _ ≤ 3 * ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖) := by gcongr
        have hsum_le : ‖∑ m : Fin n, ∏ j ∈ Finset.univ.erase m, ((y : ℂ) - αOf r j)‖ ≤
            3 * (n : ℝ) * ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖) := by
          calc ‖∑ m : Fin n, ∏ j ∈ Finset.univ.erase m, ((y : ℂ) - αOf r j)‖
              ≤ ∑ m : Fin n, ‖∏ j ∈ Finset.univ.erase m, ((y : ℂ) - αOf r j)‖ := norm_sum_le _ _
            _ = ∑ m : Fin n, ∏ j ∈ Finset.univ.erase m, ‖(y : ℂ) - αOf r j‖ := by
                simp_rw [norm_prod]
            _ ≤ ∑ _m : Fin n, (3 * ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖)) :=
                Finset.sum_le_sum fun m _ => hterm_le m
            _ = _ := by simp; ring
        calc |(r.1.leadingCoeff : ℝ)| * ‖∑ m : Fin n, ∏ j ∈ Finset.univ.erase m, ((y : ℂ) - αOf r j)‖
            ≤ |(r.1.leadingCoeff : ℝ)| *
              (3 * (n : ℝ) * ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖αOf r z0 - αOf r j‖)) := by gcongr
          _ = 3 * (n : ℝ) * (2 : ℝ) ^ (n - 1) * lamOf r := by dsimp [lamOf]; ring
          _ ≤ 3 * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr; exact hrr.2.2.2.2.2.2.2.2.2.1.le
          _ < 1 / 2 := hthr_deriv
    have hbp := hbounds p hpS hyp
    have hbq := hbounds q hqS hyq
    have hD_mem : p.1 - q.1 ∈ (boundedPolys k (2 * Q)).erase 0 := by
      refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, mem_boundedPolys_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [Polynomial.coeff_sub]
        by_cases hjn : j ≤ n
        · have hi : n - j < n - k := by omega
          have h1 : p.1.coeff (n - (n - j)) = q.1.coeff (n - (n - j)) :=
            congr_fun hkey_eq ⟨n - j, hi⟩
          rw [show n - (n - j) = j by omega] at h1
          exact sub_eq_zero.mpr h1
        · have hp_deg := (hp_rep p hpS).2.2.1
          have hq_deg := (hp_rep q hqS).2.2.1
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
      · rw [polyHeight_le_iff]
        intro j
        have hpH : polyHeight p.1 ≤ Q :=
          (mem_boundedPolys_iff.mp (Finset.mem_erase.mp (hp_rep p hpS).1).2).2
        have hqH : polyHeight q.1 ≤ Q :=
          (mem_boundedPolys_iff.mp (Finset.mem_erase.mp (hp_rep q hqS).1).2).2
        rw [Polynomial.coeff_sub]
        calc (p.1.coeff j - q.1.coeff j).natAbs
            ≤ (p.1.coeff j).natAbs + (q.1.coeff j).natAbs := Int.natAbs_sub_le _ _
          _ ≤ Q + Q := Nat.add_le_add ((polyHeight_le_iff p.1 Q).mp hpH j) ((polyHeight_le_iff q.1 Q).mp hqH j)
          _ = 2 * Q := by omega
    refine ⟨hy_ab, p.1 - q.1, hD_mem, ?_, ?_⟩
    · have hev_sub : evalR (p.1 - q.1) y = evalR p.1 y - evalR q.1 y := by
        simp [evalR, Polynomial.map_sub, Polynomial.eval_sub]
      rw [hev_sub]
      calc |evalR p.1 y - evalR q.1 y|
          ≤ |evalR p.1 y| + |evalR q.1 y| := abs_sub _ _
        _ ≤ (2 : ℝ) ^ (n + 2) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) +
            (2 : ℝ) ^ (n + 2) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := add_le_add hbp.1 hbq.1
        _ = (2 : ℝ) ^ (n + 3) * (Q : ℝ) ^ (-(k : ℝ) + δ_lo) := by ring
    · have hdv_sub : derivR (p.1 - q.1) y = derivR p.1 y - derivR q.1 y := by
        simp [derivR, Polynomial.derivative_sub, Polynomial.map_sub, Polynomial.eval_sub]
      rw [hdv_sub]
      calc |derivR p.1 y - derivR q.1 y|
          ≤ |derivR p.1 y| + |derivR q.1 y| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hbp.2 hbq.2
        _ = 1 := by norm_num
  have hvit := measure_union_intervals_by_pointwise_mult S M hab.le hρ_nn hROf_nn
    (fun _ _ => Set.inter_subset_right)
    (fun p _ => by
      show τ p ⊆ Set.Icc a b
      rw [hτ_eq]; intro y hy; exact ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩)
    hdens
  have hM_le : (M : ℝ) ≤ (n : ℝ) * (3 : ℝ) ^ (n - k) * (Q : ℝ) ^ (n - k : ℝ) := by
    have h2Q1 : (2 * (Q : ℝ) + 1) ≤ 3 * (Q : ℝ) := by linarith
    have hpow_le : (2 * (Q : ℝ) + 1) ^ (n - k) ≤ (3 * (Q : ℝ)) ^ (n - k) :=
      pow_le_pow_left₀ (by positivity) h2Q1 _
    calc (M : ℝ) = (n : ℝ) * (2 * (Q : ℝ) + 1) ^ (n - k) := by
          simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      _ ≤ (n : ℝ) * (3 * (Q : ℝ)) ^ (n - k) := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg n)
      _ = (n : ℝ) * (3 : ℝ) ^ (n - k) * (Q : ℝ) ^ (n - k) := by rw [mul_pow]; ring
      _ = (n : ℝ) * (3 : ℝ) ^ (n - k) * (Q : ℝ) ^ (n - k : ℝ) := by
          rw [← Real.rpow_natCast (Q : ℝ) (n - k), Nat.cast_sub hkn.le]
  have hmain_le : 2 * (b - a) * (M : ℝ) * ρ ≤ C_main * (Q : ℝ) ^ (-γ') := by
    have hpow : (Q : ℝ) ^ (n - k : ℝ) * (Q : ℝ) ^ (-(n - k : ℝ) - (δ_lo - δ₀)) =
        (Q : ℝ) ^ (-(δ_lo - δ₀)) := by
      rw [← Real.rpow_add hQ_pos]; congr 1; ring
    have hle_γ : (Q : ℝ) ^ (-(δ_lo - δ₀)) ≤ (Q : ℝ) ^ (-γ') :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [γ']; linarith [min_le_left (δ_lo - δ₀) γ_k])
    calc 2 * (b - a) * (M : ℝ) * ρ
        ≤ 2 * (b - a) * ((n : ℝ) * (3 : ℝ) ^ (n - k) * (Q : ℝ) ^ (n - k : ℝ)) * ρ := by gcongr
      _ = C_main * ((Q : ℝ) ^ (n - k : ℝ) * (Q : ℝ) ^ (-(n - k : ℝ) - (δ_lo - δ₀))) := by
          dsimp [C_main, ρ]; ring
      _ = C_main * (Q : ℝ) ^ (-(δ_lo - δ₀)) := by rw [hpow]
      _ ≤ C_main * (Q : ℝ) ^ (-γ') := by gcongr
  have hEk_le : volume E_high ≤ ENNReal.ofReal (C_k * (Q : ℝ) ^ (-γ')) := by
    refine (measure_mono hE_high_sub).trans ((hQ_k Q hQ_k').trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [γ']; linarith [min_le_right (δ_lo - δ₀) γ_k]))
      hCk_pos.le
  calc volume Target
      ≤ volume (⋃ p ∈ S, σ p) := measure_mono hTarget_sub
    _ ≤ ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) + 6 * volume E_high := hvit
    _ ≤ ENNReal.ofReal (C_main * (Q : ℝ) ^ (-γ')) + 6 * ENNReal.ofReal (C_k * (Q : ℝ) ^ (-γ')) :=
        add_le_add (ENNReal.ofReal_le_ofReal hmain_le) (mul_le_mul_right hEk_le 6)
    _ = ENNReal.ofReal (C' * (Q : ℝ) ^ (-γ')) := by
        rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C']; ring

/-! ### 4. Strong induction: `HasSlackPowBound n` for ALL `n ≥ 2` -/

/-- **Unconditional slackened power-law very-small-derivative bound** for **ALL `n ≥ 2`**. -/
theorem hasSlackPowBound_all_n (n : ℕ) (hn : 2 ≤ n) : HasSlackPowBound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n = 2
    · subst hn2; exact hasSlackPowBound_two
    · have hn3 : 3 ≤ n := by omega
      have hIH : ∀ d : ℕ, 2 ≤ d → d < n → HasSlackPowBound d := fun d hd2 hdn => ih d hdn hd2
      rename_i a b Cε m₀ δ₀
      intro ha hab hb hCε hm₀ hδ₀ hδ₀_lt
      let δ₁ : ℝ := (δ₀ + 1 / 20) / 2
      let δ₂ : ℝ := (δ₁ + 1 / 20) / 2
      have hδ₀₁ : δ₀ < δ₁ := by dsimp [δ₁]; linarith
      have hδ₁₂ : δ₁ < δ₂ := by dsimp [δ₁, δ₂]; linarith
      have hδ₂_lt : δ₂ < 1 / 20 := by dsimp [δ₁, δ₂]; linarith
      -- (a) Lower degree ≤ n - 1 via IH (n - 1)
      obtain ⟨γ_lt, C_lt, Q_lt, hγlt_pos, hClt_pos, hQ_lt⟩ :=
        hIH (n - 1) (by omega) (by omega) ha hab hb hCε hm₀ hδ₀ hδ₀_lt
      -- (b) Primitive reducible exact degree n
      obtain ⟨γ_red, C_red, Q_red, hγred_pos, hCred_pos, hQ_red⟩ :=
        measure_prim_reducible_slack_pow n hn3 ha hab hb hCε hδ₀ hδ₀_lt hIH
      -- (c1) Non-degenerate (lam ≥ Q^(-1/4))
      obtain ⟨γ_nd, C_nd, Q_nd, hγnd_pos, hCnd_pos, hQ_nd⟩ :=
        measure_deg_n_nondeg_slack_pow n hn3 ha hab hb hCε hm₀ hδ₀ hδ₀_lt
      -- (c2) Very-tight cluster (Λ₂ * d₁² < Q^(-(n-1) - δ₂))
      obtain ⟨C_vt, Q_vt, hCvt_pos, hQ_vt⟩ :=
        measure_deg_n_very_tight_cluster_pow n hn3 ha hb (η := δ₂) (by linarith)
      -- (c3) Moderate band k = 2 (Q^(-(2 - δ₂)) ≤ lam * Δ₁)
      obtain ⟨C_k2, Q_k2, hCk2_pos, hQ_k2⟩ :=
        measure_deg_two_small_eval_bounded_deriv_pow (δ := 1 - δ₁) (C₀ := (2 : ℝ) ^ (n + 3)) (M₀ := 1)
          (by linarith) (by positivity) one_pos
      obtain ⟨γ_m2, C_m2, Q_m2, hγm2_pos, hCm2_pos, hQ_m2⟩ :=
        measure_deg_n_band_slack_pow n 2 hn3 le_rfl (by omega) ha hab hb hCε hδ₀
          hδ₀₁ hδ₁₂ (by linarith : (0 : ℝ) < (1 - δ₁) / 2) hCk2_pos
          (fun Q hQ => by
            have := hQ_k2 Q hQ
            have hsub : {y ∈ Set.Icc a b | ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
                |evalR D y| ≤ (2 : ℝ) ^ (n + 3) * (Q : ℝ) ^ (-(2 : ℝ) + δ₁) ∧ |derivR D y| < 1} ⊆
              {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) | ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
                |evalR D y| ≤ (2 : ℝ) ^ (n + 3) * (Q : ℝ) ^ (-(1 + (1 - δ₁) : ℝ)) ∧ |derivR D y| < 1} := by
              intro y ⟨hy, D, hD, hDe, hDd⟩
              exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, D, hD,
                by rwa [show -(1 + (1 - δ₁) : ℝ) = -(2 : ℝ) + δ₁ by ring], hDd⟩
            exact (measure_mono hsub).trans this)
      -- (c4) Intermediate bands k ∈ {3, ..., n - 1}
      have hband_step : ∀ k ∈ Finset.Ico 3 n,
          ∃ (γk Ck : ℝ) (Qk : ℕ), 0 < γk ∧ 0 < Ck ∧ ∀ Q : ℕ, Qk ≤ Q →
            volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
              P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
              |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
              ∃ α : Fin n → ℂ,
                P.map (Int.castRingHom ℂ) =
                  Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
                (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
                5 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ < ‖(x : ℂ) - α ⟨1, by omega⟩‖ ∧
                |(P.leadingCoeff : ℝ)| *
                  ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ <
                  (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
                (Q : ℝ) ^ (-(k : ℝ) + δ₂) ≤
                  (|(P.leadingCoeff : ℝ)| *
                    ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖) *
                    ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖} ≤
              ENNReal.ofReal (Ck * (Q : ℝ) ^ (-γk)) := by
        intro k hk
        have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkn : k < n := (Finset.mem_Ico.mp hk).2
        obtain ⟨γ_ih, C_ih, Q_ih, hγih_pos, hCih_pos, hQ_ih⟩ :=
          hIH k (by omega) hkn ha hab hb (Cε := (2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ k) (m₀ := 1) (δ₀ := δ₁)
            (by positivity) one_pos (by linarith) (by linarith)
        exact measure_deg_n_band_slack_pow n k hn3 (by omega) (by omega) ha hab hb hCε hδ₀
          hδ₀₁ hδ₁₂ hγih_pos hCih_pos (Q_k := max 1 Q_ih) (fun Q hQ => by
            have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
            have hQ_ih_le : Q_ih ≤ Q := (le_max_right _ _).trans hQ
            have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
            have hsub : {y ∈ Set.Icc a b | ∃ D ∈ (boundedPolys k (2 * Q)).erase 0,
                |evalR D y| ≤ (2 : ℝ) ^ (n + 3) * (Q : ℝ) ^ (-(k : ℝ) + δ₁) ∧ |derivR D y| < 1} ⊆
              {y ∈ Set.Icc a b | ∃ D ∈ (boundedPolys k (2 * Q)).erase 0,
                |evalR D y| ≤ ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ k) * ((2 * Q : ℕ) : ℝ) ^ (-(k : ℝ) + δ₁) ∧
                |derivR D y| < 1} := by
              intro y ⟨hy, D, hD, hDe, hDd⟩
              refine ⟨hy, D, hD, hDe.trans ?_, hDd⟩
              have hmul : ((2 * Q : ℕ) : ℝ) ^ (-(k : ℝ) + δ₁) =
                  (2 : ℝ) ^ (-(k : ℝ) + δ₁) * (Q : ℝ) ^ (-(k : ℝ) + δ₁) := by
                push_cast; exact Real.mul_rpow (by norm_num) hQ_pos.le
              rw [hmul]
              have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) + δ₁) := by
                rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                exact Real.one_le_rpow (by norm_num) (by linarith)
              calc (2 : ℝ) ^ (n + 3) * (Q : ℝ) ^ (-(k : ℝ) + δ₁)
                  = (2 : ℝ) ^ (n + 3) * 1 * (Q : ℝ) ^ (-(k : ℝ) + δ₁) := by ring
                _ ≤ (2 : ℝ) ^ (n + 3) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) + δ₁)) *
                      (Q : ℝ) ^ (-(k : ℝ) + δ₁) := by gcongr
                _ = ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ k) *
                      ((2 : ℝ) ^ (-(k : ℝ) + δ₁) * (Q : ℝ) ^ (-(k : ℝ) + δ₁)) := by ring
            have h2Q_ge : Q_ih ≤ 2 * Q := hQ_ih_le.trans (by omega)
            refine (measure_mono hsub).trans ((hQ_ih (2 * Q) h2Q_ge).trans (ENNReal.ofReal_le_ofReal ?_))
            have hle : ((2 * Q : ℕ) : ℝ) ^ (-γ_ih) ≤ (Q : ℝ) ^ (-γ_ih) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg hQ_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hQ_pos _)
                (Real.rpow_le_rpow hQ_pos.le (by push_cast; linarith) hγih_pos.le)
            exact mul_le_mul_of_nonneg_left hle hCih_pos.le)
      -- (c5) Thin band at η = δ₂
      obtain ⟨C_tb, Q_tb, hCtb_pos, hQ_tb⟩ :=
        measure_deg_n_thin_band_slack_pow hn3 a b Cε δ₀ δ₂ ha hb hCε hδ₀ (by linarith) hδ₀_lt hδ₂_lt
      -- Combine intermediate bands k ∈ [3, n) into a single uniform bound
      let Kset : Finset ℕ := Finset.Ico 3 n
      have hmid_all : ∃ (γ_mid C_mid : ℝ) (Q_mid : ℕ), 0 < γ_mid ∧ 0 < C_mid ∧ ∀ Q : ℕ, Q_mid ≤ Q →
          volume {x ∈ Set.Icc a b | ∃ k ∈ Kset, ∃ P ∈ (boundedPolys n Q).erase 0,
            P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
            |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
            ∃ α : Fin n → ℂ,
              P.map (Int.castRingHom ℂ) =
                Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
              (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
              5 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ < ‖(x : ℂ) - α ⟨1, by omega⟩‖ ∧
              |(P.leadingCoeff : ℝ)| *
                ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ <
                (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
              (Q : ℝ) ^ (-(k : ℝ) + δ₂) ≤
                (|(P.leadingCoeff : ℝ)| *
                  ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖) *
                  ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖} ≤
            ENNReal.ofReal (C_mid * (Q : ℝ) ^ (-γ_mid)) := by
        choose γf Cf Qf hγf hCf hQf using fun (k : {k // k ∈ Kset}) => hband_step k.1 k.2
        by_cases hne : Kset.Nonempty
        · have hne' : (Finset.univ : Finset {k // k ∈ Kset}).Nonempty := by
            obtain ⟨k, hk⟩ := hne; exact ⟨⟨k, hk⟩, Finset.mem_univ _⟩
          let γ_mid := Finset.univ.inf' hne' γf
          let C_mid := ∑ k : {k // k ∈ Kset}, Cf k
          let Q_mid := max 1 (Finset.univ.sup' hne' Qf)
          have hγm_pos : 0 < γ_mid := by
            rw [Finset.lt_inf'_iff]; exact fun k _ => hγf k
          have hCm_pos : 0 < C_mid :=
            Finset.sum_pos (fun k _ => hCf k) hne'
          refine ⟨γ_mid, C_mid, Q_mid, hγm_pos, hCm_pos, fun Q hQ => ?_⟩
          have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast (le_max_left 1 _).trans hQ
          have hsub_u : {x ∈ Set.Icc a b | ∃ k ∈ Kset, ∃ P ∈ (boundedPolys n Q).erase 0,
              P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
              |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
              ∃ α : Fin n → ℂ,
                P.map (Int.castRingHom ℂ) =
                  Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
                (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
                5 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ < ‖(x : ℂ) - α ⟨1, by omega⟩‖ ∧
                |(P.leadingCoeff : ℝ)| *
                  ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ <
                  (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
                (Q : ℝ) ^ (-(k : ℝ) + δ₂) ≤
                  (|(P.leadingCoeff : ℝ)| *
                    ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖) *
                    ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖} ⊆
            ⋃ k : {k // k ∈ Kset}, {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
              P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
              |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
              ∃ α : Fin n → ℂ,
                P.map (Int.castRingHom ℂ) =
                  Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
                (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
                5 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ < ‖(x : ℂ) - α ⟨1, by omega⟩‖ ∧
                |(P.leadingCoeff : ℝ)| *
                  ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ <
                  (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
                (Q : ℝ) ^ (-(k.1 : ℝ) + δ₂) ≤
                  (|(P.leadingCoeff : ℝ)| *
                    ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖) *
                    ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖} := by
            intro x ⟨hx, k, hk, rest⟩; exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hx, rest⟩
          calc volume _
              ≤ ∑ k : {k // k ∈ Kset}, volume _ := (measure_mono hsub_u).trans (measure_iUnion_fintype_le _ _)
            _ ≤ ∑ k : {k // k ∈ Kset}, ENNReal.ofReal (Cf k * (Q : ℝ) ^ (-γf k)) :=
                Finset.sum_le_sum fun k _ =>
                  hQf k Q ((Finset.le_sup' Qf (Finset.mem_univ k)).trans ((le_max_right _ _).trans hQ))
            _ ≤ ∑ k : {k // k ∈ Kset}, ENNReal.ofReal (Cf k * (Q : ℝ) ^ (-γ_mid)) :=
                Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (neg_le_neg (Finset.inf'_le γf (Finset.mem_univ k))))
                  (hCf k).le
            _ = ENNReal.ofReal (C_mid * (Q : ℝ) ^ (-γ_mid)) := by
                rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hCf k).le (by positivity))]
                congr 1; dsimp [C_mid]; rw [Finset.sum_mul]
        · refine ⟨1, 1, 1, one_pos, one_pos, fun Q _ => ?_⟩
          have hempty : {x ∈ Set.Icc a b | ∃ k ∈ Kset, ∃ P ∈ (boundedPolys n Q).erase 0,
              P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
              |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
              ∃ α : Fin n → ℂ,
                P.map (Int.castRingHom ℂ) =
                  Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
                (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
                5 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ < ‖(x : ℂ) - α ⟨1, by omega⟩‖ ∧
                |(P.leadingCoeff : ℝ)| *
                  ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ <
                  (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
                (Q : ℝ) ^ (-(k : ℝ) + δ₂) ≤
                  (|(P.leadingCoeff : ℝ)| *
                    ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖) *
                    ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖} = ∅ := by
            ext x; simp [Finset.not_nonempty_iff_eq_empty.mp hne]
          rw [hempty, measure_empty]; exact bot_le
      obtain ⟨γ_mid, C_mid, Q_mid, hγmid_pos, hCmid_pos, hQ_mid⟩ := hmid_all
      -- Final union bound across all 7 pieces
      let γ_tb : ℝ := 1 - δ₀ - 4 * δ₂
      have hγtb_pos : 0 < γ_tb := by dsimp [γ_tb]; linarith
      let γ : ℝ := min γ_lt (min γ_red (min γ_nd (min (δ₂ / 4) (min γ_m2 (min γ_mid γ_tb)))))
      have hγ_pos : 0 < γ := lt_min hγlt_pos (lt_min hγred_pos (lt_min hγnd_pos
        (lt_min (by linarith) (lt_min hγm2_pos (lt_min hγmid_pos hγtb_pos)))))
      let C : ℝ := C_lt + C_red + C_nd + C_vt + C_m2 + C_mid + C_tb
      have hC_pos : 0 < C := by positivity
      let Q_5Cε : ℕ := Nat.ceil ((5 * Cε) ^ (1 / (1 - δ₀ - δ₂))) + 2
      let Q₀ : ℕ := max 2 <| max Q_5Cε <| max Q_lt <| max Q_red <| max Q_nd <|
        max Q_vt <| max Q_m2 <| max Q_mid Q_tb
      refine ⟨γ, C, Q₀, hγ_pos, hC_pos, fun Q hQ => ?_⟩
      have hQ_ge2 : 2 ≤ Q := (le_max_left _ _).trans hQ
      have hQ_5Cε : Q_5Cε ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
      have hQ_lt' : Q_lt ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
      have hQ_red' : Q_red ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))
      have hQ_nd' : Q_nd ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))))
      have hQ_vt' : Q_vt ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))))
      have hQ_m2' : Q_m2 ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))))))
      have hQ_mid' : Q_mid ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))))))
      have hQ_tb' : Q_tb ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))))))
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
      have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
      have h5Cε_thr : 5 * Cε * (Q : ℝ) ^ (-(1 - δ₀ - δ₂)) < 1 :=
        rpow_thr_lt hQ_pos (by positivity) (by linarith) hQ_5Cε
      let z0 : Fin n := ⟨0, by omega⟩
      let z1 : Fin n := ⟨1, by omega⟩
      let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)
      let E_lt := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys (n - 1) Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-((n - 1 : ℕ) : ℝ) + δ₀) ∧ |derivR P x| < m₀}
      let E_red := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ ¬Irreducible P ∧ |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)}
      let E_nd := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧ |derivR P x| < m₀ ∧
        ∃ α₁ : ℂ, Polynomial.aeval α₁ P = 0 ∧
          ‖(x : ℂ) - α₁‖ ≤ (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀ + 1 / 4)}
      let E_vt := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
            (Q : ℝ) ^ (-((n - 1 : ℝ) + δ₂))}
      let E_m2 := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          5 * ‖(x : ℂ) - α z0‖ < ‖(x : ℂ) - α z1‖ ∧
          |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ < (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          (Q : ℝ) ^ (-(2 : ℝ) + δ₂) ≤
            (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) * ‖α z0 - α z1‖}
      let E_mid := {x ∈ Set.Icc a b | ∃ k ∈ Kset, ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          5 * ‖(x : ℂ) - α z0‖ < ‖(x : ℂ) - α z1‖ ∧
          |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ < (Q : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          (Q : ℝ) ^ (-(k : ℝ) + δ₂) ≤
            (|(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) * ‖α z0 - α z1‖}
      let E_tb := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (Q : ℝ) ^ (-((n - 1 : ℝ) + δ₂)) ≤
            (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 ∧
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
            (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - δ₂))}
      have hcover : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧ |derivR P x| < m₀} ⊆
          E_lt ∪ (E_red ∪ (E_nd ∪ (E_vt ∪ (E_m2 ∪ (E_mid ∪ E_tb))))) := by
        intro x ⟨hx_ab, P₀, hP₀_mem, hP₀_ev, hP₀_dv⟩
        -- Replace P₀ by its primitive part P = P₀.primPart
        have hP₀_ne : P₀ ≠ 0 := (Finset.mem_erase.mp hP₀_mem).1
        have hP₀_deg : P₀.natDegree ≤ n := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₀_mem).2).1
        have hP₀_h : polyHeight P₀ ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP₀_mem).2).2
        let c : ℤ := P₀.content
        let P : ℤ[X] := P₀.primPart
        have hP_eq : P₀ = Polynomial.C c * P := Polynomial.eq_C_content_mul_primPart P₀
        have hc_ne : c ≠ 0 := fun h => hP₀_ne (by rw [hP_eq, h, map_zero, zero_mul])
        have hc_ge1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc_ne
        have hP_prim : P.IsPrimitive := Polynomial.isPrimitive_primPart P₀
        have hP_ne : P ≠ 0 := hP_prim.ne_zero
        have hP_deg_eq : P.natDegree = P₀.natDegree := by
          rw [hP_eq, Polynomial.natDegree_C_mul hc_ne]
        have hP_h : polyHeight P ≤ Q := by
          rw [polyHeight_le_iff]; intro j
          have hc_eq : P₀.coeff j = c * P.coeff j := by rw [hP_eq, Polynomial.coeff_C_mul]
          have h1 : (P.coeff j).natAbs ≤ (P₀.coeff j).natAbs := by
            rw [hc_eq, Int.natAbs_mul]
            exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc_ne)
          exact h1.trans ((polyHeight_le_iff P₀ Q).mp hP₀_h j)
        have hP_mem : P ∈ (boundedPolys n Q).erase 0 :=
          Finset.mem_erase.mpr ⟨hP_ne, mem_boundedPolys_iff.mpr ⟨by omega, hP_h⟩⟩
        have hP_ev : |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) := by
          have : evalR P₀ x = (c : ℝ) * evalR P x := by
            simp [evalR, hP_eq, Polynomial.map_mul]
          have h1 : |evalR P x| ≤ |evalR P₀ x| := by
            rw [this, abs_mul]
            exact le_mul_of_one_le_left (abs_nonneg _) hc_ge1
          exact h1.trans hP₀_ev
        have hP_dv : |derivR P x| < m₀ := by
          have : derivR P₀ x = (c : ℝ) * derivR P x := by
            simp [derivR, hP_eq, Polynomial.map_mul]
          have h1 : |derivR P x| ≤ |derivR P₀ x| := by
            rw [this, abs_mul]
            exact le_mul_of_one_le_left (abs_nonneg _) hc_ge1
          exact h1.trans_lt hP₀_dv
        by_cases hlt_deg : P.natDegree < n
        · left
          refine ⟨hx_ab, P, Finset.mem_erase.mpr ⟨hP_ne, mem_boundedPolys_iff.mpr ⟨by omega, hP_h⟩⟩, ?_, hP_dv⟩
          refine hP_ev.trans (mul_le_mul_of_nonneg_left ?_ hCε.le)
          exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith)
        · have hP_deg : P.natDegree = n := by omega
          by_cases hPirr : Irreducible P
          · obtain ⟨α, hfac, hord⟩ := exists_ordered_roots_fin hP_ne hP_deg x
            let lam : ℝ := |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
            let Δ₁ : ℝ := ‖α z0 - α z1‖
            let Λ₂ : ℝ := |(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖
            by_cases hsep : 5 * ‖(x : ℂ) - α z0‖ < ‖(x : ℂ) - α z1‖
            · by_cases hlam : (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ lam
              · -- Non-degenerate case (E_nd)
                right; right; left
                refine ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hPirr, hP_ev, hP_dv, α z0, ?_, ?_⟩
                · rw [Polynomial.aeval_def, ← Polynomial.eval_map,
                      show (algebraMap ℤ ℂ) = Int.castRingHom ℂ from rfl, hfac,
                      Polynomial.eval_mul, Polynomial.eval_prod]
                  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ z0) (by simp))
                · have hev_eq := abs_evalR_of_fac_fin x hfac
                  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => ‖(x : ℂ) - α j‖) (Finset.mem_univ z0)] at hev_eq
                  have hdist_le : ∀ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ ≤ 2 * ‖(x : ℂ) - α j‖ := by
                    intro j hj
                    have hj1 : z1 ≤ j := by
                      have hne' : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                      change 1 ≤ j.val; omega
                    have h0j : 5 * ‖(x : ℂ) - α z0‖ ≤ ‖(x : ℂ) - α j‖ := hsep.le.trans (hord z1 j hj1)
                    have htri : ‖α z0 - α j‖ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α z0‖ := by
                      calc ‖α z0 - α j‖ = ‖((x : ℂ) - α j) - ((x : ℂ) - α z0)‖ := by congr 1; ring
                        _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
                    linarith [norm_nonneg ((x : ℂ) - α j)]
                  have hprod_le : ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ ≤
                      (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
                    have hcard : (Finset.univ.erase z0).card = n - 1 := by simp [Finset.card_erase_of_mem]
                    calc ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖
                        ≤ ∏ j ∈ Finset.univ.erase z0, (2 * ‖(x : ℂ) - α j‖) := by
                          gcongr with j hj; exact hdist_le j hj
                      _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖ := by
                          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
                  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
                  have h1 : ‖(x : ℂ) - α z0‖ * lam ≤ (2 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)) := by
                    calc ‖(x : ℂ) - α z0‖ * lam
                        = |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α z0‖ *
                            ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ := by dsimp [lam]; ring
                      _ ≤ |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α z0‖ *
                            ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase z0, ‖(x : ℂ) - α j‖) := by gcongr
                      _ = (2 : ℝ) ^ (n - 1) * |evalR P x| := by rw [hev_eq]; ring
                      _ ≤ (2 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)) := by gcongr
                  have h2 : ‖(x : ℂ) - α z0‖ * (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤
                      (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) := by
                    calc ‖(x : ℂ) - α z0‖ * (Q : ℝ) ^ (-(1 / 4 : ℝ))
                        ≤ ‖(x : ℂ) - α z0‖ * lam := by gcongr
                      _ ≤ (2 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)) := h1
                      _ = (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) := by ring
                  have hpow : (Q : ℝ) ^ (-(n : ℝ) + δ₀) =
                      (Q : ℝ) ^ (-(n : ℝ) + δ₀ + 1 / 4) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
                    rw [← Real.rpow_add hQ_pos]; congr 1; ring
                  rw [hpow, ← mul_assoc] at h2
                  exact le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hQ_pos _)
              · push Not at hlam
                -- lam < Q^(-1/4): check k = 2, then k ∈ [3, n), then very-tight / thin band
                by_cases hk2 : (Q : ℝ) ^ (-(2 : ℝ) + δ₂) ≤ lam * Δ₁
                · right; right; right; right; left
                  exact ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hPirr, hP_ev, α, hfac, hord, hsep, hlam, hk2⟩
                · by_cases hmid : ∃ k ∈ Kset, (Q : ℝ) ^ (-(k : ℝ) + δ₂) ≤ lam * Δ₁
                  · right; right; right; right; right; left
                    obtain ⟨k, hk, hkle⟩ := hmid
                    exact ⟨hx_ab, k, hk, P, hP_mem, hP_prim, hP_deg, hPirr, hP_ev, α, hfac, hord, hsep, hlam, hkle⟩
                  · -- lam * Δ₁ < Q^(-(n - 1) + δ₂)
                    have hlamΔ_lt : lam * Δ₁ < (Q : ℝ) ^ (-((n - 1 : ℝ) - δ₂)) := by
                      rw [show -((n - 1 : ℝ) - δ₂) = -((n - 1 : ℕ) : ℝ) + δ₂ by
                        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring]
                      by_cases hn3_eq : n = 3
                      · subst hn3_eq; exact lt_of_not_ge (by simpa using hk2)
                      · push Not at hmid
                        exact hmid (n - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                    have hΛd1_ub : Λ₂ * ‖(x : ℂ) - α z1‖ ^ 2 < (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - δ₂)) := by
                      have hΔ_ge : (4 / 5 : ℝ) * ‖(x : ℂ) - α z1‖ ≤ Δ₁ := by
                        have htri : ‖(x : ℂ) - α z1‖ ≤ ‖(x : ℂ) - α z0‖ + Δ₁ := by
                          calc ‖(x : ℂ) - α z1‖ = ‖((x : ℂ) - α z0) + (α z0 - α z1)‖ := by congr 1; ring
                            _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α z1‖ := norm_add_le _ _
                        linarith
                      have htail_ge : ∀ j ∈ tail, (4 / 5 : ℝ) * ‖(x : ℂ) - α j‖ ≤ ‖α z0 - α j‖ := by
                        intro j hj
                        have hj1 : z1 ≤ j := by
                          change 1 ≤ j.val; have := (Finset.mem_filter.mp hj).2; omega
                        have h0j : 5 * ‖(x : ℂ) - α z0‖ ≤ ‖(x : ℂ) - α j‖ := hsep.le.trans (hord z1 j hj1)
                        have htri : ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := by
                          calc ‖(x : ℂ) - α j‖ = ‖((x : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
                            _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _
                        linarith
                      have hsplit_er : (Finset.univ.erase z0) = insert z1 tail := by
                        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
                          tail, Finset.mem_filter]
                        constructor
                        · intro hj
                          by_cases h1 : j.val = 1
                          · exact Or.inl (Fin.ext h1)
                          · exact Or.inr (by
                              have h0 : j.val ≠ 0 := fun h => hj (Fin.ext (by simpa [z0] using h))
                              exact ⟨trivial, by omega⟩)
                        · rintro (rfl | hj)
                          · intro h; have := congr_arg Fin.val h; dsimp [z0, z1] at this; omega
                          · intro h; have := congr_arg Fin.val h; dsimp [z0] at this; omega
                      have hz1_nt : z1 ∉ tail := by simp [tail, z1]
                      have hlam_eq : lam = |(P.leadingCoeff : ℝ)| * Δ₁ * ∏ j ∈ tail, ‖α z0 - α j‖ := by
                        dsimp [lam]; rw [hsplit_er, Finset.prod_insert hz1_nt]; dsimp [Δ₁]; ring
                      have hprod_ge : ∏ j ∈ tail, ((1 / 2 : ℝ) * ‖(x : ℂ) - α j‖) ≤ ∏ j ∈ tail, ‖α z0 - α j‖ := by
                        gcongr with j hj
                        linarith [htail_ge j hj, norm_nonneg ((x : ℂ) - α j)]
                      have hcard_t : tail.card = n - 2 := by
                        rw [show tail = (Finset.univ.erase z0).erase z1 by
                          rw [hsplit_er, Finset.erase_insert hz1_nt]]
                        rw [Finset.card_erase_of_mem (by rw [hsplit_er]; exact Finset.mem_insert_self _ _),
                            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                        omega
                      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_t] at hprod_ge
                      have hΛ_ge : (1 / 2 : ℝ) ^ (n - 2) * Λ₂ ≤ |(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖α z0 - α j‖ := by
                        dsimp [Λ₂]
                        calc (1 / 2 : ℝ) ^ (n - 2) * (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖)
                            = |(P.leadingCoeff : ℝ)| * ((1 / 2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) := by ring
                          _ ≤ |(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖α z0 - α j‖ := by gcongr
                      have hd1_le : (1 / 2 : ℝ) * ‖(x : ℂ) - α z1‖ ≤ Δ₁ := by
                        linarith [hΔ_ge, norm_nonneg ((x : ℂ) - α z1)]
                      have hΛd1_le : Λ₂ * ‖(x : ℂ) - α z1‖ ^ 2 ≤ (2 : ℝ) ^ n * (lam * Δ₁) := by
                        have hmul_le : ((1 / 2 : ℝ) ^ (n - 2) * Λ₂) * ((1 / 2 : ℝ) * ‖(x : ℂ) - α z1‖) ^ 2 ≤
                            (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖α z0 - α j‖) * Δ₁ ^ 2 := by
                          gcongr
                        have hrhs : (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖α z0 - α j‖) * Δ₁ ^ 2 = lam * Δ₁ := by
                          rw [hlam_eq]; ring
                        rw [hrhs] at hmul_le
                        have hpow2 : ((1 / 2 : ℝ) ^ (n - 2)) * (1 / 2 : ℝ) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
                          rw [mul_comm, ← pow_add, show 2 + (n - 2) = n by omega, one_div, inv_pow]
                        have hrewrite : ((1 / 2 : ℝ) ^ (n - 2) * Λ₂) * ((1 / 2 : ℝ) * ‖(x : ℂ) - α z1‖) ^ 2 =
                            ((2 : ℝ) ^ n)⁻¹ * (Λ₂ * ‖(x : ℂ) - α z1‖ ^ 2) := by
                          rw [mul_pow, ← hpow2]; ring
                        rw [hrewrite] at hmul_le
                        have hpos2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
                        have := mul_le_mul_of_nonneg_left hmul_le hpos2n.le
                        rwa [← mul_assoc, mul_inv_cancel₀ hpos2n.ne', one_mul] at this
                      calc Λ₂ * ‖(x : ℂ) - α z1‖ ^ 2
                          ≤ (2 : ℝ) ^ n * (lam * Δ₁) := hΛd1_le
                        _ < (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - δ₂)) := by gcongr
                    by_cases hvt : Λ₂ * ‖(x : ℂ) - α z1‖ ^ 2 < (Q : ℝ) ^ (-((n - 1 : ℝ) + δ₂))
                    · right; right; right; left
                      exact ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hPirr, α, hfac, hord, hvt⟩
                    · right; right; right; right; right; right
                      push Not at hvt
                      exact ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hPirr, hP_ev, α, hfac, hord, hvt, hΛd1_ub⟩
            · -- ‖x - α z1‖ ≤ 5 * ‖x - α z0‖ => very-tight cluster E_vt
              push Not at hsep
              right; right; right; left
              refine ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hPirr, α, hfac, hord, ?_⟩
              have hev_eq := abs_evalR_of_fac_fin x hfac
              rw [norm_prod_fin_split_two hn3] at hev_eq
              have hΛd1_le : Λ₂ * ‖(x : ℂ) - α z1‖ ^ 2 ≤ 5 * |evalR P x| := by
                dsimp [Λ₂]; rw [hev_eq]
                calc (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2
                    = (|(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α z1‖ * ∏ j ∈ tail, ‖(x : ℂ) - α j‖)) *
                        ‖(x : ℂ) - α z1‖ := by ring
                  _ ≤ (|(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α z1‖ * ∏ j ∈ tail, ‖(x : ℂ) - α j‖)) *
                        (5 * ‖(x : ℂ) - α z0‖) := by gcongr
                  _ = 5 * (|(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α z0‖ * (‖(x : ℂ) - α z1‖ *
                        ∏ j ∈ tail, ‖(x : ℂ) - α j‖))) := by ring
              have hpow_eq : (Q : ℝ) ^ (-(n : ℝ) + δ₀) =
                  (Q : ℝ) ^ (-(1 - δ₀ - δ₂)) * (Q : ℝ) ^ (-((n - 1 : ℝ) + δ₂)) := by
                rw [← Real.rpow_add hQ_pos]; congr 1; ring
              calc Λ₂ * ‖(x : ℂ) - α z1‖ ^ 2
                  ≤ 5 * |evalR P x| := hΛd1_le
                _ ≤ 5 * (Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀)) := by gcongr
                _ = (5 * Cε * (Q : ℝ) ^ (-(1 - δ₀ - δ₂))) * (Q : ℝ) ^ (-((n - 1 : ℝ) + δ₂)) := by
                    rw [hpow_eq]; ring
                _ < 1 * (Q : ℝ) ^ (-((n - 1 : ℝ) + δ₂)) :=
                    mul_lt_mul_of_pos_right h5Cε_thr (Real.rpow_pos_of_pos hQ_pos _)
                _ = (Q : ℝ) ^ (-((n - 1 : ℝ) + δ₂)) := one_mul _
          · right; left
            exact ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hPirr, hP_ev⟩
      have hmono_γ : ∀ (C' γ' : ℝ), 0 ≤ C' → γ ≤ γ' →
          ENNReal.ofReal (C' * (Q : ℝ) ^ (-γ')) ≤ ENNReal.ofReal (C' * (Q : ℝ) ^ (-γ)) := by
        intro C' γ' hC' hγ'
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (neg_le_neg hγ')) hC')
      have hγ_lt : γ ≤ γ_lt := min_le_left _ _
      have hγ_red : γ ≤ γ_red := (min_le_right _ _).trans (min_le_left _ _)
      have hγ_nd : γ ≤ γ_nd := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hγ_vt : γ ≤ δ₂ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hγ_m2 : γ ≤ γ_m2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hγ_mid : γ ≤ γ_mid := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hγ_tb : γ ≤ γ_tb := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
              |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ) + δ₀) ∧ |derivR P x| < m₀}
          ≤ volume (E_lt ∪ (E_red ∪ (E_nd ∪ (E_vt ∪ (E_m2 ∪ (E_mid ∪ E_tb)))))) := measure_mono hcover
        _ ≤ volume E_lt + (volume E_red + (volume E_nd + (volume E_vt + (volume E_m2 + (volume E_mid + volume E_tb))))) :=
            (measure_union_le _ _).trans <| add_le_add_right ((measure_union_le _ _).trans <|
              add_le_add_right ((measure_union_le _ _).trans <| add_le_add_right ((measure_union_le _ _).trans <|
                add_le_add_right ((measure_union_le _ _).trans <| add_le_add_right (measure_union_le _ _) _) _) _) _) _
        _ ≤ ENNReal.ofReal (C_lt * (Q : ℝ) ^ (-γ)) + (ENNReal.ofReal (C_red * (Q : ℝ) ^ (-γ)) +
              (ENNReal.ofReal (C_nd * (Q : ℝ) ^ (-γ)) + (ENNReal.ofReal (C_vt * (Q : ℝ) ^ (-γ)) +
              (ENNReal.ofReal (C_m2 * (Q : ℝ) ^ (-γ)) + (ENNReal.ofReal (C_mid * (Q : ℝ) ^ (-γ)) +
              ENNReal.ofReal (C_tb * (Q : ℝ) ^ (-γ))))))) :=
            add_le_add ((hQ_lt Q hQ_lt').trans (hmono_γ C_lt γ_lt hClt_pos.le hγ_lt)) <|
            add_le_add ((hQ_red Q hQ_red').trans (hmono_γ C_red γ_red hCred_pos.le hγ_red)) <|
            add_le_add ((hQ_nd Q hQ_nd').trans (hmono_γ C_nd γ_nd hCnd_pos.le hγ_nd)) <|
            add_le_add ((hQ_vt Q hQ_vt').trans (hmono_γ C_vt (δ₂ / 4) hCvt_pos.le hγ_vt)) <|
            add_le_add ((hQ_m2 Q hQ_m2').trans (hmono_γ C_m2 γ_m2 hCm2_pos.le hγ_m2)) <|
            add_le_add ((hQ_mid Q hQ_mid').trans (hmono_γ C_mid γ_mid hCmid_pos.le hγ_mid)) <|
              (hQ_tb Q hQ_tb').trans (hmono_γ C_tb γ_tb hCtb_pos.le hγ_tb)
        _ = ENNReal.ofReal (C * (Q : ℝ) ^ (-γ)) := by
            have hq : 0 ≤ (Q : ℝ) ^ (-γ) := by positivity
            rw [← ENNReal.ofReal_add (mul_nonneg hCmid_pos.le hq) (mul_nonneg hCtb_pos.le hq),
                ← ENNReal.ofReal_add (mul_nonneg hCm2_pos.le hq) (by positivity),
                ← ENNReal.ofReal_add (mul_nonneg hCvt_pos.le hq) (by positivity),
                ← ENNReal.ofReal_add (mul_nonneg hCnd_pos.le hq) (by positivity),
                ← ENNReal.ofReal_add (mul_nonneg hCred_pos.le hq) (by positivity),
                ← ENNReal.ofReal_add (mul_nonneg hClt_pos.le hq) (by positivity)]
            congr 1; dsimp [C]; ring

/-! ### 5. Unconditional Beresnevich (1999) Theorem 2.1 & Corollary 2.3 for ALL `n ≥ 1` -/

/-- Exact power-law very-small-derivative bound for **ALL `n ≥ 2`** and **ALL `a < b`**. -/
theorem measure_very_small_deriv_all_n_unconditional (n : ℕ) (hn : 2 ≤ n)
    {a b Cε m₀ : ℝ} (_hab : a < b) (hCε : 0 < Cε) (hm₀ : 0 < m₀) :
    ∃ (δ C : ℝ) (Q₀ : ℕ), 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
  let Kset : Finset ℤ := Finset.Icc ⌊a - 1 / 2⌋ ⌈b + 1 / 2⌉
  have hK_ne : Kset.Nonempty := ⟨⌊a - 1 / 2⌋, Finset.mem_Icc.mpr ⟨le_rfl, by
    have h1 : (⌊a - 1 / 2⌋ : ℝ) ≤ a - 1 / 2 := Int.floor_le _
    have h2 : b + 1 / 2 ≤ (⌈b + 1 / 2⌉ : ℝ) := Int.le_ceil _
    exact_mod_cast (by linarith : (⌊a - 1 / 2⌋ : ℝ) ≤ (⌈b + 1 / 2⌉ : ℝ))⟩⟩
  have hpiece : ∀ k : ℤ, ∃ (δk Ck : ℝ) (Qk : ℕ), 0 < δk ∧ 0 < Ck ∧ ∀ Q : ℕ, Qk ≤ Q →
      volume {x ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) |
        ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ≤
        ENNReal.ofReal (Ck * (Q : ℝ) ^ (-δk)) := by
    intro k
    let M : ℕ := (n + 1) * (1 + k.natAbs) ^ n
    have hM_ge1 : 1 ≤ M := Nat.mul_pos (Nat.succ_pos n) (Nat.one_le_pow _ _ (by omega))
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let Cε' : ℝ := Cε * (M : ℝ) ^ n
    obtain ⟨δk, Ck, Qk, hδk_pos, hCk_pos, hQk⟩ :=
      hasSlackPowBound_all_n n hn (a := -(1 / 2 : ℝ)) (b := 1 / 2)
        (Cε := Cε') (m₀ := m₀) (δ₀ := 1 / 40) le_rfl (by norm_num) le_rfl
        (by positivity) hm₀ (by norm_num) (by norm_num)
    refine ⟨δk, Ck, max 1 Qk, hδk_pos, hCk_pos, fun Q hQ => ?_⟩
    have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_Qk : Qk ≤ Q := (le_max_right _ _).trans hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hMQ_ge : Qk ≤ M * Q := hQ_Qk.trans (Nat.le_mul_of_pos_left Q hM_ge1)
    let E_src := {x ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) |
      ∃ P ∈ (boundedPolys n Q).erase 0,
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
    let E_dst := {u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
      ∃ R ∈ (boundedPolys n (M * Q)).erase 0,
        |evalR R u| ≤ Cε' * ((M * Q : ℕ) : ℝ) ^ (-(n : ℝ) + 1 / 40) ∧ |derivR R u| < m₀}
    have hmap_sub : (fun x : ℝ => x - (k : ℝ)) '' E_src ⊆ E_dst := by
      rintro _ ⟨x, ⟨hx, P, hP, hPx, hPdx⟩, rfl⟩
      have hu : x - (k : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      let R : ℤ[X] := P.comp (Polynomial.X - Polynomial.C (-k))
      have hP_ne : P ≠ 0 := (Finset.mem_erase.mp hP).1
      have hP_deg : P.natDegree ≤ n := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).1
      have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
      have hR_deg : R.natDegree ≤ n := by
        dsimp [R]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]; exact hP_deg
      have hR_h : polyHeight R ≤ M * Q := by
        have h := polyHeight_comp_X_sub_C_le P (-k)
        have hpow : (1 + (-k).natAbs) ^ P.natDegree ≤ (1 + k.natAbs) ^ n := by
          rw [Int.natAbs_neg]; exact Nat.pow_le_pow_right (by omega) hP_deg
        calc polyHeight R ≤ (P.natDegree + 1) * polyHeight P * (1 + (-k).natAbs) ^ P.natDegree := h
          _ = (P.natDegree + 1) * (1 + (-k).natAbs) ^ P.natDegree * polyHeight P := by ring
          _ ≤ (n + 1) * (1 + k.natAbs) ^ n * Q := by gcongr
          _ = M * Q := rfl
      have hR_ne : R ≠ 0 := by
        intro h0
        have : P = 0 := by
          have := congrArg (fun q : ℤ[X] => q.comp (Polynomial.X - Polynomial.C k)) h0
          simpa [R, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
            Polynomial.C_comp, sub_neg_eq_add] using this
        exact hP_ne this
      have hR_ev : evalR R (x - (k : ℝ)) = evalR P x := by
        rw [evalR, evalR, Polynomial.eval_map, Polynomial.eval_map]
        dsimp [R]; rw [Polynomial.eval₂_comp]
        have hx_eq : Polynomial.eval₂ (Int.castRingHom ℝ) (x - (k : ℝ)) (Polynomial.X - Polynomial.C (-k)) = x := by
          simp [Polynomial.eval₂_eq_eval_map]
        rw [hx_eq]
      have hR_dv : derivR R (x - (k : ℝ)) = derivR P x := by
        have hd : Polynomial.derivative R = (Polynomial.derivative P).comp (Polynomial.X - Polynomial.C (-k)) := by
          dsimp [R]; rw [Polynomial.derivative_comp]; simp
        rw [derivR, derivR, hd, Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_comp]
        have hx_eq : Polynomial.eval₂ (Int.castRingHom ℝ) (x - (k : ℝ)) (Polynomial.X - Polynomial.C (-k)) = x := by
          simp [Polynomial.eval₂_eq_eval_map]
        rw [hx_eq]
      refine ⟨hu, R, Finset.mem_erase.mpr ⟨hR_ne, mem_boundedPolys_iff.mpr ⟨hR_deg, hR_h⟩⟩, ?_,
        by rwa [hR_dv]⟩
      rw [hR_ev]
      have hMQ_pos : (0 : ℝ) < ((M * Q : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hM_ge1 (by omega))
      have hMQ_ge1R : (1 : ℝ) ≤ ((M * Q : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hM_ge1 (by omega))
      have hinv : Cε * (Q : ℝ)⁻¹ ^ n = Cε' * ((M * Q : ℕ) : ℝ) ^ (-(n : ℝ)) := by
        dsimp [Cε']; rw [Real.rpow_neg hMQ_pos.le, Real.rpow_natCast]
        push_cast; rw [mul_pow, mul_inv]; field_simp [hM_pos.ne', hQ_pos.ne']
        rw [one_div, inv_pow]; field_simp [hQ_pos.ne']
      exact hPx.trans (by
        rw [hinv]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hMQ_ge1R (by linarith)) (by positivity))
    have hvol_eq : volume E_src = volume ((fun x : ℝ => x - (k : ℝ)) '' E_src) := by
      have himg : (fun x : ℝ => x - (k : ℝ)) '' E_src = (fun x : ℝ => x + (k : ℝ)) ⁻¹' E_src := by
        ext u; constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro hu; exact ⟨u + (k : ℝ), hu, by ring⟩
      rw [himg, measure_preimage_add_right]
    have hMQ_le : ((M * Q : ℕ) : ℝ) ^ (-δk) ≤ (Q : ℝ) ^ (-δk) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hQ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hQ_pos _)
        (Real.rpow_le_rpow hQ_pos.le (by exact_mod_cast Nat.le_mul_of_pos_left Q hM_ge1) hδk_pos.le)
    calc volume E_src = volume ((fun x : ℝ => x - (k : ℝ)) '' E_src) := hvol_eq
      _ ≤ volume E_dst := measure_mono hmap_sub
      _ ≤ ENNReal.ofReal (Ck * ((M * Q : ℕ) : ℝ) ^ (-δk)) := hQk (M * Q) hMQ_ge
      _ ≤ ENNReal.ofReal (Ck * (Q : ℝ) ^ (-δk)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMQ_le hCk_pos.le)
  choose δk Ck Qk hδk_pos hCk_pos hQk using hpiece
  let δ : ℝ := Kset.inf' hK_ne δk
  have hδ_pos : 0 < δ := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hK_ne δk
    rw [show δ = δk k from hk]; exact hδk_pos k
  let C : ℝ := ∑ k ∈ Kset, Ck k
  have hC_pos : 0 < C := by
    obtain ⟨k, hk⟩ := hK_ne
    exact lt_of_lt_of_le (hCk_pos k) (Finset.single_le_sum (fun j _ => (hCk_pos j).le) hk)
  let Q₀ : ℕ := max 1 (Kset.sup Qk)
  refine ⟨δ, C, Q₀, hδ_pos, hC_pos, fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
  have hQ_sup : Kset.sup Qk ≤ Q := (le_max_right _ _).trans hQ
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} ⊆
      ⋃ k ∈ Kset, {x ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) |
        ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} := by
    intro x ⟨hx, hex⟩
    let k : ℤ := ⌊x + 1 / 2⌋
    have hk_mem : k ∈ Kset := Finset.mem_Icc.mpr ⟨by
      have h1 : a - 1 / 2 ≤ x + 1 / 2 := by linarith [hx.1]
      exact Int.floor_mono h1, by
      have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
      have h2 : b + 1 / 2 ≤ (⌈b + 1 / 2⌉ : ℝ) := Int.le_ceil _
      exact_mod_cast (by linarith [hx.2] : (⌊x + 1 / 2⌋ : ℝ) ≤ (⌈b + 1 / 2⌉ : ℝ))⟩
    refine Set.mem_biUnion hk_mem ⟨⟨?_, ?_⟩, hex⟩
    · have : (k : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2); linarith
    · have : x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2); linarith
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀}
      ≤ ∑ k ∈ Kset, volume {x ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) |
          ∃ P ∈ (boundedPolys n Q).erase 0,
            |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Kset, ENNReal.ofReal (Ck k * (Q : ℝ) ^ (-δ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hQk_le : Qk k ≤ Q := (Finset.le_sup hk).trans hQ_sup
        have hδ_le : δ ≤ δk k := Finset.inf'_le δk hk
        exact (hQk k Q hQk_le).trans (ENNReal.ofReal_le_ofReal <|
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)) (hCk_pos k).le)
    _ = ENNReal.ofReal (C * (Q : ℝ) ^ (-δ)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hCk_pos k).le (by positivity)),
            ← Finset.sum_mul]

/-- **Beresnevich (1999) Theorem 2.1 (Theorem 3)** — **100% UNCONDITIONAL FOR ALL `n ≥ 1`**. -/
theorem beresnevich_regular_system_unconditional (n : ℕ) (hn : 1 ≤ n) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), a < b →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧
              ((naiveHeight (α : ℂ) : ℝ) / (1 + |α|) ^ n) ^ (n + 1) ≤ (T : ℝ)) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (T : ℝ)⁻¹ ≤ |α - β|) ∧
            C₁ * (b - a) * (T : ℝ) ≤ (R.card : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1; exact beresnevich_regular_system_one_main
  · have hn2 : 2 ≤ n := by omega
    exact beresnevich_regular_system_of_pow_decay n hn2 (fun hab hCε hm₀ =>
      measure_very_small_deriv_all_n_unconditional n hn2 hab hCε hm₀)

/-- **Beresnevich (1999) Corollary 2.3** — **100% UNCONDITIONAL FOR ALL `n ≥ 1`**. -/
theorem corollary_2_3_unconditional (n : ℕ) (hn : 1 ≤ n) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ ≤ 1 ∧
      ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          let H : ℝ := (2 : ℝ) ^ n * (T : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))
          ∃ R : Finset ℝ,
            (∀ α ∈ R, IsAlgebraic ℚ (α : ℂ) ∧ (minpoly ℚ (α : ℂ)).natDegree = n ∧
              α ∈ Set.Icc a b ∧ (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
            (∀ α ∈ R, ∀ β ∈ R, α ≠ β →
              (2 : ℝ) ^ (n * (n + 1)) * H ^ (-((n : ℝ) + 1)) ≤ |α - β|) ∧
            (C₁ * (2 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 1)))) * H ^ (n + 1) * (b - a) ≤ (R.card : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1; exact corollary_2_3_one
  · have hn2 : 2 ≤ n := by omega
    exact corollary_2_3_of_pow_decay n hn2 (fun hab hCε hm₀ =>
      measure_very_small_deriv_all_n_unconditional n hn2 hab hCε hm₀)

end ExactOrderAlgebraic.Beresnevich
