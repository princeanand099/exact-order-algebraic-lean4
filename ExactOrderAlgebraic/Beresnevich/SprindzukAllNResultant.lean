import ExactOrderAlgebraic.Beresnevich.SprindzukTightCluster
import Mathlib.Tactic

/-!
# General Degree-`n` Resultant Separation & `k = 2` Thin-Band Closure (`n ≥ 3`)

This module builds directly on `SprindzukTightCluster`, `SprindzukDegThree`,
`SprindzukClusterClosure`, and `SprindzukNearMult` (without modifying any existing file)
and closes the entire `k = 2` sub-`(n - 1)` regime **100% unconditionally for ALL `n ≥ 3`**:

1. **`deg_n_resultant_upper_bound`**: general degree-`n` pairwise resultant bound for any
   `n ≥ 3`, `1 ≤ k ≤ n - 1`, and two non-associated primitive irreducible polynomials
   `P, R ∈ (boundedPolys n Q).erase 0` of exact degree `n`:
   - `1 ≤ ‖Polynomial.resultant (P.map (Int.castRingHom ℂ)) (R.map (Int.castRingHom ℂ))‖`,
   - `|lc(P)| ^ n * ∏_{i ≥ k} ‖R(α i)‖ ≤ 2 ^ (n * (n - k)) * ((n + 1) * Q) ^ (2 * n - k)`,
   - hence if `‖R(α i)‖ ≤ B i` for `i < k`, then
     `1 ≤ 2 ^ (n * (n - k)) * ((n + 1) * Q) ^ (2 * n - k) * ∏_{i < k} B i`.
2. **`deg_n_discriminant_k2_lower_bound`**: general degree-`n` discriminant lower bound
   in terms of `Λ_2 = |a_n| * ∏_{j ≥ 2} d_j` and `d_1`.
3. **`measure_deg_n_very_tight_cluster_pow`**: unconditional power-law bound
   `≤ ENNReal.ofReal (C' * Q ^ (-(η / 4)))` on `Λ_2 * d_1 ^ 2 < Q ^ (-(n - 1 + η))`
   for **ALL `n ≥ 3`** and ANY `η > 0`, proved via `M = 2` pointwise multiplicity.
4. **`measure_deg_n_thin_band_pow`**: unconditional power-law bound
   `≤ ENNReal.ofReal (C' * Q ^ (-(3 / 5)))` on the thin band
   `Q ^ (-(n - 1) - 1/10) ≤ Λ_2 * d_1 ^ 2 < 2 ^ n * Q ^ (-(n - 1) + 1/10)`
   for **ALL `n ≥ 3`**, proved via asymmetric `k = 2` resultant separation and `M = 2`.
5. **`measure_deg_n_below_n_sub_1_pow`**: unconditional closure of the entire regime
   `‖P'(α 0)‖ * ‖α 0 - α 1‖ < Q ^ (-(n - 1) + 1/10)` for **ALL `n ≥ 3`**.
-/

open scoped BigOperators Polynomial ENNReal
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. General degree-`n` factorization and Mahler helpers -/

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

/-- **General degree-`n` pairwise resultant upper bound**: for any `n ≥ 3`, `1 ≤ k ≤ n - 1`, and
two non-associated primitive irreducible polynomials `P, R ∈ (boundedPolys n Q).erase 0` of exact
degree `n` with complex root factorizations `α, β : Fin n → ℂ`:
1. `1 ≤ ‖Polynomial.resultant (P.map (Int.castRingHom ℂ)) (R.map (Int.castRingHom ℂ))‖`,
2. `|lc(P)| ^ n * ∏_{i ≥ k} ‖R(α i)‖ ≤ 2 ^ (n * (n - k)) * ((n + 1) * Q) ^ (2 * n - k)`,
3. If `0 ≤ B i` and `‖R(α i)‖ ≤ B i` for `i < k`, then
   `1 ≤ 2 ^ (n * (n - k)) * ((n + 1) * Q) ^ (2 * n - k) * ∏_{i < k} B i`. -/
theorem deg_n_resultant_upper_bound {P R : ℤ[X]} {n k Q : ℕ} {α β : Fin n → ℂ} {B : Fin n → ℝ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hP_mem : P ∈ (boundedPolys n Q).erase 0) (hR_mem : R ∈ (boundedPolys n Q).erase 0)
    (hP_prim : P.IsPrimitive) (hR_prim : R.IsPrimitive)
    (hP_irr : Irreducible P) (hR_irr : Irreducible R)
    (hP_deg : P.natDegree = n) (hR_deg : R.natDegree = n)
    (hnot_assoc : ¬ Associated P R)
    (hfacP : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hfacR : R.map (Int.castRingHom ℂ) =
      Polynomial.C (R.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (β j)))
    (_hB_nn : ∀ i : Fin n, i.val < k → 0 ≤ B i)
    (hB_le : ∀ i : Fin n, i.val < k → ‖Polynomial.eval (α i) (R.map (Int.castRingHom ℂ))‖ ≤ B i) :
    1 ≤ ‖Polynomial.resultant (P.map (Int.castRingHom ℂ)) (R.map (Int.castRingHom ℂ))‖ ∧
    |(P.leadingCoeff : ℝ)| ^ n *
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val),
        ‖Polynomial.eval (α i) (R.map (Int.castRingHom ℂ))‖ ≤
      (2 : ℝ) ^ (n * (n - k)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - k) ∧
    1 ≤ (2 : ℝ) ^ (n * (n - k)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - k) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), B i := by
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hR_ne : R ≠ 0 := hR_irr.ne_zero
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2).2
  have hR_h : polyHeight R ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hR_mem).2).2
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Rc : ℂ[X] := R.map (Int.castRingHom ℂ)
  have hPc_deg : Pc.natDegree = n := by
    dsimp [Pc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
  have hRc_deg : Rc.natDegree = n := by
    dsimp [Rc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hR_deg]
  have hcast_res : ((Polynomial.resultant P R : ℤ) : ℂ) = Polynomial.resultant Pc Rc := by
    have hmap := Polynomial.resultant_map_map (f := P) (g := R) (m := n) (n := n)
      (φ := Int.castRingHom ℂ)
    have h1 : Polynomial.resultant P R = Polynomial.resultant P R n n := by simp [hP_deg, hR_deg]
    have h2 : Polynomial.resultant Pc Rc = Polynomial.resultant Pc Rc n n := by simp [hPc_deg, hRc_deg]
    rw [h1, h2]; exact hmap.symm
  have hres_ge1 : (1 : ℝ) ≤ ‖Polynomial.resultant Pc Rc‖ := by
    rw [← hcast_res, Complex.norm_intCast]
    exact_mod_cast one_le_abs_resultant_of_prim_irred_not_assoc hP_prim hR_prim hP_irr hR_irr
      (by omega) (by omega) hnot_assoc
  have hres_eq : Polynomial.resultant Pc Rc =
      Pc.leadingCoeff ^ n * ((Pc.roots.map (fun z => Polynomial.eval z Rc)).prod) := by
    have h2 : Polynomial.resultant Pc Rc = Polynomial.resultant Pc Rc n n := by simp [hPc_deg, hRc_deg]
    rw [h2, ← hPc_deg]
    simpa [hPc_deg] using Polynomial.resultant_eq_prod_eval Pc Rc n hRc_deg.le (IsAlgClosed.splits Pc)
  have hlc_norm : ‖Pc.leadingCoeff‖ = |(P.leadingCoeff : ℝ)| := by
    dsimp [Pc]
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.coeff_map]; simp [Complex.norm_intCast]
  have hres_norm : ‖Polynomial.resultant Pc Rc‖ =
      |(P.leadingCoeff : ℝ)| ^ n * ∏ i : Fin n, ‖Polynomial.eval (α i) Rc‖ := by
    rw [hres_eq, norm_mul, norm_pow, hlc_norm, roots_eq_of_fac_fin hP_ne hfacP]
    congr 1
    exact norm_list_prod_map_ofFn α (fun z => Polynomial.eval z Rc)
  let far := Finset.univ.filter (fun i : Fin n => k ≤ i.val)
  let near := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hfar_card : far.card = n - k := card_filter_ge_fin
  have hmahR : mahlerMeasure Rc ≤ ((n + 1 : ℝ) * (Q : ℝ)) := by
    simpa [Rc, Nat.cast_add, Nat.cast_one] using mahlerMeasure_map_int_le hR_deg.le hR_h
  have heval_mah : ∀ i : Fin n,
      ‖Polynomial.eval (α i) Rc‖ ≤ (2 : ℝ) ^ n * (max 1 ‖α i‖) ^ n * mahlerMeasure Rc := by
    intro i
    dsimp [Rc]; rw [norm_eval_of_fac_fin _ hfacR, mahlerMeasure_eq_of_fac_fin hR_ne hfacR]
    calc |(R.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖α i - β j‖
        ≤ |(R.leadingCoeff : ℝ)| * ∏ j : Fin n, (2 * max 1 ‖α i‖ * max 1 ‖β j‖) := by
          gcongr with j _; exact pair_norm_sub_le_max (α i) (β j)
      _ = |(R.leadingCoeff : ℝ)| * ((2 * max 1 ‖α i‖) ^ n * ∏ j : Fin n, max 1 ‖β j‖) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ = (2 : ℝ) ^ n * (max 1 ‖α i‖) ^ n * (|(R.leadingCoeff : ℝ)| * ∏ j : Fin n, max 1 ‖β j‖) := by
          rw [mul_pow]; ring
  have hfar_bound : |(P.leadingCoeff : ℝ)| ^ n * ∏ i ∈ far, ‖Polynomial.eval (α i) Rc‖ ≤
      (2 : ℝ) ^ (n * (n - k)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - k) := by
    have haP_le : |(P.leadingCoeff : ℝ)| * ∏ i ∈ far, max 1 ‖α i‖ ≤ (n + 1 : ℝ) * (Q : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using prod_max_subset_le_mahler hP_ne hP_deg hP_h hfacP far
    have hprod_ev : ∏ i ∈ far, ‖Polynomial.eval (α i) Rc‖ ≤
        (2 : ℝ) ^ (n * (n - k)) * (∏ i ∈ far, max 1 ‖α i‖) ^ n * (mahlerMeasure Rc) ^ (n - k) := by
      calc ∏ i ∈ far, ‖Polynomial.eval (α i) Rc‖
          ≤ ∏ i ∈ far, ((2 : ℝ) ^ n * (max 1 ‖α i‖) ^ n * mahlerMeasure Rc) := by
            gcongr with i _; exact heval_mah i
        _ = ((2 : ℝ) ^ n) ^ far.card * (∏ i ∈ far, (max 1 ‖α i‖) ^ n) * (mahlerMeasure Rc) ^ far.card := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
        _ = (2 : ℝ) ^ (n * (n - k)) * (∏ i ∈ far, max 1 ‖α i‖) ^ n * (mahlerMeasure Rc) ^ (n - k) := by
            rw [hfar_card, ← pow_mul, ← Finset.prod_pow]
    have hmr_nn : 0 ≤ mahlerMeasure Rc := mahlerMeasure_nonneg Rc
    have hexp_eq : n + (n - k) = 2 * n - k := by omega
    calc |(P.leadingCoeff : ℝ)| ^ n * ∏ i ∈ far, ‖Polynomial.eval (α i) Rc‖
        ≤ |(P.leadingCoeff : ℝ)| ^ n *
            ((2 : ℝ) ^ (n * (n - k)) * (∏ i ∈ far, max 1 ‖α i‖) ^ n * (mahlerMeasure Rc) ^ (n - k)) := by
          gcongr
      _ = (2 : ℝ) ^ (n * (n - k)) * (|(P.leadingCoeff : ℝ)| * ∏ i ∈ far, max 1 ‖α i‖) ^ n *
            (mahlerMeasure Rc) ^ (n - k) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ (n * (n - k)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ n *
            ((n + 1 : ℝ) * (Q : ℝ)) ^ (n - k) := by gcongr
      _ = (2 : ℝ) ^ (n * (n - k)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - k) := by
          rw [mul_assoc, ← pow_add, hexp_eq]
  have hnear_bound : ∏ i ∈ near, ‖Polynomial.eval (α i) Rc‖ ≤ ∏ i ∈ near, B i := by
    gcongr with i hi
    exact hB_le i (Finset.mem_filter.mp hi).2
  refine ⟨hres_ge1, hfar_bound, ?_⟩
  calc (1 : ℝ)
      ≤ ‖Polynomial.resultant Pc Rc‖ := hres_ge1
    _ = (|(P.leadingCoeff : ℝ)| ^ n * ∏ i ∈ far, ‖Polynomial.eval (α i) Rc‖) *
          (∏ i ∈ near, ‖Polynomial.eval (α i) Rc‖) := by
        rw [hres_norm, prod_filter_split_fin (k := k)]; ring
    _ ≤ ((2 : ℝ) ^ (n * (n - k)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - k)) *
          (∏ i ∈ near, B i) :=
        mul_le_mul hfar_bound hnear_bound
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

/-! ### 3. General degree-`n` discriminant lower bound for `k = 2` -/

/-- **General degree-`n` `k = 2` discriminant lower bound**: for `n ≥ 3`,
`P ∈ (boundedPolys n Q).erase 0` primitive, irreducible, exact degree `n`, ordered roots `α`,
and `Λ_2 = |a_n| * ∏_{j ≥ 2} d_j`:
`1 ≤ 2 ^ (n ^ 2) * ((n + 1) * Q) ^ (2 * n - 6) * (Λ_2 * d_1 ^ 2) * Λ_2 ^ 3 * |a_n|`. -/
theorem deg_n_discriminant_k2_lower_bound {P : ℤ[X]} {n Q : ℕ} {x : ℝ} {α : Fin n → ℂ}
    (hn : 3 ≤ n)
    (hP_mem : P ∈ (boundedPolys n Q).erase 0)
    (hP_prim : P.IsPrimitive) (hP_irr : Irreducible P) (hdeg : P.natDegree = n)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) :
    let Λ2 : ℝ := |(P.leadingCoeff : ℝ)| *
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val), ‖(x : ℂ) - α j‖
    1 ≤ (2 : ℝ) ^ (n * n) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 6) *
      (Λ2 * ‖(x : ℂ) - α ⟨1, by omega⟩‖ ^ 2) * Λ2 ^ 3 * |(P.leadingCoeff : ℝ)| := by
  dsimp only
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2).2
  have hres_ge1 : (1 : ℝ) ≤ ‖((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast one_le_abs_resultant_deriv_of_prim_irred hP_prim hP_irr (by omega)
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Dc : ℂ[X] := (Polynomial.derivative P).map (Int.castRingHom ℂ)
  have hPc_deg : Pc.natDegree = n := by
    dsimp [Pc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hdeg_d : (Polynomial.derivative P).natDegree = n - 1 := by
    have hle := Polynomial.natDegree_derivative_le P
    have hcoeff : (Polynomial.derivative P).coeff (n - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      have hlc : P.coeff n ≠ 0 := by
        have := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        rwa [Polynomial.leadingCoeff, hdeg] at this
      have hn1_eq : n - 1 + 1 = n := by omega
      rw [hn1_eq]
      have hne_cast : ((n - 1 : ℕ) : ℤ) + 1 ≠ 0 := by omega
      exact mul_ne_zero hlc hne_cast
    exact le_antisymm (by omega) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hDc_deg : Dc.natDegree ≤ n - 1 := by
    dsimp [Dc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg_d]
  have hres_eq : ((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ) =
      Pc.leadingCoeff ^ (n - 1) * ((Pc.roots.map (fun z => Polynomial.eval z Dc)).prod) := by
    have hmap := Polynomial.resultant_map_map (f := P) (g := Polynomial.derivative P)
      (m := n) (n := n - 1) (φ := Int.castRingHom ℂ)
    have hcast_eq : ((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ) =
        Pc.resultant Dc n (n - 1) := by
      have hres_def : Polynomial.resultant P (Polynomial.derivative P) =
          Polynomial.resultant P (Polynomial.derivative P) n (n - 1) := by rw [hdeg, hdeg_d]
      rw [hres_def]; exact hmap.symm
    rw [hcast_eq]
    simpa [hPc_deg] using Polynomial.resultant_eq_prod_eval Pc Dc (n - 1) hDc_deg (IsAlgClosed.splits Pc)
  have hDc_eq : Dc = Polynomial.derivative Pc :=
    (Polynomial.derivative_map P (Int.castRingHom ℂ)).symm
  have hd_norm : ∀ i : Fin n,
      ‖Polynomial.eval (α i) Dc‖ =
        |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ := by
    intro i; rw [hDc_eq]
    let Qp : ℂ[X] := Polynomial.C (P.leadingCoeff : ℂ) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))
    have hfac' : Pc = (Polynomial.X - Polynomial.C (α i)) * Qp := by
      dsimp [Pc]
      rw [hfac, ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin n => Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ i)]
      dsimp [Qp]; ring
    have hev : Polynomial.eval (α i) (Polynomial.derivative Pc) = Polynomial.eval (α i) Qp := by
      rw [hfac']; simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
    rw [hev]; dsimp [Qp]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
      Complex.norm_intCast]
  have hlc_norm : ‖Pc.leadingCoeff‖ = |(P.leadingCoeff : ℝ)| := by
    dsimp [Pc]
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.coeff_map]; simp [Complex.norm_intCast]
  have hres_norm : ‖((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ)‖ =
      |(P.leadingCoeff : ℝ)| ^ (2 * n - 1) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ := by
    rw [hres_eq, norm_mul, norm_pow, hlc_norm, roots_eq_of_fac_fin hP_ne hfac]
    have hprod_norm : ‖((List.ofFn α).map (fun z => Polynomial.eval z Dc)).prod‖ =
        ∏ i : Fin n, ‖Polynomial.eval (α i) Dc‖ :=
      norm_list_prod_map_ofFn α (fun z => Polynomial.eval z Dc)
    change _ * ‖((List.ofFn α).map (fun z => Polynomial.eval z Dc)).prod‖ = _
    rw [hprod_norm]
    simp_rw [hd_norm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [← mul_assoc, ← pow_add, show n - 1 + n = 2 * n - 1 by omega]
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)
  let d1 : ℝ := ‖(x : ℂ) - α z1‖
  let Ptail : ℝ := ∏ j ∈ tail, ‖(x : ℂ) - α j‖
  let Mtail : ℝ := ∏ j ∈ tail, max 1 ‖α j‖
  have htail_card : tail.card = n - 2 := card_filter_ge_fin
  have hpair_d : ∀ i j : Fin n, i ≤ j → ‖α i - α j‖ ≤ 2 * ‖(x : ℂ) - α j‖ := by
    intro i j hij
    calc ‖α i - α j‖ = ‖((x : ℂ) - α j) - ((x : ℂ) - α i)‖ := by congr 1; ring
      _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α i‖ := norm_sub_le _ _
      _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α j‖ := add_le_add_right (hord i j hij) _
      _ = 2 * ‖(x : ℂ) - α j‖ := by ring
  have hfac0 : ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ ≤ (2 : ℝ) ^ (n - 1) * d1 * Ptail := by
    have hz1_mem : z1 ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr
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
    rw [← Finset.mul_prod_erase (Finset.univ.erase z0) (fun j => ‖α z0 - α j‖) hz1_mem, herase]
    calc ‖α z0 - α z1‖ * ∏ j ∈ tail, ‖α z0 - α j‖
        ≤ (2 * d1) * ∏ j ∈ tail, (2 * ‖(x : ℂ) - α j‖) := by
          gcongr with j hj
          · exact hpair_d z0 z1 (Fin.mk_le_mk.mpr (by omega))
          · exact hpair_d z0 j (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      _ = (2 * d1) * ((2 : ℝ) ^ (n - 2) * Ptail) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, htail_card]
      _ = (2 : ℝ) ^ (n - 1) * d1 * Ptail := by
          have : (2 : ℝ) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 1) := by
            rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
          rw [← this]; ring
  have hfac1 : ∏ j ∈ Finset.univ.erase z1, ‖α z1 - α j‖ ≤ (2 : ℝ) ^ (n - 1) * d1 * Ptail := by
    have hz0_mem : z0 ∈ Finset.univ.erase z1 := Finset.mem_erase.mpr
      ⟨by intro h; have := congr_arg Fin.val h; simp [z0, z1] at this, Finset.mem_univ _⟩
    have herase : (Finset.univ.erase z1).erase z0 = tail := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, tail, Finset.mem_filter]
      constructor
      · intro ⟨h0, h1⟩
        have h1v : j.val ≠ 1 := fun h => h1 (Fin.ext (by simpa [z1] using h))
        have h0v : j.val ≠ 0 := fun h => h0 (Fin.ext (by simpa [z0] using h))
        cases hv : j.val with
        | zero => exact absurd hv h0v
        | succ m =>
          cases m with
          | zero => exact absurd hv h1v
          | succ k => exact ⟨trivial, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))⟩
      · intro h2; exact ⟨fun h => by have := congr_arg Fin.val h; dsimp [z0] at this; omega,
          fun h => by have := congr_arg Fin.val h; dsimp [z1] at this; omega⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase z1) (fun j => ‖α z1 - α j‖) hz0_mem, herase]
    calc ‖α z1 - α z0‖ * ∏ j ∈ tail, ‖α z1 - α j‖
        ≤ (2 * d1) * ∏ j ∈ tail, (2 * ‖(x : ℂ) - α j‖) := by
          gcongr with j hj
          · rw [norm_sub_rev]; exact hpair_d z0 z1 (Fin.mk_le_mk.mpr (by omega))
          · exact hpair_d z1 j (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      _ = (2 * d1) * ((2 : ℝ) ^ (n - 2) * Ptail) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, htail_card]
      _ = (2 : ℝ) ^ (n - 1) * d1 * Ptail := by
          have : (2 : ℝ) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 1) := by
            rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
          rw [← this]; ring
  have hfac_tail : ∀ i ∈ tail,
      ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ ≤
        (2 : ℝ) ^ (n - 1) * ‖(x : ℂ) - α i‖ ^ 2 * (max 1 ‖α i‖) ^ (n - 3) * (∏ j ∈ tail.erase i, max 1 ‖α j‖) := by
    intro i hi
    have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hz0_in : z0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr
      ⟨fun h => by have := congr_arg Fin.val h; dsimp [z0] at this; omega, Finset.mem_univ _⟩
    have hz1_in : z1 ∈ (Finset.univ.erase i).erase z0 := Finset.mem_erase.mpr
      ⟨by intro h; have := congr_arg Fin.val h; simp [z0, z1] at this,
       Finset.mem_erase.mpr ⟨fun h => by have := congr_arg Fin.val h; dsimp [z1] at this; omega, Finset.mem_univ _⟩⟩
    have herase : ((Finset.univ.erase i).erase z0).erase z1 = tail.erase i := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, tail, Finset.mem_filter]
      constructor
      · intro ⟨h1, h0, hji⟩
        have h1v : j.val ≠ 1 := fun h => h1 (Fin.ext (by simpa [z1] using h))
        have h0v : j.val ≠ 0 := fun h => h0 (Fin.ext (by simpa [z0] using h))
        refine ⟨hji, ?_⟩
        cases hv : j.val with
        | zero => exact absurd hv h0v
        | succ m =>
          cases m with
          | zero => exact absurd hv h1v
          | succ k => exact ⟨trivial, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))⟩
      · intro ⟨hji, h2⟩
        exact ⟨fun h => by have := congr_arg Fin.val h; dsimp [z1] at this; omega,
               fun h => by have := congr_arg Fin.val h; dsimp [z0] at this; omega, hji⟩
    have hcard_ei : (tail.erase i).card = n - 3 := by
      rw [Finset.card_erase_of_mem hi, htail_card]; omega
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun j => ‖α i - α j‖) hz0_in,
        ← Finset.mul_prod_erase ((Finset.univ.erase i).erase z0) (fun j => ‖α i - α j‖) hz1_in,
        herase]
    have h0i : ‖α i - α z0‖ ≤ 2 * ‖(x : ℂ) - α i‖ := by
      rw [norm_sub_rev]; exact hpair_d z0 i (Fin.mk_le_mk.mpr (by omega))
    have h1i : ‖α i - α z1‖ ≤ 2 * ‖(x : ℂ) - α i‖ := by
      rw [norm_sub_rev]; exact hpair_d z1 i (Fin.mk_le_mk.mpr (by omega))
    have hrest : ∏ j ∈ tail.erase i, ‖α i - α j‖ ≤
        (2 : ℝ) ^ (n - 3) * (max 1 ‖α i‖) ^ (n - 3) * ∏ j ∈ tail.erase i, max 1 ‖α j‖ := by
      calc ∏ j ∈ tail.erase i, ‖α i - α j‖
          ≤ ∏ j ∈ tail.erase i, (2 * max 1 ‖α i‖ * max 1 ‖α j‖) := by
            gcongr with j _; exact pair_norm_sub_le_max (α i) (α j)
        _ = (2 * max 1 ‖α i‖) ^ (tail.erase i).card * ∏ j ∈ tail.erase i, max 1 ‖α j‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (2 : ℝ) ^ (n - 3) * (max 1 ‖α i‖) ^ (n - 3) * ∏ j ∈ tail.erase i, max 1 ‖α j‖ := by
            rw [hcard_ei, mul_pow]
    calc ‖α i - α z0‖ * (‖α i - α z1‖ * ∏ j ∈ tail.erase i, ‖α i - α j‖)
        ≤ (2 * ‖(x : ℂ) - α i‖) * ((2 * ‖(x : ℂ) - α i‖) *
            ((2 : ℝ) ^ (n - 3) * (max 1 ‖α i‖) ^ (n - 3) * ∏ j ∈ tail.erase i, max 1 ‖α j‖)) := by
          gcongr
      _ = ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 3)) * ‖(x : ℂ) - α i‖ ^ 2 * (max 1 ‖α i‖) ^ (n - 3) *
            ∏ j ∈ tail.erase i, max 1 ‖α j‖ := by ring
      _ = (2 : ℝ) ^ (n - 1) * ‖(x : ℂ) - α i‖ ^ 2 * (max 1 ‖α i‖) ^ (n - 3) *
            ∏ j ∈ tail.erase i, max 1 ‖α j‖ := by
          rw [← pow_add, show 2 + (n - 3) = n - 1 by omega]
  have hprod_tail : ∏ i ∈ tail, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ ≤
      (2 : ℝ) ^ ((n - 1) * (n - 2)) * Ptail ^ 2 * Mtail ^ (2 * n - 6) := by
    have hprod_erase_M : ∏ i ∈ tail, ∏ j ∈ tail.erase i, max 1 ‖α j‖ = Mtail ^ (n - 3) := by
      have h1 : ∀ i ∈ tail, max 1 ‖α i‖ * ∏ j ∈ tail.erase i, max 1 ‖α j‖ = Mtail :=
        fun i hi => Finset.mul_prod_erase tail (fun j => max 1 ‖α j‖) hi
      have hprod_eq : Mtail * ∏ i ∈ tail, ∏ j ∈ tail.erase i, max 1 ‖α j‖ = Mtail ^ (n - 2) := by
        calc Mtail * ∏ i ∈ tail, ∏ j ∈ tail.erase i, max 1 ‖α j‖
            = ∏ i ∈ tail, (max 1 ‖α i‖ * ∏ j ∈ tail.erase i, max 1 ‖α j‖) := by
              rw [Finset.prod_mul_distrib]
          _ = ∏ _i ∈ tail, Mtail := Finset.prod_congr rfl h1
          _ = Mtail ^ (n - 2) := by rw [Finset.prod_const, htail_card]
      have hM_pos : 0 < Mtail := Finset.prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hpow_split : Mtail ^ (n - 2) = Mtail * Mtail ^ (n - 3) := by
        rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
      rw [hpow_split] at hprod_eq
      exact mul_left_cancel₀ hM_pos.ne' hprod_eq
    calc ∏ i ∈ tail, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖
        ≤ ∏ i ∈ tail, ((2 : ℝ) ^ (n - 1) * ‖(x : ℂ) - α i‖ ^ 2 * (max 1 ‖α i‖) ^ (n - 3) *
            ∏ j ∈ tail.erase i, max 1 ‖α j‖) := by
          gcongr with i hi; exact hfac_tail i hi
      _ = ((2 : ℝ) ^ (n - 1)) ^ tail.card * (∏ i ∈ tail, ‖(x : ℂ) - α i‖ ^ 2) *
            (∏ i ∈ tail, (max 1 ‖α i‖) ^ (n - 3)) *
            (∏ i ∈ tail, ∏ j ∈ tail.erase i, max 1 ‖α j‖) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (2 : ℝ) ^ ((n - 1) * (n - 2)) * Ptail ^ 2 * Mtail ^ (n - 3) * Mtail ^ (n - 3) := by
          rw [htail_card, ← pow_mul, hprod_erase_M, Finset.prod_pow, Finset.prod_pow]
      _ = (2 : ℝ) ^ ((n - 1) * (n - 2)) * Ptail ^ 2 * Mtail ^ (2 * n - 6) := by
          rw [mul_assoc, ← pow_add, show n - 3 + (n - 3) = 2 * n - 6 by omega]
  have hsplit_all : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ =
      (∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) *
      (∏ j ∈ Finset.univ.erase z1, ‖α z1 - α j‖) *
      (∏ i ∈ tail, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖) := by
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
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖) hz0_u,
        ← Finset.mul_prod_erase (Finset.univ.erase z0) (fun i => ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖) hz1_u,
        herase, mul_assoc]
  have hmah_tail : |(P.leadingCoeff : ℝ)| * Mtail ≤ (n + 1 : ℝ) * (Q : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using prod_max_subset_le_mahler hP_ne hdeg hP_h hfac tail
  have h2_le : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ ((n - 1) * (n - 2)) ≤ (2 : ℝ) ^ (n * n) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by
      have hmul : (n - 1) * (n - 2) + (n - 1) + (n - 1) = (n - 1) * n := by
        have : n - 2 + 1 + 1 = n := by omega
        calc (n - 1) * (n - 2) + (n - 1) + (n - 1)
            = (n - 1) * (n - 2 + 1 + 1) := by ring
          _ = (n - 1) * n := by rw [this]
      calc n - 1 + (n - 1) + (n - 1) * (n - 2) = (n - 1) * n := by omega
        _ ≤ n * n := Nat.mul_le_mul_right n (by omega))
  have hpow_lc : |(P.leadingCoeff : ℝ)| ^ (2 * n - 1) =
      |(P.leadingCoeff : ℝ)| ^ (2 * n - 6) * |(P.leadingCoeff : ℝ)| ^ 5 := by
    rw [← pow_add, show 2 * n - 6 + 5 = 2 * n - 1 by omega]
  calc (1 : ℝ)
      ≤ ‖((Polynomial.resultant P (Polynomial.derivative P) : ℤ) : ℂ)‖ := hres_ge1
    _ = |(P.leadingCoeff : ℝ)| ^ (2 * n - 1) *
          ((∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖) *
           (∏ j ∈ Finset.univ.erase z1, ‖α z1 - α j‖) *
           (∏ i ∈ tail, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖)) := by
        rw [hres_norm, hsplit_all]
    _ ≤ |(P.leadingCoeff : ℝ)| ^ (2 * n - 1) *
          (((2 : ℝ) ^ (n - 1) * d1 * Ptail) *
           ((2 : ℝ) ^ (n - 1) * d1 * Ptail) *
           ((2 : ℝ) ^ ((n - 1) * (n - 2)) * Ptail ^ 2 * Mtail ^ (2 * n - 6))) := by
        gcongr
    _ = ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ ((n - 1) * (n - 2))) *
          (|(P.leadingCoeff : ℝ)| * Mtail) ^ (2 * n - 6) *
          ((|(P.leadingCoeff : ℝ)| * Ptail) * d1 ^ 2) *
          (|(P.leadingCoeff : ℝ)| * Ptail) ^ 3 * |(P.leadingCoeff : ℝ)| := by
        rw [hpow_lc, mul_pow]; ring
    _ ≤ (2 : ℝ) ^ (n * n) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 6) *
          ((|(P.leadingCoeff : ℝ)| * Ptail) * d1 ^ 2) *
          (|(P.leadingCoeff : ℝ)| * Ptail) ^ 3 * |(P.leadingCoeff : ℝ)| := by
        gcongr

/-! ### 4. General degree-`n` `k = 2` very-tight-cluster closure (`M = 2`) -/

set_option maxHeartbeats 1200000 in
/-- **General degree-`n` `k = 2` very-tight-cluster closure** (all `n ≥ 3`):
for any `n ≥ 3`, `[a, b] ⊆ [-1/2, 1/2]`, and `η > 0`, there exist `C' > 0` and `Q₀ : ℕ` such that
for all `Q ≥ Q₀`, the set of `x ∈ [a, b]` admitting a primitive irreducible exact-degree `n`
polynomial `P ∈ (boundedPolys n Q).erase 0` with ordered roots `α : Fin n → ℂ` satisfying
`Λ_2 * d_1 ^ 2 < Q ^ (-(n - 1 + η))` has measure `≤ ENNReal.ofReal (C' * Q ^ (-(η / 4)))`. -/
theorem measure_deg_n_very_tight_cluster_pow (n : ℕ) (hn : 3 ≤ n) {a b η : ℝ}
    (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) (hη : 0 < η) :
    ∃ (C' : ℝ) (Q₀ : ℕ), 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (|(P.leadingCoeff : ℝ)| *
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val), ‖(x : ℂ) - α j‖) *
            ‖(x : ℂ) - α ⟨1, by omega⟩‖ ^ 2 < (Q : ℝ) ^ (-((n - 1 : ℝ) + η))} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-(η / 4))) := by
  classical
  by_cases hab : a < b
  · have hba_pos : 0 < b - a := by linarith
    let D_n : ℝ := (2 : ℝ) ^ (n * n) * (n + 1 : ℝ) ^ (2 * n - 6)
    have hDn_pos : 0 < D_n := by positivity
    let M_n : ℝ := (2 : ℝ) ^ (n - 3) * (n + 1 : ℝ)
    have hMn_pos : 0 < M_n := by positivity
    let K_res : ℝ := (2 : ℝ) ^ (n * (n - 2)) * (n + 1 : ℝ) ^ (2 * n - 2) *
      (48 * (2 : ℝ) ^ (n - 2)) ^ 2
    have hKres_pos : 0 < K_res := by positivity
    let c0 : ℝ := (2 * K_res) ^ (-(1 / 4 : ℝ))
    have hc0_pos : 0 < c0 := by positivity
    have hK_c0 : K_res * c0 ^ 4 = 1 / 2 := by
      have hpow : c0 ^ 4 = (2 * K_res)⁻¹ := by
        dsimp [c0]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * K_res)]
        have : -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 := by push_cast; ring
        rw [this, Real.rpow_neg_one]
      rw [hpow]; field_simp [hKres_pos.ne']
    let c1 : ℝ := (2 : ℝ) ^ (n - 2)
    have hc1_pos : 0 < c1 := by positivity
    let C_ratio : ℝ := 2 * (c1 / c0)
    let C' : ℝ := 8 * (b - a) * C_ratio
    let C_Λ : ℝ := (2 : ℝ) ^ (n - 2) * D_n ^ (1 / 3 : ℝ)
    let C_sep : ℝ := 24 * c0 * M_n * (2 : ℝ) ^ (n - 2) * D_n ^ (1 / 2 : ℝ)
    let C_d1 : ℝ := 8 * M_n * D_n ^ (1 / 2 : ℝ)
    let Q₀ : ℕ := max 4 (max (Nat.ceil ((2 * C_ratio) ^ (4 / η)) + 2)
      (max (Nat.ceil ((2 * c0 * C_Λ ^ (1 / 2 : ℝ) / (b - a)) ^ (3 : ℝ)) + 2)
        (max (Nat.ceil (C_sep ^ (2 : ℝ)) + 2) (Nat.ceil (C_d1 ^ (2 : ℝ)) + 2))))
    refine ⟨C', Q₀, by positivity, fun Q hQ => ?_⟩
    have hQ_ge4 : 4 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_ratio : Nat.ceil ((2 * C_ratio) ^ (4 / η)) + 2 ≤ Q :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
    have hQ_ba : Nat.ceil ((2 * c0 * C_Λ ^ (1 / 2 : ℝ) / (b - a)) ^ (3 : ℝ)) + 2 ≤ Q :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
    have hQ_sep : Nat.ceil (C_sep ^ (2 : ℝ)) + 2 ≤ Q :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hQ
    have hQ_d1 : Nat.ceil (C_d1 ^ (2 : ℝ)) + 2 ≤ Q :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    have hthr_le : ∀ {K p : ℝ}, 0 < K → 0 < p → Nat.ceil (K ^ (1 / p)) + 2 ≤ Q →
        K * (Q : ℝ) ^ (-p) ≤ 1 := by
      intro K p hK hp hN
      have h1 : K ^ (1 / p) ≤ (Q : ℝ) := by
        have hc := Nat.le_ceil (K ^ (1 / p))
        have hle : (Nat.ceil (K ^ (1 / p)) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : Nat.ceil (K ^ (1 / p)) ≤ Q)
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 hp.le
      have hcancel : (K ^ (1 / p)) ^ p = K := by
        rw [← Real.rpow_mul hK.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hcancel] at h2
      have hmul : (Q : ℝ) ^ p * (Q : ℝ) ^ (-p) = 1 := by rw [← Real.rpow_add hQ_pos]; simp
      calc K * (Q : ℝ) ^ (-p) ≤ (Q : ℝ) ^ p * (Q : ℝ) ^ (-p) := by gcongr
        _ = 1 := hmul
    have hratio_le : 2 * C_ratio * (Q : ℝ) ^ (-(η / 4)) ≤ 1 :=
      hthr_le (by positivity) (by positivity) (by rwa [show (1 : ℝ) / (η / 4) = 4 / η by ring])
    have hba_le : c0 * C_Λ ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (b - a) / 2 := by
      have h3 := hthr_le (K := 2 * c0 * C_Λ ^ (1 / 2 : ℝ) / (b - a)) (p := 1 / 3)
        (by positivity) (by norm_num) (by rwa [show (1 : ℝ) / (1 / 3 : ℝ) = 3 by norm_num])
      have h4 := mul_le_mul_of_nonneg_right h3 hba_pos.le
      have heq : 2 * c0 * C_Λ ^ (1 / 2 : ℝ) / (b - a) * (Q : ℝ) ^ (-(1 / 3 : ℝ)) * (b - a) =
          2 * (c0 * C_Λ ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp [hba_pos.ne']
      linarith
    have hsep_le : C_sep * (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      hthr_le (by positivity) (by norm_num) (by rwa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num])
    have hd1_thr : C_d1 * (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      hthr_le (by positivity) (by norm_num) (by rwa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num])
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨1, by omega⟩
    let z2 : Fin n := ⟨2, by omega⟩
    let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)
    let Target : Set ℝ := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      ∃ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) *
          ‖(x : ℂ) - α z1‖ ^ 2 < (Q : ℝ) ^ (-((n - 1 : ℝ) + η))}
    -- Key discriminant consequence for ANY witness (P, x, α)
    have hdisc_conseq : ∀ {P : ℤ[X]} {x : ℝ} {α : Fin n → ℂ},
        x ∈ Set.Icc a b →
        P ∈ (boundedPolys n Q).erase 0 → P.IsPrimitive → P.natDegree = n → Irreducible P →
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) →
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) →
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) *
          ‖(x : ℂ) - α z1‖ ^ 2 < (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) →
        let Λ2 := |(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖
        D_n⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η)) ≤ Λ2 ^ 3 ∧
        4 * ‖(x : ℂ) - α z1‖ ≤ (1 / 2 : ℝ) * ‖(x : ℂ) - α z2‖ ∧
        (∀ j ∈ tail, 24 * (c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) /
            Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λ2)) ≤ ‖(x : ℂ) - α j‖) := by
      intro P x α hx_ab hPm hPp hPd hPi hfac hord htight Λ2
      have hdisc := deg_n_discriminant_k2_lower_bound hn hPm hPp hPi hPd hfac hord
      have hlc_le : |(P.leadingCoeff : ℝ)| ≤ (Q : ℝ) := leadingCoeff_abs_le_of_mem hPm
      have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hPm).2).2
      have hx1 : |x| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith [ha, hx_ab.1], by linarith [hb, hx_ab.2]⟩
      have hpow_disc : (Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * (Q : ℝ) =
          (Q : ℝ) ^ ((n : ℝ) - 4 - η) := by
        have h1 : (Q : ℝ) ^ (2 * n - 6) = (Q : ℝ) ^ ((2 * n - 6 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        have h2 : (Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * (Q : ℝ) =
            (Q : ℝ) ^ ((2 * n - 6 : ℕ) : ℝ) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * (Q : ℝ) ^ (1 : ℝ) := by
          rw [h1, Real.rpow_one]
        rw [h2, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
        congr 1
        have h26 : ((2 * n - 6 : ℕ) : ℝ) = 2 * (n : ℝ) - 6 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h26]; ring
      have hΛ3 : D_n⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η)) ≤ Λ2 ^ 3 := by
        have h1 : 1 ≤ D_n * (Q : ℝ) ^ ((n : ℝ) - 4 - η) * Λ2 ^ 3 := by
          calc (1 : ℝ)
              ≤ (2 : ℝ) ^ (n * n) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 6) *
                  (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) * Λ2 ^ 3 * |(P.leadingCoeff : ℝ)| := hdisc
            _ ≤ (2 : ℝ) ^ (n * n) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 6) *
                  (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * Λ2 ^ 3 * (Q : ℝ) := by gcongr
            _ = D_n * ((Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * (Q : ℝ)) * Λ2 ^ 3 := by
                dsimp [D_n]; rw [mul_pow]; ring
            _ = D_n * (Q : ℝ) ^ ((n : ℝ) - 4 - η) * Λ2 ^ 3 := by rw [hpow_disc]
        have hmul : (D_n * (Q : ℝ) ^ ((n : ℝ) - 4 - η))⁻¹ * (D_n * (Q : ℝ) ^ ((n : ℝ) - 4 - η)) = 1 :=
          inv_mul_cancel₀ (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (D_n * (Q : ℝ) ^ ((n : ℝ) - 4 - η))⁻¹)
        rw [← mul_assoc, hmul, one_mul, mul_one, mul_inv, ← Real.rpow_neg hQ_pos.le] at h2
        exact h2
      have hΛ_pos : 0 < Λ2 := by
        have hpos : 0 < D_n⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η)) := by positivity
        by_contra h0; push Not at h0
        have := pow_le_pow_left₀ (by positivity : 0 ≤ Λ2) h0 3; linarith
      have hd2_ge : M_n⁻¹ * Λ2 / (Q : ℝ) ≤ ‖(x : ℂ) - α z2‖ := by
        have h1 : Λ2 ≤ M_n * (Q : ℝ) * ‖(x : ℂ) - α z2‖ := by
          simpa [Λ2, M_n, Nat.cast_add, Nat.cast_one] using
            tail_prod_le_d2_mahler hn hx1 hPi.ne_zero hPd hP_h hfac
        rw [div_le_iff₀ hQ_pos]
        calc M_n⁻¹ * Λ2 ≤ M_n⁻¹ * (M_n * (Q : ℝ) * ‖(x : ℂ) - α z2‖) := by gcongr
          _ = ‖(x : ℂ) - α z2‖ * (Q : ℝ) := by field_simp [hMn_pos.ne']
      have h4d1 : 4 * ‖(x : ℂ) - α z1‖ ≤ (1 / 2 : ℝ) * ‖(x : ℂ) - α z2‖ := by
        have hsq : (8 * ‖(x : ℂ) - α z1‖) ^ 2 ≤ (‖(x : ℂ) - α z2‖) ^ 2 := by
          have hd1_sq : ‖(x : ℂ) - α z1‖ ^ 2 ≤ (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) / Λ2 :=
            (le_div_iff₀ hΛ_pos).mpr (by linarith)
          have hden_sq : (M_n⁻¹ * Λ2 / (Q : ℝ)) ^ 2 ≤ ‖(x : ℂ) - α z2‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hd2_ge 2
          have hC_d1_sq : 64 * M_n ^ 2 * D_n ≤ (Q : ℝ) ^ (1 + 2 * η) := by
            have h1 : C_d1 ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
              have hmul : (Q : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
                rw [← Real.rpow_add hQ_pos]; simp
              have h2 := mul_le_mul_of_nonneg_right hd1_thr (Real.rpow_pos_of_pos hQ_pos (1 / 2 : ℝ)).le
              rw [mul_assoc, mul_comm ((Q : ℝ) ^ (-(1 / 2 : ℝ))), hmul, mul_one, one_mul] at h2
              exact h2
            have hsq1 : C_d1 ^ 2 ≤ (Q : ℝ) := by
              have := pow_le_pow_left₀ (by positivity) h1 2
              rwa [← Real.rpow_natCast ((Q : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le,
                   show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by push_cast; ring, Real.rpow_one] at this
            have heq : C_d1 ^ 2 = 64 * M_n ^ 2 * D_n := by
              dsimp [C_d1]; rw [mul_pow, mul_pow, ← Real.rpow_natCast (D_n ^ _) 2,
                ← Real.rpow_mul hDn_pos.le, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by push_cast; ring,
                Real.rpow_one]; ring
            rw [← heq]
            exact hsq1.trans (by
              nth_rw 1 [← Real.rpow_one (Q : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith))
          have hgoal : 64 * M_n ^ 2 * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * (Q : ℝ) ^ 2 ≤ Λ2 ^ 3 := by
            have hpow : (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * (Q : ℝ) ^ 2 =
                (Q : ℝ) ^ (-(1 + 2 * η)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η)) := by
              rw [← Real.rpow_natCast (Q : ℝ) 2, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
              congr 1; push_cast; ring
            calc 64 * M_n ^ 2 * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * (Q : ℝ) ^ 2
                = 64 * M_n ^ 2 * ((Q : ℝ) ^ (-(1 + 2 * η)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η))) := by
                  rw [mul_assoc, hpow]
              _ = (64 * M_n ^ 2 * D_n * (Q : ℝ) ^ (-(1 + 2 * η))) *
                    (D_n⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η))) := by field_simp [hDn_pos.ne']
              _ ≤ 1 * (D_n⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η))) := by
                  gcongr
                  calc 64 * M_n ^ 2 * D_n * (Q : ℝ) ^ (-(1 + 2 * η))
                      ≤ (Q : ℝ) ^ (1 + 2 * η) * (Q : ℝ) ^ (-(1 + 2 * η)) := by gcongr
                    _ = 1 := by rw [← Real.rpow_add hQ_pos]; simp
              _ = D_n⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η)) := one_mul _
              _ ≤ Λ2 ^ 3 := hΛ3
          have hLHS : 64 * ((Q : ℝ) ^ (-((n - 1 : ℝ) + η)) / Λ2) ≤ (M_n⁻¹ * Λ2 / (Q : ℝ)) ^ 2 := by
            rw [div_pow, mul_pow, le_div_iff₀ (by positivity : 0 < (Q : ℝ) ^ 2)]
            calc 64 * ((Q : ℝ) ^ (-((n - 1 : ℝ) + η)) / Λ2) * (Q : ℝ) ^ 2
                = (M_n⁻¹) ^ 2 * (64 * M_n ^ 2 * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) * (Q : ℝ) ^ 2) * Λ2⁻¹ := by
                  field_simp [hMn_pos.ne']
              _ ≤ (M_n⁻¹) ^ 2 * Λ2 ^ 3 * Λ2⁻¹ := by gcongr
              _ = (M_n⁻¹) ^ 2 * Λ2 ^ 2 := by field_simp [hΛ_pos.ne']
          calc (8 * ‖(x : ℂ) - α z1‖) ^ 2 = 64 * ‖(x : ℂ) - α z1‖ ^ 2 := by ring
            _ ≤ 64 * ((Q : ℝ) ^ (-((n - 1 : ℝ) + η)) / Λ2) := by gcongr
            _ ≤ (M_n⁻¹ * Λ2 / (Q : ℝ)) ^ 2 := hLHS
            _ ≤ ‖(x : ℂ) - α z2‖ ^ 2 := hden_sq
        nlinarith [norm_nonneg ((x : ℂ) - α z1), norm_nonneg ((x : ℂ) - α z2)]
      have hsep_all : ∀ j ∈ tail, 24 * (c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) /
          Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λ2)) ≤ ‖(x : ℂ) - α j‖ := by
        intro j hj
        have h2j : z2 ≤ j := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
        refine le_trans ?_ (hd2_ge.trans (hord z2 j h2j))
        have hsqrt_eq : Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λ2) =
            (2 : ℝ) ^ (-((n - 2 : ℝ) / 2)) * Λ2 ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hΛ_pos.le,
              one_div, ← Real.rpow_natCast (2 : ℝ) (n - 2), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_mul (by norm_num)]
          congr 2; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hden_pos : 0 < Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λ2) :=
          Real.sqrt_pos.mpr (by positivity)
        rw [show 24 * (c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) /
              Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λ2)) =
            (24 * c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4))) /
              Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λ2) by ring,
            div_le_div_iff₀ hden_pos hQ_pos]
        have hΛ32 : D_n ^ (-(1 / 2 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 2) ≤ Λ2 * Λ2 ^ (1 / 2 : ℝ) := by
          have h1 : Λ2 * Λ2 ^ (1 / 2 : ℝ) = Λ2 ^ (3 / 2 : ℝ) := by
            nth_rw 1 [← Real.rpow_one Λ2]; rw [← Real.rpow_add hΛ_pos]; congr 1; norm_num
          rw [h1]
          have hsq := Real.rpow_le_rpow (by positivity) hΛ3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have hlhs : (D_n⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η))) ^ (1 / 2 : ℝ) =
              D_n ^ (-(1 / 2 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_neg_one D_n, ← Real.rpow_mul hDn_pos.le,
                ← Real.rpow_mul hQ_pos.le]
            congr 2 <;> ring
          have hrhs : (Λ2 ^ 3) ^ (1 / 2 : ℝ) = Λ2 ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast Λ2 3, ← Real.rpow_mul hΛ_pos.le]; congr 1; push_cast; ring
          rwa [hlhs, hrhs] at hsq
        have hpow_comb : (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) * (Q : ℝ) =
            (Q : ℝ) ^ (-(1 / 2 : ℝ) - 3 * η / 4) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 2) := by
          nth_rw 2 [← Real.rpow_one (Q : ℝ)]
          rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; congr 1; ring
        have hq_le : (Q : ℝ) ^ (-(1 / 2 : ℝ) - 3 * η / 4) ≤ (Q : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
        have h2inv : ((2 : ℝ) ^ (n - 2))⁻¹ ≤ (2 : ℝ) ^ (-((n - 2 : ℝ) / 2)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (n - 2), ← Real.rpow_neg (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            rw [Nat.cast_sub (by omega)]
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            push_cast; linarith)
        have hd_c : D_n ^ (1 / 2 : ℝ) * D_n ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hDn_pos]; simp
        calc (24 * c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4))) * (Q : ℝ)
            = 24 * c0 * M_n * D_n ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ) - 3 * η / 4) *
                (M_n⁻¹ * (D_n ^ (-(1 / 2 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 2))) := by
              calc _ = 24 * c0 * ((Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) * (Q : ℝ)) := by ring
                _ = 24 * c0 * ((Q : ℝ) ^ (-(1 / 2 : ℝ) - 3 * η / 4) *
                      (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 2)) := by rw [hpow_comb]
                _ = 24 * c0 * (M_n * M_n⁻¹) * (D_n ^ (1 / 2 : ℝ) * D_n ^ (-(1 / 2 : ℝ))) *
                      (Q : ℝ) ^ (-(1 / 2 : ℝ) - 3 * η / 4) *
                      (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 2) := by
                    rw [mul_inv_cancel₀ hMn_pos.ne', hd_c]; ring
                _ = _ := by ring
          _ ≤ 24 * c0 * M_n * D_n ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) *
                (M_n⁻¹ * (Λ2 * Λ2 ^ (1 / 2 : ℝ))) := by gcongr
          _ = (C_sep * (Q : ℝ) ^ (-(1 / 2 : ℝ))) *
                (((2 : ℝ) ^ (n - 2))⁻¹ * (M_n⁻¹ * Λ2 * Λ2 ^ (1 / 2 : ℝ))) := by
              dsimp [C_sep]; field_simp
          _ ≤ 1 * ((2 : ℝ) ^ (-((n - 2 : ℝ) / 2)) * (M_n⁻¹ * Λ2 * Λ2 ^ (1 / 2 : ℝ))) := by
              gcongr
          _ = M_n⁻¹ * Λ2 * Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λ2) := by
              rw [one_mul, hsqrt_eq]; ring
      exact ⟨hΛ3, h4d1, hsep_all⟩
    -- Index by (P, α0) ∈ S so multiple close-root pairs of the same P are handled seamlessly!
    let IsValidP (P : ℤ[X]) (α0 : ℂ) : Prop :=
      P ∈ (boundedPolys n Q).erase 0 ∧ P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      0 < P.leadingCoeff ∧
      ∃ x ∈ Target, ∃ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) *
          ‖(x : ℂ) - α z1‖ ^ 2 < (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ∧
        α z0 = α0
    let S : Finset (ℤ[X] × ℂ) :=
      ((boundedPolys n Q).erase 0).biUnion fun P =>
        (P.map (Int.castRingHom ℂ)).roots.toFinset.filter (fun α0 => IsValidP P α0)
          |>.image (fun α0 => (P, α0))
    have hp_valid : ∀ p ∈ S, IsValidP p.1 p.2 := by
      intro p hp
      obtain ⟨P, _, him⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨α0, hf, rfl⟩ := Finset.mem_image.mp him
      exact (Finset.mem_filter.mp hf).2
    let xOf (p : ℤ[X] × ℂ) : ℝ := if h : IsValidP p.1 p.2 then h.2.2.2.2.2.choose else a
    let αOf (p : ℤ[X] × ℂ) : Fin n → ℂ :=
      if h : IsValidP p.1 p.2 then h.2.2.2.2.2.choose_spec.2.choose else fun _ => 0
    let ΛOf (p : ℤ[X] × ℂ) : ℝ := |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖
    let rOf (p : ℤ[X] × ℂ) : ℝ := c1 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 2)) / Real.sqrt (ΛOf p)
    let R0Of (p : ℤ[X] × ℂ) : ℝ := c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) / Real.sqrt (ΛOf p)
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
        0 < p.1.leadingCoeff ∧ xOf p ∈ Target ∧
        p.1.map (Int.castRingHom ℂ) =
          Polynomial.C (p.1.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (αOf p j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(xOf p : ℂ) - αOf p i‖ ≤ ‖(xOf p : ℂ) - αOf p j‖) ∧
        (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) *
          ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 < (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) ∧
        αOf p z0 = p.2 := by
      intro p hp
      have hv := hp_valid p hp
      have hx : xOf p = hv.2.2.2.2.2.choose := by dsimp [xOf]; rw [dite_eq_left hv]
      have hα : αOf p = hv.2.2.2.2.2.choose_spec.2.choose := by dsimp [αOf]; rw [dite_eq_left hv]
      rw [hx, hα]
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
        hv.2.2.2.2.2.choose_spec.1,
        hv.2.2.2.2.2.choose_spec.2.choose_spec.1,
        hv.2.2.2.2.2.choose_spec.2.choose_spec.2.1,
        hv.2.2.2.2.2.choose_spec.2.choose_spec.2.2.1,
        hv.2.2.2.2.2.choose_spec.2.choose_spec.2.2.2⟩
    have hp_geom : ∀ p ∈ S,
        0 < ΛOf p ∧
        rOf p ≤ (c1 / c0) * (Q : ℝ) ^ (-(η / 4)) * R0Of p ∧
        rOf p ≤ R0Of p / 2 ∧
        R0Of p ≤ (b - a) / 2 ∧
        (∀ j ∈ tail, 12 * R0Of p ≤ ‖αOf p z0 - αOf p j‖) ∧
        ‖αOf p z0 - αOf p z1‖ ≤ 2 * rOf p ∧
        |(αOf p z0).im| ≤ rOf p ∧
        ‖(xOf p : ℂ) - αOf p z1‖ ≤ rOf p := by
      intro p hp
      obtain ⟨hPm, hPp, hPd, hPi, _, hxT, hfac, hord, htight, _⟩ := hp_rep p hp
      obtain ⟨hΛ3, h4d1, hsep_all⟩ := hdisc_conseq hxT.1 hPm hPp hPd hPi hfac hord htight
      let Λx : ℝ := |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖
      have hΛx_pos : 0 < Λx := by
        have hpos : 0 < D_n⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η)) := by positivity
        by_contra h0; push Not at h0
        have := pow_le_pow_left₀ (by positivity : 0 ≤ Λx) h0 3; linarith
      have hd0_comp : ∀ j ∈ tail,
          (1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p j‖ ≤ ‖αOf p z0 - αOf p j‖ ∧
          ‖αOf p z0 - αOf p j‖ ≤ 2 * ‖(xOf p : ℂ) - αOf p j‖ := by
        intro j hj
        have h2j : z2 ≤ j := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
        have h01 : ‖(xOf p : ℂ) - αOf p z0‖ ≤ ‖(xOf p : ℂ) - αOf p z1‖ :=
          hord z0 z1 (Fin.mk_le_mk.mpr (by omega))
        have h2dj : ‖(xOf p : ℂ) - αOf p z2‖ ≤ ‖(xOf p : ℂ) - αOf p j‖ := hord z2 j h2j
        have h0_half : ‖(xOf p : ℂ) - αOf p z0‖ ≤ (1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p j‖ := by
          linarith [norm_nonneg ((xOf p : ℂ) - αOf p z1)]
        constructor
        · have htri : ‖(xOf p : ℂ) - αOf p j‖ ≤ ‖(xOf p : ℂ) - αOf p z0‖ + ‖αOf p z0 - αOf p j‖ := by
            calc ‖(xOf p : ℂ) - αOf p j‖ = ‖((xOf p : ℂ) - αOf p z0) + (αOf p z0 - αOf p j)‖ := by congr 1; ring
              _ ≤ ‖(xOf p : ℂ) - αOf p z0‖ + ‖αOf p z0 - αOf p j‖ := norm_add_le _ _
          linarith
        · have htri : ‖αOf p z0 - αOf p j‖ ≤ ‖(xOf p : ℂ) - αOf p j‖ + ‖(xOf p : ℂ) - αOf p z0‖ := by
            calc ‖αOf p z0 - αOf p j‖ = ‖((xOf p : ℂ) - αOf p j) - ((xOf p : ℂ) - αOf p z0)‖ := by congr 1; ring
              _ ≤ ‖(xOf p : ℂ) - αOf p j‖ + ‖(xOf p : ℂ) - αOf p z0‖ := norm_sub_le _ _
          linarith [norm_nonneg ((xOf p : ℂ) - αOf p j)]
      have hcard_tail : tail.card = n - 2 := card_filter_ge_fin
      have hΛ_ge_Λx : (1 / (2 : ℝ) ^ (n - 2)) * Λx ≤ ΛOf p := by
        dsimp [ΛOf, Λx]
        have hprod : (1 / (2 : ℝ) ^ (n - 2)) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖ ≤
            ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖ := by
          calc (1 / (2 : ℝ) ^ (n - 2)) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖
              = (1 / 2 : ℝ) ^ tail.card * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖ := by
                rw [hcard_tail, one_div_pow]
            _ = ∏ j ∈ tail, ((1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p j‖) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
            _ ≤ ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖ := by
                gcongr with j hj; exact (hd0_comp j hj).1
        calc (1 / (2 : ℝ) ^ (n - 2)) * (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖)
            = |(p.1.leadingCoeff : ℝ)| * ((1 / (2 : ℝ) ^ (n - 2)) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) := by ring
          _ ≤ |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖ := by gcongr
      have hΛ_le_Λx : ΛOf p ≤ (2 : ℝ) ^ (n - 2) * Λx := by
        dsimp [ΛOf, Λx]
        have hprod : ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖ ≤
            (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖ := by
          calc ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖
              ≤ ∏ j ∈ tail, (2 * ‖(xOf p : ℂ) - αOf p j‖) := by
                gcongr with j hj; exact (hd0_comp j hj).2
            _ = (2 : ℝ) ^ tail.card * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
            _ = (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖ := by rw [hcard_tail]
        calc |(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖αOf p z0 - αOf p j‖
            ≤ |(p.1.leadingCoeff : ℝ)| * ((2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) := by gcongr
          _ = (2 : ℝ) ^ (n - 2) * (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) := by ring
      have hΛ_pos : 0 < ΛOf p := lt_of_lt_of_le (by positivity) hΛ_ge_Λx
      have hratio : rOf p ≤ (c1 / c0) * (Q : ℝ) ^ (-(η / 4)) * R0Of p := by
        have hpow_mul : (Q : ℝ) ^ (-(η / 4)) * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) =
            (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 2)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        apply le_of_eq
        calc rOf p = c1 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 2)) / Real.sqrt (ΛOf p) := rfl
          _ = (c1 / c0) * (Q : ℝ) ^ (-(η / 4)) *
                (c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) / Real.sqrt (ΛOf p)) := by
              rw [← hpow_mul]; field_simp [hc0_pos.ne']
          _ = (c1 / c0) * (Q : ℝ) ^ (-(η / 4)) * R0Of p := rfl
      have hr_le_half : rOf p ≤ R0Of p / 2 := by
        have hc : (c1 / c0) * (Q : ℝ) ^ (-(η / 4)) ≤ 1 / 2 := by
          dsimp [C_ratio] at hratio_le; linarith
        exact hratio.trans (by
          calc (c1 / c0) * (Q : ℝ) ^ (-(η / 4)) * R0Of p
              ≤ (1 / 2 : ℝ) * R0Of p := mul_le_mul_of_nonneg_right hc (by dsimp [R0Of]; positivity)
            _ = R0Of p / 2 := by ring)
      have hR0_ba : R0Of p ≤ (b - a) / 2 := by
        have hsqrt_lo : C_Λ ^ (-(1 / 2 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 6) ≤ Real.sqrt (ΛOf p) := by
          have h1 : (C_Λ ^ (-(1 / 2 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 6)) ^ 2 ≤ ΛOf p := by
            rw [mul_pow, ← Real.rpow_natCast (C_Λ ^ _) 2, ← Real.rpow_mul (by positivity : 0 ≤ C_Λ),
                ← Real.rpow_natCast ((Q : ℝ) ^ _) 2, ← Real.rpow_mul hQ_pos.le]
            have e1 : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by push_cast; ring
            have e2 : -((n : ℝ) - 4 - η) / 6 * ((2 : ℕ) : ℝ) = -((n : ℝ) - 4 - η) / 3 := by push_cast; ring
            rw [e1, e2, Real.rpow_neg_one]
            have hΛx_ge : D_n ^ (-(1 / 3 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 3) ≤ Λx := by
              have hcube : (D_n ^ (-(1 / 3 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 3)) ^ 3 ≤ Λx ^ 3 := by
                rw [mul_pow, ← Real.rpow_natCast (D_n ^ _) 3, ← Real.rpow_mul hDn_pos.le,
                    ← Real.rpow_natCast ((Q : ℝ) ^ _) 3, ← Real.rpow_mul hQ_pos.le]
                have f1 : -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 := by push_cast; ring
                have f2 : -((n : ℝ) - 4 - η) / 3 * ((3 : ℕ) : ℝ) = -((n : ℝ) - 4 - η) := by push_cast; ring
                rw [f1, f2, Real.rpow_neg_one]; exact hΛ3
              exact (pow_le_pow_iff_left₀ (by positivity) hΛx_pos.le (by norm_num : (3 : ℕ) ≠ 0)).mp hcube
            calc C_Λ⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 3)
                = (1 / (2 : ℝ) ^ (n - 2)) * (D_n ^ (-(1 / 3 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 3)) := by
                  dsimp [C_Λ]; rw [mul_inv, ← Real.rpow_neg hDn_pos.le]; ring
              _ ≤ (1 / (2 : ℝ) ^ (n - 2)) * Λx := by gcongr
              _ ≤ ΛOf p := hΛ_ge_Λx
          exact Real.le_sqrt_of_sq_le h1
        have hpow_le : (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) / (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 6) ≤
            (Q : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_sub hQ_pos]
          exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
            have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith)
        calc R0Of p
            = c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) / Real.sqrt (ΛOf p) := rfl
          _ ≤ c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) /
                (C_Λ ^ (-(1 / 2 : ℝ)) * (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 6)) := by gcongr
          _ = c0 * C_Λ ^ (1 / 2 : ℝ) *
                ((Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) / (Q : ℝ) ^ (-((n : ℝ) - 4 - η) / 6)) := by
              rw [div_mul_eq_div_div, div_eq_mul_inv (c0 * _), ← Real.rpow_neg (by positivity : 0 ≤ C_Λ)]
              ring_nf
          _ ≤ c0 * C_Λ ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-(1 / 3 : ℝ)) := by gcongr
          _ ≤ (b - a) / 2 := hba_le
      have h12R0 : ∀ j ∈ tail, 12 * R0Of p ≤ ‖αOf p z0 - αOf p j‖ := by
        intro j hj
        have hsqrt_le : Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λx) ≤ Real.sqrt (ΛOf p) :=
          Real.sqrt_le_sqrt hΛ_ge_Λx
        have hR0_le : R0Of p ≤ c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) /
            Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λx) := by
          dsimp [R0Of]; exact div_le_div_of_nonneg_left (by positivity)
            (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
        calc 12 * R0Of p
            ≤ (1 / 2 : ℝ) * (24 * (c0 * (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 4)) /
                Real.sqrt ((1 / (2 : ℝ) ^ (n - 2)) * Λx))) := by linarith
          _ ≤ (1 / 2 : ℝ) * ‖(xOf p : ℂ) - αOf p j‖ := by gcongr; exact hsep_all j hj
          _ ≤ ‖αOf p z0 - αOf p j‖ := (hd0_comp j hj).1
      have hd1_le_r : ‖(xOf p : ℂ) - αOf p z1‖ ≤ rOf p := by
        have hsq : ΛOf p * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 ≤ (2 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by
          calc ΛOf p * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2
              ≤ ((2 : ℝ) ^ (n - 2) * Λx) * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 := by gcongr
            _ = (2 : ℝ) ^ (n - 2) * (Λx * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2) := by ring
            _ ≤ (2 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by gcongr
        have hsq_r : (rOf p) ^ 2 = (2 : ℝ) ^ (2 * (n - 2)) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) / ΛOf p := by
          dsimp [rOf, c1]
          rw [div_pow, mul_pow, Real.sq_sqrt hΛ_pos.le,
              ← pow_mul, ← Real.rpow_natCast ((Q : ℝ) ^ _) 2, ← Real.rpow_mul hQ_pos.le]
          congr 2
          · ring
          · congr 1; push_cast; ring
        have hpow_le : (2 : ℝ) ^ (n - 2) ≤ (2 : ℝ) ^ (2 * (n - 2)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hle_sq : ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 ≤ (rOf p) ^ 2 := by
          rw [hsq_r, le_div_iff₀ hΛ_pos]
          calc ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 * ΛOf p
              = ΛOf p * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 := by ring
            _ ≤ (2 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := hsq
            _ ≤ (2 : ℝ) ^ (2 * (n - 2)) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by gcongr
        nlinarith [norm_nonneg ((xOf p : ℂ) - αOf p z1), (by dsimp [rOf]; positivity : 0 ≤ rOf p)]
      have h01_le : ‖αOf p z0 - αOf p z1‖ ≤ 2 * rOf p := by
        have htri : ‖αOf p z0 - αOf p z1‖ ≤
            ‖(xOf p : ℂ) - αOf p z1‖ + ‖(xOf p : ℂ) - αOf p z0‖ := by
          calc ‖αOf p z0 - αOf p z1‖ = ‖((xOf p : ℂ) - αOf p z1) - ((xOf p : ℂ) - αOf p z0)‖ := by congr 1; ring
            _ ≤ ‖(xOf p : ℂ) - αOf p z1‖ + ‖(xOf p : ℂ) - αOf p z0‖ := norm_sub_le _ _
        linarith [hord z0 z1 (Fin.mk_le_mk.mpr (by omega))]
      have him_le : |(αOf p z0).im| ≤ rOf p := by
        have h1 : |(αOf p z0).im| = |((xOf p : ℂ) - αOf p z0).im| := by simp [abs_neg]
        rw [h1]
        exact (Complex.abs_im_le_norm _).trans ((hord z0 z1 (Fin.mk_le_mk.mpr (by omega))).trans hd1_le_r)
      exact ⟨hΛ_pos, hratio, hr_le_half, hR0_ba, h12R0, h01_le, him_le, hd1_le_r⟩
    -- Coverage: Target ⊆ ⋃ p ∈ S, σ p
    have hTarget_sub : Target ⊆ ⋃ p ∈ S, σ p := by
      intro x hxT
      obtain ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hP_irr, α, hfac, hord, htight⟩ := hxT
      let P' : ℤ[X] := if 0 < P.leadingCoeff then P else -P
      obtain ⟨hP'_mem, hP'_prim, hP'_deg, hP'_irr, hP'_lc, hP'_abs, hP'_fac_fn⟩ :=
        normalize_poly_pos_lc hP_mem hP_prim hP_deg hP_irr
      have hP'_fac := hP'_fac_fn α hfac
      have hP'_tight : (|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) *
          ‖(x : ℂ) - α z1‖ ^ 2 < (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by rwa [hP'_abs]
      have hv : IsValidP P' (α z0) := ⟨hP'_mem, hP'_prim, hP'_deg, hP'_irr, hP'_lc,
        x, ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hP_irr, α, hfac, hord, htight⟩, α, hP'_fac, hord, hP'_tight, rfl⟩
      have hroot_mem : α z0 ∈ (P'.map (Int.castRingHom ℂ)).roots.toFinset := by
        refine Multiset.mem_toFinset.mpr ?_
        rw [roots_eq_of_fac_fin hP'_irr.ne_zero hP'_fac]
        change α z0 ∈ List.ofFn α; exact List.mem_ofFn.mpr ⟨z0, rfl⟩
      have hp_S : (P', α z0) ∈ S :=
        Finset.mem_biUnion.mpr ⟨P', hP'_mem,
          Finset.mem_image.mpr ⟨α z0, Finset.mem_filter.mpr ⟨hroot_mem, hv⟩, rfl⟩⟩
      obtain ⟨_, _, _, _, _, _, hfac_rep, hord_rep, htight_rep, hα0_rep⟩ := hp_rep (P', α z0) hp_S
      obtain ⟨hΛ_pos, _, hr_half, _, _, _, _, _⟩ := hp_geom (P', α z0) hp_S
      -- Compare tail product at x vs ΛOf (P', α z0)
      obtain ⟨_, h4d1_x, _⟩ := hdisc_conseq hx_ab hP'_mem hP'_prim hP'_deg hP'_irr hP'_fac hord hP'_tight
      have hd_le_r : ‖(x : ℂ) - α z1‖ ≤ rOf (P', α z0) := by
        have hm_eq : (List.ofFn α : Multiset ℂ) = (List.ofFn (αOf (P', α z0)) : Multiset ℂ) := by
          rw [← roots_eq_of_fac_fin hP'_irr.ne_zero hP'_fac,
              ← roots_eq_of_fac_fin hP'_irr.ne_zero hfac_rep]
        have hΛ_ub : ΛOf (P', α z0) ≤ (2 : ℝ) ^ (n - 2) *
            (|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) := by
          -- Directly from d0-to-dj comparison at x
          dsimp [ΛOf]; rw [hα0_rep]
          have hcard_tail : tail.card = n - 2 := card_filter_ge_fin
          have hα0_eq : αOf (P', α z0) z0 = α z0 := hα0_rep
          -- Actually use the multiset equality: both tail products omit α z0 and one close root!
          have hprod_le : ∏ j ∈ tail, ‖α z0 - αOf (P', α z0) j‖ ≤
              (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(x : ℂ) - α j‖ := by
            have hbi : ∏ j ∈ tail, ‖α z0 - αOf (P', α z0) j‖ =
                ∏ j ∈ tail, ‖α z0 - α j‖ := by
              set β := αOf (P', α z0)
              have h4d1_rep := (hdisc_conseq (hp_rep (P', α z0) hp_S).2.2.2.2.2.1.1
                hP'_mem hP'_prim hP'_deg hP'_irr hfac_rep hord_rep htight_rep).2.1
              have hstrict_α : ∀ j ∈ tail, ‖α z0 - α z1‖ < ‖α z0 - α j‖ := by
                intro j hj
                have h2j : z2 ≤ j := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
                have h01_ub : ‖α z0 - α z1‖ ≤ 2 * ‖(x : ℂ) - α z1‖ := by
                  calc ‖α z0 - α z1‖ = ‖((x : ℂ) - α z1) - ((x : ℂ) - α z0)‖ := by congr 1; ring
                    _ ≤ ‖(x : ℂ) - α z1‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
                    _ ≤ 2 * ‖(x : ℂ) - α z1‖ := by linarith [hord z0 z1 (Fin.mk_le_mk.mpr (by omega))]
                have h0j_lb : ‖(x : ℂ) - α j‖ - ‖(x : ℂ) - α z0‖ ≤ ‖α z0 - α j‖ := by
                  have := norm_sub_le ((x : ℂ) - α z0) (α j - α z0)
                  have hsub : ((x : ℂ) - α z0) - (α j - α z0) = (x : ℂ) - α j := by ring
                  have htri : ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := by
                    calc ‖(x : ℂ) - α j‖ = ‖((x : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
                      _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _
                  linarith
                have hz2_le_j : ‖(x : ℂ) - α z2‖ ≤ ‖(x : ℂ) - α j‖ := hord z2 j h2j
                have hz0_le_z1 : ‖(x : ℂ) - α z0‖ ≤ ‖(x : ℂ) - α z1‖ := hord z0 z1 (Fin.mk_le_mk.mpr (by omega))
                have hpos_z2 : 0 < ‖(x : ℂ) - α z2‖ := by
                  by_contra hnp; push Not at hnp
                  have h0 : ‖(x : ℂ) - α z2‖ = 0 := le_antisymm hnp (norm_nonneg _)
                  have h1 : ‖(x : ℂ) - α z1‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
                  have h2 : ‖(x : ℂ) - α z0‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
                  have heq0 : α z0 = (x : ℂ) := by
                    have := norm_eq_zero.mp h2; exact (sub_eq_zero.mp this).symm
                  have heq1 : α z1 = (x : ℂ) := by
                    have := norm_eq_zero.mp h1; exact (sub_eq_zero.mp this).symm
                  have hnd_01 : α z0 ≠ α z1 := by
                    intro heq
                    have hdisc0 := deg_n_discriminant_k2_lower_bound hn hP'_mem hP'_prim hP'_irr hP'_deg hP'_fac hord
                    have h0 : ‖(x : ℂ) - α z1‖ = 0 := by
                      have := hord z0 z1 (Fin.mk_le_mk.mpr (by omega)); linarith [norm_nonneg ((x : ℂ) - α z0)]
                    rw [h0] at hdisc0; norm_num at hdisc0
                  exact hnd_01 (heq0.trans heq1.symm)
                linarith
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
                have hz2_le_j : ‖(xOf (P', α z0) : ℂ) - β z2‖ ≤ ‖(xOf (P', α z0) : ℂ) - β j‖ := hord_rep z2 j h2j
                have hz0_le_z1 : ‖(xOf (P', α z0) : ℂ) - β z0‖ ≤ ‖(xOf (P', α z0) : ℂ) - β z1‖ := hord_rep z0 z1 (Fin.mk_le_mk.mpr (by omega))
                have hpos_z2 : 0 < ‖(xOf (P', α z0) : ℂ) - β z2‖ := by
                  by_contra hnp; push Not at hnp
                  have h0 : ‖(xOf (P', α z0) : ℂ) - β z2‖ = 0 := le_antisymm hnp (norm_nonneg _)
                  have h1 : ‖(xOf (P', α z0) : ℂ) - β z1‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
                  have hdisc0 := deg_n_discriminant_k2_lower_bound hn hP'_mem hP'_prim hP'_irr hP'_deg hfac_rep hord_rep
                  rw [h1] at hdisc0; norm_num at hdisc0
                linarith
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
                have hlt1 : ‖α z0 - α z1‖ < ‖α z0 - β z1‖ := by
                  rw [← hj1_eq]; exact hstrict_α j1 hj1
                have hlt2 : ‖β z0 - β z1‖ < ‖β z0 - α z1‖ := by
                  rw [← hj2_eq]; exact hstrict_β j2 hj2
                rw [hα0_eq] at hlt2; linarith
              have htail_m : tail.val.map β = tail.val.map α := by
                rw [← hα1_eq_β1] at hm2
                exact (Multiset.cons_inj_right _ |>.mp hm2).symm
              have hprod_eq := congrArg (fun m : Multiset ℂ => (m.map (fun w => ‖α z0 - w‖)).prod) htail_m
              simp only [Multiset.map_map, Function.comp_def] at hprod_eq
              exact hprod_eq
            calc ∏ j ∈ tail, ‖α z0 - αOf (P', α z0) j‖
                = ∏ j ∈ tail, ‖α z0 - α j‖ := hbi
              _ ≤ ∏ j ∈ tail, (2 * ‖(x : ℂ) - α j‖) := by
                  gcongr with j hj
                  have h2j : z2 ≤ j := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
                  have h0_h : ‖(x : ℂ) - α z0‖ ≤ ‖(x : ℂ) - α j‖ :=
                    (hord z0 j (Fin.mk_le_mk.mpr (by omega)))
                  calc ‖α z0 - α j‖ = ‖((x : ℂ) - α j) - ((x : ℂ) - α z0)‖ := by congr 1; ring
                    _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
                    _ ≤ 2 * ‖(x : ℂ) - α j‖ := by linarith
              _ = (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(x : ℂ) - α j‖ := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_tail]
          calc |(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖α z0 - αOf (P', α z0) j‖
              ≤ |(P'.leadingCoeff : ℝ)| * ((2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) := by gcongr
            _ = (2 : ℝ) ^ (n - 2) * (|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) := by ring
        have hsq_r : (rOf (P', α z0)) ^ 2 =
            (2 : ℝ) ^ (2 * (n - 2)) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) / ΛOf (P', α z0) := by
          dsimp [rOf, c1]
          rw [div_pow, mul_pow, Real.sq_sqrt hΛ_pos.le,
              ← pow_mul, ← Real.rpow_natCast ((Q : ℝ) ^ _) 2, ← Real.rpow_mul hQ_pos.le]
          have hpow1 : (2 : ℝ) ^ ((n - 2) * 2) = (2 : ℝ) ^ (2 * (n - 2)) := by rw [mul_comm]
          have hpow2 : (Q : ℝ) ^ (-((n - 1 : ℝ) / 2 + η / 2) * ((2 : ℕ) : ℝ)) =
              (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by congr 1; push_cast; ring
          rw [hpow1, hpow2]
        have hpow_le : (2 : ℝ) ^ (n - 2) ≤ (2 : ℝ) ^ (2 * (n - 2)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hle_sq : ‖(x : ℂ) - α z1‖ ^ 2 ≤ (rOf (P', α z0)) ^ 2 := by
          rw [hsq_r, le_div_iff₀ hΛ_pos]
          calc ‖(x : ℂ) - α z1‖ ^ 2 * ΛOf (P', α z0)
              ≤ ‖(x : ℂ) - α z1‖ ^ 2 * ((2 : ℝ) ^ (n - 2) *
                  (|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖)) := by gcongr
            _ = (2 : ℝ) ^ (n - 2) * ((|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) *
                  ‖(x : ℂ) - α z1‖ ^ 2) := by ring
            _ ≤ (2 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by gcongr
            _ ≤ (2 : ℝ) ^ (2 * (n - 2)) * (Q : ℝ) ^ (-((n - 1 : ℝ) + η)) := by gcongr
        nlinarith [norm_nonneg ((x : ℂ) - α z1), (by dsimp [rOf]; positivity : 0 ≤ rOf (P', α z0))]
      have hre : |x - (αOf (P', α z0) z0).re| ≤ rOf (P', α z0) := by
        rw [hα0_rep]
        have h1 : |x - (α z0).re| = |((x : ℂ) - α z0).re| := by simp
        rw [h1]
        exact (Complex.abs_re_le_norm _).trans ((hord z0 z1 (Fin.mk_le_mk.mpr (by omega))).trans hd_le_r)
      have hR0_pos : 0 < R0Of (P', α z0) := by dsimp [R0Of]; positivity
      refine Set.mem_biUnion hp_S ⟨?_, ?_⟩
      · rw [abs_le] at hre; exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
      · rw [hτ_eq]
        have hre' : |x - (αOf (P', α z0) z0).re| ≤ R0Of (P', α z0) := hre.trans (by linarith)
        rw [abs_le] at hre'
        exact ⟨max_le hx_ab.1 (by linarith [hre'.2]), le_min hx_ab.2 (by linarith [hre'.1])⟩
    -- Pointwise multiplicity M = 2 via deg_n_resultant_upper_bound + card_filter_le_two_of_pairwise_tail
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
            y ∈ τ A → y ∈ τ B → R0Of A ≤ R0Of B → False := by
          intro A B hA hB hAB hyA hyB hR0_le
          obtain ⟨hAm, hAp, hAd, hAi, hAlc, _, hfacA, _, _, _⟩ := hp_rep A hA
          obtain ⟨hBm, hBp, hBd, hBi, hBlc, _, hfacB, _, _, _⟩ := hp_rep B hB
          obtain ⟨_, _, hAr_half, _, _, hA01, hAim, _⟩ := hp_geom A hA
          obtain ⟨hΛB_pos, _, hBr_half, _, hB12, hB01, hBim, _⟩ := hp_geom B hB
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
          have h00 : ‖αOf A z0 - αOf B z0‖ ≤ 4 * R0Of B := by
            have htri : ‖αOf A z0 - αOf B z0‖ ≤ ‖(y : ℂ) - αOf B z0‖ + ‖(y : ℂ) - αOf A z0‖ := by
              calc ‖αOf A z0 - αOf B z0‖ = ‖((y : ℂ) - αOf B z0) - ((y : ℂ) - αOf A z0)‖ := by congr 1; ring
                _ ≤ ‖(y : ℂ) - αOf B z0‖ + ‖(y : ℂ) - αOf A z0‖ := norm_sub_le _ _
            linarith
          have hnot_assoc : ¬ Associated A.1 B.1 := not_associated_of_ne_of_pos_leadingCoeff hAlc hBlc hAB
          let BB : ℝ := 48 * (2 : ℝ) ^ (n - 2) * ΛOf B * (R0Of B) ^ 2
          have hB_ev : ∀ i : Fin n, i.val < 2 →
              ‖Polynomial.eval (αOf A i) (B.1.map (Int.castRingHom ℂ))‖ ≤ BB := by
            intro i hi
            have hi01 : i = z0 ∨ i = z1 := by
              have : i.val = 0 ∨ i.val = 1 := by omega
              rcases this with h0 | h1
              · exact Or.inl (Fin.ext (by simpa [z0] using h0))
              · exact Or.inr (Fin.ext (by simpa [z1] using h1))
            have hαi_β0 : ‖αOf A i - αOf B z0‖ ≤ 6 * R0Of B := by
              rcases hi01 with rfl | rfl
              · linarith
              · have htri : ‖αOf A z1 - αOf B z0‖ ≤ ‖αOf A z0 - αOf A z1‖ + ‖αOf A z0 - αOf B z0‖ := by
                  calc ‖αOf A z1 - αOf B z0‖ = ‖(αOf A z1 - αOf A z0) + (αOf A z0 - αOf B z0)‖ := by congr 1; ring
                    _ ≤ ‖αOf A z1 - αOf A z0‖ + ‖αOf A z0 - αOf B z0‖ := norm_add_le _ _
                    _ = ‖αOf A z0 - αOf A z1‖ + ‖αOf A z0 - αOf B z0‖ := by rw [norm_sub_rev]
                linarith
            have hαi_β1 : ‖αOf A i - αOf B z1‖ ≤ 8 * R0Of B := by
              have htri : ‖αOf A i - αOf B z1‖ ≤ ‖αOf A i - αOf B z0‖ + ‖αOf B z0 - αOf B z1‖ := by
                calc ‖αOf A i - αOf B z1‖ = ‖(αOf A i - αOf B z0) + (αOf B z0 - αOf B z1)‖ := by congr 1; ring
                  _ ≤ ‖αOf A i - αOf B z0‖ + ‖αOf B z0 - αOf B z1‖ := norm_add_le _ _
              linarith
            have hprod_t : ∏ j ∈ tail, ‖αOf A i - αOf B j‖ ≤
                (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖ := by
              calc ∏ j ∈ tail, ‖αOf A i - αOf B j‖
                  ≤ ∏ j ∈ tail, (2 * ‖αOf B z0 - αOf B j‖) := by
                    gcongr with j hj
                    have h12 := hB12 j hj
                    have htri : ‖αOf A i - αOf B j‖ ≤ ‖αOf A i - αOf B z0‖ + ‖αOf B z0 - αOf B j‖ := by
                      calc ‖αOf A i - αOf B j‖ = ‖(αOf A i - αOf B z0) + (αOf B z0 - αOf B j)‖ := by congr 1; ring
                        _ ≤ ‖αOf A i - αOf B z0‖ + ‖αOf B z0 - αOf B j‖ := norm_add_le _ _
                    linarith
                _ = (2 : ℝ) ^ tail.card * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖ := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const]
                _ = (2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖ := by rw [card_filter_ge_fin]
            rw [norm_eval_of_fac_fin _ hfacB, norm_prod_fin_split_two hn]
            calc |(B.1.leadingCoeff : ℝ)| * (‖αOf A i - αOf B z0‖ *
                    (‖αOf A i - αOf B z1‖ * ∏ j ∈ tail, ‖αOf A i - αOf B j‖))
                ≤ |(B.1.leadingCoeff : ℝ)| * ((6 * R0Of B) *
                    ((8 * R0Of B) * ((2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖αOf B z0 - αOf B j‖))) := by
                  gcongr
              _ = BB := by dsimp [BB, ΛOf]; ring
          have hres := (deg_n_resultant_upper_bound hn (k := 2) (by omega) (by omega)
            hAm hBm hAp hBp hAi hBi hAd hBd hnot_assoc hfacA hfacB
            (B := fun _ => BB) (fun _ _ => by dsimp [BB]; positivity) hB_ev).2.2
          rw [Finset.prod_const, card_filter_lt_two hn] at hres
          have hΛR0 : ΛOf B * (R0Of B) ^ 2 = c0 ^ 2 * (Q : ℝ) ^ (-((n - 1 : ℝ) + η / 2)) := by
            dsimp [R0Of]
            rw [div_pow, mul_pow, Real.sq_sqrt hΛB_pos.le,
                ← Real.rpow_natCast ((Q : ℝ) ^ _) 2, ← Real.rpow_mul hQ_pos.le]
            have he : -((n - 1 : ℝ) / 2 + η / 4) * ((2 : ℕ) : ℝ) = -((n - 1 : ℝ) + η / 2) := by
              push_cast; ring
            rw [he]; field_simp [hΛB_pos.ne']
          have hpow_cancel : (Q : ℝ) ^ (2 * n - 2) * ((Q : ℝ) ^ (-((n - 1 : ℝ) + η / 2))) ^ 2 =
              (Q : ℝ) ^ (-η) := by
            rw [← Real.rpow_natCast (Q : ℝ) (2 * n - 2),
                ← Real.rpow_natCast ((Q : ℝ) ^ _) 2, ← Real.rpow_mul hQ_pos.le,
                ← Real.rpow_add hQ_pos]
            congr 1
            have h22 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [h22]; push_cast; ring
          have hcontra : (1 : ℝ) ≤ (1 / 2 : ℝ) * (Q : ℝ) ^ (-η) := by
            calc (1 : ℝ)
                ≤ (2 : ℝ) ^ (n * (n - 2)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 2) * BB ^ 2 := hres
              _ = K_res * c0 ^ 4 * ((Q : ℝ) ^ (2 * n - 2) * ((Q : ℝ) ^ (-((n - 1 : ℝ) + η / 2))) ^ 2) := by
                  dsimp [BB, K_res]; rw [mul_pow, show (48 * (2 : ℝ) ^ (n - 2) * ΛOf B * R0Of B ^ 2) ^ 2 =
                    (48 * (2 : ℝ) ^ (n - 2)) ^ 2 * (ΛOf B * R0Of B ^ 2) ^ 2 by ring, hΛR0, mul_pow]
                  ring
              _ = (1 / 2 : ℝ) * (Q : ℝ) ^ (-η) := by rw [hK_c0, hpow_cancel]
          have hq_le1 : (Q : ℝ) ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ_ge1R (by linarith)
          linarith
        rcases le_total (R0Of p) (R0Of q) with hle | hle
        · exact hstep hpS hqS hne hyp hyq hle
        · exact hstep hqS hpS hne.symm hyq hyp hle
      have hcard_le2 : T.card ≤ 2 :=
        card_filter_le_two_of_pairwise_tail hn T Prod.fst Prod.snd αOf R0Of hno_diff
          (fun p hp q hq hpq heq => by
            have hpeq : p.1 = q.1 := by
              by_contra hne; exact hno_diff p hp q hq hne
            exact hpq (Prod.ext hpeq heq))
          (fun p hp => ⟨z0, (hp_rep p (Finset.mem_filter.mp hp).1).2.2.2.2.2.2.2.2.2⟩)
          (fun p hp q hq => by
            have hpS := (Finset.mem_filter.mp hp).1
            have hqS := (Finset.mem_filter.mp hq).1
            have heqP : p.1 = q.1 := by
              by_contra hne; exact hno_diff p hp q hq hne
            have hfp := (hp_rep p hpS).2.2.2.2.2.2.1
            have hfq := (hp_rep q hqS).2.2.2.2.2.2.1
            have hp_ne := (hp_rep p hpS).2.2.2.1.ne_zero
            rw [← roots_eq_of_fac_fin hp_ne hfp, ← roots_eq_of_fac_fin hp_ne (heqP ▸ hfq)])
          (fun p hp => (hp_rep p (Finset.mem_filter.mp hp).1).2.2.2.2.2.2.2.2.2)
          (fun p hp j hj => by
            have hpS := (Finset.mem_filter.mp hp).1
            rw [← (hp_rep p hpS).2.2.2.2.2.2.2.2.2]
            exact (hp_geom p hpS).2.2.2.2.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
          (fun p hp q hq => by
            have hpS := (Finset.mem_filter.mp hp).1
            have hqS := (Finset.mem_filter.mp hq).1
            have hyp := (Finset.mem_filter.mp hp).2
            have hyq := (Finset.mem_filter.mp hq).2
            have hr_p := (hp_geom p hpS).2.2.1
            have hr_q := (hp_geom q hqS).2.2.1
            have him_p := (hp_geom p hpS).2.2.2.2.2.2.1
            have him_q := (hp_geom q hqS).2.2.2.2.2.2.1
            have hR0p_pos : 0 < R0Of p := by dsimp [R0Of]; have := (hp_geom p hpS).1; positivity
            have hR0q_pos : 0 < R0Of q := by dsimp [R0Of]; have := (hp_geom q hqS).1; positivity
            have hre_p : |y - (αOf p z0).re| ≤ R0Of p := by
              rw [hτ_eq] at hyp; rw [abs_le]
              exact ⟨by linarith [(le_max_right _ _).trans hyp.1], by linarith [hyp.2.trans (min_le_right _ _)]⟩
            have hre_q : |y - (αOf q z0).re| ≤ R0Of q := by
              rw [hτ_eq] at hyq; rw [abs_le]
              exact ⟨by linarith [(le_max_right _ _).trans hyq.1], by linarith [hyq.2.trans (min_le_right _ _)]⟩
            have hd_p : ‖(y : ℂ) - p.2‖ ≤ 2 * R0Of p := by
              rw [← (hp_rep p hpS).2.2.2.2.2.2.2.2.2]
              exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
                have h1 : |((y : ℂ) - αOf p z0).re| ≤ R0Of p := by simpa using hre_p
                have h2 : |((y : ℂ) - αOf p z0).im| ≤ R0Of p := by simpa [abs_neg] using him_p.trans (by linarith)
                linarith)
            have hd_q : ‖(y : ℂ) - q.2‖ ≤ 2 * R0Of q := by
              rw [← (hp_rep q hqS).2.2.2.2.2.2.2.2.2]
              exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
                have h1 : |((y : ℂ) - αOf q z0).re| ≤ R0Of q := by simpa using hre_q
                have h2 : |((y : ℂ) - αOf q z0).im| ≤ R0Of q := by simpa [abs_neg] using him_q.trans (by linarith)
                linarith)
            calc ‖p.2 - q.2‖ = ‖((y : ℂ) - q.2) - ((y : ℂ) - p.2)‖ := by congr 1; ring
              _ ≤ ‖(y : ℂ) - q.2‖ + ‖(y : ℂ) - p.2‖ := norm_sub_le _ _
              _ ≤ 2 * R0Of p + 2 * R0Of q := by linarith)
      exact not_lt_of_ge hcard_le2 hcard
    -- Apply measure_union_intervals_by_pointwise_mult with M = 2
    let ρ : ℝ := 4 * (c1 / c0) * (Q : ℝ) ^ (-(η / 4))
    have hρ_nn : 0 ≤ ρ := by positivity
    have hτ_len_ge : ∀ p ∈ S, ENNReal.ofReal (R0Of p / 2) ≤ volume (τ p) := by
      intro p hp
      obtain ⟨_, _, _, _, _, hxT, _, hord, _, _⟩ := hp_rep p hp
      obtain ⟨hΛ_pos, _, hr_half, hR0_ba, _, _, _, hd1_r⟩ := hp_geom p hp
      have hre : |xOf p - (αOf p z0).re| ≤ R0Of p / 2 := by
        have h1 : |xOf p - (αOf p z0).re| = |((xOf p : ℂ) - αOf p z0).re| := by simp
        rw [h1]
        exact (Complex.abs_re_le_norm _).trans ((hord z0 z1 (Fin.mk_le_mk.mpr (by omega))).trans (hd1_r.trans hr_half))
      have hlen : R0Of p / 2 ≤ rightOf p - leftOf p := by
        rw [abs_le] at hre
        have hx1 := hxT.1.1; have hx2 := hxT.1.2
        dsimp [leftOf, rightOf]
        by_cases hL : a ≤ (αOf p z0).re - R0Of p
        · by_cases hR : (αOf p z0).re + R0Of p ≤ b
          · rw [max_eq_right hL, min_eq_right hR]; linarith
          · rw [max_eq_right hL, min_eq_left (le_of_not_ge hR)]; linarith
        · by_cases hR : (αOf p z0).re + R0Of p ≤ b
          · rw [max_eq_left (le_of_not_ge hL), min_eq_right hR]; linarith
          · rw [max_eq_left (le_of_not_ge hL), min_eq_left (le_of_not_ge hR)]; linarith
      rw [hτ_eq, Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal hlen
    have hROf_nn : ∀ p ∈ S, 0 ≤ ROf p := by
      intro p hp; have hlen := hτ_len_ge p hp; rw [hτ_eq, Real.volume_Icc] at hlen; dsimp [ROf]
      have hpos : 0 < R0Of p / 2 := by dsimp [R0Of]; have := (hp_geom p hp).1; positivity
      have hle : leftOf p ≤ rightOf p := by
        by_contra hlt; push Not at hlt
        have hzero : ENNReal.ofReal (rightOf p - leftOf p) = 0 :=
          ENNReal.ofReal_eq_zero.mpr (by linarith)
        rw [hzero] at hlen
        have hle0 : R0Of p / 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hlen bot_le)
        linarith
      linarith
    have hdens : ∀ p ∈ S, volume (σ p) ≤ ENNReal.ofReal ρ * volume (τ p) := by
      intro p hp
      have hratio := (hp_geom p hp).2.1
      have hσ_le : volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) :=
        (measure_mono Set.inter_subset_left).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
      calc volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) := hσ_le
        _ ≤ ENNReal.ofReal (ρ * (R0Of p / 2)) := ENNReal.ofReal_le_ofReal (by dsimp [ρ]; linarith)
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
      _ = ENNReal.ofReal (C' * (Q : ℝ) ^ (-(η / 4))) := by congr 1; dsimp [C', C_ratio, ρ]; ring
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

/-! ## Section 5: General degree-`n` `k = 2` thin-band closure (`measure_deg_n_thin_band_pow`) -/

set_option maxHeartbeats 2000000 in
/-- General degree-`n` (`n ≥ 3`) `k = 2` thin-band measure bound:
on the band `Q^(-(n - 1) - 1/10) ≤ Λ_2 * d_1^2 < 2^n * Q^(-(n - 1) + 1/10)` with
`|evalR P x| ≤ Cε * Q^(-n)`, the measure decays as `O(Q^(-3/5))` unconditionally. -/
theorem measure_deg_n_thin_band_pow {n : ℕ} (hn : 3 ≤ n) (a b Cε : ℝ)
    (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) (hCε : 0 < Cε) :
    ∃ (C' : ℝ) (Q₀ : ℕ), 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) ≤
            (|(P.leadingCoeff : ℝ)| *
              ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val), ‖(x : ℂ) - α j‖) *
              ‖(x : ℂ) - α ⟨1, by omega⟩‖ ^ 2 ∧
          (|(P.leadingCoeff : ℝ)| *
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val), ‖(x : ℂ) - α j‖) *
            ‖(x : ℂ) - α ⟨1, by omega⟩‖ ^ 2 <
            (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-(3 / 5 : ℝ))) := by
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
    let Q₀ : ℕ := max 4 <| max (Nat.ceil ((8 * Cε) ^ (10 / 9 : ℝ)) + 2) <|
      max (Nat.ceil ((16 * C_d2) ^ (5 / 2 : ℝ)) + 2) <|
      max (Nat.ceil ((4 : ℝ) ^ (10 / 3 : ℝ)) + 2) <|
      max (Nat.ceil ((2 * C_ratio) ^ (5 / 3 : ℝ)) + 2) <|
      max (Nat.ceil (4 * C_d1 / (b - a)) + 2) <|
      Nat.ceil ((2 * K_res) ^ (10 : ℝ)) + 2
    refine ⟨C', Q₀, hC'_pos, fun Q hQ => ?_⟩
    have hQ_ge4 : 4 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_d0 : Nat.ceil ((8 * Cε) ^ (10 / 9 : ℝ)) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
    have hQ_d2 : Nat.ceil ((16 * C_d2) ^ (5 / 2 : ℝ)) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
    have hQ_s : Nat.ceil ((4 : ℝ) ^ (10 / 3 : ℝ)) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hQ)))
    have hQ_ratio : Nat.ceil ((2 * C_ratio) ^ (5 / 3 : ℝ)) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))))
    have hQ_ba : Nat.ceil (4 * C_d1 / (b - a)) + 2 ≤ Q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))))
    have hQ_res : Nat.ceil ((2 * K_res) ^ (10 : ℝ)) + 2 ≤ Q :=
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
    have hd0_thr : 8 * Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 1 :=
      hthr_le (by positivity) (by norm_num) (by simpa [one_div_div] using hQ_d0)
    have hd2_thr : 16 * C_d2 * (Q : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 1 :=
      hthr_le (by positivity) (by norm_num) (by simpa [one_div_div] using hQ_d2)
    have hs_thr : (4 : ℝ) * (Q : ℝ) ^ (-(3 / 10 : ℝ)) ≤ 1 :=
      hthr_le (by norm_num) (by norm_num) (by simpa [one_div_div] using hQ_s)
    have hratio_thr : 2 * C_ratio * (Q : ℝ) ^ (-(3 / 5 : ℝ)) ≤ 1 :=
      hthr_le (by positivity) (by norm_num) (by simpa [one_div_div] using hQ_ratio)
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
    have hres_thr : 2 * K_res * (Q : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 :=
      hthr_le (by positivity) (by norm_num) (by simpa [one_div_div] using hQ_res)
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨1, by omega⟩
    let z2 : Fin n := ⟨2, by omega⟩
    let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)
    let s : ℝ := (Q : ℝ) ^ (-(3 / 10 : ℝ))
    have hs_pos : 0 < s := by positivity
    let Target : Set ℝ :=
      {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) ≤
            (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 ∧
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
            (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))}
    -- Geometric consequences on the thin band
    have hband_geom : ∀ {P : ℤ[X]} {x : ℝ} {α : Fin n → ℂ},
        x ∈ Set.Icc a b → P ∈ (boundedPolys n Q).erase 0 →
        P.IsPrimitive → P.natDegree = n → Irreducible P →
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) →
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) →
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) →
        (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) ≤
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 →
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
          (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) →
        let Λ2 := |(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖
        ‖(x : ℂ) - α z0‖ ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ‖(x : ℂ) - α z1‖ ∧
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
      have hd0_bound : ‖(x : ℂ) - α z0‖ ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ‖(x : ℂ) - α z1‖ := by
        have h1 : (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z0‖ ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) := by
          linarith [heval, heval_eq]
        have h2 : (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) ≤ (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z1‖ := by
          linarith [hlb]
        have hpow : (Q : ℝ) ^ (-(n : ℝ)) = (Q : ℝ) ^ (-(9 / 10 : ℝ)) * (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        have h3 : (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z0‖ ≤
            (Λ2 * ‖(x : ℂ) - α z1‖) * (Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ‖(x : ℂ) - α z1‖) := by
          calc (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z0‖
              ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) := h1
            _ = Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) := by rw [hpow]; ring
            _ ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ((Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z1‖) := by gcongr
            _ = (Λ2 * ‖(x : ℂ) - α z1‖) * (Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ‖(x : ℂ) - α z1‖) := by ring
        exact le_of_mul_le_mul_left h3 (mul_pos hΛ_pos hd1_pos)
      have hd0_eighth : ‖(x : ℂ) - α z0‖ ≤ (1 / 8 : ℝ) * ‖(x : ℂ) - α z1‖ := by
        calc ‖(x : ℂ) - α z0‖
            ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ‖(x : ℂ) - α z1‖ := hd0_bound
          _ ≤ (1 / 8 : ℝ) * ‖(x : ℂ) - α z1‖ := by gcongr; linarith [hd0_thr]
      have hpow_disc : (Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) * (Q : ℝ) =
          (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) := by
        have h1 : (Q : ℝ) ^ (2 * n - 6) = (Q : ℝ) ^ ((2 * n - 6 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        have h2 : (Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) * (Q : ℝ) =
            (Q : ℝ) ^ ((2 * n - 6 : ℕ) : ℝ) * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) * (Q : ℝ) ^ (1 : ℝ) := by
          rw [h1, Real.rpow_one]
        rw [h2, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
        congr 1
        have h26 : ((2 * n - 6 : ℕ) : ℝ) = 2 * (n : ℝ) - 6 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h26]; ring
      have hΛ3 : (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) ≤ Λ2 ^ 3 := by
        have h1 : 1 ≤ D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) * Λ2 ^ 3 := by
          calc (1 : ℝ)
              ≤ (2 : ℝ) ^ (n * n) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 6) *
                  (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) * Λ2 ^ 3 * |(P.leadingCoeff : ℝ)| := hdisc
            _ ≤ (2 : ℝ) ^ (n * n) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 6) *
                  ((2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))) * Λ2 ^ 3 * (Q : ℝ) := by gcongr
            _ = D_n * (2 : ℝ) ^ n * ((Q : ℝ) ^ (2 * n - 6) * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) * (Q : ℝ)) * Λ2 ^ 3 := by
                dsimp [D_n]; rw [mul_pow]; ring
            _ = D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) * Λ2 ^ 3 := by rw [hpow_disc]
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)))
        have hcancel : (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) *
            (D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10)) = 1 := by
          have : (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) = 1 := by
            rw [← Real.rpow_add hQ_pos, neg_add_cancel, Real.rpow_zero]
          calc (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) *
                (D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10))
              = ((D_n * (2 : ℝ) ^ n)⁻¹ * (D_n * (2 : ℝ) ^ n)) *
                ((Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10)) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ (by positivity), this, one_mul]
        calc (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10))
            ≤ (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) *
                (D_n * (2 : ℝ) ^ n * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10)) * Λ2 ^ 3 := by linarith
          _ = Λ2 ^ 3 := by rw [hcancel, one_mul]
      have hd2_bound : Λ2 ≤ M_n * (Q : ℝ) * ‖(x : ℂ) - α z2‖ := by
        simpa [M_n, tail, z2, Nat.cast_add, Nat.cast_one] using
          tail_prod_le_d2_mahler hn hx1 hPi.ne_zero hPd hP_h hfac
      have hd1_d2_sq : ‖(x : ℂ) - α z1‖ ^ 2 ≤ C_d2 ^ 2 * (Q : ℝ) ^ (-(4 / 5 : ℝ)) * ‖(x : ℂ) - α z2‖ ^ 2 := by
        have hΛd2_lb : (M_n ^ 2 * D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n - 2 : ℝ) + 1 / 10)) ≤
            Λ2 * ‖(x : ℂ) - α z2‖ ^ 2 := by
          have h1 : Λ2 ^ 3 ≤ Λ2 * (M_n * (Q : ℝ) * ‖(x : ℂ) - α z2‖) ^ 2 := by
            calc Λ2 ^ 3 = Λ2 * Λ2 ^ 2 := by ring
              _ ≤ Λ2 * (M_n * (Q : ℝ) * ‖(x : ℂ) - α z2‖) ^ 2 := by gcongr
          have h2 : (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) ≤
              (M_n ^ 2 * (Q : ℝ) ^ 2) * (Λ2 * ‖(x : ℂ) - α z2‖ ^ 2) := by
            linarith [hΛ3, h1]
          have hpow2 : (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) * (Q : ℝ) ^ (-(2 : ℝ)) =
              (Q : ℝ) ^ (-((n - 2 : ℝ) + 1 / 10)) := by
            rw [← Real.rpow_add hQ_pos]; congr 1; ring
          have hQ2 : (Q : ℝ) ^ (-(2 : ℝ)) * (Q : ℝ) ^ 2 = 1 := by
            rw [show (Q : ℝ) ^ 2 = (Q : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hQ_pos]; simp
          have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (M_n ^ 2)⁻¹ * (Q : ℝ) ^ (-(2 : ℝ)))
          calc (M_n ^ 2 * D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n - 2 : ℝ) + 1 / 10))
              = (M_n ^ 2)⁻¹ * (Q : ℝ) ^ (-(2 : ℝ)) *
                ((D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10))) := by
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
        have hpow_d : (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) =
            (Q : ℝ) ^ (-(4 / 5 : ℝ)) * (Q : ℝ) ^ (-((n - 2 : ℝ) + 1 / 10)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        have hmul : Λ2 * ‖(x : ℂ) - α z1‖ ^ 2 ≤ Λ2 * (C_d2 ^ 2 * (Q : ℝ) ^ (-(4 / 5 : ℝ)) * ‖(x : ℂ) - α z2‖ ^ 2) := by
          calc Λ2 * ‖(x : ℂ) - α z1‖ ^ 2
              ≤ (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) := hub.le
            _ = (2 : ℝ) ^ n * (Q : ℝ) ^ (-(4 / 5 : ℝ)) * (Q : ℝ) ^ (-((n - 2 : ℝ) + 1 / 10)) := by
                rw [hpow_d]; ring
            _ = C_d2 ^ 2 * (Q : ℝ) ^ (-(4 / 5 : ℝ)) *
                ((M_n ^ 2 * D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n - 2 : ℝ) + 1 / 10))) := by
                  rw [hCd2_sq]; field_simp
            _ ≤ C_d2 ^ 2 * (Q : ℝ) ^ (-(4 / 5 : ℝ)) * (Λ2 * ‖(x : ℂ) - α z2‖ ^ 2) := by gcongr
            _ = Λ2 * (C_d2 ^ 2 * (Q : ℝ) ^ (-(4 / 5 : ℝ)) * ‖(x : ℂ) - α z2‖ ^ 2) := by ring
        exact le_of_mul_le_mul_left hmul hΛ_pos
      have hd1_sixteenth : ‖(x : ℂ) - α z1‖ ≤ (1 / 16 : ℝ) * ‖(x : ℂ) - α z2‖ := by
        have hpow_sq : ((Q : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2 = (Q : ℝ) ^ (-(4 / 5 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; norm_num
        have h1 : ‖(x : ℂ) - α z1‖ ^ 2 ≤ ((1 / 16 : ℝ) * ‖(x : ℂ) - α z2‖) ^ 2 := by
          calc ‖(x : ℂ) - α z1‖ ^ 2
              ≤ C_d2 ^ 2 * (Q : ℝ) ^ (-(4 / 5 : ℝ)) * ‖(x : ℂ) - α z2‖ ^ 2 := hd1_d2_sq
            _ = (C_d2 * (Q : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2 * ‖(x : ℂ) - α z2‖ ^ 2 := by
                have heq : (C_d2 * (Q : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2 = C_d2 ^ 2 * (Q : ℝ) ^ (-(4 / 5 : ℝ)) := by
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
          have hmul_lb : (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) *
              ‖(x : ℂ) - α z1‖ ^ 6 ≤ (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) ^ 3 := by
            calc (D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) *
                  ‖(x : ℂ) - α z1‖ ^ 6
                ≤ Λ2 ^ 3 * ‖(x : ℂ) - α z1‖ ^ 6 := by gcongr
              _ = (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) ^ 3 := by ring
          have hmul_ub : (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) ^ 3 ≤
              ((2 : ℝ) ^ n) ^ 3 * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - 1 / 10)) := by
            calc (Λ2 * ‖(x : ℂ) - α z1‖ ^ 2) ^ 3
                ≤ ((2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))) ^ 3 := by gcongr
              _ = ((2 : ℝ) ^ n) ^ 3 * ((Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))) ^ 3 := mul_pow _ _ _
              _ = ((2 : ℝ) ^ n) ^ 3 * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - 1 / 10)) := by
                  congr 1
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring
          have hstep1 := hmul_lb.trans hmul_ub
          have hcancel : (D_n * (2 : ℝ) ^ n) * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) *
              ((D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10))) = 1 := by
            have hq : (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) = 1 := by
              rw [← Real.rpow_add hQ_pos, add_neg_cancel, Real.rpow_zero]
            calc (D_n * (2 : ℝ) ^ n) * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) *
                  ((D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)))
                = ((D_n * (2 : ℝ) ^ n) * (D_n * (2 : ℝ) ^ n)⁻¹) *
                  ((Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10))) := by ring
              _ = 1 := by rw [mul_inv_cancel₀ (by positivity), hq, one_mul]
          have hpow_comb : (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - 1 / 10)) ≤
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
              = (D_n * (2 : ℝ) ^ n) * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) *
                  ((D_n * (2 : ℝ) ^ n)⁻¹ * (Q : ℝ) ^ (-((n : ℝ) - 4 + 1 / 10)) * ‖(x : ℂ) - α z1‖ ^ 6) := by
                rw [← mul_assoc, hcancel, one_mul]
            _ ≤ (D_n * (2 : ℝ) ^ n) * (Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) *
                  (((2 : ℝ) ^ n) ^ 3 * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - 1 / 10))) := by gcongr
            _ = (((2 : ℝ) ^ n) ^ 4 * D_n) *
                  ((Q : ℝ) ^ ((n : ℝ) - 4 + 1 / 10) * (Q : ℝ) ^ (-3 * ((n - 1 : ℝ) - 1 / 10))) := by ring
            _ ≤ C_d1 ^ 6 * (Q : ℝ) ^ (-(6 : ℝ)) := by gcongr
            _ = (C_d1 * (Q : ℝ) ^ (-(1 : ℝ))) ^ 6 := by
                symm; rw [mul_pow]; congr 1
                rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; norm_num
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
      ∃ x ∈ Target, |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) ≤
            (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 ∧
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
            (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) ∧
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
    let rOf : ℤ[X] × ℂ → ℝ := fun p => 2 * Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * δOf p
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
        0 < p.1.leadingCoeff ∧ xOf p ∈ Target ∧ |evalR p.1 (xOf p)| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) ∧
        p.1.map (Int.castRingHom ℂ) =
          Polynomial.C (p.1.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (αOf p j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(xOf p : ℂ) - αOf p i‖ ≤ ‖(xOf p : ℂ) - αOf p j‖) ∧
        (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) ≤
          (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 ∧
        (|(p.1.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(xOf p : ℂ) - αOf p j‖) * ‖(xOf p : ℂ) - αOf p z1‖ ^ 2 <
          (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) ∧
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
        rOf p ≤ (2 * Cε * (Q : ℝ) ^ (-(3 / 5 : ℝ))) * R0Of p ∧
        rOf p ≤ R0Of p / 2 ∧
        (∀ j ∈ tail, 12 * R0Of p ≤ ‖αOf p z0 - αOf p j‖) ∧
        (∀ j ∈ tail, 4 * δOf p ≤ ‖αOf p z0 - αOf p j‖) ∧
        |(αOf p z0).im| ≤ rOf p ∧
        ΛOf p * (δOf p) ^ 2 ≤ 4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) := by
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
      have hratio_eq : rOf p = (2 * Cε * (Q : ℝ) ^ (-(3 / 5 : ℝ))) * R0Of p := by
        dsimp [rOf, R0Of, s]
        have hpow : (Q : ℝ) ^ (-(9 / 10 : ℝ)) = (Q : ℝ) ^ (-(3 / 5 : ℝ)) * (Q : ℝ) ^ (-(3 / 10 : ℝ)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; norm_num
        rw [hpow]; ring
      have hr_half : rOf p ≤ R0Of p / 2 := by
        rw [hratio_eq]
        have h1 : 2 * Cε * (Q : ℝ) ^ (-(3 / 5 : ℝ)) ≤ 1 / 2 := by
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
          _ ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ‖(xOf p : ℂ) - αOf p z1‖ := hd0_b
          _ ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * (2 * δOf p) := by gcongr; linarith
          _ = rOf p := by dsimp [rOf]; ring
      have hΛδ_ub : ΛOf p * (δOf p) ^ 2 ≤
          4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) := by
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
          _ ≤ 4 * (2 : ℝ) ^ (n - 2) * ((2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))) := by gcongr
          _ = 4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) := by ring
      exact ⟨hΛ_pos, hδ_pos, hratio_eq.le, hr_half, hsep, hsep4, him, hΛδ_ub⟩
    -- Inclusion Target ⊆ ⋃ p ∈ S, σ p
    have hTarget_sub : Target ⊆ ⋃ p ∈ S, σ p := by
      intro x hxT
      obtain ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hP_irr, hev, α, hfac, hord, hlb, hub⟩ := hxT
      let P' : ℤ[X] := if 0 < P.leadingCoeff then P else -P
      obtain ⟨hP'_mem, hP'_prim, hP'_deg, hP'_irr, hP'_lc, hP'_abs, hP'_fac_fn⟩ :=
        normalize_poly_pos_lc hP_mem hP_prim hP_deg hP_irr
      have hP'_fac := hP'_fac_fn α hfac
      have hP'_ev : |evalR P' x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) := by
        dsimp [P']; split_ifs
        · exact hev
        · rw [show evalR (-P) x = -evalR P x by simp [evalR], abs_neg]; exact hev
      have hP'_lb : (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) ≤
          (|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 := by
        rwa [hP'_abs]
      have hP'_ub : (|(P'.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
          (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) := by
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
          _ ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ‖(x : ℂ) - α z1‖ := hd0_b
          _ ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * (2 * δOf (P', α z0)) := by gcongr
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
          have hpow_cancel : (Q : ℝ) ^ (2 * n - 2) * s * ((Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))) ^ 2 =
              (Q : ℝ) ^ (-(1 / 10 : ℝ)) := by
            dsimp [s]
            rw [show (Q : ℝ) ^ (2 * n - 2) = (Q : ℝ) ^ ((2 * n - 2 : ℕ) : ℝ) from (Real.rpow_natCast _ _).symm,
                ← Real.rpow_add hQ_pos,
                ← Real.rpow_natCast ((Q : ℝ) ^ _) 2, ← Real.rpow_mul hQ_pos.le,
                ← Real.rpow_add hQ_pos]
            congr 1
            have h22 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [h22]; push_cast; ring
          have hcontra : (1 : ℝ) ≤ K_res * (Q : ℝ) ^ (-(1 / 10 : ℝ)) := by
            calc (1 : ℝ)
                ≤ (2 : ℝ) ^ (n * (n - 2)) * ((n + 1 : ℝ) * (Q : ℝ)) ^ (2 * n - 2) * (B0 * B1) := hres
              _ = (2 : ℝ) ^ (n * (n - 2)) * (n + 1 : ℝ) ^ (2 * n - 2) *
                  (48 * (2 : ℝ) ^ (2 * (n - 2))) * ((Q : ℝ) ^ (2 * n - 2) * s) * (ΛOf B * (δOf B) ^ 2) ^ 2 := by
                    dsimp [B0, B1]; rw [mul_pow, show (2 : ℝ) ^ (2 * (n - 2)) = ((2 : ℝ) ^ (n - 2)) ^ 2 by
                      rw [← pow_mul, mul_comm]]; ring
              _ ≤ (2 : ℝ) ^ (n * (n - 2)) * (n + 1 : ℝ) ^ (2 * n - 2) *
                  (48 * (2 : ℝ) ^ (2 * (n - 2))) * ((Q : ℝ) ^ (2 * n - 2) * s) *
                  (4 * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))) ^ 2 := by gcongr
              _ = K_res * ((Q : ℝ) ^ (2 * n - 2) * s * ((Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))) ^ 2) := by
                    dsimp [K_res]; rw [mul_pow]; ring
              _ = K_res * (Q : ℝ) ^ (-(1 / 10 : ℝ)) := by rw [hpow_cancel]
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
    let ρ : ℝ := 2 * C_ratio * (Q : ℝ) ^ (-(3 / 5 : ℝ))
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
              ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * ‖(xOf p : ℂ) - αOf p z1‖ := hd0_b
            _ ≤ Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) * (2 * δOf p) := by gcongr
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
      _ = ENNReal.ofReal (C' * (Q : ℝ) ^ (-(3 / 5 : ℝ))) := by congr 1; dsimp [C', ρ]; ring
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

/-! ## Section 6: Full unconditional closure of `‖P'(α_0)‖ * ‖α_0 - α_1‖ < Q^(-(n - 1) + 1/10)` -/

/-- Unconditional degree-`n` (`n ≥ 3`) measure bound closing the entire regime
`‖P'(α 0)‖ * ‖α 0 - α 1‖ < Q ^ (-(n - 1) + 1/10)` (with `|evalR P x| ≤ Cε * Q^(-n)`),
by combining `measure_deg_n_very_tight_cluster_pow` (`η = 1/10`) and `measure_deg_n_thin_band_pow`. -/
theorem measure_deg_n_below_n_sub_1_pow {n : ℕ} (hn : 3 ≤ n) (a b Cε : ℝ)
    (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) (hCε : 0 < Cε) :
    ∃ (C' : ℝ) (Q₀ : ℕ), 0 < C' ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          ‖Polynomial.eval (α ⟨0, by omega⟩) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
            ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖ <
            (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))} ≤
        ENNReal.ofReal (C' * (Q : ℝ) ^ (-(1 / 40 : ℝ))) := by
  obtain ⟨C1, Q1, hC1, h1⟩ := measure_deg_n_very_tight_cluster_pow n hn (a := a) (b := b) (η := 1 / 10) ha hb (by norm_num)
  obtain ⟨C2, Q2, hC2, h2⟩ := measure_deg_n_thin_band_pow hn a b Cε ha hb hCε
  let Q3 : ℕ := Nat.ceil ((2 * Cε) ^ (10 / 9 : ℝ)) + 2
  refine ⟨C1 + C2, max 2 (max Q1 (max Q2 Q3)), by positivity, fun Q hQ => ?_⟩
  have hQ_ge2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ1 : Q1 ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQ2 : Q2 ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hQ3 : Q3 ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have h2Cε : 2 * Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 1 := by
    have hle : (2 * Cε) ^ (10 / 9 : ℝ) ≤ (Q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 * Cε) ^ (10 / 9 : ℝ)) ≤ Q))
    have hpow := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 9 / 10)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Cε)] at hpow
    have hmul : (10 / 9 : ℝ) * (9 / 10 : ℝ) = 1 := by norm_num
    rw [hmul, Real.rpow_one] at hpow
    calc 2 * Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ))
        ≤ (Q : ℝ) ^ (9 / 10 : ℝ) * (Q : ℝ) ^ (-(9 / 10 : ℝ)) := by gcongr
      _ = 1 := by rw [← Real.rpow_add hQ_pos]; simp
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 ≤ j.val)
  let E1 : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      ∃ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
          (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10))}
  let E2 : Set ℝ :=
    {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) ∧
      ∃ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) ≤
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 ∧
        (|(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2 <
          (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
            ‖α z0 - α z1‖ < (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10))} ⊆ E1 ∪ E2 := by
    intro x ⟨hx_ab, P, hPm, hPp, hPd, hPi, hev, α, hfac, hord, hlt⟩
    let Λ2 : ℝ := |(P.leadingCoeff : ℝ)| * ∏ j ∈ tail, ‖(x : ℂ) - α j‖
    by_cases hband : Λ2 * ‖(x : ℂ) - α z1‖ ^ 2 < (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10))
    · exact Or.inl ⟨hx_ab, P, hPm, hPp, hPd, hPi, α, hfac, hord, hband⟩
    · push Not at hband
      -- Check d0 ≤ (1/2) * d1; otherwise Λ2 * d1^2 < 2 * |evalR P x| ≤ 2 * Cε * Q^(-n) < Q^(-(n-1)-1/10)
      have hderiv_eq : ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ =
          |(P.leadingCoeff : ℝ)| * (‖α z0 - α z1‖ * ∏ j ∈ tail, ‖α z0 - α j‖) := by
        rw [norm_deriv_at_root0_fin (by omega) hfac]
        have hz1_u : z1 ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr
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
        rw [← Finset.mul_prod_erase (Finset.univ.erase z0) (fun j => ‖α z0 - α j‖) hz1_u, her]
      have hd0_half : ‖(x : ℂ) - α z0‖ ≤ (1 / 2 : ℝ) * ‖(x : ℂ) - α z1‖ := by
        by_contra hgt; push Not at hgt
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
          rw [h2, hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_prod]
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.norm_intCast]
          rw [norm_prod_fin_split_two hn]; dsimp [Λ2, z0, z1, tail]; ring
        have hΛ_nn : 0 ≤ Λ2 := mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        have hprod_lt : Λ2 * ‖(x : ℂ) - α z1‖ ^ 2 < 2 * Cε * (Q : ℝ) ^ (-(n : ℝ)) := by
          by_cases h0 : Λ2 * ‖(x : ℂ) - α z1‖ = 0
          · have : Λ2 * ‖(x : ℂ) - α z1‖ ^ 2 = 0 := by
              calc Λ2 * ‖(x : ℂ) - α z1‖ ^ 2 = (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z1‖ := by ring
                _ = 0 := by rw [h0, zero_mul]
            rw [this]; positivity
          · have hpos : 0 < Λ2 * ‖(x : ℂ) - α z1‖ := lt_of_le_of_ne (mul_nonneg hΛ_nn (norm_nonneg _)) (Ne.symm h0)
            have h1 := mul_lt_mul_of_pos_left hgt (show 0 < 2 * (Λ2 * ‖(x : ℂ) - α z1‖) by positivity)
            calc Λ2 * ‖(x : ℂ) - α z1‖ ^ 2
                = 2 * (Λ2 * ‖(x : ℂ) - α z1‖) * ((1 / 2 : ℝ) * ‖(x : ℂ) - α z1‖) := by ring
              _ < 2 * (Λ2 * ‖(x : ℂ) - α z1‖) * ‖(x : ℂ) - α z0‖ := h1
              _ = 2 * |evalR P x| := by rw [heval_eq]; ring
              _ ≤ 2 * (Cε * (Q : ℝ) ^ (-(n : ℝ))) := by gcongr
              _ = 2 * Cε * (Q : ℝ) ^ (-(n : ℝ)) := by ring
        have hpow : (Q : ℝ) ^ (-(n : ℝ)) = (Q : ℝ) ^ (-(9 / 10 : ℝ)) * (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; ring
        have hle_q : 2 * Cε * (Q : ℝ) ^ (-(n : ℝ)) ≤ (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) := by
          calc 2 * Cε * (Q : ℝ) ^ (-(n : ℝ))
              = (2 * Cε * (Q : ℝ) ^ (-(9 / 10 : ℝ))) * (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) := by rw [hpow]; ring
            _ ≤ 1 * (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) := by gcongr
            _ = (Q : ℝ) ^ (-((n - 1 : ℝ) + 1 / 10)) := one_mul _
        linarith
      have hcard : tail.card = n - 2 := card_filter_ge_fin
      have hΛd1_ub : Λ2 * ‖(x : ℂ) - α z1‖ ^ 2 < (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) := by
        have h01 : (1 / 2 : ℝ) * ‖(x : ℂ) - α z1‖ ≤ ‖α z0 - α z1‖ := by
          have htri : ‖(x : ℂ) - α z1‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α z1‖ := by
            calc ‖(x : ℂ) - α z1‖ = ‖((x : ℂ) - α z0) + (α z0 - α z1)‖ := by congr 1; ring
              _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α z1‖ := norm_add_le _ _
          linarith
        have htail_lb : (1 / 2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(x : ℂ) - α j‖ ≤
            ∏ j ∈ tail, ‖α z0 - α j‖ := by
          calc (1 / 2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(x : ℂ) - α j‖
              = ∏ j ∈ tail, ((1 / 2 : ℝ) * ‖(x : ℂ) - α j‖) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
            _ ≤ ∏ j ∈ tail, ‖α z0 - α j‖ := by
                gcongr with j hj
                have h1j : z1 ≤ j := Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
                have htri : ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := by
                  calc ‖(x : ℂ) - α j‖ = ‖((x : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
                    _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _
                linarith [hord z1 j h1j]
        have hpow_2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 2 ^ 2 := by
          rw [← pow_add, show n - 2 + 2 = n by omega]
        calc Λ2 * ‖(x : ℂ) - α z1‖ ^ 2
            = (2 : ℝ) ^ n * (|(P.leadingCoeff : ℝ)| * (((1 / 2 : ℝ) * ‖(x : ℂ) - α z1‖) ^ 2 *
                ((1 / 2 : ℝ) ^ (n - 2) * ∏ j ∈ tail, ‖(x : ℂ) - α j‖))) := by
                  dsimp [Λ2]
                  rw [hpow_2, mul_pow]
                  simp only [one_div, inv_pow]
                  have hcan1 : (2 : ℝ) ^ (n - 2) * ((2 : ℝ) ^ (n - 2))⁻¹ = 1 :=
                    mul_inv_cancel₀ (by positivity)
                  have hcan2 : (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 2)⁻¹ = 1 := by norm_num
                  calc |(P.leadingCoeff : ℝ)| * (∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2
                      = ((2 : ℝ) ^ (n - 2) * ((2 : ℝ) ^ (n - 2))⁻¹) * ((2 : ℝ) ^ 2 * ((2 : ℝ) ^ 2)⁻¹) *
                          (|(P.leadingCoeff : ℝ)| * (∏ j ∈ tail, ‖(x : ℂ) - α j‖) * ‖(x : ℂ) - α z1‖ ^ 2) := by
                        rw [hcan1, hcan2, one_mul, one_mul]
                    _ = (2 : ℝ) ^ (n - 2) * 2 ^ 2 *
                          (|(P.leadingCoeff : ℝ)| * (((2 : ℝ) ^ 2)⁻¹ * ‖(x : ℂ) - α z1‖ ^ 2 *
                            (((2 : ℝ) ^ (n - 2))⁻¹ * ∏ j ∈ tail, ‖(x : ℂ) - α j‖))) := by ring
          _ ≤ (2 : ℝ) ^ n * (|(P.leadingCoeff : ℝ)| * (‖α z0 - α z1‖ ^ 2 * ∏ j ∈ tail, ‖α z0 - α j‖)) := by
                gcongr
          _ = (2 : ℝ) ^ n * (‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
                ‖α z0 - α z1‖) := by rw [hderiv_eq]; ring
          _ < (2 : ℝ) ^ n * (Q : ℝ) ^ (-((n - 1 : ℝ) - 1 / 10)) := by gcongr
      exact Or.inr ⟨hx_ab, P, hPm, hPp, hPd, hPi, hev, α, hfac, hord, hband, hΛd1_ub⟩
  have h1' := h1 Q hQ1
  have h2' := h2 Q hQ2
  have hpow1 : (Q : ℝ) ^ (-((1 / 10 : ℝ) / 4)) = (Q : ℝ) ^ (-(1 / 40 : ℝ)) := by congr 1; norm_num
  have hpow2 : (Q : ℝ) ^ (-(3 / 5 : ℝ)) ≤ (Q : ℝ) ^ (-(1 / 40 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by norm_num)
  calc volume _ ≤ volume (E1 ∪ E2) := measure_mono hsub
    _ ≤ volume E1 + volume E2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C1 * (Q : ℝ) ^ (-((1 / 10 : ℝ) / 4))) +
        ENNReal.ofReal (C2 * (Q : ℝ) ^ (-(3 / 5 : ℝ))) := add_le_add h1' h2'
    _ ≤ ENNReal.ofReal (C1 * (Q : ℝ) ^ (-(1 / 40 : ℝ))) +
        ENNReal.ofReal (C2 * (Q : ℝ) ^ (-(1 / 40 : ℝ))) := by
          rw [hpow1]; gcongr
    _ = ENNReal.ofReal ((C1 + C2) * (Q : ℝ) ^ (-(1 / 40 : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end ExactOrderAlgebraic.Beresnevich
