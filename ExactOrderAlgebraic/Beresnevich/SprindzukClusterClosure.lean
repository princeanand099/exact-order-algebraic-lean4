import ExactOrderAlgebraic.Beresnevich.SprindzukNearMult
import Mathlib.Tactic

/-!
# Tight-Cluster Reduction & Higher-Order Cluster Bounds for `hmult` (`n ≥ 3`)

This module builds directly on `ExactOrderAlgebraic.Beresnevich.SprindzukNearMult` (without
editing any existing `.lean` files) and provides unconditional, `sorry`-free results:

## Section 1 — Collapsing ALL remaining sub-regimes of `hmult` into a single tight-cluster condition
1. **`tight_cluster_of_close_root`**: for any exact-degree `n ≥ 3` polynomial `P` with ordered
   roots `α : Fin n → ℂ` (`d_0 ≤ d_1 ≤ ... ≤ d_{n-1}`) and `|evalR P x| ≤ Cε * Q⁻¹ ^ n`, if
   `∃ j ≠ 0, ‖α 0 - α j‖ < 4 * ‖(x : ℂ) - α 0‖`, then for `Q ≥ ceil (6 * 2 ^ (n - 1) * Cε) + 2`
   and `0 < γ ≤ 1/2`, we have `‖P'(α 0)‖ * ‖α 0 - α 1‖ < Q ^ (-(2 - γ))`.
2. **`measure_prim_irred_near_mult_non_tight_pow`**: strengthens
   `SprindzukNearMult.measure_prim_irred_near_mult_moderate_pow` by **removing** the lower bound
   `(2 / (b - a)) * Q ^ (-3/2) ≤ ‖P'(α 0)‖` completely (capping `R0Of p` at `(b - a) / 2` and using
   `‖α 0 - α 1‖ < Q ^ (-ε₁ / (n - 1)) ≤ 1` from `cluster_second_root_le_of_near_mult` to deduce
   `Q ^ (-(2 - γ)) ≤ ‖P'(α 0)‖` automatically).
3. **`measure_prim_irred_near_mult_of_tight_cluster`**: reduces the **entire `hmult` obligation**
   of `SprindzukPrimIrred.measure_prim_irred_of_nondeg_and_near_mult` (all `n ≥ 3`, all
   `[a, b] ⊆ [-1/2, 1/2]`, `Cε > 0`, `m₀ > 0`, `ε₁ > 0`, `0 < γ ≤ 1/2`) to the single tight-cluster
   condition `‖P'(α 0)‖ * ‖α 0 - α 1‖ < Q ^ (-(2 - γ))`!

## Section 2 — Higher-order `k`-cluster Taylor bounds & Mahler measure bound on `Λ_k`
4. **`abs_evalR_le_of_cluster_k`** and **`abs_derivR_le_of_cluster_k`**: for any `1 ≤ k ≤ n - 1`,
   `d_{k-1} ≤ R ≤ d_k`, and `|y - x| ≤ R`:
   - `|evalR P y| ≤ 2 ^ n * Λ_k * R ^ k`
   - `|derivR P y| ≤ n * 2 ^ (n - 1) * Λ_k * R ^ (k - 1)`,
   where `Λ_k = |P.leadingCoeff| * ∏ j ≥ k, ‖(x : ℂ) - α j‖`.
5. **`cluster_scale_le_mahler`**: for any `|x| ≤ 1/2`, `P.natDegree = n`, `polyHeight P ≤ Q`,
   and any `S : Finset (Fin n)`:
   `|P.leadingCoeff| * ∏ j ∈ S, ‖(x : ℂ) - α j‖ ≤ 2 ^ S.card * ((n + 1 : ℕ) : ℝ) * (Q : ℝ)`.

## Section 3 — Cubic (`n = 3`) derivative reduction for the extreme tight-cluster sub-regime
6. **`abs_derivR_le_of_ordered_roots_deg_three`**: for `P` of degree `3` with ordered roots
   `α : Fin 3 → ℂ`, `|derivR P x| ≤ 3 * |P.leadingCoeff| * d_1 * d_2`.
7. **`derivative_mem_boundedPolys_and_small_eval_of_small_root_deriv`**: for `P` of degree `3`
   with `polyHeight P ≤ Q`, ordered roots `α : Fin 3 → ℂ`, `‖α 0 - α j‖ ≥ 4 * d_0` (`j ≠ 0`),
   and `‖P'(α 0)‖ < Q ^ (-(2 + δ))`: `P' ∈ (boundedPolys 2 (3 * Q)).erase 0` and
   `|evalR (derivative P) x| ≤ 3 * (4 / 3) ^ 2 * Q ^ (-(2 + δ))`.
-/

open scoped Polynomial ENNReal BigOperators
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### Helper lemmas -/

/-- Complex derivative of a product of linear factors `∏ j : Fin n, (X - C (α j))`. -/
private lemma eval_derivative_prod_linear' {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    Polynomial.eval z (Polynomial.derivative (∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))) =
      ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (z - α j) := by
  rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd : Polynomial.derivative (Polynomial.X - Polynomial.C (α k)) = (1 : ℂ[X]) := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
  rw [hd, mul_one, Polynomial.eval_prod]
  simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- For a factorization `P.map (Int.castRingHom ℂ) = C (P.leadingCoeff : ℂ) * ∏ j, (X - C (α j))`,
the derivative norm at `α 0` equals `|P.leadingCoeff| * ∏ j ≠ 0, ‖α 0 - α j‖`. -/
private lemma norm_deriv_at_root_eq_prod' {P : ℤ[X]} {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    ‖Polynomial.eval (α ⟨0, by omega⟩)
        (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ =
      |(P.leadingCoeff : ℝ)| *
        ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, ‖α ⟨0, by omega⟩ - α j‖ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let Qp : ℂ[X] := Polynomial.C (P.leadingCoeff : ℂ) *
    ∏ j ∈ Finset.univ.erase z0, (Polynomial.X - Polynomial.C (α j))
  have hfac' : P.map (Int.castRingHom ℂ) = (Polynomial.X - Polynomial.C (α z0)) * Qp := by
    rw [hfac, ← Finset.mul_prod_erase Finset.univ
      (fun j : Fin n => Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ z0)]
    dsimp [Qp]; ring
  have hd_eval : Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ))) =
      Polynomial.eval (α z0) Qp := by
    rw [hfac']
    simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
  change ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ = _
  rw [hd_eval]
  dsimp [Qp]
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
    Complex.norm_intCast]
  left; rfl

/-- Evaluation norm identity from linear factorization over `ℂ`. -/
private lemma abs_evalR_eq_prod_of_fac {P : ℤ[X]} {n : ℕ} {y : ℝ} {α : Fin n → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    |evalR P y| = |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, ‖(y : ℂ) - α j‖ := by
  let Pc := P.map (Int.castRingHom ℂ)
  have hcy : Pc.eval (y : ℂ) = ((evalR P y : ℝ) : ℂ) := by
    have h1 : Polynomial.aeval (y : ℂ) P = ((Polynomial.aeval y P : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) y P)
    simpa [Pc, evalR, Polynomial.aeval_def, Polynomial.eval_map] using h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcy]
  change ‖(P.map (Int.castRingHom ℂ)).eval (y : ℂ)‖ = _
  rw [hfac]
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_prod,
    Complex.norm_intCast]

/-- Derivative norm identity from linear factorization over `ℂ`. -/
private lemma abs_derivR_eq_sum_prod_of_fac {P : ℤ[X]} {n : ℕ} {y : ℝ} {α : Fin n → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    |derivR P y| =
      |(P.leadingCoeff : ℝ)| * ‖∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((y : ℂ) - α j)‖ := by
  let Dc := (Polynomial.derivative P).map (Int.castRingHom ℂ)
  have hcy : Dc.eval (y : ℂ) = ((derivR P y : ℝ) : ℂ) := by
    have h1 : Polynomial.aeval (y : ℂ) (Polynomial.derivative P) =
        ((Polynomial.aeval y (Polynomial.derivative P) : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) y (Polynomial.derivative P))
    simpa [Dc, derivR, Polynomial.aeval_def, Polynomial.eval_map] using h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcy]
  have hd_map : Dc = Polynomial.derivative (P.map (Int.castRingHom ℂ)) :=
    (Polynomial.derivative_map P (Int.castRingHom ℂ)).symm
  rw [hd_map, hfac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      eval_derivative_prod_linear', norm_mul, Complex.norm_intCast]

/-! ### Section 1: Collapsing all remaining sub-regimes of `hmult` into tight cluster -/

/-- **Sub-regime 1 collapse**: if `α : Fin n → ℂ` (`n ≥ 3`) is ordered by distance to `x`,
`|evalR P x| ≤ Cε * Q⁻¹ ^ n`, and some other root satisfies `‖α 0 - α j‖ < 4 * ‖x - α 0‖`,
then `‖P'(α 0)‖ * ‖α 0 - α 1‖ ≤ 6 * 2 ^ (n - 1) * Cε * Q ^ (-n) < Q ^ (-(2 - γ))` for all
`Q ≥ ceil (6 * 2 ^ (n - 1) * Cε) + 2` and `0 < γ ≤ 1/2`. -/
theorem tight_cluster_of_close_root {P : ℤ[X]} {n Q : ℕ} {x Cε γ : ℝ} {α : Fin n → ℂ}
    (hn : 3 ≤ n) (hCε : 0 < Cε) (hγ_pos : 0 < γ) (_hγ_le : γ ≤ 1 / 2)
    (hQ : Nat.ceil (6 * (2 : ℝ) ^ (n - 1) * Cε) + 2 ≤ Q)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖)
    (hPx : |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n)
    (hclose : ∃ j : Fin n, j ≠ ⟨0, by omega⟩ ∧
      ‖α ⟨0, by omega⟩ - α j‖ < 4 * ‖(x : ℂ) - α ⟨0, by omega⟩‖) :
    ‖Polynomial.eval (α ⟨0, by omega⟩)
        (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
      ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖ < (Q : ℝ) ^ (-(2 - γ)) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  obtain ⟨j, hj_ne, hj_lt⟩ := hclose
  have hz1_le_j : z1 ≤ j := Fin.mk_le_mk.mpr (by
    have : j.val ≠ 0 := fun h => hj_ne (Fin.ext h)
    omega)
  have hd1_lt : ‖(x : ℂ) - α z1‖ < 5 * ‖(x : ℂ) - α z0‖ := by
    have htri : ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := by
      calc ‖(x : ℂ) - α j‖ = ‖((x : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _
    have h1j : ‖(x : ℂ) - α z1‖ ≤ ‖(x : ℂ) - α j‖ := hord z1 j hz1_le_j
    linarith
  have h01_lt : ‖α z0 - α z1‖ < 6 * ‖(x : ℂ) - α z0‖ := by
    have htri : ‖α z0 - α z1‖ ≤ ‖(x : ℂ) - α z0‖ + ‖(x : ℂ) - α z1‖ := by
      calc ‖α z0 - α z1‖ = ‖((x : ℂ) - α z1) - ((x : ℂ) - α z0)‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ) - α z1‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
        _ = ‖(x : ℂ) - α z0‖ + ‖(x : ℂ) - α z1‖ := add_comm _ _
    linarith
  have hk_le : ∀ k ∈ Finset.univ.erase z0, ‖α z0 - α k‖ ≤ 2 * ‖(x : ℂ) - α k‖ := by
    intro k _
    have hmin : ‖(x : ℂ) - α z0‖ ≤ ‖(x : ℂ) - α k‖ := hord z0 k (Fin.mk_le_mk.mpr (Nat.zero_le _))
    calc ‖α z0 - α k‖ = ‖((x : ℂ) - α k) - ((x : ℂ) - α z0)‖ := by congr 1; ring
      _ ≤ ‖(x : ℂ) - α k‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
      _ ≤ ‖(x : ℂ) - α k‖ + ‖(x : ℂ) - α k‖ := add_le_add_right hmin _
      _ = 2 * ‖(x : ℂ) - α k‖ := by ring
  have hcard : (Finset.univ.erase z0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hprod_le : ∏ k ∈ Finset.univ.erase z0, ‖α z0 - α k‖ ≤
      (2 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.univ.erase z0, ‖(x : ℂ) - α k‖ := by
    calc ∏ k ∈ Finset.univ.erase z0, ‖α z0 - α k‖
        ≤ ∏ k ∈ Finset.univ.erase z0, (2 * ‖(x : ℂ) - α k‖) := by
          gcongr with k hk; exact hk_le k hk
      _ = (2 : ℝ) ^ (Finset.univ.erase z0).card * ∏ k ∈ Finset.univ.erase z0, ‖(x : ℂ) - α k‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (2 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.univ.erase z0, ‖(x : ℂ) - α k‖ := by rw [hcard]
  have hlam_eq := norm_deriv_at_root_eq_prod' (by omega : 1 ≤ n) hfac
  have hev_eq := abs_evalR_eq_prod_of_fac (y := x) hfac
  have hlam_nn : 0 ≤ ‖Polynomial.eval (α z0)
      (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ := norm_nonneg _
  have h0_pos : 0 ≤ ‖(x : ℂ) - α z0‖ := norm_nonneg _
  have hprod_mul : ‖Polynomial.eval (α z0)
      (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ * ‖α z0 - α z1‖ ≤
      6 * (2 : ℝ) ^ (n - 1) * |evalR P x| := by
    rw [hlam_eq, hev_eq, ← Finset.mul_prod_erase Finset.univ (fun k => ‖(x : ℂ) - α k‖) (Finset.mem_univ z0)]
    calc (|(P.leadingCoeff : ℝ)| * ∏ k ∈ Finset.univ.erase z0, ‖α z0 - α k‖) * ‖α z0 - α z1‖
        ≤ (|(P.leadingCoeff : ℝ)| * ((2 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.univ.erase z0, ‖(x : ℂ) - α k‖)) *
            (6 * ‖(x : ℂ) - α z0‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)) h01_lt.le
            (norm_nonneg _) (by positivity)
      _ = 6 * (2 : ℝ) ^ (n - 1) *
            (|(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α z0‖ * ∏ k ∈ Finset.univ.erase z0, ‖(x : ℂ) - α k‖)) := by ring
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hC_lt_Q : 6 * (2 : ℝ) ^ (n - 1) * Cε < (Q : ℝ) := by
    have h1 := Nat.le_ceil (6 * (2 : ℝ) ^ (n - 1) * Cε)
    have h2 : (Nat.ceil (6 * (2 : ℝ) ^ (n - 1) * Cε) : ℝ) < (Q : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (6 * (2 : ℝ) ^ (n - 1) * Cε) < Q)
    linarith
  have hpow_le : (Q : ℝ)⁻¹ ^ n ≤ (Q : ℝ) ^ (-(1 : ℝ)) * (Q : ℝ) ^ (-(2 - γ)) := by
    rw [inv_pow, ← Real.rpow_natCast (Q : ℝ) n, ← Real.rpow_neg hQ_pos.le, ← Real.rpow_add hQ_pos]
    exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
      have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
  have hstrict : 6 * (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹ ^ n < (Q : ℝ) ^ (-(2 - γ)) := by
    calc 6 * (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹ ^ n
        ≤ 6 * (2 : ℝ) ^ (n - 1) * Cε * ((Q : ℝ) ^ (-(1 : ℝ)) * (Q : ℝ) ^ (-(2 - γ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (6 * (2 : ℝ) ^ (n - 1) * Cε / (Q : ℝ)) * (Q : ℝ) ^ (-(2 - γ)) := by
          rw [Real.rpow_neg_one]; ring
      _ < 1 * (Q : ℝ) ^ (-(2 - γ)) := by
          gcongr
          exact (div_lt_one hQ_pos).mpr hC_lt_Q
      _ = (Q : ℝ) ^ (-(2 - γ)) := one_mul _
  have hbound : 6 * (2 : ℝ) ^ (n - 1) * |evalR P x| ≤ 6 * (2 : ℝ) ^ (n - 1) * Cε * (Q : ℝ)⁻¹ ^ n := by
    have := mul_le_mul_of_nonneg_left hPx (by positivity : (0 : ℝ) ≤ 6 * (2 : ℝ) ^ (n - 1))
    linarith
  exact lt_of_le_of_lt (hprod_mul.trans hbound) hstrict

/-- **Strengthened moderate near-multiple-root bound (all `n ≥ 3`)**:
removes the lower bound `(2 / (b - a)) * Q ^ (-(3 / 2 : ℝ)) ≤ ‖P'(α 0)‖` from
`SprindzukNearMult.measure_prim_irred_near_mult_moderate_pow` completely, capping `R0Of p` at
`(b - a) / 2` and deducing `Q ^ (-(2 - γ)) ≤ ‖P'(α 0)‖` automatically from
`cluster_second_root_le_of_near_mult`. -/
theorem measure_prim_irred_near_mult_non_tight_pow (n : ℕ) (hn : 3 ≤ n)
    {a b Cε ε₁ γ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hε₁ : 0 < ε₁) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2) :
    ∃ (C₂ : ℝ) (Q₂ : ℕ), 0 < C₂ ∧ ∀ Q : ℕ, Q₂ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          ‖Polynomial.eval (α ⟨0, by omega⟩)
              (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁) ∧
          (∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
            4 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ ≤ ‖α ⟨0, by omega⟩ - α j‖ ∧
            (Q : ℝ) ^ (-(2 - γ)) ≤
              ‖Polynomial.eval (α ⟨0, by omega⟩)
                  (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
                ‖α ⟨0, by omega⟩ - α j‖)} ≤
        ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-(min γ (1 / 4 : ℝ)))) := by
  classical
  by_cases hab : a < b
  · have hba_pos : 0 < b - a := by linarith
    let C₀ : ℝ := 2 * (2 : ℝ) ^ n
    let M₀ : ℝ := (n : ℝ) * (2 : ℝ) ^ n
    obtain ⟨C', Q_deg2, hC'_pos, hQ_deg2⟩ :=
      measure_deg_two_small_eval_bounded_deriv_pow (δ := 1 / 2) (C₀ := C₀) (M₀ := M₀)
        (by norm_num) (by positivity) (by positivity)
    let C_ba : ℝ := max 5 (2 / (b - a))
    have hCba_ge5 : 5 ≤ C_ba := le_max_left _ _
    have hCba_ge_ba : 2 / (b - a) ≤ C_ba := le_max_right _ _
    have hCba_pos : 0 < C_ba := by linarith
    let C_rad : ℝ := (4 / 3 : ℝ) ^ (n - 1) * Cε
    let δ : ℝ := min γ (1 / 4 : ℝ)
    let C_low : ℝ := 2 * (b - a) * (3 : ℝ) ^ (n - 2) * (4 * C_ba * C_rad)
    let C₂ : ℝ := C_low + 6 * C'
    let Q₂ : ℕ := max 2 (max Q_deg2 (Nat.ceil (2 * C_ba * C_rad) + 2))
    refine ⟨C₂, Q₂, by positivity, fun Q hQ => ?_⟩
    have hQ_ge2 : 2 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_ge1 : 1 ≤ Q := by omega
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
    have hQ_2 : Q_deg2 ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
    have h2C_Q : 2 * C_ba * C_rad ≤ (Q : ℝ) := by
      have hc := Nat.le_ceil (2 * C_ba * C_rad)
      have hleN : Nat.ceil (2 * C_ba * C_rad) ≤ Q := by
        have := (le_max_right _ _).trans ((le_max_right _ _).trans hQ); omega
      have hleR : (Nat.ceil (2 * C_ba * C_rad) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hleN
      linarith
    let Target : Set ℝ := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧
      ∃ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
        ‖Polynomial.eval (α ⟨0, by omega⟩)
            (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁) ∧
        (∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
          4 * ‖(x : ℂ) - α ⟨0, by omega⟩‖ ≤ ‖α ⟨0, by omega⟩ - α j‖ ∧
          (Q : ℝ) ^ (-(2 - γ)) ≤
            ‖Polynomial.eval (α ⟨0, by omega⟩)
                (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
              ‖α ⟨0, by omega⟩ - α j‖)}
    let lamOf (P : ℤ[X]) (α0 : ℂ) : ℝ :=
      ‖Polynomial.eval α0 (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖
    let d1Of (P : ℤ[X]) (α0 : ℂ) : ℝ :=
      let Pc := P.map (Int.castRingHom ℂ)
      let others := Pc.roots.toFinset.erase α0
      if h : others.Nonempty then others.inf' h (fun β => ‖α0 - β‖) else 0
    let rOf (p : ℤ[X] × ℂ) : ℝ := C_rad * (Q : ℝ) ^ (-(n : ℝ)) / lamOf p.1 p.2
    let R0Of (p : ℤ[X] × ℂ) : ℝ :=
      min (d1Of p.1 p.2 / 5) (min ((Q : ℝ) ^ (-(3 / 2 : ℝ)) / lamOf p.1 p.2) ((b - a) / 2))
    let leftOf (p : ℤ[X] × ℂ) : ℝ := max a (p.2.re - R0Of p)
    let rightOf (p : ℤ[X] × ℂ) : ℝ := min b (p.2.re + R0Of p)
    let cOf (p : ℤ[X] × ℂ) : ℝ := (leftOf p + rightOf p) / 2
    let ROf (p : ℤ[X] × ℂ) : ℝ := (rightOf p - leftOf p) / 2
    let σ (p : ℤ[X] × ℂ) : Set ℝ :=
      Set.Icc (p.2.re - rOf p) (p.2.re + rOf p) ∩ Set.Icc (cOf p - ROf p) (cOf p + ROf p)
    let τ (p : ℤ[X] × ℂ) : Set ℝ := Set.Icc (cOf p - ROf p) (cOf p + ROf p)
    let validPairs (P : ℤ[X]) : Finset ℂ :=
      let Pc := P.map (Int.castRingHom ℂ)
      Pc.roots.toFinset.filter fun α0 =>
        (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf P α0 ∧
        lamOf P α0 < (Q : ℝ) ^ (-ε₁) ∧
        (∀ β ∈ Pc.roots.toFinset.erase α0,
          (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf P α0 * ‖α0 - β‖) ∧
        (∃ x ∈ Target, |x - α0.re| ≤ rOf (P, α0) ∧ |α0.im| ≤ rOf (P, α0))
    let S : Finset (ℤ[X] × ℂ) :=
      ((boundedPolys n Q).erase 0).filter (fun P => P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P)
        |>.biUnion (fun P => (validPairs P).image (fun α0 => (P, α0)))
    have hτ_eq : ∀ p : ℤ[X] × ℂ, τ p = Set.Icc (leftOf p) (rightOf p) := by
      intro p; dsimp [τ, cOf, ROf]; congr 1 <;> ring
    have hp_spec : ∀ p ∈ S,
        p.1 ∈ (boundedPolys n Q).erase 0 ∧ p.1.IsPrimitive ∧ p.1.natDegree = n ∧ Irreducible p.1 ∧
        (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf p.1 p.2 ∧
        lamOf p.1 p.2 < (Q : ℝ) ^ (-ε₁) ∧
        p.2 ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset ∧
        (∀ β ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2,
          (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf p.1 p.2 * ‖p.2 - β‖) ∧
        (∃ x ∈ Target, |x - p.2.re| ≤ rOf p ∧ |p.2.im| ≤ rOf p) := by
      intro p hp
      obtain ⟨P, hP_f, hp_im⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hP_mem, hP_prim, hP_deg, hP_irr⟩ := Finset.mem_filter.mp hP_f
      obtain ⟨α0, hα0_f, rfl⟩ := Finset.mem_image.mp hp_im
      obtain ⟨hα0_root, hlam_lo, hlam_hi, hd1_ge, hx_ex⟩ := Finset.mem_filter.mp hα0_f
      exact ⟨hP_mem, hP_prim, hP_deg, hP_irr, hlam_lo, hlam_hi, hα0_root, hd1_ge, hx_ex⟩
    have hlam_pos : ∀ p ∈ S, 0 < lamOf p.1 p.2 := fun p hp =>
      lt_of_lt_of_le (Real.rpow_pos_of_pos hQ_pos _) (hp_spec p hp).2.2.2.2.1
    have hothers_ne : ∀ p ∈ S,
        ((p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2).Nonempty := by
      intro p hp
      obtain ⟨hP_mem, _, hdeg, _, _, _, hroot, _, _⟩ := hp_spec p hp
      have hlpos := hlam_pos p hp
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      let Pc := p.1.map (Int.castRingHom ℂ)
      have hP_ne : p.1 ≠ 0 := (Finset.mem_erase.mp hP_mem).1
      have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
      have hPc_deg : Pc.natDegree = n := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
      have hcard_r : Pc.roots.card = n := by
        rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Pc)
      have hmem_r : p.2 ∈ Pc.roots := Multiset.mem_toFinset.mp hroot
      have hcard_e : (Pc.roots.erase p.2).card = n - 1 := by
        rw [Multiset.card_erase_of_mem hmem_r, hcard_r]; rfl
      obtain ⟨β, hβ_m⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (Pc.roots.erase p.2).card)
      have hβ_ne : β ≠ p.2 := by
        intro heq; rw [heq] at hβ_m
        have hmult : 2 ≤ Pc.roots.count p.2 := by
          have h1 := Multiset.count_erase_self p.2 Pc.roots
          have hpos : 0 < (Pc.roots.erase p.2).count p.2 := Multiset.count_pos.mpr hβ_m
          omega
        have hsq : (Polynomial.X - Polynomial.C p.2) ^ 2 ∣ Pc := by
          rw [← Polynomial.le_rootMultiplicity_iff hPc_ne]
          simpa [Polynomial.count_roots] using hmult
        rcases hsq with ⟨q, hq⟩
        have hd0 : Polynomial.eval p.2 (Polynomial.derivative Pc) = 0 := by
          rw [hq]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
        have : lamOf p.1 p.2 = 0 := by dsimp [lamOf]; rw [hd0]; simp
        linarith
      have hβ_in : β ∈ Pc.roots.toFinset.erase p.2 :=
        Finset.mem_erase.mpr ⟨hβ_ne, Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hβ_m)⟩
      rw [hemp] at hβ_in; exact Finset.notMem_empty _ hβ_in
    have hR0_ge : ∀ p ∈ S, (Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2) ≤ R0Of p := by
      intro p hp
      have hlpos := hlam_pos p hp
      have hlam_lo := (hp_spec p hp).2.2.2.2.1
      have hd1_ge := (hp_spec p hp).2.2.2.2.2.2.2.1
      have hne := hothers_ne p hp
      have h1 : (Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2) ≤ d1Of p.1 p.2 / 5 := by
        dsimp [d1Of]; rw [dite_eq_left hne]
        refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr ?_
        have hinf : ∀ β ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2,
            (Q : ℝ) ^ (-(2 - γ)) / lamOf p.1 p.2 ≤ ‖p.2 - β‖ := fun β hβ =>
          (div_le_iff₀ hlpos).mpr (by linarith [hd1_ge β hβ])
        calc (Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2) * 5
            ≤ (Q : ℝ) ^ (-(2 - γ)) / (5 * lamOf p.1 p.2) * 5 := by
              gcongr
          _ = (Q : ℝ) ^ (-(2 - γ)) / lamOf p.1 p.2 := by field_simp [hlpos.ne']
          _ ≤ _ := (Finset.le_inf'_iff hne _).mpr hinf
      have h2 : (Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2) ≤
          (Q : ℝ) ^ (-(3 / 2 : ℝ)) / lamOf p.1 p.2 := by
        have hpow : (Q : ℝ) ^ (-(2 - γ)) ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith)
        have hdiv : (Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2) ≤
            (Q : ℝ) ^ (-(2 - γ)) / lamOf p.1 p.2 := by
          rw [div_le_div_iff₀ (by positivity) hlpos]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlpos.le (by linarith))
            (Real.rpow_pos_of_pos hQ_pos _).le
        exact hdiv.trans (div_le_div_of_nonneg_right hpow hlpos.le)
      have h3 : (Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2) ≤ (b - a) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have h2_le : 2 ≤ C_ba * (b - a) := by
          have := mul_le_mul_of_nonneg_right hCba_ge_ba hba_pos.le
          have heq : 2 / (b - a) * (b - a) = 2 := by field_simp [hba_pos.ne']
          linarith
        calc (Q : ℝ) ^ (-(2 - γ)) * 2
            ≤ (Q : ℝ) ^ (-(2 - γ)) * (C_ba * (b - a)) :=
              mul_le_mul_of_nonneg_left h2_le (Real.rpow_pos_of_pos hQ_pos _).le
          _ ≤ lamOf p.1 p.2 * (C_ba * (b - a)) :=
              mul_le_mul_of_nonneg_right hlam_lo (by positivity)
          _ = (b - a) * (C_ba * lamOf p.1 p.2) := by ring
      exact le_min h1 (le_min h2 h3)
    have hR0_le_half : ∀ p ∈ S, R0Of p ≤ (b - a) / 2 := fun _ _ =>
      (min_le_right _ _).trans (min_le_right _ _)
    have hr_le_half_R0 : ∀ p ∈ S, rOf p ≤ R0Of p / 2 := by
      intro p hp
      have hlpos := hlam_pos p hp
      have hQ_inv_le : (Q : ℝ) ^ (-(n : ℝ)) ≤ (Q : ℝ) ^ (-(2 - γ)) * (Q : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hQ_pos]
        exact Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by
          have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
      have h2C : 2 * C_ba * C_rad * (Q : ℝ) ^ (-(n : ℝ)) ≤ (Q : ℝ) ^ (-(2 - γ)) := by
        calc 2 * C_ba * C_rad * (Q : ℝ) ^ (-(n : ℝ))
            ≤ 2 * C_ba * C_rad * ((Q : ℝ) ^ (-(2 - γ)) * (Q : ℝ) ^ (-(1 : ℝ))) := by gcongr
          _ = (2 * C_ba * C_rad / (Q : ℝ)) * (Q : ℝ) ^ (-(2 - γ)) := by
              rw [Real.rpow_neg_one]; ring
          _ ≤ 1 * (Q : ℝ) ^ (-(2 - γ)) := by gcongr; rw [div_le_one hQ_pos]; linarith
          _ = (Q : ℝ) ^ (-(2 - γ)) := one_mul _
      have hr_le : rOf p ≤ ((Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2)) / 2 := by
        have heq : ((Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2)) / 2 =
            (Q : ℝ) ^ (-(2 - γ)) / (2 * C_ba * lamOf p.1 p.2) := by ring
        rw [heq]; dsimp [rOf]
        rw [div_le_div_iff₀ hlpos (by positivity)]
        have := mul_le_mul_of_nonneg_right h2C hlpos.le
        linarith
      exact hr_le.trans (div_le_div_of_nonneg_right (hR0_ge p hp) (by norm_num))
    have hr_le_R0 : ∀ p ∈ S, rOf p ≤ R0Of p := fun p hp =>
      (hr_le_half_R0 p hp).trans (by
        have hpos : 0 < R0Of p := lt_of_lt_of_le (by have := hlam_pos p hp; positivity) (hR0_ge p hp)
        linarith)
    have hτ_len_ge : ∀ p ∈ S, ENNReal.ofReal (R0Of p / 2) ≤ volume (τ p) := by
      intro p hp
      obtain ⟨x, hxT, hxr, _⟩ := (hp_spec p hp).2.2.2.2.2.2.2.2
      have hR0_half := hR0_le_half p hp
      have hlen : R0Of p / 2 ≤ rightOf p - leftOf p := by
        have hxr' : |x - p.2.re| ≤ R0Of p / 2 := hxr.trans (hr_le_half_R0 p hp)
        rw [abs_le] at hxr'
        have hx1 : a ≤ x := hxT.1.1
        have hx2 : x ≤ b := hxT.1.2
        dsimp [leftOf, rightOf]
        by_cases hL : a ≤ p.2.re - R0Of p
        · by_cases hR : p.2.re + R0Of p ≤ b
          · rw [max_eq_right hL, min_eq_right hR]; linarith
          · rw [max_eq_right hL, min_eq_left (le_of_not_ge hR)]; linarith
        · by_cases hR : p.2.re + R0Of p ≤ b
          · rw [max_eq_left (le_of_not_ge hL), min_eq_right hR]; linarith
          · rw [max_eq_left (le_of_not_ge hL), min_eq_left (le_of_not_ge hR)]; linarith
      rw [hτ_eq, Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal hlen
    have hROf_nn : ∀ p ∈ S, 0 ≤ ROf p := by
      intro p hp
      have hlen := hτ_len_ge p hp
      rw [hτ_eq, Real.volume_Icc] at hlen
      dsimp [ROf]
      have : leftOf p ≤ rightOf p := by
        by_contra hlt; push Not at hlt
        have hz : ENNReal.ofReal (rightOf p - leftOf p) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
        rw [hz] at hlen
        have := ENNReal.ofReal_eq_zero.mp (le_antisymm hlen (by simp))
        have hpos : 0 < R0Of p := lt_of_lt_of_le (by have := hlam_pos p hp; positivity) (hR0_ge p hp)
        linarith
      linarith
    have hτ_sub_ab : ∀ p ∈ S, τ p ⊆ Set.Icc a b := by
      intro p _; rw [hτ_eq]; intro y hy
      exact ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    let ρ : ℝ := 4 * C_ba * C_rad * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ)
    have hρ_nn : 0 ≤ ρ := by positivity
    have hdens : ∀ p ∈ S, volume (σ p) ≤ ENNReal.ofReal ρ * volume (τ p) := by
      intro p hp
      have hlpos := hlam_pos p hp
      have hσ_le : volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) := by
        calc volume (σ p) ≤ volume (Set.Icc (p.2.re - rOf p) (p.2.re + rOf p)) :=
              measure_mono Set.inter_subset_left
          _ = ENNReal.ofReal (2 * rOf p) := by rw [Real.volume_Icc]; congr 1; ring
      have hratio : 2 * rOf p ≤ ρ * (R0Of p / 2) := by
        have hR0_lo := hR0_ge p hp
        calc 2 * rOf p = 2 * C_rad * (Q : ℝ) ^ (-(n : ℝ)) / lamOf p.1 p.2 := by dsimp [rOf]; ring
          _ = ρ * (((Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2)) / 2) := by
              dsimp [ρ]
              have hexp : (Q : ℝ) ^ (-(n : ℝ) + 2 - γ) * (Q : ℝ) ^ (-(2 - γ)) = (Q : ℝ) ^ (-(n : ℝ)) := by
                rw [← Real.rpow_add hQ_pos]; congr 1; ring
              calc 2 * C_rad * (Q : ℝ) ^ (-(n : ℝ)) / lamOf p.1 p.2
                  = 2 * C_rad * ((Q : ℝ) ^ (-(n : ℝ) + 2 - γ) * (Q : ℝ) ^ (-(2 - γ))) / lamOf p.1 p.2 := by
                    rw [hexp]
                _ = 4 * C_ba * C_rad * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ) *
                      (((Q : ℝ) ^ (-(2 - γ)) / (C_ba * lamOf p.1 p.2)) / 2) := by
                      field_simp [hlpos.ne', hCba_pos.ne']; ring
          _ ≤ ρ * (R0Of p / 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hR0_lo (by norm_num)) hρ_nn
      calc volume (σ p) ≤ ENNReal.ofReal (2 * rOf p) := hσ_le
        _ ≤ ENNReal.ofReal (ρ * (R0Of p / 2)) := ENNReal.ofReal_le_ofReal hratio
        _ = ENNReal.ofReal ρ * ENNReal.ofReal (R0Of p / 2) := ENNReal.ofReal_mul hρ_nn
        _ ≤ ENNReal.ofReal ρ * volume (τ p) := mul_le_mul_right (hτ_len_ge p hp) _
    have hTarget_sub : Target ⊆ ⋃ p ∈ S, σ p := by
      intro x hxT
      have hxT_orig : x ∈ Target := hxT
      obtain ⟨hx_ab, P, hP_mem, hP_prim, hP_deg, hP_irr, hPx, α, hfac, hlam_hi, hsep_all⟩ := hxT
      let z0 : Fin n := ⟨0, by omega⟩
      have hlam_eq : lamOf P (α z0) =
          |(P.leadingCoeff : ℝ)| * ∏ j ∈ Finset.univ.erase z0, ‖α z0 - α j‖ :=
        norm_deriv_at_root_eq_prod' (by omega : 1 ≤ n) hfac
      -- Deduce `Q ^ (-(2 - γ)) ≤ lamOf P (α z0)` automatically from `cluster_second_root_le_of_near_mult`.
      have hlam_lo : (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf P (α z0) := by
        obtain ⟨j, hj_ne, hj_lt⟩ := cluster_second_root_le_of_near_mult
          (Finset.mem_erase.mp hP_mem).1 (by omega) hQ_ge1 hlam_eq hlam_hi
        have hj_le1 : ‖α z0 - α j‖ ≤ 1 :=
          hj_lt.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hQ_ge1R (by
            have : (0 : ℝ) < (n : ℝ) - 1 := by
              have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) this.le))
        calc (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf P (α z0) * ‖α z0 - α j‖ := (hsep_all j hj_ne).2
          _ ≤ lamOf P (α z0) * 1 := mul_le_mul_of_nonneg_left hj_le1 (norm_nonneg _)
          _ = lamOf P (α z0) := mul_one _
      have hlam_p : 0 < lamOf P (α z0) := lt_of_lt_of_le (Real.rpow_pos_of_pos hQ_pos _) hlam_lo
      have hdist_le : ‖(x : ℂ) - α z0‖ ≤ rOf (P, α z0) := by
        have h1 := norm_sub_root_le_of_well_separated (by omega) hfac
          (fun j hj => (hsep_all j hj).1) (hlam_eq ▸ hlam_p)
        rw [← hlam_eq] at h1
        have hPx' : |evalR P x| ≤ Cε * (Q : ℝ) ^ (-(n : ℝ)) := by
          simpa [inv_pow, Real.rpow_neg hQ_pos.le, Real.rpow_natCast] using hPx
        exact h1.trans (by
          dsimp [rOf, C_rad]
          have : (4 / 3 : ℝ) ^ (n - 1) * |evalR P x| ≤
              (4 / 3 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ) ^ (-(n : ℝ))) := by gcongr
          calc (4 / 3 : ℝ) ^ (n - 1) * |evalR P x| / lamOf P (α z0)
              ≤ (4 / 3 : ℝ) ^ (n - 1) * (Cε * (Q : ℝ) ^ (-(n : ℝ))) / lamOf P (α z0) :=
                div_le_div_of_nonneg_right this hlam_p.le
            _ = (4 / 3 : ℝ) ^ (n - 1) * Cε * (Q : ℝ) ^ (-(n : ℝ)) / lamOf P (α z0) := by ring)
      have ⟨hre, him⟩ := dist_re_im_le_of_norm_sub_le hdist_le
      have hα0_root : α z0 ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset := by
        have hP_ne : P ≠ 0 := (Finset.mem_erase.mp hP_mem).1
        have hPc_ne : P.map (Int.castRingHom ℂ) ≠ 0 :=
          (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPc_ne).mpr ?_)
        rw [hfac]; simp [Polynomial.eval_mul, Polynomial.eval_prod]
        right; exact Finset.prod_eq_zero (Finset.mem_univ z0) (sub_self _)
      have hd1_all : ∀ β ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset.erase (α z0),
          (Q : ℝ) ^ (-(2 - γ)) ≤ lamOf P (α z0) * ‖α z0 - β‖ := by
        intro β hβ
        have hβ_ne : β ≠ α z0 := (Finset.mem_erase.mp hβ).1
        have hβ_r : β ∈ (P.map (Int.castRingHom ℂ)).roots :=
          Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hβ)
        have hβ_ev : Polynomial.eval β (P.map (Int.castRingHom ℂ)) = 0 :=
          Polynomial.isRoot_of_mem_roots hβ_r
        rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hβ_ev
        have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by
          exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr (Finset.mem_erase.mp hP_mem).1
        have hprod0 := hβ_ev.resolve_left hlc_ne
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hprod0
        obtain ⟨j, _, hj0⟩ := hprod0
        have hβ_eq : β = α j := sub_eq_zero.mp (by simpa using hj0)
        have hj_ne : j ≠ z0 := fun h => hβ_ne (hβ_eq.trans (by rw [h]))
        rw [hβ_eq]; exact (hsep_all j hj_ne).2
      have hp_in_S : (P, α z0) ∈ S :=
        Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hP_mem, hP_prim, hP_deg, hP_irr⟩,
          Finset.mem_image.mpr ⟨α z0, Finset.mem_filter.mpr
            ⟨hα0_root, hlam_lo, hlam_hi, hd1_all, ⟨x, hxT_orig, hre, him⟩⟩, rfl⟩⟩
      refine Set.mem_biUnion hp_in_S ⟨?_, ?_⟩
      · rw [abs_le] at hre; exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
      · change x ∈ τ (P, α z0)
        rw [hτ_eq]
        have hre' : |x - (α z0).re| ≤ R0Of (P, α z0) := hre.trans (hr_le_R0 (P, α z0) hp_in_S)
        rw [abs_le] at hre'
        exact ⟨max_le hx_ab.1 (by linarith [hre'.2]), le_min hx_ab.2 (by linarith [hre'.1])⟩
    let M : ℕ := (2 * Q + 1) ^ (n - 2)
    have hvit := measure_union_intervals_by_pointwise_mult S M hab.le hρ_nn hROf_nn
      (fun _ _ => Set.inter_subset_right) hτ_sub_ab hdens
    let E_high : Set ℝ := {y ∈ Set.Icc a b | M < (S.filter (fun p => y ∈ τ p)).card}
    let E_deg2 : Set ℝ := {y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) |
      ∃ D ∈ (boundedPolys 2 (2 * Q)).erase 0,
        |evalR D y| ≤ C₀ * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ∧ |derivR D y| < M₀}
    have hE_high_sub : E_high ⊆ E_deg2 := by
      intro y ⟨hy_ab, hcard⟩
      have hy_half : y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hy_ab.1], by linarith [hy_ab.2]⟩
      let hitS := S.filter (fun p => y ∈ τ p)
      let key (p : ℤ[X] × ℂ) : Fin (n - 2) → ℤ := fun i => p.1.coeff (n - i.val)
      let B_all : Finset (Fin (n - 2) → ℤ) :=
        Fintype.piFinset fun _ : Fin (n - 2) => Finset.Icc (-(Q : ℤ)) (Q : ℤ)
      have hB_card : B_all.card = M := by
        dsimp [B_all, M]; rw [Fintype.card_piFinset]; simp [Int.card_Icc]; congr 1; omega
      have hmaps : ∀ p ∈ hitS, key p ∈ B_all := by
        intro p hp
        have hP_mem := (hp_spec p (Finset.mem_filter.mp hp).1).1
        have hH : polyHeight p.1 ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP_mem).2).2
        refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
        have hle := (polyHeight_le_iff p.1 Q).mp hH (n - i.val)
        dsimp [key]; omega
      have hfst_inj : Set.InjOn Prod.fst (hitS : Set (ℤ[X] × ℂ)) := by
        intro p hp q hq heq
        by_contra hne
        have hp_f := Finset.mem_filter.mp hp
        have hq_f := Finset.mem_filter.mp hq
        have hα_ne : p.2 ≠ q.2 := fun h => hne (Prod.ext heq h)
        have hq_root : q.2 ∈ (p.1.map (Int.castRingHom ℂ)).roots.toFinset.erase p.2 := by
          refine Finset.mem_erase.mpr ⟨hα_ne.symm, ?_⟩
          have := (hp_spec q hq_f.1).2.2.2.2.2.2.1
          rwa [← heq] at this
        have hR0_p : 5 * R0Of p ≤ ‖p.2 - q.2‖ := by
          have h1 : R0Of p ≤ d1Of p.1 p.2 / 5 := min_le_left _ _
          have h2 : d1Of p.1 p.2 ≤ ‖p.2 - q.2‖ := by
            dsimp [d1Of]; rw [dite_eq_left (hothers_ne p hp_f.1)]
            exact Finset.inf'_le _ hq_root
          linarith
        have hR0_q : 5 * R0Of q ≤ ‖p.2 - q.2‖ := by
          have h1 : R0Of q ≤ d1Of q.1 q.2 / 5 := min_le_left _ _
          have h2 : d1Of q.1 q.2 ≤ ‖q.2 - p.2‖ := by
            dsimp [d1Of]; rw [dite_eq_left (hothers_ne q hq_f.1)]
            refine Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hα_ne, ?_⟩)
            have := (hp_spec p hp_f.1).2.2.2.2.2.2.1
            rwa [heq] at this
          rw [norm_sub_rev] at h2; linarith
        have hpy : |y - p.2.re| ≤ R0Of p := by
          have := hp_f.2; rw [hτ_eq] at this
          rw [abs_le]; exact ⟨by linarith [(le_max_right _ _).trans this.1],
            by linarith [this.2.trans (min_le_right _ _)]⟩
        have hqy : |y - q.2.re| ≤ R0Of q := by
          have := hq_f.2; rw [hτ_eq] at this
          rw [abs_le]; exact ⟨by linarith [(le_max_right _ _).trans this.1],
            by linarith [this.2.trans (min_le_right _ _)]⟩
        have hpim : |p.2.im| ≤ R0Of p :=
          (hp_spec p hp_f.1).2.2.2.2.2.2.2.2.choose_spec.2.2.trans (hr_le_R0 p hp_f.1)
        have hqim : |q.2.im| ≤ R0Of q :=
          (hp_spec q hq_f.1).2.2.2.2.2.2.2.2.choose_spec.2.2.trans (hr_le_R0 q hq_f.1)
        have hdist_p : ‖(y : ℂ) - p.2‖ ≤ 2 * R0Of p := by
          have hre : |((y : ℂ) - p.2).re| ≤ R0Of p := by simpa using hpy
          have hi : |((y : ℂ) - p.2).im| ≤ R0Of p := by simpa [abs_neg] using hpim
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
        have hdist_q : ‖(y : ℂ) - q.2‖ ≤ 2 * R0Of q := by
          have hre : |((y : ℂ) - q.2).re| ≤ R0Of q := by simpa using hqy
          have hi : |((y : ℂ) - q.2).im| ≤ R0Of q := by simpa [abs_neg] using hqim
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
        have htri : ‖p.2 - q.2‖ ≤ ‖(y : ℂ) - p.2‖ + ‖(y : ℂ) - q.2‖ := by
          calc ‖p.2 - q.2‖ = ‖((y : ℂ) - q.2) - ((y : ℂ) - p.2)‖ := by congr 1; ring
            _ ≤ ‖(y : ℂ) - q.2‖ + ‖(y : ℂ) - p.2‖ := norm_sub_le _ _
            _ = ‖(y : ℂ) - p.2‖ + ‖(y : ℂ) - q.2‖ := add_comm _ _
        have hpos_d : 0 < ‖p.2 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hα_ne)
        linarith
      obtain ⟨p, hp_in, q, hq_in, hpq_ne, hkey_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to (hB_card.symm ▸ hcard) hmaps
      have hP_ne_R : p.1 ≠ q.1 := fun h => hpq_ne (hfst_inj hp_in hq_in h)
      have htop : ∀ i : ℕ, i < n - 2 → p.1.coeff (n - i) = q.1.coeff (n - i) := fun i hi =>
        congr_fun hkey_eq ⟨i, hi⟩
      have hpS := (Finset.mem_filter.mp hp_in).1
      have hqS := (Finset.mem_filter.mp hq_in).1
      obtain ⟨hD_mem, hev_tri, hdv_tri⟩ :=
        exists_deg_le_of_same_top_coeffs (k := n - 2) (by omega) (by omega)
          (hp_spec p hpS).1 (hp_spec q hqS).1 (hp_spec p hpS).2.2.1 (hp_spec q hqS).2.2.1
          htop hP_ne_R
      rw [show n - (n - 2) = 2 by omega] at hD_mem
      have hbound_pt : ∀ r ∈ hitS,
          |evalR r.1 y| ≤ (2 : ℝ) ^ n * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ∧
          |derivR r.1 y| < (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
        intro r hr
        have hrS := (Finset.mem_filter.mp hr).1
        obtain ⟨hPr_mem, _, hPr_deg, _, _, hlam_lt, hr_root, _, hr_x⟩ := hp_spec r hrS
        have hPr_ne : r.1 ≠ 0 := (Finset.mem_erase.mp hPr_mem).1
        let Pc := r.1.map (Int.castRingHom ℂ)
        have hPc_splits : Pc.Splits := IsAlgClosed.splits Pc
        have hPc_deg : Pc.natDegree = n := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPr_deg]
        have hcard_r : Pc.roots.card = n := by
          rw [← hPc_deg]; exact Polynomial.splits_iff_card_roots.mp hPc_splits
        have hmem_r : r.2 ∈ Pc.roots := Multiset.mem_toFinset.mp hr_root
        let L : List ℂ := (Pc.roots.erase r.2).toList
        have hL_len : L.length = n - 1 := by
          dsimp [L]; rw [Multiset.length_toList, Multiset.card_erase_of_mem hmem_r, hcard_r]; rfl
        let α : Fin n → ℂ := fun j => if h : j.val = 0 then r.2 else L.get ⟨j.val - 1, by omega⟩
        have hα_0 : α ⟨0, by omega⟩ = r.2 := by simp [α]
        have hmult_eq : ((List.ofFn α : List ℂ) : Multiset ℂ) = Pc.roots := by
          have hcons : List.ofFn α = r.2 :: L := by
            apply List.ext_getElem
            · simp [hL_len]; omega
            · intro i hi1 hi2
              cases i with
              | zero => simp [α]
              | succ m => simp [α]
          rw [hcons]
          change r.2 ::ₘ (L : Multiset ℂ) = Pc.roots
          rw [Multiset.coe_toList, Multiset.cons_erase hmem_r]
        have hfac : Pc = Polynomial.C (r.1.leadingCoeff : ℂ) *
            ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) := by
          have h1 := hPc_splits.eq_prod_roots
          have hPc_lc : Pc.leadingCoeff = (r.1.leadingCoeff : ℂ) := by
            rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
              Polynomial.coeff_map]; rfl
          rw [hPc_lc, ← hmult_eq] at h1
          rw [h1]; congr 1
          change ((List.ofFn α).map (fun a => Polynomial.X - Polynomial.C a)).prod = _
          rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
        have hy_re : |y - (α ⟨0, by omega⟩).re| ≤ R0Of r := by
          rw [hα_0]
          have := (Finset.mem_filter.mp hr).2; rw [hτ_eq] at this
          rw [abs_le]; exact ⟨by linarith [(le_max_right _ _).trans this.1],
            by linarith [this.2.trans (min_le_right _ _)]⟩
        have him : |(α ⟨0, by omega⟩).im| ≤ R0Of r := by
          rw [hα_0]; exact hr_x.choose_spec.2.2.trans (hr_le_R0 r hrS)
        have hd1 : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → 2 * R0Of r ≤ ‖α ⟨0, by omega⟩ - α j‖ := by
          intro j hj
          rw [hα_0]
          have hj_pos : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have hαj_mem_L : α j ∈ L := by
            dsimp [α]; rw [dite_eq_right hj_pos]; exact List.get_mem _ _
          have hαj_mem_e : α j ∈ Pc.roots.erase r.2 := by rwa [← Multiset.mem_toList]
          have hαj_ne : α j ≠ r.2 := by
            intro heq; rw [heq] at hαj_mem_e
            have hmult : 2 ≤ Pc.roots.count r.2 := by
              have h1 := Multiset.count_erase_self r.2 Pc.roots
              have hpos : 0 < (Pc.roots.erase r.2).count r.2 := Multiset.count_pos.mpr hαj_mem_e
              omega
            have hsq : (Polynomial.X - Polynomial.C r.2) ^ 2 ∣ Pc := by
              rw [← Polynomial.le_rootMultiplicity_iff ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hPr_ne)]
              simpa [Polynomial.count_roots] using hmult
            rcases hsq with ⟨q, hq⟩
            have hd0 : Polynomial.eval r.2 (Polynomial.derivative Pc) = 0 := by
              rw [hq]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
            have : lamOf r.1 r.2 = 0 := by dsimp [lamOf]; rw [hd0]; simp
            linarith [hlam_pos r hrS]
          have hαj_in : α j ∈ Pc.roots.toFinset.erase r.2 :=
            Finset.mem_erase.mpr ⟨hαj_ne, Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hαj_mem_e)⟩
          have h1 : R0Of r ≤ d1Of r.1 r.2 / 5 := min_le_left _ _
          have h2 : d1Of r.1 r.2 ≤ ‖r.2 - α j‖ := by
            dsimp [d1Of]; rw [dite_eq_left (hothers_ne r hrS)]
            exact Finset.inf'_le _ hαj_in
          have hR0_nn : 0 ≤ R0Of r := (div_nonneg (by positivity) (hlam_pos r hrS).le).trans (hr_le_R0 r hrS)
          linarith
        have ⟨hev_r, hdv_r⟩ := abs_evalR_derivR_le_around_root (by omega) hfac hy_re him hd1
        have hlam_eq := norm_deriv_at_root_eq_prod' (by omega : 1 ≤ n) hfac
        rw [hα_0] at hlam_eq
        have hlam_le_1 : lamOf r.1 r.2 < 1 :=
          hlam_lt.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hQ_ge1R (by linarith))
        constructor
        · have hR_up : lamOf r.1 r.2 * R0Of r ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
            have : R0Of r ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) / lamOf r.1 r.2 :=
              (min_le_right (d1Of r.1 r.2 / 5) _).trans (min_le_left _ _)
            exact (le_div_iff₀' (hlam_pos r hrS)).mp this
          calc |evalR r.1 y| ≤ (2 : ℝ) ^ n * lamOf r.1 r.2 * R0Of r := by
                dsimp [lamOf]; rw [hlam_eq]; rw [hα_0] at hev_r; exact hev_r
            _ = (2 : ℝ) ^ n * (lamOf r.1 r.2 * R0Of r) := by ring
            _ ≤ (2 : ℝ) ^ n * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
        · calc |derivR r.1 y| ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) * lamOf r.1 r.2 := by
                dsimp [lamOf]; rw [hlam_eq]; rw [hα_0] at hdv_r; exact hdv_r
            _ < (n : ℝ) * (2 : ℝ) ^ (n - 1) * 1 := by gcongr
            _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) := mul_one _
      have ⟨hp_ev, hp_dv⟩ := hbound_pt p hp_in
      have ⟨hq_ev, hq_dv⟩ := hbound_pt q hq_in
      refine ⟨hy_half, p.1 - q.1, hD_mem, ?_, ?_⟩
      · exact (hev_tri y).trans (by dsimp [C₀]; linarith)
      · exact (hdv_tri y).trans_lt (by
          dsimp [M₀]
          have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
            rw [← pow_succ', show n - 1 + 1 = n by omega]
          have heq : (n : ℝ) * (2 : ℝ) ^ (n - 1) + (n : ℝ) * (2 : ℝ) ^ (n - 1) =
              (n : ℝ) * (2 : ℝ) ^ n := by
            rw [← hpow]; ring
          linarith)
    have hE_high_vol : volume E_high ≤ ENNReal.ofReal (C' * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
      have h1 := hQ_deg2 Q hQ_2
      have hexp : -(1 + (1 / 2 : ℝ)) = -(3 / 2 : ℝ) := by norm_num
      have hexp2 : -((1 / 2 : ℝ) / 2) = -(1 / 4 : ℝ) := by norm_num
      rw [hexp, hexp2] at h1
      exact (measure_mono hE_high_sub).trans h1
    have hlow_final : ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) ≤
        ENNReal.ofReal (C_low * (Q : ℝ) ^ (-δ)) := by
      apply ENNReal.ofReal_le_ofReal
      have hM_le : (M : ℝ) ≤ (3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2) := by
        have h2Q : ((2 * Q + 1 : ℕ) : ℝ) ≤ 3 * (Q : ℝ) := by push_cast; linarith
        calc (M : ℝ) = (((2 * Q + 1 : ℕ) : ℝ)) ^ (n - 2) := by dsimp [M]; push_cast; rfl
          _ ≤ (3 * (Q : ℝ)) ^ (n - 2) := pow_le_pow_left₀ (by positivity) h2Q (n - 2)
          _ = (3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2) := mul_pow _ _ _
      have hrpow_eq : (Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ) = (Q : ℝ) ^ (-γ) := by
        rw [← Real.rpow_natCast (Q : ℝ) (n - 2), ← Real.rpow_add hQ_pos]
        congr 1; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
      have hrpow_le : (Q : ℝ) ^ (-γ) ≤ (Q : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [δ]; linarith [min_le_left γ (1 / 4)])
      calc 2 * (b - a) * (M : ℝ) * ρ
          ≤ 2 * (b - a) * ((3 : ℝ) ^ (n - 2) * (Q : ℝ) ^ (n - 2)) *
              (4 * C_ba * C_rad * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ)) := by gcongr
        _ = C_low * ((Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ (-(n : ℝ) + 2 - γ)) := by dsimp [C_low]; ring
        _ = C_low * (Q : ℝ) ^ (-γ) := by rw [hrpow_eq]
        _ ≤ C_low * (Q : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have hhigh_final : 6 * volume E_high ≤ ENNReal.ofReal (6 * C' * (Q : ℝ) ^ (-δ)) := by
      have hrpow_le : (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (Q : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by dsimp [δ]; linarith [min_le_right γ (1 / 4)])
      calc 6 * volume E_high
          ≤ 6 * ENNReal.ofReal (C' * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := mul_le_mul_right hE_high_vol 6
        _ = ENNReal.ofReal (6 * C' * (Q : ℝ) ^ (-(1 / 4 : ℝ))) := by
            have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
            rw [h6, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]; congr 1; ring
        _ ≤ ENNReal.ofReal (6 * C' * (Q : ℝ) ^ (-δ)) := ENNReal.ofReal_le_ofReal (by gcongr)
    calc volume Target
        ≤ volume (⋃ p ∈ S, σ p) := measure_mono hTarget_sub
      _ ≤ ENNReal.ofReal (2 * (b - a) * (M : ℝ) * ρ) + 6 * volume E_high := hvit
      _ ≤ ENNReal.ofReal (C_low * (Q : ℝ) ^ (-δ)) + ENNReal.ofReal (6 * C' * (Q : ℝ) ^ (-δ)) :=
          add_le_add hlow_final hhigh_final
      _ = ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp [C₂]; ring
  · have hvol : volume (Set.Icc a b) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (by linarith)]
    refine ⟨1, 1, by norm_num, fun Q _ => ?_⟩
    exact (measure_mono (fun x hx => hx.1)).trans (by rw [hvol]; simp)

/-- **Full reduction of ordered `hmult` to a single tight-cluster condition (all `n ≥ 3`)**:
combines `tight_cluster_of_close_root` and `measure_prim_irred_near_mult_non_tight_pow` to reduce
the near-multiple-root hypothesis (with `α 0` closest to `x`, as provided by
`SprindzukInessential.prim_irred_small_deriv_split`) to the single tight-cluster condition
`‖P'(α 0)‖ * ‖α 0 - α 1‖ < Q ^ (-(2 - γ))`. -/
theorem measure_prim_irred_near_mult_of_tight_cluster (n : ℕ) (hn : 3 ≤ n)
    {a b Cε m₀ ε₁ γ : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2)
    (hCε : 0 < Cε) (hε₁ : 0 < ε₁) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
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
    ∃ (δ₂ C₂ : ℝ) (Q₂ : ℕ), 0 < δ₂ ∧ 0 < C₂ ∧ ∀ Q : ℕ, Q₂ ≤ Q →
      volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
        P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
        |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
        ∃ α : Fin n → ℂ,
          P.map (Int.castRingHom ℂ) =
            Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
          (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
          ‖Polynomial.eval (α ⟨0, by omega⟩)
              (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁)} ≤
        ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ₂)) := by
  let γ' : ℝ := γ / 2
  have hγ'_pos : 0 < γ' := by positivity
  have hγ'_le : γ' ≤ 1 / 2 := by dsimp [γ']; linarith
  obtain ⟨Cm, Qm, hCm_pos, hQm⟩ :=
    measure_prim_irred_near_mult_non_tight_pow n hn ha hb hCε hε₁ hγ'_pos hγ'_le
  obtain ⟨δt, Ct, Qt, hδt_pos, hCt_pos, hQt⟩ := htight
  let δm : ℝ := min γ' (1 / 4 : ℝ)
  let δ₂ : ℝ := min δm δt
  let C₂ : ℝ := Cm + Ct
  let Q_gap : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / γ')) + 2
  let Q_close : ℕ := Nat.ceil (6 * (2 : ℝ) ^ (n - 1) * Cε) + 2
  refine ⟨δ₂, C₂, max 2 (max Qm (max Qt (max Q_gap Q_close))),
    lt_min (lt_min hγ'_pos (by norm_num)) hδt_pos, add_pos hCm_pos hCt_pos, fun Q hQ => ?_⟩
  have hQ_ge2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_m : Qm ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ_t : Qt ≤ Q := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
  have hQ_gap : Q_gap ≤ Q :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hQ
  have hQ_cl : Q_close ≤ Q :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have h2_lt_Qγ' : (2 : ℝ) ≤ (Q : ℝ) ^ γ' := by
    have h1 : (2 : ℝ) ^ (1 / γ') ≤ (Q : ℝ) := by
      have hc := Nat.le_ceil ((2 : ℝ) ^ (1 / γ'))
      have hle : (Nat.ceil ((2 : ℝ) ^ (1 / γ')) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (1 / γ')) ≤ Q)
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 hγ'_pos.le
    have hcancel : ((2 : ℝ) ^ (1 / γ')) ^ γ' = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hγ'_pos.ne', Real.rpow_one]
    rwa [hcancel] at h2
  have h2Q_le : 2 * (Q : ℝ) ^ (-(2 - γ')) ≤ (Q : ℝ) ^ (-(2 - γ)) := by
    calc 2 * (Q : ℝ) ^ (-(2 - γ'))
        ≤ (Q : ℝ) ^ γ' * (Q : ℝ) ^ (-(2 - γ')) :=
          mul_le_mul_of_nonneg_right h2_lt_Qγ' (Real.rpow_pos_of_pos hQ_pos _).le
      _ = (Q : ℝ) ^ (γ' + (-(2 - γ'))) := (Real.rpow_add hQ_pos _ _).symm
      _ = (Q : ℝ) ^ (-(2 - γ)) := by congr 1; dsimp [γ']; ring
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let Sm : Set ℝ := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧
    ∃ α : Fin n → ℂ,
      P.map (Int.castRingHom ℂ) =
        Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
      ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁) ∧
      (∀ j : Fin n, j ≠ z0 →
        4 * ‖(x : ℂ) - α z0‖ ≤ ‖α z0 - α j‖ ∧
        (Q : ℝ) ^ (-(2 - γ')) ≤
          ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
            ‖α z0 - α j‖)}
  let St : Set ℝ := {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
    P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
    |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
    ∃ α : Fin n → ℂ,
      P.map (Int.castRingHom ℂ) =
        Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
      (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
      ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁) ∧
      ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
        ‖α z0 - α z1‖ < (Q : ℝ) ^ (-(2 - γ))}
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
      |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
      ∃ α : Fin n → ℂ,
        P.map (Int.castRingHom ℂ) =
          Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
        (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
        ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁)} ⊆
      Sm ∪ St := by
    intro x ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α, hfac, hord, hα0_small⟩
    by_cases hsep : ∀ j : Fin n, j ≠ z0 → 4 * ‖(x : ℂ) - α z0‖ ≤ ‖α z0 - α j‖
    · by_cases hmod : ∀ j : Fin n, j ≠ z0 →
          (Q : ℝ) ^ (-(2 - γ')) ≤
            ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
              ‖α z0 - α j‖
      · exact Or.inl ⟨hx, P, hP, hprim, hdeg, hirr, hPx, α, hfac, hα0_small,
          fun j hj => ⟨hsep j hj, hmod j hj⟩⟩
      · push Not at hmod
        obtain ⟨j, hj_ne, hj_lt⟩ := hmod
        have h01_le : ‖α z0 - α z1‖ ≤ 2 * ‖α z0 - α j‖ := by
          have hz1_le_j : z1 ≤ j := Fin.mk_le_mk.mpr (by
            have : j.val ≠ 0 := fun h => hj_ne (Fin.ext h); omega)
          have h1j : ‖(x : ℂ) - α z1‖ ≤ ‖(x : ℂ) - α j‖ := hord z1 j hz1_le_j
          have hsj := hsep j hj_ne
          have htri1 : ‖α z0 - α z1‖ ≤ ‖(x : ℂ) - α z0‖ + ‖(x : ℂ) - α z1‖ := by
            calc ‖α z0 - α z1‖ = ‖((x : ℂ) - α z1) - ((x : ℂ) - α z0)‖ := by congr 1; ring
              _ ≤ ‖(x : ℂ) - α z1‖ + ‖(x : ℂ) - α z0‖ := norm_sub_le _ _
              _ = ‖(x : ℂ) - α z0‖ + ‖(x : ℂ) - α z1‖ := add_comm _ _
          have htri2 : ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := by
            calc ‖(x : ℂ) - α j‖ = ‖((x : ℂ) - α z0) + (α z0 - α j)‖ := by congr 1; ring
              _ ≤ ‖(x : ℂ) - α z0‖ + ‖α z0 - α j‖ := norm_add_le _ _
          linarith [norm_nonneg (α z0 - α j)]
        have htight01 : ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
            ‖α z0 - α z1‖ < (Q : ℝ) ^ (-(2 - γ)) := by
          calc ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
                  ‖α z0 - α z1‖
              ≤ ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
                  (2 * ‖α z0 - α j‖) := mul_le_mul_of_nonneg_left h01_le (norm_nonneg _)
            _ = 2 * (‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ *
                  ‖α z0 - α j‖) := by ring
            _ < 2 * (Q : ℝ) ^ (-(2 - γ')) := by linarith
            _ ≤ (Q : ℝ) ^ (-(2 - γ)) := h2Q_le
        exact Or.inr ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α, hfac, hord, hα0_small, htight01⟩
    · push Not at hsep
      have htight01 := tight_cluster_of_close_root hn hCε hγ_pos hγ_le hQ_cl hfac hord hPx hsep
      exact Or.inr ⟨hx, P, hP, hprim, hdeg, hirr, hPx, hPdx, α, hfac, hord, hα0_small, htight01⟩
  have h1 : volume Sm ≤ ENNReal.ofReal (Cm * (Q : ℝ) ^ (-δ₂)) :=
    (hQm Q hQ_m).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_left δm δt])) hCm_pos.le)
  have h2 : volume St ≤ ENNReal.ofReal (Ct * (Q : ℝ) ^ (-δ₂)) :=
    (hQt Q hQ_t).trans (ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1R (by linarith [min_le_right δm δt])) hCt_pos.le)
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          P.IsPrimitive ∧ P.natDegree = n ∧ Irreducible P ∧
          |evalR P x| ≤ Cε * (Q : ℝ)⁻¹ ^ n ∧ |derivR P x| < m₀ ∧
          ∃ α : Fin n → ℂ,
            P.map (Int.castRingHom ℂ) =
              Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) ∧
            (∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) ∧
            ‖Polynomial.eval (α z0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ < (Q : ℝ) ^ (-ε₁)}
      ≤ volume (Sm ∪ St) := measure_mono hsub
    _ ≤ volume Sm + volume St := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cm * (Q : ℝ) ^ (-δ₂)) + ENNReal.ofReal (Ct * (Q : ℝ) ^ (-δ₂)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (C₂ * (Q : ℝ) ^ (-δ₂)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [C₂]; ring

/-! ### Section 2: Higher-order `k`-cluster Taylor bounds & Mahler measure bound -/

/-- Higher-order `k`-cluster evaluation bound: for `1 ≤ k ≤ n - 1`, ordered roots `α : Fin n → ℂ`,
`d_{k-1} ≤ R ≤ d_k`, and `|y - x| ≤ R`:
`|evalR P y| ≤ 2 ^ n * Λ_k * R ^ k`, where `Λ_k = |P.leadingCoeff| * ∏ j ≥ k, ‖(x : ℂ) - α j‖`. -/
theorem abs_evalR_le_of_cluster_k {P : ℤ[X]} {n k : ℕ} {x y R : ℝ} {α : Fin n → ℂ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖)
    (hy : |y - x| ≤ R)
    (hd_lo : ‖(x : ℂ) - α ⟨k - 1, by omega⟩‖ ≤ R)
    (hd_hi : R ≤ ‖(x : ℂ) - α ⟨k, by omega⟩‖) :
    |evalR P y| ≤ (2 : ℝ) ^ n *
      (|(P.leadingCoeff : ℝ)| *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), ‖(x : ℂ) - α j‖) * R ^ k := by
  let S_lt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
  let S_ge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k ≤ j.val)
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hd_lo
  have hyx : ‖(y : ℂ) - (x : ℂ)‖ ≤ R := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hy
  have hcard_lt : S_lt.card = k := by
    have heq : S_lt.image Fin.val = Finset.range k := by
      ext m; simp only [S_lt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
    rw [← Finset.card_range k, ← heq, Finset.card_image_of_injective _ Fin.val_injective]
  have hcard_ge : S_ge.card = n - k := by
    have hdisj : Disjoint S_lt S_ge := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : S_lt ∪ S_ge = Finset.univ := by
      ext j; simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact lt_or_ge j.val k
    have hsum : S_lt.card + S_ge.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  have hlt_le : ∀ j ∈ S_lt, ‖(y : ℂ) - α j‖ ≤ 2 * R := by
    intro j hj
    have hj_lt : j.val < k := (Finset.mem_filter.mp hj).2
    have hle : j ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hdj : ‖(x : ℂ) - α j‖ ≤ R := (hord j ⟨k - 1, by omega⟩ hle).trans hd_lo
    calc ‖(y : ℂ) - α j‖ = ‖((y : ℂ) - (x : ℂ)) + ((x : ℂ) - α j)‖ := by congr 1; ring
      _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - α j‖ := norm_add_le _ _
      _ ≤ R + R := add_le_add hyx hdj
      _ = 2 * R := by ring
  have hge_le : ∀ j ∈ S_ge, ‖(y : ℂ) - α j‖ ≤ 2 * ‖(x : ℂ) - α j‖ := by
    intro j hj
    have hj_ge : k ≤ j.val := (Finset.mem_filter.mp hj).2
    have hle : ⟨k, by omega⟩ ≤ j := Fin.mk_le_mk.mpr hj_ge
    have hdj : R ≤ ‖(x : ℂ) - α j‖ := hd_hi.trans (hord ⟨k, by omega⟩ j hle)
    calc ‖(y : ℂ) - α j‖ = ‖((y : ℂ) - (x : ℂ)) + ((x : ℂ) - α j)‖ := by congr 1; ring
      _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - α j‖ := norm_add_le _ _
      _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α j‖ := add_le_add (hyx.trans hdj) le_rfl
      _ = 2 * ‖(x : ℂ) - α j‖ := by ring
  have hsplit : ∏ j : Fin n, ‖(y : ℂ) - α j‖ =
      (∏ j ∈ S_lt, ‖(y : ℂ) - α j‖) * (∏ j ∈ S_ge, ‖(y : ℂ) - α j‖) := by
    have h := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.val < k)
      (fun j => ‖(y : ℂ) - α j‖)
    rw [← h]; congr 1
    exact Finset.prod_congr (by ext j; simp [S_ge, not_lt]) (fun _ _ => rfl)
  have hprod_lt : ∏ j ∈ S_lt, ‖(y : ℂ) - α j‖ ≤ (2 : ℝ) ^ k * R ^ k := by
    calc ∏ j ∈ S_lt, ‖(y : ℂ) - α j‖
        ≤ ∏ _j ∈ S_lt, (2 * R) := by gcongr with j hj; exact hlt_le j hj
      _ = (2 * R) ^ S_lt.card := Finset.prod_const _
      _ = (2 : ℝ) ^ k * R ^ k := by rw [hcard_lt, mul_pow]
  have hprod_ge : ∏ j ∈ S_ge, ‖(y : ℂ) - α j‖ ≤
      (2 : ℝ) ^ (n - k) * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖ := by
    calc ∏ j ∈ S_ge, ‖(y : ℂ) - α j‖
        ≤ ∏ j ∈ S_ge, (2 * ‖(x : ℂ) - α j‖) := by gcongr with j hj; exact hge_le j hj
      _ = (2 : ℝ) ^ S_ge.card * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (2 : ℝ) ^ (n - k) * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖ := by rw [hcard_ge]
  have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
    rw [← pow_add, show k + (n - k) = n by omega]
  rw [abs_evalR_eq_prod_of_fac hfac, hsplit]
  calc |(P.leadingCoeff : ℝ)| * ((∏ j ∈ S_lt, ‖(y : ℂ) - α j‖) * (∏ j ∈ S_ge, ‖(y : ℂ) - α j‖))
      ≤ |(P.leadingCoeff : ℝ)| * (((2 : ℝ) ^ k * R ^ k) *
          ((2 : ℝ) ^ (n - k) * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hprod_lt hprod_ge (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
          (abs_nonneg _)
    _ = ((2 : ℝ) ^ k * (2 : ℝ) ^ (n - k)) *
          (|(P.leadingCoeff : ℝ)| * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖) * R ^ k := by ring
    _ = (2 : ℝ) ^ n * (|(P.leadingCoeff : ℝ)| * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖) * R ^ k := by rw [hpow]

/-- Higher-order `k`-cluster derivative bound: for `1 ≤ k ≤ n - 1`, ordered roots `α : Fin n → ℂ`,
`d_{k-1} ≤ R ≤ d_k`, and `|y - x| ≤ R`:
`|derivR P y| ≤ n * 2 ^ (n - 1) * Λ_k * R ^ (k - 1)`, where `Λ_k = |P.leadingCoeff| * ∏ j ≥ k, ‖x - α j‖`. -/
theorem abs_derivR_le_of_cluster_k {P : ℤ[X]} {n k : ℕ} {x y R : ℝ} {α : Fin n → ℂ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin n, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖)
    (hy : |y - x| ≤ R)
    (hd_lo : ‖(x : ℂ) - α ⟨k - 1, by omega⟩‖ ≤ R)
    (hd_hi : R ≤ ‖(x : ℂ) - α ⟨k, by omega⟩‖) :
    |derivR P y| ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) *
      (|(P.leadingCoeff : ℝ)| *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), ‖(x : ℂ) - α j‖) *
      R ^ (k - 1) := by
  let S_lt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
  let S_ge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k ≤ j.val)
  let m : Fin n := ⟨k - 1, by omega⟩
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hd_lo
  have hyx : ‖(y : ℂ) - (x : ℂ)‖ ≤ R := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hy
  have hmaj : ∀ j : Fin n, ‖(y : ℂ) - α j‖ ≤ 2 * (if j.val < k then R else ‖(x : ℂ) - α j‖) := by
    intro j
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceIte]
      have hdj : ‖(x : ℂ) - α j‖ ≤ R :=
        (hord j m (Fin.mk_le_mk.mpr (by omega))).trans hd_lo
      calc ‖(y : ℂ) - α j‖ = ‖((y : ℂ) - (x : ℂ)) + ((x : ℂ) - α j)‖ := by congr 1; ring
        _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - α j‖ := norm_add_le _ _
        _ ≤ R + R := add_le_add hyx hdj
        _ = 2 * R := by ring
    · simp only [hj, ↓reduceIte]
      have hdj : R ≤ ‖(x : ℂ) - α j‖ :=
        hd_hi.trans (hord ⟨k, by omega⟩ j (Fin.mk_le_mk.mpr (by omega)))
      calc ‖(y : ℂ) - α j‖ = ‖((y : ℂ) - (x : ℂ)) + ((x : ℂ) - α j)‖ := by congr 1; ring
        _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - α j‖ := norm_add_le _ _
        _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α j‖ := add_le_add (hyx.trans hdj) le_rfl
        _ = 2 * ‖(x : ℂ) - α j‖ := by ring
  let g (j : Fin n) : ℝ := if j.val < k then R else ‖(x : ℂ) - α j‖
  have hg_nn : ∀ j : Fin n, 0 ≤ g j := fun j => by
    dsimp [g]; split_ifs <;> [exact hR_nn; exact norm_nonneg _]
  have hgm_le : ∀ j : Fin n, g m ≤ g j := by
    intro j
    have hm_lt : m.val < k := by dsimp [m]; omega
    dsimp [g]; simp only [hm_lt, ↓reduceIte]
    split_ifs with hj
    · exact le_rfl
    · exact hd_hi.trans (hord ⟨k, by omega⟩ j (Fin.mk_le_mk.mpr (by omega)))
  have hprod_g_eq : ∏ j ∈ Finset.univ.erase m, g j =
      R ^ (k - 1) * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖ := by
    have hdisj : Disjoint (S_lt.erase m) S_ge := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 : j.val < k := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj1)).2
      have h2 : k ≤ j.val := (Finset.mem_filter.mp hj2).2
      omega
    have hunion : (S_lt.erase m) ∪ S_ge = Finset.univ.erase m := by
      ext j
      simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      constructor
      · rintro (⟨hjm, _⟩ | hj)
        · exact hjm
        · intro h; subst h; dsimp [m] at hj; omega
      · intro hjm
        by_cases hj : j.val < k
        · exact Or.inl ⟨hjm, hj⟩
        · exact Or.inr (by omega)
    have hcard_lt : S_lt.card = k := by
      have heq : S_lt.image Fin.val = Finset.range k := by
        ext r; simp only [S_lt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hr; exact ⟨⟨r, by omega⟩, hr, rfl⟩
      rw [← Finset.card_range k, ← heq, Finset.card_image_of_injective _ Fin.val_injective]
    have hm_in_lt : m ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [m]; omega⟩
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · calc ∏ j ∈ S_lt.erase m, g j
          = ∏ _j ∈ S_lt.erase m, R :=
            Finset.prod_congr rfl fun j hj => by
              have hlt : j.val < k := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
              simp [g, hlt]
        _ = R ^ (S_lt.erase m).card := Finset.prod_const _
        _ = R ^ (k - 1) := by rw [Finset.card_erase_of_mem hm_in_lt, hcard_lt]
    · exact Finset.prod_congr rfl fun j hj => by
        have hge : k ≤ j.val := (Finset.mem_filter.mp hj).2
        simp [g, show ¬ j.val < k by omega]
  have hterm_le : ∀ r : Fin n, ∏ j ∈ Finset.univ.erase r, ‖(y : ℂ) - α j‖ ≤
      (2 : ℝ) ^ (n - 1) * (∏ j ∈ Finset.univ.erase m, g j) := by
    intro r
    have hcard_r : (Finset.univ.erase r).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have h1 : ∏ j ∈ Finset.univ.erase r, ‖(y : ℂ) - α j‖ ≤
        (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase r, g j := by
      calc ∏ j ∈ Finset.univ.erase r, ‖(y : ℂ) - α j‖
          ≤ ∏ j ∈ Finset.univ.erase r, (2 * g j) := by gcongr with j _; exact hmaj j
        _ = (2 : ℝ) ^ (Finset.univ.erase r).card * ∏ j ∈ Finset.univ.erase r, g j := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase r, g j := by rw [hcard_r]
    have h2 : ∏ j ∈ Finset.univ.erase r, g j ≤ ∏ j ∈ Finset.univ.erase m, g j := by
      by_cases hrm : r = m
      · subst hrm; exact le_rfl
      · have hm_in : m ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrm, Finset.mem_univ _⟩
        have hr_in : r ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hrm, Finset.mem_univ _⟩
        have herase : (Finset.univ.erase r).erase m = (Finset.univ.erase m).erase r := by
          ext j; simp [and_comm]
        rw [← Finset.mul_prod_erase (Finset.univ.erase r) g hm_in,
            ← Finset.mul_prod_erase (Finset.univ.erase m) g hr_in, herase]
        exact mul_le_mul_of_nonneg_right (hgm_le r) (Finset.prod_nonneg fun j _ => hg_nn j)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hsum_le : ‖∑ r : Fin n, ∏ j ∈ Finset.univ.erase r, ((y : ℂ) - α j)‖ ≤
      (n : ℝ) * (2 : ℝ) ^ (n - 1) * (R ^ (k - 1) * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖) := by
    calc ‖∑ r : Fin n, ∏ j ∈ Finset.univ.erase r, ((y : ℂ) - α j)‖
        ≤ ∑ r : Fin n, ‖∏ j ∈ Finset.univ.erase r, ((y : ℂ) - α j)‖ := norm_sum_le _ _
      _ = ∑ r : Fin n, ∏ j ∈ Finset.univ.erase r, ‖(y : ℂ) - α j‖ :=
          Finset.sum_congr rfl fun _ _ => norm_prod _ _
      _ ≤ ∑ _r : Fin n, ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase m, g j) :=
          Finset.sum_le_sum fun r _ => hterm_le r
      _ = (n : ℝ) * ((2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase m, g j) := by simp
      _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) * (R ^ (k - 1) * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖) := by
          rw [hprod_g_eq]; ring
  rw [abs_derivR_eq_sum_prod_of_fac hfac]
  calc |(P.leadingCoeff : ℝ)| * ‖∑ r : Fin n, ∏ j ∈ Finset.univ.erase r, ((y : ℂ) - α j)‖
      ≤ |(P.leadingCoeff : ℝ)| *
          ((n : ℝ) * (2 : ℝ) ^ (n - 1) * (R ^ (k - 1) * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) * (|(P.leadingCoeff : ℝ)| * ∏ j ∈ S_ge, ‖(x : ℂ) - α j‖) *
          R ^ (k - 1) := by ring

/-- **Mahler measure bound on any partial root product `Λ_S`**:
for any `P : ℤ[X]` with `P.natDegree = n`, `polyHeight P ≤ Q`, `|x| ≤ 1/2`, and any subset
`S : Finset (Fin n)`:
`|P.leadingCoeff| * ∏ j ∈ S, ‖(x : ℂ) - α j‖ ≤ 2 ^ S.card * (n + 1) * Q`. -/
theorem cluster_scale_le_mahler {P : ℤ[X]} {n Q : ℕ} {x : ℝ} {α : Fin n → ℂ} (S : Finset (Fin n))
    (hP_ne : P ≠ 0) (hdeg : P.natDegree = n) (hH : polyHeight P ≤ Q) (hx : |x| ≤ 1 / 2)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))) :
    |(P.leadingCoeff : ℝ)| * ∏ j ∈ S, ‖(x : ℂ) - α j‖ ≤
      (2 : ℝ) ^ S.card * ((n + 1 : ℕ) : ℝ) * (Q : ℝ) := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_ne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
  have hPc_lc : ‖Pc.leadingCoeff‖ = |(P.leadingCoeff : ℝ)| := by
    have hlc : Pc.leadingCoeff = (P.leadingCoeff : ℂ) := by
      dsimp [Pc]
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.coeff_map]
      rfl
    rw [hlc, Complex.norm_intCast]
  have hroots_eq : Pc.roots = (List.ofFn α : Multiset ℂ) := by
    have h1 : (Polynomial.C (P.leadingCoeff : ℂ) *
        ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))).roots =
        (∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))).roots := by
      have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by
        exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      exact Polynomial.roots_C_mul _ hlc_ne
    have hprod_eq : ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) =
        ((List.ofFn α).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
    have h2 : ((List.ofFn α).map (fun a => Polynomial.X - Polynomial.C a)).prod.roots =
        (List.ofFn α : Multiset ℂ) := by
      exact Polynomial.roots_multiset_prod_X_sub_C (List.ofFn α : Multiset ℂ)
    dsimp [Pc]
    rw [hfac, h1, hprod_eq, h2]
  have hmahler_eq : mahlerMeasure Pc =
      |(P.leadingCoeff : ℝ)| * ∏ j : Fin n, max (1 : ℝ) ‖α j‖ := by
    unfold mahlerMeasure
    rw [hPc_lc, hroots_eq]
    congr 1
    change ((List.ofFn α).map (fun a => max (1 : ℝ) ‖a‖)).prod = _
    rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
  have hfactor : ∀ j ∈ S, ‖(x : ℂ) - α j‖ ≤ 2 * max (1 : ℝ) ‖α j‖ := by
    intro j _
    calc ‖(x : ℂ) - α j‖
        ≤ ‖(x : ℂ)‖ + ‖α j‖ := norm_sub_le _ _
      _ = |x| + ‖α j‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + ‖α j‖ := by linarith
      _ ≤ max (1 : ℝ) ‖α j‖ + max (1 : ℝ) ‖α j‖ :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max (1 : ℝ) ‖α j‖ := by ring
  have hprod_sub : ∏ j ∈ S, max (1 : ℝ) ‖α j‖ ≤ ∏ j : Fin n, max (1 : ℝ) ‖α j‖ := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have h1 : 1 ≤ ∏ j ∈ Finset.univ \ S, max (1 : ℝ) ‖α j‖ := by
      have haux : ∀ (T : Finset (Fin n)), 1 ≤ ∏ j ∈ T, max (1 : ℝ) ‖α j‖ := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih
      exact haux _
    have h2 : 0 ≤ ∏ j ∈ S, max (1 : ℝ) ‖α j‖ :=
      Finset.prod_nonneg fun _ _ => by positivity
    nlinarith
  have hmah_le : mahlerMeasure Pc ≤ ((n + 1 : ℕ) : ℝ) * (Q : ℝ) :=
    mahlerMeasure_map_int_le hdeg.le hH
  calc |(P.leadingCoeff : ℝ)| * ∏ j ∈ S, ‖(x : ℂ) - α j‖
      ≤ |(P.leadingCoeff : ℝ)| * ∏ j ∈ S, (2 * max (1 : ℝ) ‖α j‖) := by
        gcongr with j hj; exact hfactor j hj
    _ = (2 : ℝ) ^ S.card * (|(P.leadingCoeff : ℝ)| * ∏ j ∈ S, max (1 : ℝ) ‖α j‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
    _ ≤ (2 : ℝ) ^ S.card * (|(P.leadingCoeff : ℝ)| * ∏ j : Fin n, max (1 : ℝ) ‖α j‖) := by
        gcongr
    _ = (2 : ℝ) ^ S.card * mahlerMeasure Pc := by rw [hmahler_eq]
    _ ≤ (2 : ℝ) ^ S.card * (((n + 1 : ℕ) : ℝ) * (Q : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ S.card * ((n + 1 : ℕ) : ℝ) * (Q : ℝ) := by ring

/-! ### Section 3: Cubic (`n = 3`) derivative reduction for extreme tight clusters -/

/-- For any cubic polynomial `P` with ordered roots `α : Fin 3 → ℂ` (`d_0 ≤ d_1 ≤ d_2`),
`|derivR P x| ≤ 3 * |P.leadingCoeff| * d_1 * d_2`. -/
theorem abs_derivR_le_of_ordered_roots_deg_three {P : ℤ[X]} {x : ℝ} {α : Fin 3 → ℂ}
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖) :
    |derivR P x| ≤ 3 * |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ := by
  have hd01 : ‖(x : ℂ) - α 0‖ ≤ ‖(x : ℂ) - α 1‖ := hord 0 1 (by decide)
  have hd02 : ‖(x : ℂ) - α 0‖ ≤ ‖(x : ℂ) - α 2‖ := hord 0 2 (by decide)
  have hd12 : ‖(x : ℂ) - α 1‖ ≤ ‖(x : ℂ) - α 2‖ := hord 1 2 (by decide)
  have hsum : ‖∑ k : Fin 3, ∏ j ∈ Finset.univ.erase k, ((x : ℂ) - α j)‖ ≤
      3 * ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ := by
    calc ‖∑ k : Fin 3, ∏ j ∈ Finset.univ.erase k, ((x : ℂ) - α j)‖
        ≤ ∑ k : Fin 3, ‖∏ j ∈ Finset.univ.erase k, ((x : ℂ) - α j)‖ := norm_sum_le _ _
      _ = ∑ k : Fin 3, ∏ j ∈ Finset.univ.erase k, ‖(x : ℂ) - α j‖ :=
          Finset.sum_congr rfl fun _ _ => norm_prod _ _
      _ = ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ +
            ‖(x : ℂ) - α 0‖ * ‖(x : ℂ) - α 2‖ +
            ‖(x : ℂ) - α 0‖ * ‖(x : ℂ) - α 1‖ := by
          rw [Fin.sum_univ_three]
          have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
          have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
          have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
          rw [h0, h1, h2,
              Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
              Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
              Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      _ ≤ ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ +
            ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ +
            ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ := by
          gcongr
      _ = 3 * ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ := by ring
  rw [abs_derivR_eq_sum_prod_of_fac hfac]
  calc |(P.leadingCoeff : ℝ)| * ‖∑ k : Fin 3, ∏ j ∈ Finset.univ.erase k, ((x : ℂ) - α j)‖
      ≤ |(P.leadingCoeff : ℝ)| * (3 * ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 3 * |(P.leadingCoeff : ℝ)| * ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ := by ring

/-- For any cubic polynomial `P ∈ (boundedPolys 3 Q).erase 0` of exact degree `3` with ordered
roots `α : Fin 3 → ℂ`, well-separated `α 0` (`4 * d_0 ≤ ‖α 0 - α j‖` for `j ≠ 0`), and
`‖P'(α 0)‖ < Q ^ (-(2 + δ))`: the quadratic derivative `P' = Polynomial.derivative P` lies in
`(boundedPolys 2 (3 * Q)).erase 0` and satisfies `|evalR P' x| ≤ (16 / 3) * Q ^ (-(2 + δ))`. -/
theorem derivative_mem_boundedPolys_and_small_eval_deg_three {P : ℤ[X]} {Q : ℕ} {x δ : ℝ}
    {α : Fin 3 → ℂ}
    (hP : P ∈ (boundedPolys 3 Q).erase 0) (hdeg : P.natDegree = 3)
    (hfac : P.map (Int.castRingHom ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) * ∏ j : Fin 3, (Polynomial.X - Polynomial.C (α j)))
    (hord : ∀ i j : Fin 3, i ≤ j → ‖(x : ℂ) - α i‖ ≤ ‖(x : ℂ) - α j‖)
    (hsep : ∀ j : Fin 3, j ≠ 0 → 4 * ‖(x : ℂ) - α 0‖ ≤ ‖α 0 - α j‖)
    (hsmall : ‖Polynomial.eval (α 0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ <
      (Q : ℝ) ^ (-(2 + δ))) :
    Polynomial.derivative P ∈ (boundedPolys 2 (3 * Q)).erase 0 ∧
      |evalR (Polynomial.derivative P) x| ≤ (16 / 3 : ℝ) * (Q : ℝ) ^ (-(2 + δ)) := by
  have hP_ne : P ≠ 0 := (Finset.mem_erase.mp hP).1
  have hP_h : polyHeight P ≤ Q := (mem_boundedPolys_iff.mp (Finset.mem_erase.mp hP).2).2
  have hd_ne : Polynomial.derivative P ≠ 0 := by
    intro h0
    have hdeg0 := Polynomial.derivative_eq_zero.mp h0
    omega
  have hd_deg : (Polynomial.derivative P).natDegree ≤ 2 := by
    have := Polynomial.natDegree_derivative_le P; omega
  have hd_h : polyHeight (Polynomial.derivative P) ≤ 3 * Q := by
    rw [polyHeight_le_iff]
    intro m
    rw [Polynomial.coeff_derivative]
    by_cases hm : m + 1 ≤ 3
    · have hc : (P.coeff (m + 1)).natAbs ≤ Q := (polyHeight_le_iff P Q).mp hP_h (m + 1)
      calc (P.coeff (m + 1) * ((m : ℤ) + 1)).natAbs
          = (P.coeff (m + 1)).natAbs * (m + 1) := by
            rw [Int.natAbs_mul]; congr 1
        _ ≤ Q * 3 := Nat.mul_le_mul hc hm
        _ = 3 * Q := Nat.mul_comm _ _
    · have hc0 : P.coeff (m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc0]
  have hd_mem : Polynomial.derivative P ∈ (boundedPolys 2 (3 * Q)).erase 0 :=
    Finset.mem_erase.mpr ⟨hd_ne, mem_boundedPolys_iff.mpr ⟨hd_deg, hd_h⟩⟩
  have hj_le : ∀ j : Fin 3, j ≠ 0 → ‖(x : ℂ) - α j‖ ≤ (4 / 3 : ℝ) * ‖α 0 - α j‖ := by
    intro j hj
    have hs := hsep j hj
    have htri : ‖α 0 - α j‖ ≤ ‖(x : ℂ) - α 0‖ + ‖(x : ℂ) - α j‖ := by
      calc ‖α 0 - α j‖ = ‖((x : ℂ) - α j) - ((x : ℂ) - α 0)‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ) - α j‖ + ‖(x : ℂ) - α 0‖ := norm_sub_le _ _
        _ = ‖(x : ℂ) - α 0‖ + ‖(x : ℂ) - α j‖ := add_comm _ _
    have htri2 : ‖(x : ℂ) - α j‖ ≤ ‖(x : ℂ) - α 0‖ + ‖α 0 - α j‖ := by
      calc ‖(x : ℂ) - α j‖ = ‖((x : ℂ) - α 0) + (α 0 - α j)‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ) - α 0‖ + ‖α 0 - α j‖ := norm_add_le _ _
    linarith
  have hlam_eq := norm_deriv_at_root_eq_prod' (by omega : 1 ≤ 3) hfac
  have heq_ev : evalR (Polynomial.derivative P) x = derivR P x := rfl
  refine ⟨hd_mem, ?_⟩
  rw [heq_ev]
  have h3 := abs_derivR_le_of_ordered_roots_deg_three hfac hord
  have hprod_le : ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖ ≤
      (16 / 9 : ℝ) * (‖α 0 - α 1‖ * ‖α 0 - α 2‖) := by
    have h1 := hj_le 1 (by decide)
    have h2 := hj_le 2 (by decide)
    calc ‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖
        ≤ ((4 / 3 : ℝ) * ‖α 0 - α 1‖) * ((4 / 3 : ℝ) * ‖α 0 - α 2‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (16 / 9 : ℝ) * (‖α 0 - α 1‖ * ‖α 0 - α 2‖) := by ring
  have hlam_3 : ‖Polynomial.eval (α 0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ =
      |(P.leadingCoeff : ℝ)| * (‖α 0 - α 1‖ * ‖α 0 - α 2‖) := by
    have h := hlam_eq
    have herase : ∏ j ∈ Finset.univ.erase (0 : Fin 3), ‖α 0 - α j‖ =
        ‖α 0 - α 1‖ * ‖α 0 - α 2‖ := by
      have hs : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [hs, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    simpa [herase] using h
  calc |derivR P x|
      ≤ 3 * |(P.leadingCoeff : ℝ)| * (‖(x : ℂ) - α 1‖ * ‖(x : ℂ) - α 2‖) := by linarith
    _ ≤ 3 * |(P.leadingCoeff : ℝ)| * ((16 / 9 : ℝ) * (‖α 0 - α 1‖ * ‖α 0 - α 2‖)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (16 / 3 : ℝ) * (|(P.leadingCoeff : ℝ)| * (‖α 0 - α 1‖ * ‖α 0 - α 2‖)) := by ring
    _ = (16 / 3 : ℝ) * ‖Polynomial.eval (α 0) (Polynomial.derivative (P.map (Int.castRingHom ℂ)))‖ := by
        rw [hlam_3]
    _ ≤ (16 / 3 : ℝ) * (Q : ℝ) ^ (-(2 + δ)) := mul_le_mul_of_nonneg_left hsmall.le (by norm_num)

end ExactOrderAlgebraic.Beresnevich
