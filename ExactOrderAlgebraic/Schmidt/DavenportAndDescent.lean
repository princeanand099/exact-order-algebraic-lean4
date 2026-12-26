import ExactOrderAlgebraic.Schmidt.PenultimateUnconditional
import ExactOrderAlgebraic.Schmidt.PenultimateLowerBound
import ExactOrderAlgebraic.Schmidt.CompoundDescent
import ExactOrderAlgebraic.Schmidt.MinkowskiSecond
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Int.Basic

/-!
# Davenport's Lemma (Exact Version) and Compound-Body Descent

Builds on `PenultimateUnconditional`, `PenultimateLowerBound`, `CompoundDescent`, and
`MinkowskiSecond` to formalize:

1. **`exists_minor_perm`**: For any `k × k` real matrix `B` with `|B r j| ≤ lam r`, there exists
   a column permutation `π : Equiv.Perm (Fin k)` such that every leading `l × l` minor satisfies
   `|(B.submatrix cast cast ∘ π).det| ≥ (l! / k!) * |B.det| / ∏_{r ≥ l} lam r`.
2. **`davenport_lemma_exact`** (Schmidt 1980, Ch. IV, Lemma 8A, p. 114):
   For any `m ≥ 1`, invertible `M : Matrix (Fin m) (Fin m) ℝ`, positive `A : Fin m → ℝ`,
   and positive `ρ : Fin m → ℝ` with `∏ ρ = 1`, `ρ` antitone, and `ρ * succMin M A` monotone,
   there exists a permutation `π : Equiv.Perm (Fin m)` such that for the rescaled bounds
   `A' i = A i / ρ (π.symm i)`:
   - `∀ k, succMin M A' k ≤ davenportConst m * (ρ k * succMin M A k)`
   - `∀ k, ρ k * succMin M A k ≤ m! * (davenportConst m) ^ (m - 1) * succMin M A' k`.
3. **Unconditional `succMin_dual_first_min_le_of_compound` and `exists_davenport_gap_rescaling`**:
   Connects `MinkowskiSecond.succMin`, `CompoundDescent.compoundFirstMin`, and
   `davenport_lemma_exact` for the final descent step toward `h_norm_dual_ge3`.
-/

open Matrix Equiv
open scoped BigOperators

namespace ExactOrderAlgebraic.Schmidt

/-! ### 1. Leading Principal Minor Selection (`exists_minor_perm`) -/

/-- For any `k × k` real matrix `B` and positive row bounds `lam : Fin k → ℝ` with
`|B r j| ≤ lam r`, there exists a column permutation `π : Equiv.Perm (Fin k)` such that for
every `l ≤ k`,
`|B.det| ≤ (k! / l!) * (∏_{r ≥ l} lam r) * |det(B_{r, π j})_{r, j < l}|`. -/
theorem exists_minor_perm : ∀ {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (lam : Fin k → ℝ) (_hlam : ∀ r, 0 < lam r)
    (_hB : ∀ r j, |B r j| ≤ lam r),
    ∃ π : Equiv.Perm (Fin k),
      ∀ (l : ℕ) (hl : l ≤ k),
        |B.det| ≤ ((Nat.factorial k : ℝ) / (Nat.factorial l : ℝ)) *
          (∏ r : Fin (k - l), lam ⟨l + r.1, by omega⟩) *
          |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩)
            (fun j : Fin l => π ⟨j.1, by omega⟩)).det|
  | 0, B, _, _, _ => by
    refine ⟨1, fun l hl => ?_⟩
    have hl0 : l = 0 := by omega
    subst hl0
    simp
  | k + 1, B, lam, hlam, hB => by
    -- Expand `B.det` along the last row `Fin.last k`
    have hexp : B.det = ∑ j : Fin (k + 1),
        (-1 : ℝ) ^ ((Fin.last k).1 + j.1) * B (Fin.last k) j *
          (B.submatrix (Fin.last k).succAbove j.succAbove).det := by
      exact Matrix.det_succ_row B (Fin.last k)
    have hsum_bd : |B.det| ≤ ∑ j : Fin (k + 1),
        lam (Fin.last k) * |(B.submatrix Fin.castSucc j.succAbove).det| := by
      rw [hexp]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hsucc : (Fin.last k).succAbove = Fin.castSucc := Fin.succAbove_last
      rw [hsucc]
      exact mul_le_mul_of_nonneg_right (hB (Fin.last k) j) (abs_nonneg _)
    -- Pick `j0` maximizing `|(B.submatrix Fin.castSucc j.succAbove).det|`
    obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1)))
      (fun j => |(B.submatrix Fin.castSucc j.succAbove).det|) Finset.univ_nonempty
    have hj0_bd : |B.det| ≤ ((k + 1 : ℕ) : ℝ) * lam (Fin.last k) *
        |(B.submatrix Fin.castSucc j0.succAbove).det| := by
      calc |B.det|
          ≤ ∑ j : Fin (k + 1),
              lam (Fin.last k) * |(B.submatrix Fin.castSucc j.succAbove).det| := hsum_bd
        _ ≤ ∑ _j : Fin (k + 1),
              lam (Fin.last k) * |(B.submatrix Fin.castSucc j0.succAbove).det| :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hj0_max j (Finset.mem_univ j)) (hlam (Fin.last k)).le
        _ = ((k + 1 : ℕ) : ℝ) * lam (Fin.last k) *
              |(B.submatrix Fin.castSucc j0.succAbove).det| := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- Apply IH to the `k × k` minor `B' = B.submatrix Fin.castSucc j0.succAbove`
    let B' : Matrix (Fin k) (Fin k) ℝ := B.submatrix Fin.castSucc j0.succAbove
    obtain ⟨π', hπ'⟩ := exists_minor_perm B' (fun r => lam r.castSucc)
      (fun r => hlam r.castSucc) (fun r j => hB r.castSucc (j0.succAbove j))
    -- Construct `π : Equiv.Perm (Fin (k + 1))` mapping `Fin.last k ↦ j0`, `r.castSucc ↦ j0.succAbove (π' r)`
    let f : Fin (k + 1) → Fin (k + 1) := Fin.lastCases j0 (fun r => j0.succAbove (π' r))
    have hf_inj : Function.Injective f := by
      intro a b
      refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases ?_ ?_ b
        · intro _; rfl
        · intro r hr
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hr
          exact absurd hr.symm (Fin.succAbove_ne j0 (π' r))
      · intro r
        refine Fin.lastCases ?_ ?_ b
        · intro hr
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hr
          exact absurd hr (Fin.succAbove_ne j0 (π' r))
        · intro s hrs
          simp only [f, Fin.lastCases_castSucc] at hrs
          exact congrArg Fin.castSucc (π'.injective (Fin.succAbove_right_injective hrs))
    let π : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨π, fun l hl => ?_⟩
    by_cases hlk : l = k + 1
    · subst hlk
      have hfac : ((Nat.factorial (k + 1) : ℝ) / (Nat.factorial (k + 1) : ℝ)) = 1 :=
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [hfac, one_mul]
      have hprod0 : (∏ r : Fin (k + 1 - (k + 1)), lam ⟨k + 1 + r.1, by omega⟩) = 1 := by
        simp
      rw [hprod0, one_mul]
      have hsub_eq : (B.submatrix (fun r : Fin (k + 1) => ⟨r.1, by omega⟩)
          (fun j : Fin (k + 1) => π ⟨j.1, by omega⟩)) = B.submatrix id π := by
        ext r j; rfl
      rw [hsub_eq, Matrix.det_permute', abs_mul]
      have hsign : |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      rw [hsign, one_mul]
    · have hl' : l ≤ k := by omega
      have hih := hπ' l hl'
      have hminor_eq : (B'.submatrix (fun r : Fin l => ⟨r.1, by omega⟩)
          (fun j : Fin l => π' ⟨j.1, by omega⟩)) =
          (B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩)
            (fun j : Fin l => π ⟨j.1, by omega⟩)) := by
        ext r j
        have hj : (⟨j.1, by omega⟩ : Fin (k + 1)) = (⟨j.1, by omega⟩ : Fin k).castSucc := rfl
        dsimp [B', π, f]
        rw [hj, Fin.lastCases_castSucc]
      rw [hminor_eq] at hih
      have hprod_split : (∏ r : Fin (k + 1 - l), lam ⟨l + r.1, by omega⟩) =
          (∏ r : Fin (k - l), lam ⟨l + r.1, by omega⟩) * lam (Fin.last k) := by
        have hlen : k + 1 - l = (k - l) + 1 := by omega
        let e : Fin ((k - l) + 1) ≃ Fin (k + 1 - l) := finCongr hlen.symm
        rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
        congr 1
        congr 1; ext; dsimp [e, Fin.last]; omega
      have hfac_split : ((Nat.factorial (k + 1) : ℝ) / (Nat.factorial l : ℝ)) =
          ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℝ) / (Nat.factorial l : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring
      rw [hfac_split, hprod_split]
      calc |B.det|
          ≤ ((k + 1 : ℕ) : ℝ) * lam (Fin.last k) * |B'.det| := hj0_bd
        _ ≤ ((k + 1 : ℕ) : ℝ) * lam (Fin.last k) *
              (((Nat.factorial k : ℝ) / (Nat.factorial l : ℝ)) *
                (∏ r : Fin (k - l), lam ⟨l + r.1, by omega⟩) *
                |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩)
                  (fun j : Fin l => π ⟨j.1, by omega⟩)).det|) :=
            mul_le_mul_of_nonneg_left hih (mul_nonneg (Nat.cast_nonneg _) (hlam _).le)
        _ = ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℝ) / (Nat.factorial l : ℝ)) *
              ((∏ r : Fin (k - l), lam ⟨l + r.1, by omega⟩) * lam (Fin.last k)) *
              |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩)
                (fun j : Fin l => π ⟨j.1, by omega⟩)).det| := by ring

/-! ### 2. Davenport's Lemma (Exact Version — Schmidt 1980, Ch. IV, Lemma 8A) -/

/-- Recursive envelope constant for the forward coordinate bound in Davenport's Lemma. -/
noncomputable def davenportEnv (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((Nat.factorial m : ℝ) + 1) * davenportEnv m n + 1 / 2

lemma davenportEnv_ge_one (m : ℕ) : ∀ n, 1 ≤ davenportEnv m n
  | 0 => le_rfl
  | n + 1 => by
    have ih := davenportEnv_ge_one m n
    have hfac : (0 : ℝ) ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg _
    dsimp [davenportEnv]; nlinarith

lemma davenportEnv_mono (m : ℕ) {a b : ℕ} (hab : a ≤ b) :
    davenportEnv m a ≤ davenportEnv m b := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    refine ih.trans ?_
    have hc : 1 ≤ davenportEnv m c := davenportEnv_ge_one m c
    have hfac : (0 : ℝ) ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg _
    dsimp [davenportEnv]; nlinarith

/-- Recursive constant for the reduced coordinates `j < k` in Davenport's Lemma. -/
noncomputable def davenportRed (m : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | r + 1 => (Nat.factorial m : ℝ) * ((r + 2 : ℕ) : ℝ) * (1 / 2 + ∑ j : Fin (r + 1), davenportRed m j.1)

lemma davenportRed_pos (m : ℕ) : ∀ r, 0 < davenportRed m r
  | 0 => by simp only [davenportRed]; norm_num
  | r + 1 => by
    simp only [davenportRed]
    have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hsum : 0 ≤ ∑ j : Fin (r + 1), davenportRed m j.1 :=
      Finset.sum_nonneg fun j _ => (davenportRed_pos m j.1).le
    positivity

lemma davenportRed_mono (m : ℕ) {a b : ℕ} (hab : a ≤ b) :
    davenportRed m a ≤ davenportRed m b := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    refine ih.trans ?_
    cases c with
    | zero =>
      change davenportRed m 0 ≤ davenportRed m 1
      simp only [davenportRed]
      have hfac : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hsum : (0 : ℝ) ≤ ∑ j : Fin 1, davenportRed m j.1 :=
        Finset.sum_nonneg fun j _ => (davenportRed_pos m j.1).le
      nlinarith
    | succ c' =>
      change davenportRed m (c' + 1) ≤ davenportRed m (c' + 2)
      simp only [davenportRed]
      have hfac : (0 : ℝ) ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg _
      have hsum_le : ∑ j : Fin (c' + 1), davenportRed m j.1 ≤
          ∑ j : Fin (c' + 2), davenportRed m j.1 := by
        calc ∑ j : Fin (c' + 1), davenportRed m j.1
            ≤ (∑ j : Fin (c' + 1), davenportRed m j.1) + davenportRed m (c' + 1) :=
              le_add_of_nonneg_right (davenportRed_pos m (c' + 1)).le
          _ = ∑ j : Fin (c' + 2), davenportRed m j.1 := by
              rw [Fin.sum_univ_castSucc (n := c' + 1)]; rfl
      have hsum_nn : 0 ≤ ∑ j : Fin (c' + 1), davenportRed m j.1 :=
        Finset.sum_nonneg fun j _ => (davenportRed_pos m j.1).le
      have h1 : ((c' + 2 : ℕ) : ℝ) ≤ ((c' + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (c' + 2)
      have h2 : (1 / 2 + ∑ j : Fin (c' + 1), davenportRed m j.1) ≤
          (1 / 2 + ∑ j : Fin (c' + 2), davenportRed m j.1) := by linarith
      calc (Nat.factorial m : ℝ) * ((c' + 2 : ℕ) : ℝ) * (1 / 2 + ∑ j : Fin (c' + 1), davenportRed m j.1)
          = (Nat.factorial m : ℝ) * (((c' + 2 : ℕ) : ℝ) * (1 / 2 + ∑ j : Fin (c' + 1), davenportRed m j.1)) := by ring
        _ ≤ (Nat.factorial m : ℝ) * (((c' + 1 + 2 : ℕ) : ℝ) * (1 / 2 + ∑ j : Fin (c' + 2), davenportRed m j.1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by linarith) (by positivity)) hfac
        _ = (Nat.factorial m : ℝ) * ((c' + 1 + 2 : ℕ) : ℝ) * (1 / 2 + ∑ j : Fin (c' + 2), davenportRed m j.1) := by ring

/-- Explicit constant `C(m) ≥ 1` in Davenport's Lemma. -/
noncomputable def davenportConst (m : ℕ) : ℝ :=
  max (davenportEnv m m) (davenportRed m m)

lemma davenportConst_ge_one (m : ℕ) : 1 ≤ davenportConst m :=
  (davenportEnv_ge_one m m).trans (le_max_left _ _)

/-- Helper: Leibniz upper bound on the determinant of a matrix with row bounds `|A r j| ≤ μ r`. -/
private lemma abs_det_le_factorial_mul_prod {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (μ : Fin k → ℝ) (_hμ : ∀ r, 0 ≤ μ r)
    (hA : ∀ r j, |A r j| ≤ μ r) :
    |A.det| ≤ (Nat.factorial k : ℝ) * ∏ r : Fin k, μ r := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ j : Fin k, A (σ j) j|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ j : Fin k, A (σ j) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ j : Fin k, |A (σ j) j| := by
        apply Finset.sum_congr rfl; intro σ _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ j : Fin k, μ (σ j) := by
        apply Finset.sum_le_sum; intro σ _
        gcongr with j _
        exact hA (σ j) j
    _ = ∑ _σ : Equiv.Perm (Fin k), ∏ r : Fin k, μ r := by
        apply Finset.sum_congr rfl; intro σ _; exact Equiv.prod_comp σ μ
    _ = (Nat.factorial k : ℝ) * ∏ r : Fin k, μ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Rounded reduction step (backward induction on `n = k - r`):
Given an `m × m` matrix `B` with `|B r j| ≤ lam r` (`lam` positive, monotone) and leading
principal minor lower bounds `|det B_l| ≥ (l! / m!) * ∏_{r < l} lam r`, for any `k : Fin m`
there exist integers `t : Fin k.1 → ℤ` such that `w j = B k j - ∑_{l < k} t l * B l j` satisfies:
- `∀ j < k, |w j| ≤ davenportRed m j * lam j`
- `∀ j, |w j| ≤ davenportEnv m k.1 * lam k`. -/
private lemma davenport_reduce_row {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (hlam_pos : ∀ r, 0 < lam r) (hlam_mono : Monotone lam)
    (hB_bd : ∀ r j, |B r j| ≤ lam r)
    (hminor : ∀ (l : ℕ) (hl : l ≤ m),
      ((Nat.factorial l : ℝ) / (Nat.factorial m : ℝ)) * (∏ r : Fin l, lam ⟨r.1, by omega⟩) ≤
        |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => ⟨j.1, by omega⟩)).det|)
    (k : Fin m) :
    ∃ t : Fin k.1 → ℤ,
      let w : Fin m → ℝ := fun j => B k j - ∑ l : Fin k.1, (t l : ℝ) * B ⟨l.1, by omega⟩ j
      (∀ (j : Fin m), j.1 < k.1 → |w j| ≤ davenportRed m j.1 * lam j) ∧
      (∀ (j : Fin m), |w j| ≤ davenportEnv m k.1 * lam k) := by
  have hfac_m_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  let leadDet : (l : ℕ) → (hl : l ≤ m) → ℝ := fun l hl =>
    (B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => ⟨j.1, by omega⟩)).det
  have hlead_ne : ∀ (l : ℕ) (hl : l ≤ m), leadDet l hl ≠ 0 := by
    intro l hl h0
    have hlo := hminor l hl
    change _ ≤ |leadDet l hl| at hlo
    rw [h0, abs_zero] at hlo
    have hpos : 0 < ((Nat.factorial l : ℝ) / (Nat.factorial m : ℝ)) *
        ∏ r : Fin l, lam ⟨r.1, by omega⟩ :=
      mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos l)) hfac_m_pos)
        (Finset.prod_pos fun r _ => hlam_pos _)
    linarith
  -- Construct `t` backward from `r = k - 1` down to `0`, proving:
  -- 1. `|det(B_0, ..., B_{l-1}, w)| ≤ (1/2) * |leadDet (l+1)|` for all `l` with `k - n ≤ l < k`
  -- 2. `|w j| ≤ davenportEnv m n * lam k` for all `j`.
  have hback : ∀ (n : ℕ) (hn : n ≤ k.1),
      ∃ (w : Fin m → ℝ) (t : Fin k.1 → ℤ),
        (∀ j, w j = B k j - ∑ l : Fin k.1, (t l : ℝ) * B ⟨l.1, by omega⟩ j) ∧
        (∀ (l : ℕ) (hl : l < k.1), k.1 - n ≤ l →
          |(Matrix.of fun (r c : Fin (l + 1)) =>
              if r.1 < l then B ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ else w ⟨c.1, by omega⟩).det| ≤
            (1 / 2) * |leadDet (l + 1) (by omega)|) ∧
        (∀ j, |w j| ≤ davenportEnv m n * lam k) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨B k, 0, fun j => by simp, fun l hl hge => by omega, fun j => ?_⟩
      dsimp [davenportEnv]; rw [one_mul]; exact hB_bd k j
    | succ n ih =>
      intro hn
      obtain ⟨w0, t0, hw0_eq, hw0_det, hw0_bd⟩ := ih (by omega)
      let r : ℕ := k.1 - (n + 1)
      have hr_lt : r < k.1 := by omega
      have hr_le : r + 1 ≤ m := by omega
      let M_r : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun a c =>
        if a.1 < r then B ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ else w0 ⟨c.1, by omega⟩
      let u : ℝ := M_r.det / leadDet (r + 1) hr_le
      let tr : ℤ := round u
      have hround : |u - (tr : ℝ)| ≤ 1 / 2 := by
        simpa [tr] using abs_sub_round u
      let w : Fin m → ℝ := fun j => w0 j - (tr : ℝ) * B ⟨r, by omega⟩ j
      let t : Fin k.1 → ℤ := Function.update t0 ⟨r, hr_lt⟩ (t0 ⟨r, hr_lt⟩ + tr)
      have hw_eq : ∀ j, w j = B k j - ∑ l : Fin k.1, (t l : ℝ) * B ⟨l.1, by omega⟩ j := by
        intro j
        dsimp [w]; rw [hw0_eq j]
        have hsum_upd : ∑ l : Fin k.1, (t l : ℝ) * B ⟨l.1, by omega⟩ j =
            (∑ l : Fin k.1, (t0 l : ℝ) * B ⟨l.1, by omega⟩ j) + (tr : ℝ) * B ⟨r, by omega⟩ j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨r, hr_lt⟩),
            ← Finset.add_sum_erase Finset.univ (fun l : Fin k.1 => (t0 l : ℝ) * B ⟨l.1, by omega⟩ j)
              (Finset.mem_univ ⟨r, hr_lt⟩)]
          have hrest : ∑ l ∈ Finset.univ.erase ⟨r, hr_lt⟩, (t l : ℝ) * B ⟨l.1, by omega⟩ j =
              ∑ l ∈ Finset.univ.erase ⟨r, hr_lt⟩, (t0 l : ℝ) * B ⟨l.1, by omega⟩ j := by
            apply Finset.sum_congr rfl; intro l hl
            have hne : l ≠ ⟨r, hr_lt⟩ := (Finset.mem_erase.mp hl).1
            simp [t, Function.update_of_ne hne]
          rw [hrest]; simp only [t, Function.update_self, Int.cast_add]; ring
        rw [hsum_upd]; ring
      -- Bound `|u|` by Leibniz expansion along last row
      have hu_bd : |u| ≤ (Nat.factorial m : ℝ) * davenportEnv m n * (lam k / lam ⟨r, by omega⟩) := by
        let μ : Fin (r + 1) → ℝ := fun a =>
          if a.1 < r then lam ⟨a.1, by omega⟩ else davenportEnv m n * lam k
        have hμ_nn : ∀ a, 0 ≤ μ a := fun a => by
          dsimp [μ]; split_ifs
          · exact (hlam_pos _).le
          · exact mul_nonneg (by linarith [davenportEnv_ge_one m n]) (hlam_pos k).le
        have hM_le : |M_r.det| ≤ (Nat.factorial (r + 1) : ℝ) * ∏ a : Fin (r + 1), μ a :=
          abs_det_le_factorial_mul_prod M_r μ hμ_nn fun a c => by
            dsimp [M_r, μ]; split_ifs
            · exact hB_bd _ _
            · exact hw0_bd _
        have hprod_μ : ∏ a : Fin (r + 1), μ a =
            (∏ a : Fin r, lam ⟨a.1, by omega⟩) * (davenportEnv m n * lam k) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · apply Finset.prod_congr rfl; intro a _; simp [μ, a.2]
          · simp [μ]
        have hprod_lam : ∏ a : Fin (r + 1), lam ⟨a.1, by omega⟩ =
            (∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩ := by
          rw [Fin.prod_univ_castSucc]
          congr 1
        have hlo := hminor (r + 1) hr_le
        have hfac_r_pos : (0 : ℝ) < (Nat.factorial (r + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hprod_r_pos : 0 < ∏ a : Fin r, lam ⟨a.1, by omega⟩ :=
          Finset.prod_pos fun a _ => hlam_pos _
        have hlam_r_pos : 0 < lam ⟨r, by omega⟩ := hlam_pos _
        rw [abs_div]
        calc |M_r.det| / |leadDet (r + 1) hr_le|
            ≤ ((Nat.factorial (r + 1) : ℝ) *
                ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * (davenportEnv m n * lam k))) /
              (((Nat.factorial (r + 1) : ℝ) / (Nat.factorial m : ℝ)) *
                ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩)) := by
              rw [hprod_μ] at hM_le
              rw [hprod_lam] at hlo
              have hden_pos : 0 < ((Nat.factorial (r + 1) : ℝ) / (Nat.factorial m : ℝ)) *
                  ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩) :=
                mul_pos (div_pos hfac_r_pos hfac_m_pos) (mul_pos hprod_r_pos hlam_r_pos)
              have hnum_nn : 0 ≤ (Nat.factorial (r + 1) : ℝ) *
                  ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * (davenportEnv m n * lam k)) :=
                mul_nonneg hfac_r_pos.le (mul_nonneg hprod_r_pos.le
                  (mul_nonneg (by linarith [davenportEnv_ge_one m n]) (hlam_pos k).le))
              exact div_le_div₀ hnum_nn hM_le hden_pos hlo
          _ = (Nat.factorial m : ℝ) * davenportEnv m n * (lam k / lam ⟨r, by omega⟩) := by
              field_simp [hfac_r_pos.ne', hfac_m_pos.ne', hprod_r_pos.ne', hlam_r_pos.ne']
      have hw_bd : ∀ j, |w j| ≤ davenportEnv m (n + 1) * lam k := by
        intro j
        have htr_abs : |(tr : ℝ)| ≤ (Nat.factorial m : ℝ) * davenportEnv m n *
            (lam k / lam ⟨r, by omega⟩) + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (tr : ℝ) u
          rw [abs_sub_comm] at this
          linarith
        have hterm : |(tr : ℝ) * B ⟨r, by omega⟩ j| ≤
            ((Nat.factorial m : ℝ) * davenportEnv m n + 1 / 2) * lam k := by
          rw [abs_mul]
          have hlam_r_le : lam ⟨r, by omega⟩ ≤ lam k :=
            hlam_mono (show (⟨r, by omega⟩ : Fin m) ≤ k by change r ≤ k.1; omega)
          have hcoef_nn : 0 ≤ (Nat.factorial m : ℝ) * davenportEnv m n *
              (lam k / lam ⟨r, by omega⟩) + 1 / 2 := by
            have h1 : 0 ≤ (Nat.factorial m : ℝ) * davenportEnv m n :=
              mul_nonneg hfac_m_pos.le (by linarith [davenportEnv_ge_one m n])
            have h2 : 0 ≤ lam k / lam ⟨r, by omega⟩ := div_nonneg (hlam_pos k).le (hlam_pos _).le
            linarith [mul_nonneg h1 h2]
          calc |(tr : ℝ)| * |B ⟨r, by omega⟩ j|
              ≤ ((Nat.factorial m : ℝ) * davenportEnv m n *
                  (lam k / lam ⟨r, by omega⟩) + 1 / 2) * lam ⟨r, by omega⟩ :=
                mul_le_mul htr_abs (hB_bd _ _) (abs_nonneg _) hcoef_nn
            _ = (Nat.factorial m : ℝ) * davenportEnv m n * lam k +
                  (1 / 2) * lam ⟨r, by omega⟩ := by
                have hne : lam ⟨r, by omega⟩ ≠ 0 := (hlam_pos _).ne'
                field_simp [hne]
            _ ≤ (Nat.factorial m : ℝ) * davenportEnv m n * lam k + (1 / 2) * lam k := by linarith
            _ = ((Nat.factorial m : ℝ) * davenportEnv m n + 1 / 2) * lam k := by ring
        calc |w j| = |w0 j - (tr : ℝ) * B ⟨r, by omega⟩ j| := rfl
          _ ≤ |w0 j| + |(tr : ℝ) * B ⟨r, by omega⟩ j| := abs_sub _ _
          _ ≤ davenportEnv m n * lam k +
                ((Nat.factorial m : ℝ) * davenportEnv m n + 1 / 2) * lam k :=
              add_le_add (hw0_bd j) hterm
          _ = davenportEnv m (n + 1) * lam k := by dsimp [davenportEnv]; ring
      -- Determinant condition for all `l` with `r ≤ l < k`
      have hdet_cond : ∀ (l : ℕ) (hl : l < k.1), r ≤ l →
          |(Matrix.of fun (a c : Fin (l + 1)) =>
              if a.1 < l then B ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ else w ⟨c.1, by omega⟩).det| ≤
            (1 / 2) * |leadDet (l + 1) (by omega)| := by
        intro l hl hrl
        let last : Fin (l + 1) := Fin.last l
        let Ml : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := Matrix.of fun a c =>
          if a.1 < l then B ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ else w ⟨c.1, by omega⟩
        let Ml0 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := Matrix.of fun a c =>
          if a.1 < l then B ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ else w0 ⟨c.1, by omega⟩
        have hupd : Ml = Ml0.updateRow last (fun c => w0 ⟨c.1, by omega⟩ - (tr : ℝ) * B ⟨r, by omega⟩ ⟨c.1, by omega⟩) := by
          ext a c
          by_cases ha : a = last
          · subst ha; simp [Ml, w, last, Matrix.updateRow_self]
          · have hlt : a.1 < l := by
              have : a.1 ≠ l := fun h => ha (Fin.ext h)
              omega
            simp [Ml, Ml0, Matrix.updateRow_ne ha, hlt]
        have hlin : Ml.det = Ml0.det - (tr : ℝ) *
            (Ml0.updateRow last (fun c => B ⟨r, by omega⟩ ⟨c.1, by omega⟩)).det := by
          rw [hupd]
          have hsub : (fun c : Fin (l + 1) => w0 ⟨c.1, by omega⟩ - (tr : ℝ) * B ⟨r, by omega⟩ ⟨c.1, by omega⟩) =
              (Ml0 last) + (-tr : ℝ) • (fun c : Fin (l + 1) => B ⟨r, by omega⟩ ⟨c.1, by omega⟩) := by
            ext c; simp [Ml0, last, sub_eq_add_neg]
          rw [hsub, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
            Matrix.updateRow_eq_self]
          ring
        by_cases heq : l = r
        · subst heq
          have hupd_eq : (Ml0.updateRow last (fun c => B ⟨r, by omega⟩ ⟨c.1, by omega⟩)).det =
              leadDet (r + 1) hr_le := by
            congr 1; ext a c
            by_cases ha : a = last
            · subst ha; simp [last, Matrix.updateRow_self]
            · have hlt : a.1 < r := by
                have : a.1 ≠ r := fun h => ha (Fin.ext h)
                omega
              simp [Ml0, Matrix.updateRow_ne ha, hlt]
          have hdet_eq : Ml.det = (u - (tr : ℝ)) * leadDet (r + 1) hr_le := by
            rw [hlin, hupd_eq]
            have : Ml0.det = M_r.det := rfl
            rw [this]
            dsimp [u]
            field_simp [hlead_ne (r + 1) hr_le]
          change |Ml.det| ≤ _
          rw [hdet_eq, abs_mul]
          exact mul_le_mul_of_nonneg_right hround (abs_nonneg _)
        · have hrl_lt : r < l := by omega
          have hdet0 : (Ml0.updateRow last (fun c => B ⟨r, by omega⟩ ⟨c.1, by omega⟩)).det = 0 := by
            apply Matrix.det_zero_of_row_eq (i := ⟨r, by omega⟩) (j := last)
            · intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
            · ext c
              have hne : (⟨r, by omega⟩ : Fin (l + 1)) ≠ last := fun h => by
                have := congrArg Fin.val h; dsimp [last] at this; omega
              rw [Matrix.updateRow_ne hne, Matrix.updateRow_self]
              simp [Ml0, hrl_lt]
          change |Ml.det| ≤ _
          rw [hlin, hdet0, mul_zero, sub_zero]
          exact hw0_det l hl (by omega)
      exact ⟨w, t, hw_eq, hdet_cond, hw_bd⟩
  -- Instantiate `hback` at `n = k.1`
  obtain ⟨w, t, hw_eq, hdet_all, hw_env⟩ := hback k.1 le_rfl
  refine ⟨t, ?_, ?_⟩
  · -- Upward induction on `j.1 < k.1` to prove `|w j| ≤ davenportRed m j.1 * lam j`
    have hw_red : ∀ (r : ℕ) (hr : r < k.1), |w ⟨r, by omega⟩| ≤ davenportRed m r * lam ⟨r, by omega⟩ := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih =>
        intro hr
        have hdet_r := hdet_all r hr (by omega)
        let Mr : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun a c =>
          if a.1 < r then B ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ else w ⟨c.1, by omega⟩
        have hexp : Mr.det = ∑ c : Fin (r + 1),
            (-1 : ℝ) ^ (r + c.1) * w ⟨c.1, by omega⟩ *
              (Mr.submatrix (Fin.last r).succAbove c.succAbove).det := by
          rw [Matrix.det_succ_row Mr (Fin.last r)]
          apply Finset.sum_congr rfl; intro c _
          have hlast_eq : Mr (Fin.last r) c = w ⟨c.1, by omega⟩ := by
            simp [Mr, Fin.last]
          rw [hlast_eq]
          rfl
        have hlast_term : (Mr.submatrix (Fin.last r).succAbove (Fin.last r).succAbove).det =
            leadDet r (by omega) := by
          congr 1; ext a c
          simp [Mr, Fin.succAbove_last, a.2]
        have hsplit : ∑ c : Fin (r + 1),
            (-1 : ℝ) ^ (r + c.1) * w ⟨c.1, by omega⟩ *
              (Mr.submatrix (Fin.last r).succAbove c.succAbove).det =
            (-1 : ℝ) ^ (r + r) * w ⟨r, by omega⟩ * leadDet r (by omega) +
              ∑ c : Fin r, (-1 : ℝ) ^ (r + c.1) * w ⟨c.1, by omega⟩ *
                (Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det := by
          rw [Fin.sum_univ_castSucc, hlast_term, add_comm]
          rfl
        have hisol : |w ⟨r, by omega⟩| * |leadDet r (by omega)| ≤
            |Mr.det| + ∑ c : Fin r, |w ⟨c.1, by omega⟩| *
              |(Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det| := by
          have heq : (-1 : ℝ) ^ (r + r) * w ⟨r, by omega⟩ * leadDet r (by omega) =
              Mr.det - ∑ c : Fin r, (-1 : ℝ) ^ (r + c.1) * w ⟨c.1, by omega⟩ *
                (Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det := by
            linarith [hexp, hsplit]
          have hsign : |(-1 : ℝ) ^ (r + r)| = 1 := by
            rw [abs_pow, abs_neg, abs_one, one_pow]
          calc |w ⟨r, by omega⟩| * |leadDet r (by omega)|
              = |(-1 : ℝ) ^ (r + r) * w ⟨r, by omega⟩ * leadDet r (by omega)| := by
                rw [abs_mul, abs_mul, hsign, one_mul]
            _ = |Mr.det - ∑ c : Fin r, (-1 : ℝ) ^ (r + c.1) * w ⟨c.1, by omega⟩ *
                  (Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det| := by rw [heq]
            _ ≤ |Mr.det| + |∑ c : Fin r, (-1 : ℝ) ^ (r + c.1) * w ⟨c.1, by omega⟩ *
                  (Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det| := abs_sub _ _
            _ ≤ |Mr.det| + ∑ c : Fin r, |(-1 : ℝ) ^ (r + c.1) * w ⟨c.1, by omega⟩ *
                  (Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det| :=
                add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
            _ = |Mr.det| + ∑ c : Fin r, |w ⟨c.1, by omega⟩| *
                  |(Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det| := by
                congr 1; apply Finset.sum_congr rfl; intro c _
                rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hMr_up : |Mr.det| ≤ (1 / 2) * ((Nat.factorial (r + 1) : ℝ) *
            ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩)) := by
          have h1 := abs_det_le_factorial_mul_prod
            (B.submatrix (fun a : Fin (r + 1) => ⟨a.1, by omega⟩)
              (fun j : Fin (r + 1) => ⟨j.1, by omega⟩))
            (fun a : Fin (r + 1) => lam ⟨a.1, by omega⟩)
            (fun a => (hlam_pos _).le)
            (fun a j => hB_bd _ _)
          have hprod : ∏ a : Fin (r + 1), lam ⟨a.1, by omega⟩ =
              (∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩ := by
            rw [Fin.prod_univ_castSucc]; congr 1
          rw [hprod] at h1
          exact hdet_r.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
        have hsum_up : ∑ c : Fin r, |w ⟨c.1, by omega⟩| *
              |(Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det| ≤
            (∑ c : Fin r, davenportRed m c.1) * ((Nat.factorial (r + 1) : ℝ) *
              ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum; intro c _
          have hc_w := ih c.1 c.2 (by omega)
          have hmin_c : |(Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det| ≤
              (Nat.factorial r : ℝ) * ∏ a : Fin r, lam ⟨a.1, by omega⟩ :=
            abs_det_le_factorial_mul_prod _ (fun a : Fin r => lam ⟨a.1, by omega⟩)
              (fun a => (hlam_pos _).le)
              (fun a j => by simp [Mr, Fin.succAbove_last, a.2]; exact hB_bd _ _)
          have hlam_le : lam ⟨c.1, by omega⟩ ≤ lam ⟨r, by omega⟩ :=
            hlam_mono (show (⟨c.1, by omega⟩ : Fin m) ≤ ⟨r, by omega⟩ by change c.1 ≤ r; omega)
          have hfac_le : (Nat.factorial r : ℝ) ≤ (Nat.factorial (r + 1) : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ r)
          calc |w ⟨c.1, by omega⟩| *
                  |(Mr.submatrix (Fin.last r).succAbove c.castSucc.succAbove).det|
              ≤ (davenportRed m c.1 * lam ⟨c.1, by omega⟩) *
                  ((Nat.factorial r : ℝ) * ∏ a : Fin r, lam ⟨a.1, by omega⟩) :=
                mul_le_mul hc_w hmin_c (abs_nonneg _)
                  (mul_nonneg (davenportRed_pos m c.1).le (hlam_pos _).le)
            _ ≤ (davenportRed m c.1 * lam ⟨r, by omega⟩) *
                  ((Nat.factorial (r + 1) : ℝ) * ∏ a : Fin r, lam ⟨a.1, by omega⟩) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left hlam_le (davenportRed_pos m c.1).le)
                  (mul_le_mul_of_nonneg_right hfac_le (Finset.prod_nonneg fun a _ => (hlam_pos _).le))
                  (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun a _ => (hlam_pos _).le))
                  (mul_nonneg (davenportRed_pos m c.1).le (hlam_pos _).le)
            _ = davenportRed m c.1 * ((Nat.factorial (r + 1) : ℝ) *
                  ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩)) := by ring
        have hcomb : |w ⟨r, by omega⟩| * |leadDet r (by omega)| ≤
            (1 / 2 + ∑ c : Fin r, davenportRed m c.1) * ((Nat.factorial (r + 1) : ℝ) *
              ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩)) := by
          linarith [hisol, hMr_up, hsum_up]
        have hlo_r := hminor r (by omega)
        have hprod_pos : 0 < ∏ a : Fin r, lam ⟨a.1, by omega⟩ :=
          Finset.prod_pos fun a _ => hlam_pos _
        have hfac_r_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
        have hmul_lo : |w ⟨r, by omega⟩| * (((Nat.factorial r : ℝ) / (Nat.factorial m : ℝ)) *
            ∏ a : Fin r, lam ⟨a.1, by omega⟩) ≤
            (1 / 2 + ∑ c : Fin r, davenportRed m c.1) * ((Nat.factorial (r + 1) : ℝ) *
              ((∏ a : Fin r, lam ⟨a.1, by omega⟩) * lam ⟨r, by omega⟩)) :=
          (mul_le_mul_of_nonneg_left hlo_r (abs_nonneg _)).trans hcomb
        cases r with
        | zero =>
          have hdet0 : |leadDet 0 (by omega)| = 1 := by simp [leadDet]
          rw [hdet0, mul_one] at hisol
          have hsum0 : (∑ c : Fin 0,
              |w ⟨c.1, by omega⟩| *
                |(Mr.submatrix (Fin.last 0).succAbove c.castSucc.succAbove).det|) = 0 := by simp
          rw [hsum0, add_zero] at hisol
          have h1 := hdet_all 0 hr (by omega)
          have hM0 : |(Matrix.of fun (a c : Fin 1) =>
              if a.1 < 0 then B ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ else w ⟨c.1, by omega⟩).det| =
              |w ⟨0, by omega⟩| := by
            simp [Matrix.det_unique]
          have hL0 : |leadDet 1 (by omega)| = |B ⟨0, by omega⟩ ⟨0, by omega⟩| := by
            simp [leadDet, Matrix.det_unique]
          rw [hM0, hL0] at h1
          simp only [davenportRed]
          exact h1.trans (mul_le_mul_of_nonneg_left (hB_bd _ _) (by norm_num))
        | succ r' =>
          have hdiv_pos : 0 < ((Nat.factorial (r' + 1) : ℝ) / (Nat.factorial m : ℝ)) *
              ∏ a : Fin (r' + 1), lam ⟨a.1, by omega⟩ :=
            mul_pos (div_pos hfac_r_pos hfac_m_pos) hprod_pos
          have hdiv := (le_div_iff₀ hdiv_pos).mpr hmul_lo
          refine hdiv.trans_eq ?_
          simp only [davenportRed]
          rw [Nat.factorial_succ (r' + 1), Nat.cast_mul]
          field_simp [hfac_r_pos.ne', hfac_m_pos.ne', hprod_pos.ne']
    intro j hj
    have := hw_red j.1 hj
    simpa [hw_eq j] using this
  · intro j
    simpa [hw_eq j] using hw_env j

/-- **Davenport's Lemma (Exact Version, Schmidt 1980, Ch. IV, Lemma 8A, p. 114)**:
Given `m ≥ 1`, invertible `M : Matrix (Fin m) (Fin m) ℝ`, positive `A : Fin m → ℝ`,
and positive `ρ : Fin m → ℝ` satisfying:
- `∏ i, ρ i = 1`,
- `ρ` antitone (`ρ_0 ≥ ρ_1 ≥ ... ≥ ρ_{m-1}`),
- `fun k => ρ k * succMin M A k` monotone (`ρ_0 λ_0 ≤ ... ≤ ρ_{m-1} λ_{m-1}`),

there exists a permutation `π : Equiv.Perm (Fin m)` such that for the rescaled bounds
`A' i = A i / ρ (π.symm i)` (which preserve `∏ A' i = ∏ A i`):
1. `∀ k, succMin M A' k ≤ davenportConst m * (ρ k * succMin M A k)`,
2. `∀ k, ρ k * succMin M A k ≤ m! * (davenportConst m) ^ (m - 1) * succMin M A' k`. -/
theorem davenport_lemma_exact {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    (ρ : Fin m → ℝ) (hρ : ∀ k, 0 < ρ k) (hρ_prod : ∏ k : Fin m, ρ k = 1)
    (hρ_anti : Antitone ρ)
    (hρlam_mono : Monotone fun k => ρ k * succMin M A k) :
    ∃ π : Equiv.Perm (Fin m),
      let A' : Fin m → ℝ := fun i => A i / ρ (π.symm i)
      (∀ i, 0 < A' i) ∧
      (∏ i : Fin m, A' i = ∏ i : Fin m, A i) ∧
      (∀ k : Fin m, succMin M A' k ≤ davenportConst m * (ρ k * succMin M A k)) ∧
      (∀ k : Fin m, ρ k * succMin M A k ≤
        (Nat.factorial m : ℝ) * (davenportConst m) ^ (m - 1) * succMin M A' k) := by
  let lam : Fin m → ℝ := succMin M A
  have hlam_pos : ∀ k, 0 < lam k := succMin_pos hdet hA
  have hlam_mono : Monotone lam := fun _ _ hab => succMin_monotone hdet hA hab
  obtain ⟨z, hz_li, hz_bd⟩ := exists_succMin_basis hdet hA
  -- Normalized matrix `B0 r i = (M *ᵥ z r) i / A i`
  let B0 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r i => (M.mulVec (intVecToReal (z r))) i / A i
  have hB0_bd : ∀ r i, |B0 r i| ≤ lam r := fun r i => by
    dsimp [B0]; rw [abs_div, abs_of_pos (hA i)]
    exact (div_le_iff₀ (hA i)).mpr (hz_bd r i)
  -- Determinant lower bound `|B0.det| ≥ ∏ r, lam r`
  have hB0_det_ge : ∏ r : Fin m, lam r ≤ |B0.det| := by
    let Z : Matrix (Fin m) (Fin m) ℤ := fun i j => z j i
    let ZR : Matrix (Fin m) (Fin m) ℝ := fun i j => intVecToReal (z j) i
    have hZR_det_ge : (1 : ℝ) ≤ |ZR.det| := by
      have hmap : ZR = (Int.castRingHom ℝ).mapMatrix Z := by ext i j; rfl
      rw [hmap, ← RingHom.map_det]
      have hZ_ne : Z.det ≠ 0 := by
        intro h0
        have hZR0 : ZR.det = 0 := by rw [hmap, ← RingHom.map_det, h0, map_zero]
        obtain ⟨g, hg_ne, hZg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hZR0
        have hsum : ∑ j : Fin m, g j • intVecToReal (z j) = 0 := by
          ext i
          have := congrFun hZg i
          simpa [ZR, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            mul_comm] using this
        exact hg_ne (funext (Fintype.linearIndependent_iff.mp hz_li g hsum))
      have h1 : (1 : ℤ) ≤ |Z.det| := Int.one_le_abs hZ_ne
      simpa [Int.coe_castRingHom] using (Int.cast_le (R := ℝ).mpr h1)
    -- `B0 = (M * ZR)ᵀ * diagonal A⁻¹`
    have hB0_eq' : B0 = (M * ZR)ᵀ * Matrix.diagonal fun i => (A i)⁻¹ := by
      ext r i
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mul_apply]
      simp [B0, ZR, Matrix.mulVec, dotProduct, div_eq_mul_inv]
    have hB0_det : |B0.det| = |M.det| * |ZR.det| / ∏ i : Fin m, A i := by
      rw [hB0_eq', Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal,
        abs_mul, abs_mul, Finset.abs_prod]
      have hAabs : ∏ i : Fin m, |(A i)⁻¹| = (∏ i : Fin m, A i)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun i _ => abs_of_pos (inv_pos.mpr (hA i))
      rw [hAabs, div_eq_mul_inv]
    have hmink := minkowski_second_theorem_parallelepiped hm M hdet A hA
    have hAprod_pos : 0 < ∏ i : Fin m, A i := Finset.prod_pos fun i _ => hA i
    rw [hB0_det]
    calc ∏ r : Fin m, lam r
        ≤ |M.det| / ∏ i : Fin m, A i := (le_div_iff₀ hAprod_pos).mpr hmink
      _ ≤ (|M.det| * |ZR.det|) / ∏ i : Fin m, A i := by
          apply div_le_div_of_nonneg_right _ hAprod_pos.le
          calc |M.det| = |M.det| * 1 := (mul_one _).symm
            _ ≤ |M.det| * |ZR.det| := mul_le_mul_of_nonneg_left hZR_det_ge (abs_nonneg _)
  -- Apply `exists_minor_perm` to `B0`
  obtain ⟨π, hπ⟩ := exists_minor_perm B0 lam hlam_pos hB0_bd
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r j => B0 r (π j)
  have hB_bd : ∀ r j, |B r j| ≤ lam r := fun r j => hB0_bd r (π j)
  have hminor : ∀ (l : ℕ) (hl : l ≤ m),
      ((Nat.factorial l : ℝ) / (Nat.factorial m : ℝ)) * (∏ r : Fin l, lam ⟨r.1, by omega⟩) ≤
        |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => ⟨j.1, by omega⟩)).det| := by
    intro l hl
    have h1 := hπ l hl
    have hprod_split : (∏ r : Fin m, lam r) =
        (∏ r : Fin l, lam ⟨r.1, by omega⟩) * (∏ r : Fin (m - l), lam ⟨l + r.1, by omega⟩) := by
      have hlen : l + (m - l) = m := by omega
      let e : Fin (l + (m - l)) ≃ Fin m := finCongr hlen
      rw [← Equiv.prod_comp e, Fin.prod_univ_add]
      rfl
    have hfac_l_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    have hfac_m_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have htail_pos : 0 < ∏ r : Fin (m - l), lam ⟨l + r.1, by omega⟩ :=
      Finset.prod_pos fun r _ => hlam_pos _
    have h2 : (∏ r : Fin l, lam ⟨r.1, by omega⟩) * (∏ r : Fin (m - l), lam ⟨l + r.1, by omega⟩) ≤
        (((Nat.factorial m : ℝ) / (Nat.factorial l : ℝ)) *
          |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => ⟨j.1, by omega⟩)).det|) *
          (∏ r : Fin (m - l), lam ⟨l + r.1, by omega⟩) := by
      rw [← hprod_split]
      have hsub : B0.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => π ⟨j.1, by omega⟩) =
          B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => ⟨j.1, by omega⟩) := rfl
      rw [hsub] at h1
      exact hB0_det_ge.trans (h1.trans_eq (by ring))
    have h3 : (∏ r : Fin l, lam ⟨r.1, by omega⟩) ≤
        ((Nat.factorial m : ℝ) / (Nat.factorial l : ℝ)) *
          |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => ⟨j.1, by omega⟩)).det| :=
      le_of_mul_le_mul_right h2 htail_pos
    have h4 := mul_le_mul_of_nonneg_left h3 (div_pos hfac_l_pos hfac_m_pos).le
    calc ((Nat.factorial l : ℝ) / (Nat.factorial m : ℝ)) * (∏ r : Fin l, lam ⟨r.1, by omega⟩)
        ≤ ((Nat.factorial l : ℝ) / (Nat.factorial m : ℝ)) *
            (((Nat.factorial m : ℝ) / (Nat.factorial l : ℝ)) *
              |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => ⟨j.1, by omega⟩)).det|) := h4
      _ = |(B.submatrix (fun r : Fin l => ⟨r.1, by omega⟩) (fun j : Fin l => ⟨j.1, by omega⟩)).det| := by
          field_simp [hfac_l_pos.ne', hfac_m_pos.ne']
  -- Build the reduced integer vectors `y k = z k - ∑_{l < k} t k l * z l`
  choose t ht_red ht_env using fun k : Fin m => davenport_reduce_row B lam hlam_pos hlam_mono hB_bd hminor k
  let y : Fin m → (Fin m → ℤ) := fun k => z k - ∑ l : Fin k.1, t k l • z ⟨l.1, by omega⟩
  -- Define `A' i = A i / ρ (π.symm i)`
  let A' : Fin m → ℝ := fun i => A i / ρ (π.symm i)
  have hA'_pos : ∀ i, 0 < A' i := fun i => div_pos (hA i) (hρ (π.symm i))
  have hA'_prod : ∏ i : Fin m, A' i = ∏ i : Fin m, A i := by
    dsimp [A']; rw [Finset.prod_div_distrib, Equiv.prod_comp π.symm ρ, hρ_prod, div_one]
  -- Upper bound on `succMin M A' k`
  have hupper : ∀ k : Fin m, succMin M A' k ≤ davenportConst m * (ρ k * lam k) := by
    intro k
    let v : Fin (k.1 + 1) → (Fin m → ℤ) := fun a => y ⟨a.1, by omega⟩
    have hv_li : LinearIndependent ℝ (fun a => intVecToReal (v a)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hconv : ∀ (a : Fin (k.1 + 1)),
          intVecToReal (v a) = intVecToReal (z ⟨a.1, by omega⟩) -
            ∑ l : Fin a.1, (t ⟨a.1, by omega⟩ l : ℝ) • intVecToReal (z ⟨l.1, by omega⟩) := by
        intro a; ext i; simp [v, y, intVecToReal, Finset.sum_apply, Pi.smul_apply]
      have hzero : ∀ (n : ℕ) (hn : n ≤ k.1), c ⟨k.1 - n, by omega⟩ = 0 := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro hn
          let a0 : Fin m := ⟨k.1 - n, by omega⟩
          let coeff : Fin m → ℝ := fun r =>
            (if hr : r.1 ≤ k.1 then c ⟨r.1, by omega⟩ else 0) -
              ∑ a : Fin (k.1 + 1), if hr2 : r.1 < a.1 then
                c a * (t ⟨a.1, by omega⟩ ⟨r.1, hr2⟩ : ℝ) else 0
          have hsum_z : ∑ r : Fin m, coeff r • intVecToReal (z r) = 0 := by
            rw [← hc]
            have hstep : ∑ a : Fin (k.1 + 1), c a • intVecToReal (v a) =
                (∑ a : Fin (k.1 + 1), c a • intVecToReal (z ⟨a.1, by omega⟩)) -
                  ∑ a : Fin (k.1 + 1), ∑ l : Fin a.1,
                    (c a * (t ⟨a.1, by omega⟩ l : ℝ)) • intVecToReal (z ⟨l.1, by omega⟩) := by
              simp_rw [hconv, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
            rw [hstep]
            have h1 : ∑ r : Fin m, (if hr : r.1 ≤ k.1 then c ⟨r.1, by omega⟩ else 0) • intVecToReal (z r) =
                ∑ a : Fin (k.1 + 1), c a • intVecToReal (z ⟨a.1, by omega⟩) := by
              rw [show (∑ r : Fin m, (if hr : r.1 ≤ k.1 then c ⟨r.1, by omega⟩ else 0) • intVecToReal (z r)) =
                  ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.1 ≤ k.1),
                    (if hr : r.1 ≤ k.1 then c ⟨r.1, by omega⟩ else 0) • intVecToReal (z r) by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl; intro r _
                by_cases hr : r.1 ≤ k.1
                · simp [hr]
                · simp [hr]]
              symm
              refine Finset.sum_bij (fun a _ => (⟨a.1, by omega⟩ : Fin m))
                (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ a.2⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun r hr =>
                  have hrle : r.1 ≤ k.1 := (Finset.mem_filter.mp hr).2
                  ⟨⟨r.1, Nat.lt_succ_of_le hrle⟩, Finset.mem_univ _, rfl⟩)
                (fun a _ => by
                  have hle : a.1 ≤ k.1 := Nat.le_of_lt_succ a.2
                  simp [hle])
            have h2 : ∑ r : Fin m, (∑ a : Fin (k.1 + 1), if hr2 : r.1 < a.1 then
                  c a * (t ⟨a.1, by omega⟩ ⟨r.1, hr2⟩ : ℝ) else 0) • intVecToReal (z r) =
                ∑ a : Fin (k.1 + 1), ∑ l : Fin a.1,
                  (c a * (t ⟨a.1, by omega⟩ l : ℝ)) • intVecToReal (z ⟨l.1, by omega⟩) := by
              simp_rw [Finset.sum_smul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              rw [show (∑ r : Fin m, (if hr2 : r.1 < a.1 then
                    c a * (t ⟨a.1, by omega⟩ ⟨r.1, hr2⟩ : ℝ) else 0) • intVecToReal (z r)) =
                  ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < a.1),
                    (if hr2 : r.1 < a.1 then
                      c a * (t ⟨a.1, by omega⟩ ⟨r.1, hr2⟩ : ℝ) else 0) • intVecToReal (z r) by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl; intro r _
                by_cases hr2 : r.1 < a.1
                · simp [hr2]
                · simp [hr2]]
              symm
              refine Finset.sum_bij (fun l _ => (⟨l.1, by omega⟩ : Fin m))
                (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun r hr =>
                  have hrlt : r.1 < a.1 := (Finset.mem_filter.mp hr).2
                  ⟨⟨r.1, hrlt⟩, Finset.mem_univ _, rfl⟩)
                (fun l _ => by simp [l.2])
            simp_rw [coeff, sub_smul, Finset.sum_sub_distrib, h1, h2]
          have hcoeff0 := Fintype.linearIndependent_iff.mp hz_li coeff hsum_z a0
          have htail0 : (∑ a : Fin (k.1 + 1), if hr2 : a0.1 < a.1 then
              c a * (t ⟨a.1, by omega⟩ ⟨a0.1, hr2⟩ : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro a _
            split_ifs with hr2
            · have hca : c a = 0 := by
                have := ih (k.1 - a.1) (by dsimp [a0] at hr2; omega) (by omega)
                convert this using 2; ext; dsimp; omega
              rw [hca, zero_mul]
            · rfl
          have ha0_le : a0.1 ≤ k.1 := by dsimp [a0]; omega
          have hfinal : c ⟨a0.1, by omega⟩ = 0 := by
            simp [coeff, htail0] at hcoeff0
            exact hcoeff0 ha0_le
          simpa [a0] using hfinal
      intro a
      have := hzero (k.1 - a.1) (by omega)
      convert this using 2; ext; dsimp; omega
    have hlam'_pos : 0 < davenportConst m * (ρ k * lam k) :=
      mul_pos (by linarith [davenportConst_ge_one m]) (mul_pos (hρ k) (hlam_pos k))
    refine csInf_le ⟨0, fun _ ht => ht.1.le⟩ ⟨hlam'_pos, v, hv_li, fun a i => ?_⟩
    let j : Fin m := π.symm i
    have hπj : π j = i := π.apply_symm_apply i
    let ka : Fin m := ⟨a.1, by omega⟩
    have hmul_eq : (M.mulVec (intVecToReal (v a))) i / A i =
        B ka j - ∑ l : Fin ka.1, (t ka l : ℝ) * B ⟨l.1, by omega⟩ j := by
      have hvec : intVecToReal (v a) = intVecToReal (z ka) -
          ∑ l : Fin ka.1, (t ka l : ℝ) • intVecToReal (z ⟨l.1, by omega⟩) := by
        ext r; simp [v, y, ka, intVecToReal, Finset.sum_apply, Pi.smul_apply]
      rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sub_div, Finset.sum_div, mul_div_assoc]
      simp [B, B0, hπj]
    have hA'_eq : A' i = A i / ρ j := rfl
    rw [hA'_eq]
    have hrho_div : |(M.mulVec (intVecToReal (v a))) i| ≤
        davenportConst m * (ρ k * lam k) * (A i / ρ j) ↔
        ρ j * |(M.mulVec (intVecToReal (v a))) i / A i| ≤ davenportConst m * (ρ k * lam k) := by
      rw [abs_div, abs_of_pos (hA i)]
      have hAj : 0 < A i := hA i
      have hρj : 0 < ρ j := hρ j
      constructor
      · intro h
        calc ρ j * (|(M.mulVec (intVecToReal (v a))) i| / A i)
            = |(M.mulVec (intVecToReal (v a))) i| * ρ j / A i := by ring
          _ ≤ (davenportConst m * (ρ k * lam k) * (A i / ρ j)) * ρ j / A i := by gcongr
          _ = davenportConst m * (ρ k * lam k) := by field_simp [hAj.ne', hρj.ne']
      · intro h
        calc |(M.mulVec (intVecToReal (v a))) i|
            = (ρ j * (|(M.mulVec (intVecToReal (v a))) i| / A i)) * (A i / ρ j) := by
              field_simp [hAj.ne', hρj.ne']
          _ ≤ (davenportConst m * (ρ k * lam k)) * (A i / ρ j) :=
              mul_le_mul_of_nonneg_right h (div_pos hAj hρj).le
    rw [hrho_div, hmul_eq]
    by_cases hjk : j.1 < ka.1
    · calc ρ j * |B ka j - ∑ l : Fin ka.1, (t ka l : ℝ) * B ⟨l.1, by omega⟩ j|
          ≤ ρ j * (davenportRed m j.1 * lam j) :=
            mul_le_mul_of_nonneg_left (ht_red ka j hjk) (hρ j).le
        _ = davenportRed m j.1 * (ρ j * lam j) := by ring
        _ ≤ davenportConst m * (ρ k * lam k) :=
            mul_le_mul
              ((davenportRed_mono m j.2.le).trans (le_max_right _ _))
              (hρlam_mono (show j ≤ k by change j.1 ≤ k.1; dsimp [ka] at hjk; omega))
              (mul_nonneg (hρ j).le (hlam_pos j).le)
              (by linarith [davenportConst_ge_one m])
    · have hρ_le : ρ j ≤ ρ ka := hρ_anti (show ka ≤ j by change ka.1 ≤ j.1; exact Nat.le_of_not_lt hjk)
      have hka_le : ka ≤ k := show a.1 ≤ k.1 by omega
      calc ρ j * |B ka j - ∑ l : Fin ka.1, (t ka l : ℝ) * B ⟨l.1, by omega⟩ j|
          ≤ ρ j * (davenportEnv m ka.1 * lam ka) :=
            mul_le_mul_of_nonneg_left (ht_env ka j) (hρ j).le
        _ = davenportEnv m ka.1 * (ρ j * lam ka) := by ring
        _ ≤ davenportEnv m ka.1 * (ρ ka * lam ka) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ_le (hlam_pos ka).le)
              (by linarith [davenportEnv_ge_one m ka.1])
        _ ≤ davenportConst m * (ρ k * lam k) :=
            mul_le_mul
              ((davenportEnv_mono m ka.2.le).trans (le_max_left _ _))
              (hρlam_mono hka_le)
              (mul_nonneg (hρ ka).le (hlam_pos ka).le)
              (by linarith [davenportConst_ge_one m])
  -- Lower bound from `minkowski_second_lower_bound` + `minkowski_second_theorem_parallelepiped`
  have hlower : ∀ k : Fin m, ρ k * lam k ≤
      (Nat.factorial m : ℝ) * (davenportConst m) ^ (m - 1) * succMin M A' k := by
    intro k
    have hlow := minkowski_second_lower_bound M hdet A' hA'_pos
    rw [hA'_prod] at hlow
    have hmink := minkowski_second_theorem_parallelepiped hm M hdet A hA
    have hlam'_pos : ∀ j, 0 < succMin M A' j := succMin_pos hdet hA'_pos
    have hprod_erase : ∏ j ∈ Finset.univ.erase k, succMin M A' j ≤
        (davenportConst m) ^ (m - 1) * ∏ j ∈ Finset.univ.erase k, (ρ j * lam j) := by
      calc ∏ j ∈ Finset.univ.erase k, succMin M A' j
          ≤ ∏ j ∈ Finset.univ.erase k, (davenportConst m * (ρ j * lam j)) := by
            have hgen : ∀ s : Finset (Fin m),
                ∏ j ∈ s, succMin M A' j ≤ ∏ j ∈ s, (davenportConst m * (ρ j * lam j)) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert j s hj ih =>
                rw [Finset.prod_insert hj, Finset.prod_insert hj]
                exact mul_le_mul (hupper j) ih
                  (Finset.prod_nonneg fun x _ => (hlam'_pos x).le)
                  (mul_nonneg (by linarith [davenportConst_ge_one m]) (mul_nonneg (hρ j).le (hlam_pos j).le))
            exact hgen (Finset.univ.erase k)
        _ = (∏ _j ∈ Finset.univ.erase k, davenportConst m) *
              ∏ j ∈ Finset.univ.erase k, (ρ j * lam j) := Finset.prod_mul_distrib
        _ = (davenportConst m) ^ (m - 1) * ∏ j ∈ Finset.univ.erase k, (ρ j * lam j) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin]
    have hprod_ρlam : ∏ j : Fin m, (ρ j * lam j) = ∏ j : Fin m, lam j := by
      rw [Finset.prod_mul_distrib, hρ_prod, one_mul]
    have hsplit_ρlam := Finset.mul_prod_erase Finset.univ (fun j => ρ j * lam j) (Finset.mem_univ k)
    have hsplit' := Finset.mul_prod_erase Finset.univ (fun j => succMin M A' j) (Finset.mem_univ k)
    have hAprod_pos : 0 < ∏ i : Fin m, A i := Finset.prod_pos fun i _ => hA i
    have hchain : (∏ j : Fin m, lam j) * (∏ i : Fin m, A i) ≤
        (Nat.factorial m : ℝ) * (davenportConst m) ^ (m - 1) * succMin M A' k *
          (∏ j ∈ Finset.univ.erase k, (ρ j * lam j)) * (∏ i : Fin m, A i) := by
      calc (∏ j : Fin m, lam j) * (∏ i : Fin m, A i)
          ≤ |M.det| := hmink
        _ ≤ (Nat.factorial m : ℝ) * (∏ j : Fin m, succMin M A' j) * (∏ i : Fin m, A i) := hlow
        _ = (Nat.factorial m : ℝ) * (succMin M A' k * ∏ j ∈ Finset.univ.erase k, succMin M A' j) *
              (∏ i : Fin m, A i) := by rw [← hsplit']
        _ ≤ (Nat.factorial m : ℝ) *
              (succMin M A' k * ((davenportConst m) ^ (m - 1) *
                ∏ j ∈ Finset.univ.erase k, (ρ j * lam j))) * (∏ i : Fin m, A i) := by
            have := hlam'_pos k
            gcongr
        _ = (Nat.factorial m : ℝ) * (davenportConst m) ^ (m - 1) * succMin M A' k *
              (∏ j ∈ Finset.univ.erase k, (ρ j * lam j)) * (∏ i : Fin m, A i) := by ring
    have hcancel_A := le_of_mul_le_mul_right hchain hAprod_pos
    rw [← hprod_ρlam, ← hsplit_ρlam] at hcancel_A
    have herase_pos : 0 < ∏ j ∈ Finset.univ.erase k, (ρ j * lam j) :=
      Finset.prod_pos fun j _ => mul_pos (hρ j) (hlam_pos j)
    have hfinal : ρ k * lam k * (∏ j ∈ Finset.univ.erase k, (ρ j * lam j)) ≤
        ((Nat.factorial m : ℝ) * (davenportConst m) ^ (m - 1) * succMin M A' k) *
          (∏ j ∈ Finset.univ.erase k, (ρ j * lam j)) := by linarith
    exact le_of_mul_le_mul_right hfinal herase_pos
  exact ⟨π, hA'_pos, hA'_prod, hupper, hlower⟩

/-! ### 3. Compound-Body Penultimate-Minimum Descent Bridges -/

/-- For `m = n + 1 ≥ 2`, `|M.det| = 1`, `∏ A = 1`, if the first `n = m - 1` successive minima
of `(M, A)` satisfy `∏_{k < n} succMin M A k ≤ Q ^ (-δ)`, then the first dual minimum satisfies
`succMin (dualMatrix M) A⁻¹ 0 ≤ n! * Q ^ (-δ)`. -/
theorem succMin_dual_first_min_le_of_prod_first_le {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (habs : |M.det| = 1)
    (A : Fin (n + 1) → ℝ) (hA : ∀ i, 0 < A i) (hAprod : ∏ i : Fin (n + 1), A i = 1)
    {Q δ : ℝ}
    (hprod : ∏ k : Fin n, succMin M A ⟨k.1, Nat.lt_succ_of_lt k.2⟩ ≤ Q ^ (-δ)) :
    succMin (dualMatrix M) (fun i => (A i)⁻¹) 0 ≤
      (Nat.factorial n : ℝ) * Q ^ (-δ) := by
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have h1 := succMin_dual_le_compoundFirstMin M hdet A hA
  rw [habs, inv_one, hAprod, one_mul, one_mul] at h1
  have h2 := compound_first_min_upper_bound (Nat.le_succ n) M hdet A hA
  calc succMin (dualMatrix M) (fun i => (A i)⁻¹) 0
      ≤ compoundFirstMin (p := n) M A := h1
    _ ≤ (Nat.factorial n : ℝ) * ∏ k : Fin n, succMin M A ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := h2
    _ ≤ (Nat.factorial n : ℝ) * Q ^ (-δ) :=
        mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)

/-- **Penultimate-minimum rescaling via Davenport's Lemma** (first reduction toward `h_norm_dual_ge3`):
If `m ≥ 3`, `|M.det| = 1`, `∏ A = 1`, and the successive minima `λ_k = succMin M A k` satisfy
`λ_0 ≤ ... ≤ λ_{m-2} ≤ Q ^ (-δ)` with `λ_0 = ... = λ_{m-2}` balanced (or `ρ_k = 1`),
there exist `m - 1` linearly independent integer vectors `u k` satisfying
`∀ k i, |(M *ᵥ u k) i| ≤ Q ^ (-δ) * A i`. -/
theorem exists_penultimate_vectors_of_succMin_le {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    {r : ℝ} (hpen : succMin M A ⟨m - 2, by omega⟩ ≤ r) :
    ∃ u : Fin (m - 1) → Fin m → ℤ,
      LinearIndependent ℚ (fun k j => (u k j : ℚ)) ∧
      ∀ k i, |(M.mulVec (intVecToReal (u k))) i| ≤ r * A i := by
  obtain ⟨v, hv_li, hv_bd⟩ := exists_succMin_basis hdet hA
  let u : Fin (m - 1) → Fin m → ℤ := fun k => v ⟨k.1, by omega⟩
  have hu_li_R : LinearIndependent ℝ (fun k : Fin (m - 1) => intVecToReal (u k)) :=
    hv_li.comp (fun k : Fin (m - 1) => (⟨k.1, by omega⟩ : Fin m))
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  have hu_li_Q : LinearIndependent ℚ (fun k : Fin (m - 1) => fun j : Fin m => (u k j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hcR : ∑ a : Fin (m - 1), (c a : ℝ) • intVecToReal (u a) = 0 := by
      ext j
      have hcj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj ⊢
      simpa [intVecToReal, Rat.smul_def] using congrArg (Rat.cast (K := ℝ)) hcj
    exact Rat.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hu_li_R (fun a => (c a : ℝ)) hcR k)
  refine ⟨u, hu_li_Q, fun k i => ?_⟩
  have hle : succMin M A ⟨k.1, by omega⟩ ≤ succMin M A ⟨m - 2, by omega⟩ :=
    succMin_monotone hdet hA (show (⟨k.1, by omega⟩ : Fin m) ≤ ⟨m - 2, by omega⟩ by
      change k.1 ≤ m - 2; omega)
  exact (hv_bd ⟨k.1, by omega⟩ i).trans (mul_le_mul_of_nonneg_right (hle.trans hpen) (hA i).le)

/-- **Davenport-balanced rescaling of `M` when `succMin M A 0 ≤ Q ^ (-δ)`**:
Combines `MinkowskiSecond.minkowski_second_theorem_parallelepiped`,
`PenultimateLowerBound.minkowski_second_lower_bound`, and `davenport_lemma_exact` to obtain
rescaled bounds `A'` (via a permutation `π`) whose successive minima are ALL bounded by
`davenportConst m` on the upper side and `m! * (davenportConst m)^(m-1)` on the lower side
relative to `ρ k * succMin M A k`. -/
theorem davenport_balanced_parallelepiped {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (habs : |M.det| = 1)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) (hAprod : ∏ i : Fin m, A i = 1)
    {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ_prod : ∏ k : Fin m, ρ k = 1)
    (hρ_anti : Antitone ρ)
    (hρlam_mono : Monotone fun k => ρ k * succMin M A k) :
    ∃ (π : Equiv.Perm (Fin m)),
      let A' : Fin m → ℝ := fun i => A i / ρ (π.symm i)
      (∀ i, 0 < A' i) ∧
      (∏ i : Fin m, A' i = 1) ∧
      (∀ k : Fin m, succMin M A' k ≤ davenportConst m * (ρ k * succMin M A k)) ∧
      (∀ k : Fin m, ρ k * succMin M A k ≤
        (Nat.factorial m : ℝ) * (davenportConst m) ^ (m - 1) * succMin M A' k) := by
  have hdet : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  obtain ⟨π, hA'_pos, hA'_prod, hup, hlo⟩ :=
    davenport_lemma_exact (by omega : 0 < m) M hdet A hA ρ hρ hρ_prod hρ_anti hρlam_mono
  rw [hAprod] at hA'_prod
  exact ⟨π, hA'_pos, hA'_prod, hup, hlo⟩

end ExactOrderAlgebraic.Schmidt
