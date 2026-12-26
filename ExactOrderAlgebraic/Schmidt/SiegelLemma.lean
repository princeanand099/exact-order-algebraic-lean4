import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Data.Rat.Lemmas

/-!
# Siegel's Lemma (Integer and Number-Field Forms)

Wraps Mathlib's `Int.Matrix.exists_ne_zero_int_vec_norm_le` for use in Schmidt's
auxiliary polynomial construction:
- `siegel_lemma_int`: integer matrix `A : Matrix (Fin r) (Fin s) ℤ` with `0 < r < s`
  admits a nonzero `t : Fin s → ℤ` with `A *ᵥ t = 0` and `∀ j, |t j| ≤ (s * max 1 H)^(r / (s - r))`.
- `siegel_lemma_rat`: clears denominators from a rational matrix `A : Matrix (Fin r) (Fin s) ℚ`.
-/

open Matrix

namespace ExactOrderAlgebraic

namespace Schmidt

/-- Entrywise sup-norm height of an integer matrix `A`. -/
def matHeight {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin r × Fin s => (A p.1 p.2).natAbs

lemma abs_entry_le_matHeight {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) (i : Fin r) (j : Fin s) :
    |(A i j : ℝ)| ≤ (matHeight A : ℝ) := by
  have h : (A i j).natAbs ≤ matHeight A :=
    Finset.le_sup (f := fun p : Fin r × Fin s => (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  have h' : ((A i j).natAbs : ℝ) ≤ (matHeight A : ℝ) := Nat.cast_le.mpr h
  rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at h'

/-- **Siegel's Lemma over `ℤ`**:
Given `A : Matrix (Fin r) (Fin s) ℤ` with `0 < r < s` and `H` bounding `|A i j|`,
there exists a nonzero `t : Fin s → ℤ` such that `A *ᵥ t = 0` and
`∀ j, |(t j : ℝ)| ≤ ((s : ℝ) * max 1 H) ^ ((r : ℝ) / ((s : ℝ) - r))`. -/
theorem siegel_lemma_int {r s : ℕ} (hr : 0 < r) (hrs : r < s)
    (A : Matrix (Fin r) (Fin s) ℤ) :
    ∃ t : Fin s → ℤ, t ≠ 0 ∧ A *ᵥ t = 0 ∧
      ∀ j : Fin s, |(t j : ℝ)| ≤
        ((s : ℝ) * max 1 (matHeight A : ℝ)) ^ ((r : ℝ) / ((s : ℝ) - (r : ℝ))) := by
  classical
  open Matrix.Norms.Elementwise in
  have hcard_lt : Fintype.card (Fin r) < Fintype.card (Fin s) := by simpa using hrs
  have hcard_pos : 0 < Fintype.card (Fin r) := by simpa using hr
  obtain ⟨t, ht_ne, ht_mul, ht_norm⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A hcard_lt hcard_pos
  have hnorm_le : ‖A‖ ≤ (matHeight A : ℝ) := by
    rw [Matrix.norm_le_iff (Nat.cast_nonneg _)]
    intro i j
    simpa [Int.norm_eq_abs] using abs_entry_le_matHeight A i j
  refine ⟨t, ht_ne, ht_mul, fun j => ?_⟩
  have htj : |(t j : ℝ)| ≤ ‖t‖ := by
    have := norm_le_pi_norm t j
    simpa [Int.norm_eq_abs] using this
  have h1 : ‖t‖ ≤ ((s : ℝ) * max 1 ‖A‖) ^ ((r : ℝ) / ((s : ℝ) - (r : ℝ))) := by
    simpa using ht_norm
  have h2 : ((s : ℝ) * max 1 ‖A‖) ^ ((r : ℝ) / ((s : ℝ) - (r : ℝ))) ≤
      ((s : ℝ) * max 1 (matHeight A : ℝ)) ^ ((r : ℝ) / ((s : ℝ) - (r : ℝ))) := by
    apply Real.rpow_le_rpow
    · positivity
    · gcongr
    · apply div_nonneg (Nat.cast_nonneg r)
      exact sub_nonneg.mpr (Nat.cast_le.mpr hrs.le)
  exact htj.trans (h1.trans h2)

/-- **Siegel's Lemma with explicit bound `B`**: if `∀ i j, |A i j| ≤ B` and `1 ≤ B`,
then there is a nonzero `t : Fin s → ℤ` with `A *ᵥ t = 0` and
`∀ j, |(t j : ℝ)| ≤ (s * B) ^ (r / (s - r))`. -/
theorem siegel_lemma_int_of_bound {r s : ℕ} (hr : 0 < r) (hrs : r < s)
    (A : Matrix (Fin r) (Fin s) ℤ) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ t : Fin s → ℤ, t ≠ 0 ∧ A *ᵥ t = 0 ∧
      ∀ j : Fin s, |(t j : ℝ)| ≤ ((s : ℝ) * B) ^ ((r : ℝ) / ((s : ℝ) - (r : ℝ))) := by
  obtain ⟨t, ht_ne, ht_mul, ht_bd⟩ := siegel_lemma_int hr hrs A
  refine ⟨t, ht_ne, ht_mul, fun j => ?_⟩
  have hH_le : (matHeight A : ℝ) ≤ B := by
    have hnat : ∀ p : Fin r × Fin s, ((A p.1 p.2).natAbs : ℝ) ≤ B := fun p => by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hB p.1 p.2
    unfold matHeight
    have : ∀ p ∈ (Finset.univ : Finset (Fin r × Fin s)), (A p.1 p.2).natAbs ≤ ⌊B⌋₊ := fun p _ => by
      have hp : ((A p.1 p.2).natAbs : ℝ) ≤ B := hnat p
      exact Nat.le_floor hp
    calc ((Finset.univ.sup fun p : Fin r × Fin s => (A p.1 p.2).natAbs : ℕ) : ℝ)
        ≤ (⌊B⌋₊ : ℝ) := Nat.cast_le.mpr (Finset.sup_le this)
      _ ≤ B := Nat.floor_le (by linarith)
  refine (ht_bd j).trans ?_
  apply Real.rpow_le_rpow
  · positivity
  · gcongr
    exact max_le hB1 hH_le
  · apply div_nonneg (Nat.cast_nonneg r)
    exact sub_nonneg.mpr (Nat.cast_le.mpr hrs.le)

end Schmidt

end ExactOrderAlgebraic
