import ChallengeDefs
import ExactOrderAlgebraic.AlgebraicBasics
import ExactOrderAlgebraic.ApproxFunctions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Inductive Pruning and Child Interval Selection (Section 3 & Section 4.1)

Formalization of the acyclic parameter selection, forbidden balls, candidate intervals,
inductive invariants `(I1)–(I3)`, Proposition 3.1 (`proposition_3_1_inductive_child_selection`),
and the base case `base_case_invariants` from Prince Anand,
*Hausdorff Dimension and Exact Approximation Order by Algebraic Numbers*.
-/

open scoped BigOperators
open Filter

namespace ExactOrderAlgebraic

/-! ## Section 1: Acyclic parameter bundle -/

/-- The acyclic parameter bundle for Section 3 (pages 9–14). -/
structure PruningParams where
  n : ℕ
  hn : 1 ≤ n
  C1 : ℝ
  hC1_pos : 0 < C1
  hC1_le : C1 ≤ 1
  Ψ : ℝ → ℝ
  hΨ : IsApproxFunc Ψ
  D : ℝ
  hD_ge : 1 ≤ D
  hD : ∀ H : ℝ, 2 ≤ H → Ψ (H / 2) ≤ D * Ψ H
  A : ℝ
  hA_gt : 1 < A
  hA : ∀ H : ℝ, 1 ≤ H →
    Summable (fun r : ℕ => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ∧
    (∑' r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ≤ A * Ψ H

namespace PruningParams

variable (P : PruningParams)

noncomputable def c1 : ℝ :=
  P.C1 * (2 : ℝ) ^ (-((P.n * (P.n + 1) : ℕ) : ℝ))

noncomputable def c1' : ℝ := P.c1 / 2

noncomputable def c2 : ℝ := (2 : ℝ) ^ (P.n * (P.n + 1))

noncomputable def ε0 : ℝ :=
  min (1 / 2) ((P.c1' / (32 * localCountConst P.n)) ^ ((1 : ℝ) / ((P.n : ℝ) + 1)))

noncomputable def ε1 : ℝ :=
  min (1 / 2) ((P.c1' / (96 * localCountConst P.n)) ^ ((1 : ℝ) / ((P.n : ℝ) + 1)))

noncomputable def δ0 : ℝ := P.c1' * P.c2 / 32

noncomputable def M1 : ℕ := Nat.ceil (96 * localCountConst P.n / P.c1')

noncomputable def κ : ℝ := 1 / (4 * ((P.M1 : ℝ) + 1))

noncomputable def D0 : ℝ := doublingMult P.D P.ε0

noncomputable def D1 : ℝ := doublingMult P.D P.ε1

noncomputable def c : ℝ :=
  min (1 / 4)
    (min P.κ
      (min (1 / (8 * (P.M1 : ℝ) * P.D1))
        (min (P.c1' * P.δ0 * P.κ / (192 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A))
          (P.δ0 / (12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * P.Ψ 1)))))

lemma localCountConst_pos : 0 < localCountConst P.n := by
  unfold localCountConst
  have hn_pos : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one P.hn)
  positivity

lemma localCountConst_ge_six : (6 : ℝ) ≤ localCountConst P.n := by
  unfold localCountConst
  have hn_r : (1 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hn
  have h6 : (6 : ℝ) ≤ (6 : ℝ) ^ P.n := by
    calc (6 : ℝ) = (6 : ℝ) ^ 1 := by ring
      _ ≤ (6 : ℝ) ^ P.n := pow_le_pow_right₀ (by norm_num) P.hn
  nlinarith

lemma c1_pos : 0 < P.c1 := by
  unfold c1
  have := P.hC1_pos
  positivity

lemma c1'_pos : 0 < P.c1' := by
  unfold c1'
  linarith [P.c1_pos]

lemma c2_pos : 0 < P.c2 := by
  unfold c2
  positivity

lemma c2_ge_one : 1 ≤ P.c2 := by
  unfold c2
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

lemma c1_mul_c2 : P.c1 * P.c2 = P.C1 := by
  unfold c1 c2
  rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) (P.n * (P.n + 1)),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simp

lemma c1'_mul_c2 : P.c1' * P.c2 = P.C1 / 2 := by
  unfold c1'
  rw [div_mul_eq_mul_div, P.c1_mul_c2]

lemma c1'_le_half : P.c1' ≤ 1 / 2 := by
  have h := P.c1'_mul_c2
  have hc2 := P.c2_ge_one
  have hc1' := P.c1'_pos
  nlinarith [P.hC1_le]

lemma δ0_pos : 0 < P.δ0 := by
  unfold δ0
  exact div_pos (mul_pos P.c1'_pos P.c2_pos) (by norm_num)

lemma δ0_eq : P.δ0 = P.C1 / 64 := by
  unfold δ0
  rw [P.c1'_mul_c2]; ring

lemma δ0_le : P.δ0 ≤ 1 / 64 := by
  rw [P.δ0_eq]
  linarith [P.hC1_le]

lemma ε0_pos : 0 < P.ε0 := by
  unfold ε0
  apply lt_min (by norm_num)
  exact Real.rpow_pos_of_pos (div_pos P.c1'_pos (mul_pos (by norm_num) P.localCountConst_pos)) _

lemma ε0_le_half : P.ε0 ≤ 1 / 2 := min_le_left _ _

lemma ε0_lt_one : P.ε0 < 1 := lt_of_le_of_lt P.ε0_le_half (by norm_num)

lemma ε1_pos : 0 < P.ε1 := by
  unfold ε1
  apply lt_min (by norm_num)
  exact Real.rpow_pos_of_pos (div_pos P.c1'_pos (mul_pos (by norm_num) P.localCountConst_pos)) _

lemma ε1_le_half : P.ε1 ≤ 1 / 2 := min_le_left _ _

lemma ε1_lt_one : P.ε1 < 1 := lt_of_le_of_lt P.ε1_le_half (by norm_num)

lemma ε0_pow_le : P.ε0 ^ (P.n + 1) ≤ P.c1' / (32 * localCountConst P.n) := by
  have hle : P.ε0 ≤ (P.c1' / (32 * localCountConst P.n)) ^ ((1 : ℝ) / ((P.n : ℝ) + 1)) :=
    min_le_right _ _
  have hbase_nn : 0 ≤ P.c1' / (32 * localCountConst P.n) :=
    (div_pos P.c1'_pos (mul_pos (by norm_num) P.localCountConst_pos)).le
  calc P.ε0 ^ (P.n + 1)
      ≤ ((P.c1' / (32 * localCountConst P.n)) ^ ((1 : ℝ) / ((P.n : ℝ) + 1))) ^ (P.n + 1) :=
        pow_le_pow_left₀ P.ε0_pos.le hle (P.n + 1)
    _ = (P.c1' / (32 * localCountConst P.n)) ^ (((1 : ℝ) / ((P.n : ℝ) + 1)) * ((P.n + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    _ = P.c1' / (32 * localCountConst P.n) := by
        have hpos : (0 : ℝ) < (P.n : ℝ) + 1 := by positivity
        push_cast
        rw [one_div_mul_cancel hpos.ne', Real.rpow_one]

lemma ε1_pow_le : P.ε1 ^ (P.n + 1) ≤ P.c1' / (96 * localCountConst P.n) := by
  have hle : P.ε1 ≤ (P.c1' / (96 * localCountConst P.n)) ^ ((1 : ℝ) / ((P.n : ℝ) + 1)) :=
    min_le_right _ _
  have hbase_nn : 0 ≤ P.c1' / (96 * localCountConst P.n) :=
    (div_pos P.c1'_pos (mul_pos (by norm_num) P.localCountConst_pos)).le
  calc P.ε1 ^ (P.n + 1)
      ≤ ((P.c1' / (96 * localCountConst P.n)) ^ ((1 : ℝ) / ((P.n : ℝ) + 1))) ^ (P.n + 1) :=
        pow_le_pow_left₀ P.ε1_pos.le hle (P.n + 1)
    _ = (P.c1' / (96 * localCountConst P.n)) ^ (((1 : ℝ) / ((P.n : ℝ) + 1)) * ((P.n + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    _ = P.c1' / (96 * localCountConst P.n) := by
        have hpos : (0 : ℝ) < (P.n : ℝ) + 1 := by positivity
        push_cast
        rw [one_div_mul_cancel hpos.ne', Real.rpow_one]

lemma M1_ge_one : 1 ≤ P.M1 := by
  unfold M1
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  have hle : 96 * localCountConst P.n / P.c1' ≤ 0 := by
    have := Nat.le_ceil (96 * localCountConst P.n / P.c1')
    have hM : P.M1 = 0 := h
    calc 96 * localCountConst P.n / P.c1'
        ≤ (Nat.ceil (96 * localCountConst P.n / P.c1') : ℝ) := this
      _ = (P.M1 : ℝ) := rfl
      _ = 0 := by exact_mod_cast hM
  have hpos : 0 < 96 * localCountConst P.n / P.c1' :=
    div_pos (mul_pos (by norm_num) P.localCountConst_pos) P.c1'_pos
  linarith

lemma M1_ge_real : 96 * localCountConst P.n / P.c1' ≤ (P.M1 : ℝ) :=
  Nat.le_ceil _

lemma κ_pos : 0 < P.κ := by
  unfold κ
  positivity

lemma κ_le_eighth : P.κ ≤ 1 / 8 := by
  unfold κ
  have hM1 : (1 : ℝ) ≤ (P.M1 : ℝ) := by exact_mod_cast P.M1_ge_one
  rw [one_div_le_one_div (by positivity) (by norm_num)]
  linarith

lemma D0_ge_one : 1 ≤ P.D0 := doublingMult_ge_one P.hD_ge P.ε0

lemma D1_ge_one : 1 ≤ P.D1 := doublingMult_ge_one P.hD_ge P.ε1

lemma c_pos : 0 < P.c := by
  unfold c
  have hC := P.localCountConst_pos
  have hM1 : (0 : ℝ) < (P.M1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one P.M1_ge_one)
  have hD1 : 0 < P.D1 := lt_of_lt_of_le zero_lt_one P.D1_ge_one
  have hA : 0 < P.A := lt_trans zero_lt_one P.hA_gt
  have hΨ1 : 0 < P.Ψ 1 := P.hΨ.1 1 le_rfl
  have hc1' := P.c1'_pos
  have hδ0 := P.δ0_pos
  have hκ := P.κ_pos
  refine lt_min (by norm_num) (lt_min hκ (lt_min ?_ (lt_min ?_ ?_))) <;> positivity

lemma c_le_quarter : P.c ≤ 1 / 4 := min_le_left _ _

lemma c_le_κ : P.c ≤ P.κ := (min_le_right _ _).trans (min_le_left _ _)

lemma c_le_med : P.c ≤ 1 / (8 * (P.M1 : ℝ) * P.D1) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

lemma c_le_tail :
    P.c ≤ P.c1' * P.δ0 * P.κ / (192 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

lemma c_le_base :
    P.c ≤ P.δ0 / (12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * P.Ψ 1) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

lemma c_mul_Ψ1_le_one : P.c * P.Ψ 1 ≤ 1 := by
  have hC := P.localCountConst_ge_six
  have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (P.n + 1) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (P.n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right P.hn 1)
  have hA : 1 < P.A := P.hA_gt
  have hΨ1 : 0 < P.Ψ 1 := P.hΨ.1 1 le_rfl
  have hdenom : (1 : ℝ) ≤ 12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A := by
    have h1 : (72 : ℝ) ≤ 12 * localCountConst P.n := by linarith
    have h2 : (288 : ℝ) ≤ 12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) := by nlinarith
    nlinarith
  have h1 : P.c * P.Ψ 1 ≤ P.δ0 / (12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A) := by
    have := mul_le_mul_of_nonneg_right P.c_le_base hΨ1.le
    calc P.c * P.Ψ 1
        ≤ P.δ0 / (12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * P.Ψ 1) * P.Ψ 1 := this
      _ = P.δ0 / (12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A) := by
          field_simp [hΨ1.ne']
  calc P.c * P.Ψ 1
      ≤ P.δ0 / (12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A) := h1
    _ ≤ P.δ0 := div_le_self P.δ0_pos.le hdenom
    _ ≤ 1 / 64 := P.δ0_le
    _ ≤ 1 := by norm_num

end PruningParams

/-! ## Section 2: Forbidden balls, candidate intervals, and invariants `(I1)–(I3)` -/

/-- The open forbidden ball `B(β; c) := (β - c·Ψ(H(β)), β + c·Ψ(H(β)))`. -/
noncomputable def forbiddenBall (Ψ : ℝ → ℝ) (c : ℝ) (β : ℝ) : Set ℝ :=
  Set.Ioo (β - c * Ψ (naiveHeight (β : ℂ))) (β + c * Ψ (naiveHeight (β : ℂ)))

/-- The closed candidate interval `I_cand(α; c) := [α + c·Ψ(H(α)), α + Ψ(H(α))]`. -/
noncomputable def candidateInterval (Ψ : ℝ → ℝ) (c : ℝ) (α : ℝ) : Set ℝ :=
  Set.Icc (α + c * Ψ (naiveHeight (α : ℂ))) (α + Ψ (naiveHeight (α : ℂ)))

/-- The index type of high-height algebraic numbers whose forbidden ball meets `[a, b]`. -/
abbrev HighTailSet (n : ℕ) (Ψ : ℝ → ℝ) (c a b Hprev : ℝ) : Type :=
  {β : ℝ // β ∈ RealAlgDegLe n ∧ Hprev < (naiveHeight (β : ℂ) : ℝ) ∧
    (forbiddenBall Ψ c β ∩ Set.Icc a b).Nonempty}

/-- Inductive invariants `(I1)–(I3)` on an interval `[a, b]` at height threshold `Hprev`. -/
def SatisfiesInvariants (n : ℕ) (Ψ : ℝ → ℝ) (c δ0 κ a b Hprev : ℝ) : Prop :=
  0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
  (∀ β ∈ RealAlgDegLe n, (naiveHeight (β : ℂ) : ℝ) ≤ Hprev →
    Disjoint (Set.Icc a b) (forbiddenBall Ψ c β)) ∧
  (Summable (fun β : HighTailSet n Ψ c a b Hprev => 2 * c * Ψ (naiveHeight (β.1 : ℂ))) ∧
   (∑' β : HighTailSet n Ψ c a b Hprev, 2 * c * Ψ (naiveHeight (β.1 : ℂ))) ≤ δ0 * (b - a)) ∧
  (0 < Hprev → b - a = κ * Ψ Hprev)

/-! ## Section 3: Helper lemmas (dyadic tail bound, separation, interval packing) -/

/-- If `n ≥ 1`, `Ψ` satisfies `(T)` with constant `A`, `1 ≤ H0`, and `a ≤ b` with
`[a - r, b + r] ⊆ [-1, 2]`, then the sum of `2 * c * Ψ(H(β))` over all `β ∈ RealAlgDegLe n`
with `H0 < H(β)` and `forbiddenBall Ψ c β` intersecting `[a, b]` (with `c * Ψ H0 ≤ r`) is
summable and bounded via the dyadic shell decomposition. -/
private lemma tail_sum_bound_general {n : ℕ} (hn : 1 ≤ n) {Ψ : ℝ → ℝ} (hΨ : IsApproxFunc Ψ)
    {A : ℝ} (hA : ∀ H : ℝ, 1 ≤ H →
      Summable (fun r : ℕ => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ∧
      (∑' r : ℕ, (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H)) ≤ A * Ψ H)
    {c a b H0 pad B_const : ℝ} (hc_pos : 0 < c) (hab : a ≤ b) (hH0 : 1 ≤ H0)
    (hpad_lo : -1 ≤ a - pad) (hpad_hi : b + pad ≤ 2) (hpad_bound : c * Ψ H0 ≤ pad)
    (hS_bound : ∀ r : ℕ,
      ((RealAlgDegLeH n ((2 : ℝ) ^ (r + 1) * H0) ∩ Set.Icc (a - pad) (b + pad)).ncard : ℝ) ≤
        B_const * (2 : ℝ) ^ (r * (n + 1))) :
    let S := {β : ℝ // β ∈ RealAlgDegLe n ∧ H0 < (naiveHeight (β : ℂ) : ℝ) ∧
      (forbiddenBall Ψ c β ∩ Set.Icc a b).Nonempty}
    Summable (fun β : S => 2 * c * Ψ (naiveHeight (β.1 : ℂ))) ∧
    (∑' β : S, 2 * c * Ψ (naiveHeight (β.1 : ℂ))) ≤ 2 * c * B_const * (A * Ψ H0) := by
  classical
  intro S
  have hH0_pos : 0 < H0 := lt_of_lt_of_le zero_lt_one hH0
  have hA_pos : 0 < A := lt_trans zero_lt_one (lemma_2_6_i_A_gt_one hΨ hA)
  have hpad_nn : 0 ≤ pad := (mul_nonneg hc_pos.le (hΨ.1 H0 hH0).le).trans hpad_bound
  have hB_nn : 0 ≤ B_const := by
    have h0 := hS_bound 0
    simp only [zero_mul, pow_zero, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  -- Assign each β ∈ S its dyadic shell r such that 2^r * H0 < H(β) ≤ 2^(r+1) * H0
  let shell (r : ℕ) : Set ℝ :=
    RealAlgDegLeH n ((2 : ℝ) ^ (r + 1) * H0) ∩ Set.Icc (a - pad) (b + pad)
  have hshell_fin : ∀ r : ℕ, (shell r).Finite := fun r =>
    finite_realAlgDegLeH_inter_Icc n hn (a - pad) (b + pad) ((2 : ℝ) ^ (r + 1) * H0)
      (by linarith) hpad_lo hpad_hi
      (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r + 1)])
  let shellIdx : S → ℕ := fun β =>
    Nat.floor (Real.log ((naiveHeight (β.1 : ℂ) : ℝ) / H0) / Real.log 2)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hidx_lo : ∀ β : S, (2 : ℝ) ^ (shellIdx β) * H0 ≤ (naiveHeight (β.1 : ℂ) : ℝ) := by
    intro β
    have hratio : 1 ≤ (naiveHeight (β.1 : ℂ) : ℝ) / H0 :=
      (one_le_div hH0_pos).mpr β.2.2.1.le
    have hlog_nn : 0 ≤ Real.log ((naiveHeight (β.1 : ℂ) : ℝ) / H0) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hratio) hlog2.le
    have hfl : (shellIdx β : ℝ) ≤ Real.log ((naiveHeight (β.1 : ℂ) : ℝ) / H0) / Real.log 2 :=
      Nat.floor_le hlog_nn
    have hmul : (shellIdx β : ℝ) * Real.log 2 ≤ Real.log ((naiveHeight (β.1 : ℂ) : ℝ) / H0) :=
      (le_div_iff₀ hlog2).mp hfl
    have hpow : (2 : ℝ) ^ (shellIdx β) ≤ (naiveHeight (β.1 : ℂ) : ℝ) / H0 := by
      calc (2 : ℝ) ^ (shellIdx β)
          = Real.exp ((shellIdx β : ℝ) * Real.log 2) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
        _ ≤ Real.exp (Real.log ((naiveHeight (β.1 : ℂ) : ℝ) / H0)) := Real.exp_le_exp.mpr hmul
        _ = (naiveHeight (β.1 : ℂ) : ℝ) / H0 := Real.exp_log (by linarith)
    exact (le_div_iff₀ hH0_pos).mp hpow
  have hidx_hi : ∀ β : S, (naiveHeight (β.1 : ℂ) : ℝ) ≤ (2 : ℝ) ^ (shellIdx β + 1) * H0 := by
    intro β
    have hratio_pos : 0 < (naiveHeight (β.1 : ℂ) : ℝ) / H0 := div_pos (by linarith [β.2.2.1]) hH0_pos
    have hlt : Real.log ((naiveHeight (β.1 : ℂ) : ℝ) / H0) / Real.log 2 < (shellIdx β : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hmul : Real.log ((naiveHeight (β.1 : ℂ) : ℝ) / H0) < ((shellIdx β + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      exact (div_lt_iff₀ hlog2).mp hlt
    have hpow : (naiveHeight (β.1 : ℂ) : ℝ) / H0 ≤ (2 : ℝ) ^ (shellIdx β + 1) := by
      calc (naiveHeight (β.1 : ℂ) : ℝ) / H0
          = Real.exp (Real.log ((naiveHeight (β.1 : ℂ) : ℝ) / H0)) := (Real.exp_log hratio_pos).symm
        _ ≤ Real.exp (((shellIdx β + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul.le
        _ = (2 : ℝ) ^ (shellIdx β + 1) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
    exact (div_le_iff₀ hH0_pos).mp hpow
  have hmem_shell : ∀ β : S, β.1 ∈ shell (shellIdx β) := by
    intro β
    refine ⟨⟨β.2.1, hidx_hi β⟩, ?_⟩
    obtain ⟨x, hx_ball, hx_Icc⟩ := β.2.2.2
    have hΨ_le : Ψ (naiveHeight (β.1 : ℂ)) ≤ Ψ H0 :=
      hΨ.2 hH0 (hH0.trans β.2.2.1.le) β.2.2.1.le
    have hcΨ : c * Ψ (naiveHeight (β.1 : ℂ)) ≤ pad :=
      (mul_le_mul_of_nonneg_left hΨ_le hc_pos.le).trans hpad_bound
    exact ⟨by linarith [hx_ball.2, hx_Icc.1], by linarith [hx_ball.1, hx_Icc.2]⟩
  -- Bound finite sums over S by the geometric tail series
  let g : ℕ → ℝ := fun r => (2 : ℝ) ^ (r * (n + 1)) * Ψ ((2 : ℝ) ^ r * H0)
  obtain ⟨hg_sum, hg_le⟩ := hA H0 hH0
  have hg_nn : ∀ r : ℕ, 0 ≤ g r := fun r =>
    mul_nonneg (by positivity) (hΨ.1 _ (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)])).le
  have hterm_nn : ∀ β : S, 0 ≤ 2 * c * Ψ (naiveHeight (β.1 : ℂ)) := fun β =>
    mul_nonneg (by positivity) (hΨ.1 _ (hH0.trans β.2.2.1.le)).le
  have hfin_bound : ∀ F : Finset S,
      ∑ β ∈ F, 2 * c * Ψ (naiveHeight (β.1 : ℂ)) ≤ 2 * c * B_const * (A * Ψ H0) := by
    intro F
    let Rfin : Finset ℕ := F.image shellIdx
    have hdecomp : ∑ β ∈ F, 2 * c * Ψ (naiveHeight (β.1 : ℂ)) =
        ∑ r ∈ Rfin, ∑ β ∈ F.filter (fun β => shellIdx β = r), 2 * c * Ψ (naiveHeight (β.1 : ℂ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Rfin) (g := shellIdx)]
      intro β hβ
      exact Finset.mem_image_of_mem shellIdx hβ
    rw [hdecomp]
    calc ∑ r ∈ Rfin, ∑ β ∈ F.filter (fun β => shellIdx β = r), 2 * c * Ψ (naiveHeight (β.1 : ℂ))
        ≤ ∑ r ∈ Rfin, ((F.filter (fun β => shellIdx β = r)).card : ℝ) * (2 * c * Ψ ((2 : ℝ) ^ r * H0)) := by
          apply Finset.sum_le_sum
          intro r _
          calc ∑ β ∈ F.filter (fun β => shellIdx β = r), 2 * c * Ψ (naiveHeight (β.1 : ℂ))
              ≤ ∑ _β ∈ F.filter (fun β => shellIdx β = r), 2 * c * Ψ ((2 : ℝ) ^ r * H0) := by
                apply Finset.sum_le_sum
                intro β hβ
                have hr : shellIdx β = r := (Finset.mem_filter.mp hβ).2
                have h2r_ge1 : 1 ≤ (2 : ℝ) ^ r * H0 := by
                  nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)]
                have hlo : (2 : ℝ) ^ r * H0 ≤ (naiveHeight (β.1 : ℂ) : ℝ) := hr ▸ hidx_lo β
                exact mul_le_mul_of_nonneg_left (hΨ.2 h2r_ge1 (h2r_ge1.trans hlo) hlo) (by positivity)
            _ = ((F.filter (fun β => shellIdx β = r)).card : ℝ) * (2 * c * Ψ ((2 : ℝ) ^ r * H0)) := by
                simp
      _ ≤ ∑ r ∈ Rfin, (B_const * (2 : ℝ) ^ (r * (n + 1))) * (2 * c * Ψ ((2 : ℝ) ^ r * H0)) := by
          apply Finset.sum_le_sum
          intro r _
          have hcard_le : (F.filter (fun β => shellIdx β = r)).card ≤ (shell r).ncard := by
            have hsub : ((F.filter (fun β => shellIdx β = r)).image Subtype.val : Set ℝ) ⊆ shell r := by
              intro x hx
              rw [Finset.mem_coe, Finset.mem_image] at hx
              obtain ⟨β, hβ, rfl⟩ := hx
              have hr : shellIdx β = r := (Finset.mem_filter.mp hβ).2
              exact hr ▸ hmem_shell β
            calc (F.filter (fun β => shellIdx β = r)).card
                = ((F.filter (fun β => shellIdx β = r)).image Subtype.val).card := by
                    rw [Finset.card_image_of_injective _ Subtype.val_injective]
              _ = (((F.filter (fun β => shellIdx β = r)).image Subtype.val : Set ℝ)).ncard :=
                    (Set.ncard_coe_finset _).symm
              _ ≤ (shell r).ncard := Set.ncard_le_ncard hsub (hshell_fin r)
          have hΨ_nn : 0 ≤ 2 * c * Ψ ((2 : ℝ) ^ r * H0) :=
            mul_nonneg (by positivity)
              (hΨ.1 _ (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)])).le
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard_le).trans (hS_bound r)) hΨ_nn
      _ = 2 * c * B_const * ∑ r ∈ Rfin, g r := by
          simp only [g, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _; ring
      _ ≤ 2 * c * B_const * ∑' r : ℕ, g r := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hg_sum.sum_le_tsum Rfin (fun r _ => hg_nn r)
      _ ≤ 2 * c * B_const * (A * Ψ H0) := by
          exact mul_le_mul_of_nonneg_left hg_le (by positivity)
  have hsumm : Summable (fun β : S => 2 * c * Ψ (naiveHeight (β.1 : ℂ))) :=
    summable_of_sum_le hterm_nn hfin_bound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩

/-- Open-interval avoidance packing lemma: given `[u, v]`, a finite set `F` of open intervals
`(l, r)` with `l < r`, and `ℓ > 0` satisfying `(F.card + 1) * ℓ + ∑ (r - l) ≤ v - u`, there
exists `x` with `[x, x + ℓ] ⊆ [u, v]` disjoint from every open interval in `F`. -/
private lemma exists_subinterval_avoiding_open_intervals :
    ∀ (k : ℕ) (F : Finset (ℝ × ℝ)), F.card = k →
      (∀ p ∈ F, p.1 < p.2) →
      ∀ (u v ℓ : ℝ), 0 < ℓ →
        ((k : ℝ) + 1) * ℓ + ∑ p ∈ F, (p.2 - p.1) ≤ v - u →
        ∃ x : ℝ, u ≤ x ∧ x + ℓ ≤ v ∧
          ∀ p ∈ F, Disjoint (Set.Icc x (x + ℓ)) (Set.Ioo p.1 p.2) := by
  intro k
  induction k with
  | zero =>
    intro F hcard _ u v ℓ _ hlen
    have hF : F = ∅ := Finset.card_eq_zero.mp hcard
    subst hF
    simp only [Nat.cast_zero, zero_add, one_mul, Finset.sum_empty, add_zero] at hlen
    exact ⟨u, le_rfl, by linarith, fun p hp => (Finset.notMem_empty p hp).elim⟩
  | succ k ih =>
    intro F hcard hlt u v ℓ hℓ hlen
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem, hp_min⟩ := F.exists_min_image Prod.fst hFne
    by_cases hfit : u + ℓ ≤ p.1
    · refine ⟨u, le_rfl, ?_, ?_⟩
      · have hsum_nn : 0 ≤ ∑ q ∈ F, (q.2 - q.1) :=
          Finset.sum_nonneg fun q hq => sub_nonneg.mpr (hlt q hq).le
        have : ℓ ≤ ((k + 1 : ℕ) : ℝ) * ℓ + ℓ := by
          have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        linarith
      · intro q hq
        rw [Set.disjoint_left]
        intro x hx hx_q
        have h1 : p.1 ≤ q.1 := hp_min q hq
        linarith [hx.2, hx_q.1]
    · push Not at hfit
      let F' := F.erase p
      have hF'_card : F'.card = k := by
        rw [Finset.card_erase_of_mem hp_mem, hcard]; omega
      have hF'_lt : ∀ q ∈ F', q.1 < q.2 := fun q hq => hlt q (Finset.mem_of_mem_erase hq)
      let u' := max u p.2
      have hu'_diff : u' - u ≤ (p.2 - p.1) + ℓ := by
        have hp_lt : p.1 < p.2 := hlt p hp_mem
        by_cases h : u ≤ p.2
        · have : u' = p.2 := max_eq_right h
          linarith
        · have : u' = u := max_eq_left (le_of_not_ge h)
          linarith
      have hsum_split : ∑ q ∈ F, (q.2 - q.1) = (p.2 - p.1) + ∑ q ∈ F', (q.2 - q.1) :=
        (Finset.add_sum_erase F (fun q => q.2 - q.1) hp_mem).symm
      have hlen' : ((k : ℝ) + 1) * ℓ + ∑ q ∈ F', (q.2 - q.1) ≤ v - u' := by
        push_cast at hlen
        linarith
      obtain ⟨x, hx_lo, hx_hi, hx_disj⟩ := ih F' hF'_card hF'_lt u' v ℓ hℓ hlen'
      refine ⟨x, (le_max_left u p.2).trans hx_lo, hx_hi, ?_⟩
      intro q hq
      by_cases hqp : q = p
      · have hpx : p.2 ≤ x := (le_max_right u p.2).trans hx_lo
        subst hqp
        rw [Set.disjoint_left]
        intro y hy hy_p
        linarith [hy.1, hy_p.2, hpx]
      · exact hx_disj q (Finset.mem_erase.mpr ⟨hqp, hq⟩)

/-- A finite set of `Δ`-separated intervals has at most `1 + (r - l) / Δ` of them intersecting
any open interval `(l, r)`. -/
private lemma card_separated_intersecting_open_le {S : Finset ℝ} {L R : ℝ → ℝ} {Δ l r : ℝ}
    (hΔ : 0 < Δ) (hlr : l ≤ r)
    (hsep : ∀ α ∈ S, ∀ α' ∈ S, α ≠ α' →
      ∀ x ∈ Set.Icc (L α) (R α), ∀ y ∈ Set.Icc (L α') (R α'), Δ ≤ |x - y|)
    (hinter : ∀ α ∈ S, (Set.Icc (L α) (R α) ∩ Set.Ioo l r).Nonempty) :
    (S.card : ℝ) ≤ 1 + (r - l) / Δ := by
  classical
  by_cases hS : S.card ≤ 1
  · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS
    have : 0 ≤ (r - l) / Δ := div_nonneg (sub_nonneg.mpr hlr) hΔ.le
    linarith
  · push Not at hS
    have hpt : ∀ α ∈ S, ∃ x : ℝ, x ∈ Set.Icc (L α) (R α) ∧ l < x ∧ x < r := by
      intro α hα
      obtain ⟨x, hx1, hx2⟩ := hinter α hα
      exact ⟨x, hx1, hx2.1, hx2.2⟩
    choose f hf using fun α : S => hpt α.1 α.2
    -- Map each α ∈ S to its bucket ⌊(f α - l) / Δ⌋₊
    let bucket : S → ℕ := fun α => Nat.floor ((f α - l) / Δ)
    have hinj : Function.Injective bucket := by
      intro α α' heq
      by_contra hne
      have hval_ne : α.1 ≠ α'.1 := fun h => hne (Subtype.ext h)
      have hdist : Δ ≤ |f α - f α'| :=
        hsep α.1 α.2 α'.1 α'.2 hval_ne (f α) (hf α).1 (f α') (hf α').1
      have hnn1 : 0 ≤ (f α - l) / Δ := div_nonneg (by linarith [(hf α).2.1]) hΔ.le
      have hnn2 : 0 ≤ (f α' - l) / Δ := div_nonneg (by linarith [(hf α').2.1]) hΔ.le
      have h1_lo : (bucket α : ℝ) ≤ (f α - l) / Δ := Nat.floor_le hnn1
      have h1_hi : (f α - l) / Δ < (bucket α : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2_lo : (bucket α' : ℝ) ≤ (f α' - l) / Δ := Nat.floor_le hnn2
      have h2_hi : (f α' - l) / Δ < (bucket α' : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiff : |(f α - l) / Δ - (f α' - l) / Δ| < 1 := by
        rw [heq] at h1_lo h1_hi
        rw [abs_lt]; constructor <;> linarith
      have hscaled : |f α - f α'| < Δ := by
        have hsub : (f α - l) / Δ - (f α' - l) / Δ = (f α - f α') / Δ := by ring
        rw [hsub, abs_div, abs_of_pos hΔ, div_lt_one hΔ] at hdiff
        exact hdiff
      linarith
    have hbound : ∀ α : S, bucket α ≤ Nat.floor ((r - l) / Δ) := by
      intro α
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (by linarith [(hf α).2.2]) hΔ.le
    have hcard_le : S.card ≤ Nat.floor ((r - l) / Δ) + 1 := by
      calc S.card = Fintype.card S := (Fintype.card_coe S).symm
        _ = (Finset.univ.image bucket).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ (Finset.Iic (Nat.floor ((r - l) / Δ))).card := by
            apply Finset.card_le_card
            intro m hm
            rw [Finset.mem_image] at hm
            obtain ⟨α, _, rfl⟩ := hm
            exact Finset.mem_Iic.mpr (hbound α)
        _ = Nat.floor ((r - l) / Δ) + 1 := by simp [Nat.card_Iic]
    have hfl_le : (Nat.floor ((r - l) / Δ) : ℝ) ≤ (r - l) / Δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hlr) hΔ.le)
    calc (S.card : ℝ)
        ≤ (Nat.floor ((r - l) / Δ) : ℝ) + 1 := by exact_mod_cast hcard_le
      _ ≤ 1 + (r - l) / Δ := by linarith

/-- When `r - l < Δ`, at most one of a family of `Δ`-separated intervals intersects `(l, r)`. -/
private lemma subsingleton_separated_intersecting_open {S : Finset ℝ} {L R : ℝ → ℝ} {Δ l r : ℝ}
    (_hΔ : 0 < Δ) (_hlr : l ≤ r) (hsmall : r - l < Δ)
    (hsep : ∀ α ∈ S, ∀ α' ∈ S, α ≠ α' →
      ∀ x ∈ Set.Icc (L α) (R α), ∀ y ∈ Set.Icc (L α') (R α'), Δ ≤ |x - y|)
    {α α' : ℝ} (hα : α ∈ S) (hα' : α' ∈ S)
    (hi : (Set.Icc (L α) (R α) ∩ Set.Ioo l r).Nonempty)
    (hi' : (Set.Icc (L α') (R α') ∩ Set.Ioo l r).Nonempty) :
    α = α' := by
  by_contra hne
  obtain ⟨x, hx1, hx2⟩ := hi
  obtain ⟨y, hy1, hy2⟩ := hi'
  have hd : Δ ≤ |x - y| := hsep α hα α' hα' hne x hx1 y hy1
  have hxy : |x - y| < r - l := by
    rw [abs_lt]; constructor <;> linarith [hx2.1, hx2.2, hy2.1, hy2.2]
  linarith

/-! ## Section 4: Base case verification (Section 4.1, p. 15) -/

/-- **Base case** (Section 4.1, p. 15): `[0, 1]` satisfies invariants `(I1)–(I3)` with
`Hprev = 0`. -/
theorem base_case_invariants (P : PruningParams) :
    SatisfiesInvariants P.n P.Ψ P.c P.δ0 P.κ 0 1 0 := by
  refine ⟨le_rfl, zero_lt_one, le_rfl, ?_, ?_, fun h => (lt_irrefl 0 h).elim⟩
  · intro β hβ hle
    have hpos : 1 ≤ naiveHeight (β : ℂ) := naiveHeight_pos hβ.1
    have : (1 : ℝ) ≤ (naiveHeight (β : ℂ) : ℝ) := by exact_mod_cast hpos
    linarith
  · -- Reduce Hprev = 0 to H0 = 1 since naiveHeight (β : ℂ) ≥ 1 for all algebraic β
    let S0 := HighTailSet P.n P.Ψ P.c 0 1 0
    have hH_ge1 : ∀ β : S0, (1 : ℝ) ≤ (naiveHeight (β.1 : ℂ) : ℝ) := fun β => by
      exact_mod_cast naiveHeight_pos β.2.1.1
    have hB_bound : ∀ r : ℕ,
        ((RealAlgDegLeH P.n ((2 : ℝ) ^ (r + 1) * 1) ∩ Set.Icc (0 - 1) (1 + 1)).ncard : ℝ) ≤
          (4 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1)) * (2 : ℝ) ^ (r * (P.n + 1)) := by
      intro r
      have hH_r : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) * 1 := by
        simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r + 1)
      have hloc := lemma_2_4_local_counting P.n P.hn (-1) 2 ((2 : ℝ) ^ (r + 1) * 1)
        (by norm_num) le_rfl le_rfl hH_r
      have hpow_le : ((2 : ℝ) ^ (r + 1) * 1) ^ P.n ≤ ((2 : ℝ) ^ (r + 1) * 1) ^ (P.n + 1) :=
        pow_le_pow_right₀ hH_r (Nat.le_succ P.n)
      have hC_nn : 0 ≤ localCountConst P.n := P.localCountConst_pos.le
      calc ((RealAlgDegLeH P.n ((2 : ℝ) ^ (r + 1) * 1) ∩ Set.Icc (0 - 1) (1 + 1)).ncard : ℝ)
          = ((RealAlgDegLeH P.n ((2 : ℝ) ^ (r + 1) * 1) ∩ Set.Icc (-1) 2).ncard : ℝ) := by norm_num
        _ ≤ localCountConst P.n * (((2 : ℝ) ^ (r + 1) * 1) ^ P.n + ((2 : ℝ) ^ (r + 1) * 1) ^ (P.n + 1) * (2 - (-1))) := hloc
        _ ≤ localCountConst P.n * (4 * ((2 : ℝ) ^ (r + 1)) ^ (P.n + 1)) := by
            apply mul_le_mul_of_nonneg_left _ hC_nn
            simp only [mul_one] at hpow_le ⊢
            linarith
        _ = (4 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1)) * (2 : ℝ) ^ (r * (P.n + 1)) := by
            rw [← pow_mul, show (r + 1) * (P.n + 1) = (P.n + 1) + r * (P.n + 1) by ring, pow_add]
            ring
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    let shell (r : ℕ) : Set ℝ :=
      RealAlgDegLeH P.n ((2 : ℝ) ^ (r + 1) * 1) ∩ Set.Icc (-1) 2
    have hshell_fin : ∀ r : ℕ, (shell r).Finite := fun r =>
      finite_realAlgDegLeH_inter_Icc P.n P.hn (-1) 2 ((2 : ℝ) ^ (r + 1) * 1)
        (by norm_num) le_rfl le_rfl (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r + 1))
    let shellIdx : S0 → ℕ := fun β =>
      Nat.floor (Real.log (naiveHeight (β.1 : ℂ) : ℝ) / Real.log 2)
    have hidx_lo : ∀ β : S0, (2 : ℝ) ^ (shellIdx β) ≤ (naiveHeight (β.1 : ℂ) : ℝ) := by
      intro β
      have h1 := hH_ge1 β
      have hfl : (shellIdx β : ℝ) ≤ Real.log (naiveHeight (β.1 : ℂ) : ℝ) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg h1) hlog2.le)
      calc (2 : ℝ) ^ (shellIdx β)
          = Real.exp ((shellIdx β : ℝ) * Real.log 2) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ Real.exp (Real.log (naiveHeight (β.1 : ℂ) : ℝ)) :=
              Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hfl)
        _ = (naiveHeight (β.1 : ℂ) : ℝ) := Real.exp_log (by linarith)
    have hidx_hi : ∀ β : S0, (naiveHeight (β.1 : ℂ) : ℝ) ≤ (2 : ℝ) ^ (shellIdx β + 1) * 1 := by
      intro β
      have h1 := hH_ge1 β
      have hlt : Real.log (naiveHeight (β.1 : ℂ) : ℝ) / Real.log 2 < (shellIdx β : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hmul : Real.log (naiveHeight (β.1 : ℂ) : ℝ) < ((shellIdx β + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast; exact (div_lt_iff₀ hlog2).mp hlt
      have hpow : (naiveHeight (β.1 : ℂ) : ℝ) ≤ (2 : ℝ) ^ (shellIdx β + 1) := by
        calc (naiveHeight (β.1 : ℂ) : ℝ)
            = Real.exp (Real.log (naiveHeight (β.1 : ℂ) : ℝ)) := (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp (((shellIdx β + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul.le
          _ = (2 : ℝ) ^ (shellIdx β + 1) := by
                rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      linarith
    have hmem_shell : ∀ β : S0, β.1 ∈ shell (shellIdx β) := by
      intro β
      refine ⟨⟨β.2.1, hidx_hi β⟩, ?_⟩
      obtain ⟨x, hx_ball, hx_Icc⟩ := β.2.2.2
      have hΨ_le : P.Ψ (naiveHeight (β.1 : ℂ)) ≤ P.Ψ 1 :=
        P.hΨ.2 ((by simp : (1 : ℝ) ∈ Set.Ici 1)) (hH_ge1 β) (hH_ge1 β)
      have hcΨ : P.c * P.Ψ (naiveHeight (β.1 : ℂ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hΨ_le P.c_pos.le).trans P.c_mul_Ψ1_le_one
      exact ⟨by linarith [hx_ball.2, hx_Icc.1], by linarith [hx_ball.1, hx_Icc.2]⟩
    obtain ⟨hg_sum, hg_le⟩ := P.hA 1 le_rfl
    let g : ℕ → ℝ := fun r => (2 : ℝ) ^ (r * (P.n + 1)) * P.Ψ ((2 : ℝ) ^ r * 1)
    have hg_nn : ∀ r : ℕ, 0 ≤ g r := fun r =>
      mul_nonneg (by positivity) (P.hΨ.1 _ (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r))).le
    have hterm_nn : ∀ β : S0, 0 ≤ 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) := fun β =>
      mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le) (P.hΨ.1 _ (hH_ge1 β)).le
    let B_const : ℝ := 4 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1)
    have hfin_bound : ∀ F : Finset S0,
        ∑ β ∈ F, 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) ≤ 2 * P.c * B_const * (P.A * P.Ψ 1) := by
      intro F
      let Rfin : Finset ℕ := F.image shellIdx
      have hdecomp : ∑ β ∈ F, 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) =
          ∑ r ∈ Rfin, ∑ β ∈ F.filter (fun β => shellIdx β = r), 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Rfin) (g := shellIdx)]
        intro β hβ; exact Finset.mem_image_of_mem shellIdx hβ
      rw [hdecomp]
      calc ∑ r ∈ Rfin, ∑ β ∈ F.filter (fun β => shellIdx β = r), 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))
          ≤ ∑ r ∈ Rfin, ((F.filter (fun β => shellIdx β = r)).card : ℝ) * (2 * P.c * P.Ψ ((2 : ℝ) ^ r * 1)) := by
            apply Finset.sum_le_sum
            intro r _
            calc ∑ β ∈ F.filter (fun β => shellIdx β = r), 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))
                ≤ ∑ _β ∈ F.filter (fun β => shellIdx β = r), 2 * P.c * P.Ψ ((2 : ℝ) ^ r * 1) := by
                  apply Finset.sum_le_sum
                  intro β hβ
                  have hr : shellIdx β = r := (Finset.mem_filter.mp hβ).2
                  have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r * 1 := by
                    simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)
                  have hlo : (2 : ℝ) ^ r * 1 ≤ (naiveHeight (β.1 : ℂ) : ℝ) := by
                    simpa [hr] using hidx_lo β
                  exact mul_le_mul_of_nonneg_left (P.hΨ.2 h2r_ge1 (hH_ge1 β) hlo)
                    (mul_nonneg (by norm_num) P.c_pos.le)
              _ = ((F.filter (fun β => shellIdx β = r)).card : ℝ) * (2 * P.c * P.Ψ ((2 : ℝ) ^ r * 1)) := by
                  simp
        _ ≤ ∑ r ∈ Rfin, (B_const * (2 : ℝ) ^ (r * (P.n + 1))) * (2 * P.c * P.Ψ ((2 : ℝ) ^ r * 1)) := by
            apply Finset.sum_le_sum
            intro r _
            have hcard_le : (F.filter (fun β => shellIdx β = r)).card ≤ (shell r).ncard := by
              have hsub : ((F.filter (fun β => shellIdx β = r)).image Subtype.val : Set ℝ) ⊆ shell r := by
                intro x hx
                rw [Finset.mem_coe, Finset.mem_image] at hx
                obtain ⟨β, hβ, rfl⟩ := hx
                have hr : shellIdx β = r := (Finset.mem_filter.mp hβ).2
                exact hr ▸ hmem_shell β
              calc (F.filter (fun β => shellIdx β = r)).card
                  = ((F.filter (fun β => shellIdx β = r)).image Subtype.val).card := by
                      rw [Finset.card_image_of_injective _ Subtype.val_injective]
                _ = (((F.filter (fun β => shellIdx β = r)).image Subtype.val : Set ℝ)).ncard :=
                      (Set.ncard_coe_finset _).symm
                _ ≤ (shell r).ncard := Set.ncard_le_ncard hsub (hshell_fin r)
            have hbound_r : ((shell r).ncard : ℝ) ≤ B_const * (2 : ℝ) ^ (r * (P.n + 1)) := by
              have h := hB_bound r
              dsimp only [shell, B_const] at h ⊢
              norm_num at h ⊢
              exact h
            have hΨ_nn : 0 ≤ 2 * P.c * P.Ψ ((2 : ℝ) ^ r * 1) :=
              mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le)
                (P.hΨ.1 _ (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r))).le
            exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard_le).trans hbound_r) hΨ_nn
        _ = 2 * P.c * B_const * ∑ r ∈ Rfin, g r := by
            simp only [g, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _; ring
        _ ≤ 2 * P.c * B_const * ∑' r : ℕ, g r := by
            apply mul_le_mul_of_nonneg_left _ (by have := P.c_pos; have := P.localCountConst_pos; positivity)
            exact hg_sum.sum_le_tsum Rfin (fun r _ => hg_nn r)
        _ ≤ 2 * P.c * B_const * (P.A * P.Ψ 1) := by
            exact mul_le_mul_of_nonneg_left hg_le (by have := P.c_pos; have := P.localCountConst_pos; positivity)
    have hsumm : Summable (fun β : S0 => 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))) :=
      summable_of_sum_le hterm_nn hfin_bound
    refine ⟨hsumm, (hsumm.tsum_le_of_sum_le hfin_bound).trans ?_⟩
    have hC_pos := P.localCountConst_pos
    have hA_pos : 0 < P.A := lt_trans zero_lt_one P.hA_gt
    have hΨ1_pos : 0 < P.Ψ 1 := P.hΨ.1 1 le_rfl
    have hmul_le := mul_le_mul_of_nonneg_right P.c_le_base
      (show 0 ≤ 12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * P.Ψ 1 by positivity)
    have hsimp : P.δ0 / (12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * P.Ψ 1) *
        (12 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * P.Ψ 1) = P.δ0 :=
      div_mul_cancel₀ _ (by positivity)
    rw [hsimp] at hmul_le
    dsimp only [B_const]
    nlinarith [P.δ0_pos]

/-! ## Section 5: Proposition 3.1 (Inductive Child Selection) -/
/-- Step 1 of Proposition 3.1: prune elements of `R` with height below `ε₀ · H`. -/
private lemma step1_prune_height_floor (P : PruningParams)
    {a b H Δ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hH_ge1 : 1 ≤ H) (hε0H_ge1 : 1 ≤ P.ε0 * H) (hH_ε0_ba : 1 ≤ (P.ε0 * H) * (b - a))
    (hΔ_pos : 0 < Δ) (hdoub0 : P.Ψ (P.ε0 * H) ≤ P.D0 * P.Ψ H)
    (hD0_Ψ : P.D0 * P.Ψ H ≤ (b - a) / 4) (hD0_Ψ_lt_Δ : P.D0 * P.Ψ H < Δ / 2)
    {R : Finset ℝ}
    (hR_deg : ∀ α ∈ R, α ∈ RealAlgDeg P.n)
    (hR_ht : ∀ α ∈ R, (naiveHeight (α : ℂ) : ℝ) ≤ H)
    (hR_in : ∀ α ∈ R, α ∈ Set.Icc (a + (b - a) / 4) (b - (b - a) / 4))
    (hR_sep : ∀ α ∈ R, ∀ α' ∈ R, α ≠ α' → 2 * Δ ≤ |α - α'|) :
    let R1 : Finset ℝ := R.filter (fun α => P.ε0 * H ≤ (naiveHeight (α : ℂ) : ℝ))
    let Lc : ℝ → ℝ := fun α => α + P.c * P.Ψ (naiveHeight (α : ℂ))
    let Rc : ℝ → ℝ := fun α => α + P.Ψ (naiveHeight (α : ℂ))
    (R.card : ℝ) - (R1.card : ℝ) ≤ (P.c1' / 16) * H ^ (P.n + 1) * (b - a) ∧
    (∀ α ∈ R1, candidateInterval P.Ψ P.c α ⊆ Set.Icc a b) ∧
    (∀ α ∈ R1, ∀ α' ∈ R1, α ≠ α' →
      ∀ x ∈ Set.Icc (Lc α) (Rc α), ∀ y ∈ Set.Icc (Lc α') (Rc α'), Δ ≤ |x - y|) ∧
    (∀ α ∈ R1, (3 / 4) * P.Ψ H ≤ Rc α - Lc α) := by
  classical
  intro R1 Lc Rc
  have hC_pos : 0 < localCountConst P.n := P.localCountConst_pos
  have hH_pos : 0 < H := by linarith only [hH_ge1]
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · let B1 : Finset ℝ := R.filter (fun α => ¬(P.ε0 * H ≤ (naiveHeight (α : ℂ) : ℝ)))
    have hsum : R1.card + B1.card = R.card := Finset.card_filter_add_card_filter_not _
    have hdiff : (R.card : ℝ) - (R1.card : ℝ) = (B1.card : ℝ) := by
      have : (R1.card : ℝ) + (B1.card : ℝ) = (R.card : ℝ) := by exact_mod_cast hsum
      linarith only [this]
    rw [hdiff]
    have hsub : (B1 : Set ℝ) ⊆ RealAlgDegLeH P.n (P.ε0 * H) ∩ Set.Icc a b := by
      intro α hα
      have hαR : α ∈ R := (Finset.mem_filter.mp hα).1
      have hαlt : (naiveHeight (α : ℂ) : ℝ) < P.ε0 * H := lt_of_not_ge (Finset.mem_filter.mp hα).2
      exact ⟨⟨⟨(hR_deg α hαR).1, (hR_deg α hαR).2.le⟩, hαlt.le⟩,
        ⟨by linarith only [(hR_in α hαR).1, hba_pos], by linarith only [(hR_in α hαR).2, hba_pos]⟩⟩
    have hfin := finite_realAlgDegLeH_inter_Icc P.n P.hn a b (P.ε0 * H) hab.le
      (by linarith only [ha0]) (by linarith only [hb1]) hε0H_ge1
    have hncard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at hncard
    have hcor := lemma_2_4_cor P.n P.hn a b (P.ε0 * H) hab.le
      (by linarith only [ha0]) (by linarith only [hb1]) hε0H_ge1 hH_ε0_ba
    have h1 : (B1.card : ℝ) ≤ 2 * localCountConst P.n * (P.ε0 * H) ^ (P.n + 1) * (b - a) :=
      (Nat.cast_le.mpr hncard).trans hcor
    have h2 : 2 * localCountConst P.n * P.ε0 ^ (P.n + 1) ≤ P.c1' / 16 := by
      have hm := mul_le_mul_of_nonneg_left P.ε0_pow_le (show 0 ≤ 2 * localCountConst P.n by positivity)
      have hs : 2 * localCountConst P.n * (P.c1' / (32 * localCountConst P.n)) = P.c1' / 16 := by
        field_simp [hC_pos.ne']; ring
      linarith only [hm, hs]
    calc (B1.card : ℝ)
        ≤ 2 * localCountConst P.n * (P.ε0 * H) ^ (P.n + 1) * (b - a) := h1
      _ = (2 * localCountConst P.n * P.ε0 ^ (P.n + 1)) * (H ^ (P.n + 1) * (b - a)) := by
          rw [mul_pow]; ring
      _ ≤ (P.c1' / 16) * (H ^ (P.n + 1) * (b - a)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (P.c1' / 16) * H ^ (P.n + 1) * (b - a) := by ring
  · intro α hα x hx
    have hαR : α ∈ R := (Finset.mem_filter.mp hα).1
    have hαge : P.ε0 * H ≤ (naiveHeight (α : ℂ) : ℝ) := (Finset.mem_filter.mp hα).2
    have hΨ_le : P.Ψ (naiveHeight (α : ℂ)) ≤ P.D0 * P.Ψ H :=
      (P.hΨ.2 hε0H_ge1 (hε0H_ge1.trans hαge) hαge).trans hdoub0
    have hc_nn : 0 ≤ P.c * P.Ψ (naiveHeight (α : ℂ)) :=
      mul_nonneg P.c_pos.le (P.hΨ.1 _ (hε0H_ge1.trans hαge)).le
    have hx_lo : α + P.c * P.Ψ (naiveHeight (α : ℂ)) ≤ x := hx.1
    have hx_hi : x ≤ α + P.Ψ (naiveHeight (α : ℂ)) := hx.2
    exact ⟨by linarith only [(hR_in α hαR).1, hx_lo, hc_nn, hba_pos],
           by linarith only [(hR_in α hαR).2, hx_hi, hΨ_le, hD0_Ψ]⟩
  · intro α hα α' hα' hne x hx y hy
    have hαR : α ∈ R := (Finset.mem_filter.mp hα).1
    have hαge : P.ε0 * H ≤ (naiveHeight (α : ℂ) : ℝ) := (Finset.mem_filter.mp hα).2
    have hα'R : α' ∈ R := (Finset.mem_filter.mp hα').1
    have hα'ge : P.ε0 * H ≤ (naiveHeight (α' : ℂ) : ℝ) := (Finset.mem_filter.mp hα').2
    have hΨα : P.Ψ (naiveHeight (α : ℂ)) ≤ P.D0 * P.Ψ H :=
      (P.hΨ.2 hε0H_ge1 (hε0H_ge1.trans hαge) hαge).trans hdoub0
    have hΨα' : P.Ψ (naiveHeight (α' : ℂ)) ≤ P.D0 * P.Ψ H :=
      (P.hΨ.2 hε0H_ge1 (hε0H_ge1.trans hα'ge) hα'ge).trans hdoub0
    have hx_lo : α + P.c * P.Ψ (naiveHeight (α : ℂ)) ≤ x := hx.1
    have hx_hi : x ≤ α + P.Ψ (naiveHeight (α : ℂ)) := hx.2
    have hy_lo : α' + P.c * P.Ψ (naiveHeight (α' : ℂ)) ≤ y := hy.1
    have hy_hi : y ≤ α' + P.Ψ (naiveHeight (α' : ℂ)) := hy.2
    have hx_dist : |x - α| ≤ Δ / 2 := by
      rw [abs_le]; constructor
      · have hnn := mul_nonneg P.c_pos.le (P.hΨ.1 _ (hε0H_ge1.trans hαge)).le
        linarith only [hx_lo, hΔ_pos, hnn]
      · linarith only [hx_hi, hΨα, hD0_Ψ_lt_Δ]
    have hy_dist : |y - α'| ≤ Δ / 2 := by
      rw [abs_le]; constructor
      · have hnn := mul_nonneg P.c_pos.le (P.hΨ.1 _ (hε0H_ge1.trans hα'ge)).le
        linarith only [hy_lo, hΔ_pos, hnn]
      · linarith only [hy_hi, hΨα', hD0_Ψ_lt_Δ]
    have hα_sep : 2 * Δ ≤ |α - α'| := hR_sep α hαR α' hα'R hne
    have htri : |α - α'| ≤ |x - α| + |x - y| + |y - α'| := by
      calc |α - α'| = |(α - x) + (x - y) + (y - α')| := by ring_nf
        _ ≤ |(α - x) + (x - y)| + |y - α'| := abs_add_le _ _
        _ ≤ |α - x| + |x - y| + |y - α'| := by linarith only [abs_add_le (α - x) (x - y)]
        _ = |x - α| + |x - y| + |y - α'| := by rw [abs_sub_comm α x]
    linarith only [hα_sep, htri, hx_dist, hy_dist]
  · intro α hα
    have hαR : α ∈ R := (Finset.mem_filter.mp hα).1
    have hαge : P.ε0 * H ≤ (naiveHeight (α : ℂ) : ℝ) := (Finset.mem_filter.mp hα).2
    have hHα_ge1 : (1 : ℝ) ≤ (naiveHeight (α : ℂ) : ℝ) := hε0H_ge1.trans hαge
    have hΨ_ge : P.Ψ H ≤ P.Ψ (naiveHeight (α : ℂ)) := P.hΨ.2 hHα_ge1 hH_ge1 (hR_ht α hαR)
    have h1 : (3 / 4 : ℝ) ≤ 1 - P.c := by linarith only [P.c_le_quarter]
    calc (3 / 4) * P.Ψ H
        ≤ (3 / 4) * P.Ψ (naiveHeight (α : ℂ)) := mul_le_mul_of_nonneg_left hΨ_ge (by norm_num)
      _ ≤ (1 - P.c) * P.Ψ (naiveHeight (α : ℂ)) := mul_le_mul_of_nonneg_right h1 (P.hΨ.1 _ hHα_ge1).le
      _ = Rc α - Lc α := by dsimp only [Lc, Rc]; ring

/-- Step 2 of Proposition 3.1: discard `α ∈ R1` whose candidate interval intersects any
forbidden ball with `Hprev < H(β) ≤ ε₁ · H`. -/
private lemma step2_prune_low_balls (P : PruningParams)
    {a b Hprev H Δ H_fix N_fix : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hH_pos : 0 < H) (hε1H_ge1 : 1 ≤ P.ε1 * H) (hH_ε1_ba : 1 ≤ (P.ε1 * H) * (b - a))
    (hΔ_pos : 0 < Δ) (hinvΔ : 1 / Δ = (2 / P.c2) * H ^ (P.n + 1))
    (hH_fix_ge1 : 1 ≤ H_fix) (hH_fix_bound : P.c * P.Ψ H_fix ≤ b - a)
    (hN_fix_le_ncard : ((RealAlgDegLeH P.n H_fix ∩ Set.Icc (-1) 2).ncard : ℝ) ≤ N_fix)
    (hN_fix_le : N_fix ≤ (P.c1' / 16) * H ^ (P.n + 1) * (b - a))
    (hI2_summ : Summable (fun β : HighTailSet P.n P.Ψ P.c a b Hprev => 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))))
    (hI2_le : (∑' β : HighTailSet P.n P.Ψ P.c a b Hprev, 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))) ≤ P.δ0 * (b - a))
    {R1 : Finset ℝ}
    (hcand_sep : ∀ α ∈ R1, ∀ α' ∈ R1, α ≠ α' →
      ∀ x ∈ candidateInterval P.Ψ P.c α, ∀ y ∈ candidateInterval P.Ψ P.c α', Δ ≤ |x - y|) :
    ∃ R2 : Finset ℝ, R2 ⊆ R1 ∧
      (R1.card : ℝ) - (R2.card : ℝ) ≤ (3 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) ∧
      (∀ α ∈ R2, ∀ β ∈ RealAlgDegLe P.n, Hprev < (naiveHeight (β : ℂ) : ℝ) →
        (naiveHeight (β : ℂ) : ℝ) ≤ P.ε1 * H →
        (forbiddenBall P.Ψ P.c β ∩ Set.Icc a b).Nonempty →
        Disjoint (candidateInterval P.Ψ P.c α) (forbiddenBall P.Ψ P.c β)) := by
  classical
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hC_pos : 0 < localCountConst P.n := P.localCountConst_pos
  have hexp_lo : -1 ≤ a - (b - a) := by linarith only [ha0, hb1]
  have hexp_hi : b + (b - a) ≤ 2 := by linarith only [ha0, hb1]
  let lowSet : Set ℝ :=
    {β : ℝ | β ∈ RealAlgDegLe P.n ∧ Hprev < (naiveHeight (β : ℂ) : ℝ) ∧
      (naiveHeight (β : ℂ) : ℝ) ≤ P.ε1 * H ∧ (forbiddenBall P.Ψ P.c β ∩ Set.Icc a b).Nonempty}
  have hlow_fin : lowSet.Finite := by
    have hsub : lowSet ⊆ RealAlgDegLeH P.n (P.ε1 * H) ∩ Set.Icc (-1) 2 := by
      intro β ⟨hβd, _, hβh, x, hx_b, hx_I⟩
      have hHβ1 : (1 : ℝ) ≤ (naiveHeight (β : ℂ) : ℝ) := by exact_mod_cast naiveHeight_pos hβd.1
      have hΨ_le : P.Ψ (naiveHeight (β : ℂ)) ≤ P.Ψ 1 :=
        P.hΨ.2 (by simp : (1 : ℝ) ∈ Set.Ici 1) hHβ1 hHβ1
      have hcΨ : P.c * P.Ψ (naiveHeight (β : ℂ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hΨ_le P.c_pos.le).trans P.c_mul_Ψ1_le_one
      exact ⟨⟨hβd, hβh⟩, ⟨by linarith only [hx_b.2, hx_I.1, ha0, hcΨ], by linarith only [hx_b.1, hx_I.2, hb1, hcΨ]⟩⟩
    exact (finite_realAlgDegLeH_inter_Icc P.n P.hn (-1) 2 (P.ε1 * H)
      (by norm_num) le_rfl le_rfl hε1H_ge1).subset hsub
  let lowFin : Finset ℝ := hlow_fin.toFinset
  let R2 : Finset ℝ := R1.filter (fun α => ∀ β ∈ lowFin, Disjoint (candidateInterval P.Ψ P.c α) (forbiddenBall P.Ψ P.c β))
  let B2 : Finset ℝ := R1.filter (fun α => ¬∀ β ∈ lowFin, Disjoint (candidateInterval P.Ψ P.c α) (forbiddenBall P.Ψ P.c β))
  refine ⟨R2, Finset.filter_subset _ _, ?_, ?_⟩
  · have hsum : R2.card + B2.card = R1.card := Finset.card_filter_add_card_filter_not _
    have hdiff : (R1.card : ℝ) - (R2.card : ℝ) = (B2.card : ℝ) := by
      have : (R2.card : ℝ) + (B2.card : ℝ) = (R1.card : ℝ) := by exact_mod_cast hsum
      linarith only [this]
    rw [hdiff]
    have hB2_sub : B2 ⊆ lowFin.biUnion (fun β => R1.filter (fun α => (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty)) := by
      intro α hα
      have ⟨hα1, hnot⟩ := Finset.mem_filter.mp hα
      push Not at hnot
      obtain ⟨β, hβ, hnd⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨hα1, Set.not_disjoint_iff_nonempty_inter.mp hnd⟩⟩
    have hsum_le : (B2.card : ℝ) ≤ ∑ β ∈ lowFin, (1 + 2 * P.c * P.Ψ (naiveHeight (β : ℂ)) / Δ) := by
      calc (B2.card : ℝ)
          ≤ ((lowFin.biUnion (fun β => R1.filter (fun α => (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty))).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hB2_sub)
        _ ≤ ∑ β ∈ lowFin, ((R1.filter (fun α => (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ β ∈ lowFin, (1 + 2 * P.c * P.Ψ (naiveHeight (β : ℂ)) / Δ) := by
            apply Finset.sum_le_sum; intro β hβ
            have hβs : β ∈ lowSet := hlow_fin.mem_toFinset.mp hβ
            have hHβ1 : (1 : ℝ) ≤ (naiveHeight (β : ℂ) : ℝ) := by exact_mod_cast naiveHeight_pos hβs.1.1
            have hcΨ_nn : 0 ≤ P.c * P.Ψ (naiveHeight (β : ℂ)) :=
              mul_nonneg P.c_pos.le (P.hΨ.1 _ hHβ1).le
            have h1 := card_separated_intersecting_open_le
              (S := R1.filter (fun α => (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty))
              (L := fun α => α + P.c * P.Ψ (naiveHeight (α : ℂ)))
              (R := fun α => α + P.Ψ (naiveHeight (α : ℂ)))
              hΔ_pos (by linarith only [hcΨ_nn])
              (fun α hα α' hα' hne => hcand_sep α (Finset.mem_filter.mp hα).1 α' (Finset.mem_filter.mp hα').1 hne)
              (fun α hα => (Finset.mem_filter.mp hα).2)
            have heq : β + P.c * P.Ψ (naiveHeight (β : ℂ)) - (β - P.c * P.Ψ (naiveHeight (β : ℂ))) =
                2 * P.c * P.Ψ (naiveHeight (β : ℂ)) := by ring
            rw [heq] at h1; exact h1
    have hsplit : ∑ β ∈ lowFin, (1 + 2 * P.c * P.Ψ (naiveHeight (β : ℂ)) / Δ) =
        (lowFin.card : ℝ) + (1 / Δ) * ∑ β ∈ lowFin, 2 * P.c * P.Ψ (naiveHeight (β : ℂ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; apply Finset.sum_congr rfl; intro β _; ring
    have hlow_card : (lowFin.card : ℝ) ≤ (1 / 8) * P.c1' * H ^ (P.n + 1) * (b - a) := by
      let lowA : Finset ℝ := lowFin.filter (fun β : ℝ => (naiveHeight (β : ℂ) : ℝ) ≤ H_fix)
      let lowB : Finset ℝ := lowFin.filter (fun β : ℝ => ¬((naiveHeight (β : ℂ) : ℝ) ≤ H_fix))
      have hAB : (lowFin.card : ℝ) = (lowA.card : ℝ) + (lowB.card : ℝ) := by
        have := Finset.card_filter_add_card_filter_not (s := lowFin)
          (p := fun β : ℝ => (naiveHeight (β : ℂ) : ℝ) ≤ H_fix)
        have : (lowA.card : ℝ) + (lowB.card : ℝ) = (lowFin.card : ℝ) := by exact_mod_cast this
        linarith only [this]
      have hlowA_le : (lowA.card : ℝ) ≤ N_fix := by
        have hsub : (lowA : Set ℝ) ⊆ RealAlgDegLeH P.n H_fix ∩ Set.Icc (-1) 2 := by
          intro β hβ
          have ⟨hβL, hβh⟩ := Finset.mem_filter.mp hβ
          have hβs : β ∈ lowSet := hlow_fin.mem_toFinset.mp hβL
          obtain ⟨x, hx_b, hx_I⟩ := hβs.2.2.2
          have hHβ1 : (1 : ℝ) ≤ (naiveHeight (β : ℂ) : ℝ) := by exact_mod_cast naiveHeight_pos hβs.1.1
          have hΨ_le : P.Ψ (naiveHeight (β : ℂ)) ≤ P.Ψ 1 :=
            P.hΨ.2 (by simp : (1 : ℝ) ∈ Set.Ici 1) hHβ1 hHβ1
          have hcΨ : P.c * P.Ψ (naiveHeight (β : ℂ)) ≤ 1 :=
            (mul_le_mul_of_nonneg_left hΨ_le P.c_pos.le).trans P.c_mul_Ψ1_le_one
          exact ⟨⟨hβs.1, hβh⟩, ⟨by linarith only [hx_b.2, hx_I.1, ha0, hcΨ], by linarith only [hx_b.1, hx_I.2, hb1, hcΨ]⟩⟩
        have hncard := Set.ncard_le_ncard hsub
          (finite_realAlgDegLeH_inter_Icc P.n P.hn (-1) 2 H_fix (by norm_num) le_rfl le_rfl hH_fix_ge1)
        rw [Set.ncard_coe_finset] at hncard
        exact (Nat.cast_le.mpr hncard).trans hN_fix_le_ncard
      have hlowB_le : (lowB.card : ℝ) ≤ (1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) := by
        have hsub : (lowB : Set ℝ) ⊆ RealAlgDegLeH P.n (P.ε1 * H) ∩ Set.Icc (a - (b - a)) (b + (b - a)) := by
          intro β hβ
          have ⟨hβL, hβnot⟩ := Finset.mem_filter.mp hβ
          have hβh : H_fix < (naiveHeight (β : ℂ) : ℝ) := lt_of_not_ge hβnot
          have hβs : β ∈ lowSet := hlow_fin.mem_toFinset.mp hβL
          obtain ⟨x, hx_b, hx_I⟩ := hβs.2.2.2
          have hΨ_le : P.Ψ (naiveHeight (β : ℂ)) ≤ P.Ψ H_fix :=
            P.hΨ.2 hH_fix_ge1 (hH_fix_ge1.trans hβh.le) hβh.le
          have hcΨ : P.c * P.Ψ (naiveHeight (β : ℂ)) ≤ b - a :=
            (mul_le_mul_of_nonneg_left hΨ_le P.c_pos.le).trans hH_fix_bound
          exact ⟨⟨hβs.1, hβs.2.2.1⟩, ⟨by linarith only [hx_b.2, hx_I.1, hcΨ], by linarith only [hx_b.1, hx_I.2, hcΨ]⟩⟩
        have hfin_exp := finite_realAlgDegLeH_inter_Icc P.n P.hn (a - (b - a)) (b + (b - a)) (P.ε1 * H)
          (by linarith only [hab]) hexp_lo hexp_hi hε1H_ge1
        have hncard := Set.ncard_le_ncard hsub hfin_exp
        rw [Set.ncard_coe_finset] at hncard
        have hlen_exp : (b + (b - a)) - (a - (b - a)) = 3 * (b - a) := by ring
        have hcor := lemma_2_4_cor P.n P.hn (a - (b - a)) (b + (b - a)) (P.ε1 * H)
          (by linarith only [hab]) hexp_lo hexp_hi hε1H_ge1
          (by rw [hlen_exp]; have hnn := mul_nonneg (mul_nonneg P.ε1_pos.le hH_pos.le) hba_pos.le; linarith only [hH_ε1_ba, hnn])
        rw [hlen_exp] at hcor
        have h2 : 6 * localCountConst P.n * P.ε1 ^ (P.n + 1) ≤ P.c1' / 16 := by
          have hm := mul_le_mul_of_nonneg_left P.ε1_pow_le (show 0 ≤ 6 * localCountConst P.n by positivity)
          have hs : 6 * localCountConst P.n * (P.c1' / (96 * localCountConst P.n)) = P.c1' / 16 := by
            field_simp [hC_pos.ne']; ring
          linarith only [hm, hs]
        calc (lowB.card : ℝ)
            ≤ 2 * localCountConst P.n * (P.ε1 * H) ^ (P.n + 1) * (3 * (b - a)) :=
              (Nat.cast_le.mpr hncard).trans hcor
          _ = (6 * localCountConst P.n * P.ε1 ^ (P.n + 1)) * (H ^ (P.n + 1) * (b - a)) := by
              rw [mul_pow]; ring
          _ ≤ (P.c1' / 16) * (H ^ (P.n + 1) * (b - a)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) := by ring
      linarith only [hAB, hlowA_le, hlowB_le, hN_fix_le]
    have hlow_tail : (1 / Δ) * ∑ β ∈ lowFin, 2 * P.c * P.Ψ (naiveHeight (β : ℂ)) ≤
        (1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) := by
      let S_prev := HighTailSet P.n P.Ψ P.c a b Hprev
      let embed : lowFin → S_prev := fun β =>
        ⟨β.1, let h := hlow_fin.mem_toFinset.mp β.2; ⟨h.1, h.2.1, h.2.2.2⟩⟩
      have hinj : Function.Injective embed := fun x y h =>
        Subtype.ext (congrArg (fun z : S_prev => z.1) h)
      have hsum_I2 : ∑ β ∈ lowFin, 2 * P.c * P.Ψ (naiveHeight (β : ℂ)) ≤ P.δ0 * (b - a) := by
        let F_prev : Finset S_prev := Finset.univ.image embed
        have heq : ∑ β ∈ lowFin, 2 * P.c * P.Ψ (naiveHeight (β : ℂ)) =
            ∑ β ∈ F_prev, 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) := by
          rw [Finset.sum_image (fun x _ y _ h => hinj h)]
          simpa [embed] using (Finset.sum_coe_sort lowFin (fun β => 2 * P.c * P.Ψ (naiveHeight (β : ℂ)))).symm
        rw [heq]
        refine (hI2_summ.sum_le_tsum F_prev (fun β _ => ?_)).trans hI2_le
        have hHβ1 : (1 : ℝ) ≤ (naiveHeight (β.1 : ℂ) : ℝ) := by exact_mod_cast naiveHeight_pos β.2.1.1
        exact mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le) (P.hΨ.1 _ hHβ1).le
      calc (1 / Δ) * ∑ β ∈ lowFin, 2 * P.c * P.Ψ (naiveHeight (β : ℂ))
          ≤ (1 / Δ) * (P.δ0 * (b - a)) := mul_le_mul_of_nonneg_left hsum_I2 (by positivity)
        _ = (2 * P.δ0 / P.c2) * H ^ (P.n + 1) * (b - a) := by rw [hinvΔ]; ring
        _ = (1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) := by
            unfold PruningParams.δ0; field_simp [P.c2_pos.ne']; ring
    linarith only [hsum_le, hsplit, hlow_card, hlow_tail]
  · intro α hα β hβd hβgt hβle hinter
    have hβ_low : β ∈ lowFin := hlow_fin.mem_toFinset.mpr ⟨hβd, hβgt, hβle, hinter⟩
    exact (Finset.mem_filter.mp hα).2 β hβ_low

/-- Step 3 of Proposition 3.1: discard `α ∈ R2` hit by more than `M₁` medium-height forbidden
balls (`ε₁ · H < H(β) ≤ H`), and pack a child subinterval of length `ℓ = κ · Ψ(H)` inside each
surviving candidate interval. -/
private lemma step3_prune_med_and_pack (P : PruningParams)
    {a b H Δ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hH_ge1 : 1 ≤ H) (hε1H_ge1 : 1 ≤ P.ε1 * H) (hH_ba : 1 ≤ H * (b - a))
    (hΔ_pos : 0 < Δ) (hdoub1 : P.Ψ (P.ε1 * H) ≤ P.D1 * P.Ψ H)
    (hD1_Ψ : P.D1 * P.Ψ H ≤ b - a) (hD1_Ψ_lt_Δ : P.D1 * P.Ψ H < Δ / 2)
    {R2 : Finset ℝ}
    (hcand_sub_ab : ∀ α ∈ R2, candidateInterval P.Ψ P.c α ⊆ Set.Icc a b)
    (hcand_sep : ∀ α ∈ R2, ∀ α' ∈ R2, α ≠ α' →
      ∀ x ∈ candidateInterval P.Ψ P.c α, ∀ y ∈ candidateInterval P.Ψ P.c α', Δ ≤ |x - y|)
    (hcand_len : ∀ α ∈ R2, (3 / 4) * P.Ψ H ≤ (α + P.Ψ (naiveHeight (α : ℂ))) - (α + P.c * P.Ψ (naiveHeight (α : ℂ)))) :
    let ℓ : ℝ := P.κ * P.Ψ H
    ∃ (R3 : Finset ℝ) (leftJ : ℝ → ℝ), R3 ⊆ R2 ∧
      (R2.card : ℝ) - (R3.card : ℝ) ≤ (1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) ∧
      (∀ α ∈ R3, Set.Icc (leftJ α) (leftJ α + ℓ) ⊆ candidateInterval P.Ψ P.c α) ∧
      (∀ α ∈ R3, ∀ β ∈ RealAlgDegLe P.n, P.ε1 * H < (naiveHeight (β : ℂ) : ℝ) →
        (naiveHeight (β : ℂ) : ℝ) ≤ H →
        Disjoint (Set.Icc (leftJ α) (leftJ α + ℓ)) (forbiddenBall P.Ψ P.c β)) := by
  classical
  intro ℓ
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hH_pos : 0 < H := by linarith only [hH_ge1]
  have hΨH_pos : 0 < P.Ψ H := P.hΨ.1 H hH_ge1
  have hℓ_pos : 0 < ℓ := mul_pos P.κ_pos hΨH_pos
  have hD1_pos : 0 < P.D1 := lt_of_lt_of_le zero_lt_one P.D1_ge_one
  have hexp_lo : -1 ≤ a - (b - a) := by linarith only [ha0, hb1]
  have hexp_hi : b + (b - a) ≤ 2 := by linarith only [ha0, hb1]
  let medSet : Set ℝ :=
    {β : ℝ | β ∈ RealAlgDegLe P.n ∧ P.ε1 * H < (naiveHeight (β : ℂ) : ℝ) ∧
      (naiveHeight (β : ℂ) : ℝ) ≤ H ∧ (forbiddenBall P.Ψ P.c β ∩ Set.Icc a b).Nonempty}
  have hmed_sub : medSet ⊆ RealAlgDegLeH P.n H ∩ Set.Icc (a - (b - a)) (b + (b - a)) := by
    intro β ⟨hβd, hβgt, hβle, x, hx_b, hx_I⟩
    have hΨ_le : P.Ψ (naiveHeight (β : ℂ)) ≤ P.D1 * P.Ψ H :=
      (P.hΨ.2 hε1H_ge1 (hε1H_ge1.trans hβgt.le) hβgt.le).trans hdoub1
    have hcΨ : P.c * P.Ψ (naiveHeight (β : ℂ)) ≤ b - a := by
      calc P.c * P.Ψ (naiveHeight (β : ℂ))
          ≤ P.c * (P.D1 * P.Ψ H) := mul_le_mul_of_nonneg_left hΨ_le P.c_pos.le
        _ ≤ 1 * (b - a) := mul_le_mul (by linarith only [P.c_le_quarter]) hD1_Ψ
            (mul_nonneg hD1_pos.le hΨH_pos.le) (by norm_num)
        _ = b - a := one_mul _
    exact ⟨⟨hβd, hβle⟩, ⟨by linarith only [hx_b.2, hx_I.1, hcΨ], by linarith only [hx_b.1, hx_I.2, hcΨ]⟩⟩
  have hmed_fin : medSet.Finite :=
    (finite_realAlgDegLeH_inter_Icc P.n P.hn (a - (b - a)) (b + (b - a)) H
      (by linarith only [hab]) hexp_lo hexp_hi hH_ge1).subset hmed_sub
  let medFin : Finset ℝ := hmed_fin.toFinset
  let hitMed (α : ℝ) : Finset ℝ :=
    medFin.filter (fun β => (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty)
  let R3 : Finset ℝ := R2.filter (fun α => (hitMed α).card ≤ P.M1)
  let B3 : Finset ℝ := R2.filter (fun α => ¬((hitMed α).card ≤ P.M1))
  have hB3_le : (B3.card : ℝ) ≤ (1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) := by
    have hmarkov : (P.M1 : ℝ) * (B3.card : ℝ) ≤ ∑ α ∈ R2, ((hitMed α).card : ℝ) := by
      calc (P.M1 : ℝ) * (B3.card : ℝ)
          = ∑ _α ∈ B3, (P.M1 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ α ∈ B3, ((hitMed α).card : ℝ) := by
            apply Finset.sum_le_sum; intro α hα
            exact_mod_cast (lt_of_not_ge (Finset.mem_filter.mp hα).2).le
        _ ≤ ∑ α ∈ R2, ((hitMed α).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have hdouble : ∑ α ∈ R2, ((hitMed α).card : ℝ) ≤ (medFin.card : ℝ) := by
      have hnat : ∑ α ∈ R2, (hitMed α).card ≤ medFin.card := by
        calc ∑ α ∈ R2, (hitMed α).card
            = ∑ α ∈ R2, ∑ β ∈ medFin, if (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty then 1 else 0 := by
                apply Finset.sum_congr rfl; intro α _; rw [show hitMed α = medFin.filter (fun β => (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty) from rfl, Finset.card_filter]
          _ = ∑ β ∈ medFin, ∑ α ∈ R2, if (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty then 1 else 0 :=
                Finset.sum_comm
          _ ≤ ∑ _β ∈ medFin, 1 := by
                apply Finset.sum_le_sum; intro β hβ
                have hβs : β ∈ medSet := hmed_fin.mem_toFinset.mp hβ
                have hHβ1 : (1 : ℝ) ≤ (naiveHeight (β : ℂ) : ℝ) := hε1H_ge1.trans hβs.2.1.le
                have hΨ_le : P.Ψ (naiveHeight (β : ℂ)) ≤ P.D1 * P.Ψ H :=
                  (P.hΨ.2 hε1H_ge1 hHβ1 hβs.2.1.le).trans hdoub1
                have hdiam : (β + P.c * P.Ψ (naiveHeight (β : ℂ))) - (β - P.c * P.Ψ (naiveHeight (β : ℂ))) < Δ := by
                  calc (β + P.c * P.Ψ (naiveHeight (β : ℂ))) - (β - P.c * P.Ψ (naiveHeight (β : ℂ)))
                      = (2 * P.c) * P.Ψ (naiveHeight (β : ℂ)) := by ring
                    _ ≤ 1 * (P.D1 * P.Ψ H) := mul_le_mul (by linarith only [P.c_le_quarter]) hΨ_le
                        (P.hΨ.1 _ hHβ1).le (by norm_num)
                    _ < Δ := by linarith only [hD1_Ψ_lt_Δ, hΔ_pos]
                rw [← Finset.card_filter]
                apply Finset.card_le_one.mpr
                intro α hα α' hα'
                have ⟨hα2, hαi⟩ := Finset.mem_filter.mp hα
                have ⟨hα'2, hα'i⟩ := Finset.mem_filter.mp hα'
                have hlr : β - P.c * P.Ψ (naiveHeight (β : ℂ)) ≤ β + P.c * P.Ψ (naiveHeight (β : ℂ)) := by
                  linarith only [mul_nonneg P.c_pos.le (P.hΨ.1 _ hHβ1).le]
                exact subsingleton_separated_intersecting_open
                  (L := fun x => x + P.c * P.Ψ (naiveHeight (x : ℂ)))
                  (R := fun x => x + P.Ψ (naiveHeight (x : ℂ)))
                  hΔ_pos hlr hdiam
                  (fun x hx y hy hne => hcand_sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
                  hα hα' hαi hα'i
          _ = medFin.card := by simp
      exact_mod_cast hnat
    have hmed_card : (medFin.card : ℝ) ≤ 6 * localCountConst P.n * H ^ (P.n + 1) * (b - a) := by
      have hfin_exp := finite_realAlgDegLeH_inter_Icc P.n P.hn (a - (b - a)) (b + (b - a)) H
        (by linarith only [hab]) hexp_lo hexp_hi hH_ge1
      have hncard := Set.ncard_le_ncard (hmed_fin.coe_toFinset.subset.trans hmed_sub) hfin_exp
      rw [Set.ncard_coe_finset] at hncard
      have hlen_exp : (b + (b - a)) - (a - (b - a)) = 3 * (b - a) := by ring
      have hcor := lemma_2_4_cor P.n P.hn (a - (b - a)) (b + (b - a)) H
        (by linarith only [hab]) hexp_lo hexp_hi hH_ge1
        (by rw [hlen_exp]; have hnn := mul_nonneg hH_pos.le hba_pos.le; linarith only [hH_ba, hnn])
      rw [hlen_exp] at hcor
      exact (Nat.cast_le.mpr hncard).trans (by linarith only [hcor])
    have hM1_pos : (0 : ℝ) < (P.M1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one P.M1_ge_one)
    have h1 : (B3.card : ℝ) ≤ (6 * localCountConst P.n / (P.M1 : ℝ)) * (H ^ (P.n + 1) * (b - a)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM1_pos]
      linarith only [hmarkov, hdouble, hmed_card]
    have h2 : 6 * localCountConst P.n / (P.M1 : ℝ) ≤ (1 / 16) * P.c1' := by
      rw [div_le_iff₀ hM1_pos]
      have hm := mul_le_mul_of_nonneg_right P.M1_ge_real P.c1'_pos.le
      rw [div_mul_cancel₀ _ P.c1'_pos.ne'] at hm
      linarith only [hm]
    calc (B3.card : ℝ)
        ≤ (6 * localCountConst P.n / (P.M1 : ℝ)) * (H ^ (P.n + 1) * (b - a)) := h1
      _ ≤ ((1 / 16) * P.c1') * (H ^ (P.n + 1) * (b - a)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) := by ring
  have hpick : ∀ α ∈ R3, ∃ x : ℝ,
      α + P.c * P.Ψ (naiveHeight (α : ℂ)) ≤ x ∧
      x + ℓ ≤ α + P.Ψ (naiveHeight (α : ℂ)) ∧
      ∀ β ∈ hitMed α, Disjoint (Set.Icc x (x + ℓ)) (forbiddenBall P.Ψ P.c β) := by
    intro α hα
    have ⟨hα2, hcard_le⟩ := Finset.mem_filter.mp hα
    let toPair : ℝ → ℝ × ℝ := fun β =>
      (β - P.c * P.Ψ (naiveHeight (β : ℂ)), β + P.c * P.Ψ (naiveHeight (β : ℂ)))
    let F : Finset (ℝ × ℝ) := (hitMed α).image toPair
    have hF_card : F.card ≤ P.M1 := Finset.card_image_le.trans hcard_le
    have hF_lt : ∀ p ∈ F, p.1 < p.2 := by
      intro p hp
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (show p ∈ (hitMed α).image toPair from hp)
      have hβs : β ∈ medSet := hmed_fin.mem_toFinset.mp (Finset.mem_filter.mp hβ).1
      have hcΨ_pos : 0 < P.c * P.Ψ (naiveHeight (β : ℂ)) :=
        mul_pos P.c_pos (P.hΨ.1 _ (hε1H_ge1.trans hβs.2.1.le))
      dsimp only [toPair]; linarith only [hcΨ_pos]
    have hsum_F : ∑ p ∈ F, (p.2 - p.1) ≤ (1 / 4) * P.Ψ H := by
      calc ∑ p ∈ F, (p.2 - p.1)
          ≤ ∑ β ∈ hitMed α, ((toPair β).2 - (toPair β).1) :=
            Finset.sum_image_le_of_nonneg fun p hp => by
              obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (show p ∈ (F : Set (ℝ × ℝ)) from hp))
              have hβs : β ∈ medSet := hmed_fin.mem_toFinset.mp (Finset.mem_filter.mp hβ).1
              have hnn := mul_nonneg P.c_pos.le (P.hΨ.1 _ (hε1H_ge1.trans hβs.2.1.le)).le
              dsimp only [toPair]; linarith only [hnn]
        _ ≤ ∑ _β ∈ hitMed α, (2 * P.c * P.D1 * P.Ψ H) := by
            apply Finset.sum_le_sum; intro β hβ
            have hβs : β ∈ medSet := hmed_fin.mem_toFinset.mp (Finset.mem_filter.mp hβ).1
            have hΨ_le : P.Ψ (naiveHeight (β : ℂ)) ≤ P.D1 * P.Ψ H :=
              (P.hΨ.2 hε1H_ge1 (hε1H_ge1.trans hβs.2.1.le) hβs.2.1.le).trans hdoub1
            have hmul := mul_le_mul_of_nonneg_left hΨ_le (show 0 ≤ 2 * P.c by linarith only [P.c_pos])
            dsimp only [toPair]; linarith only [hmul]
        _ = ((hitMed α).card : ℝ) * (2 * P.c * P.D1 * P.Ψ H) := by simp
        _ ≤ (P.M1 : ℝ) * (2 * P.c * P.D1 * P.Ψ H) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le) hD1_pos.le) hΨH_pos.le)
        _ ≤ (1 / 4) * P.Ψ H := by
            have hM1_pos : (0 : ℝ) < (P.M1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one P.M1_ge_one)
            have hm := mul_le_mul_of_nonneg_right P.c_le_med (show 0 ≤ 8 * (P.M1 : ℝ) * P.D1 by positivity)
            have hs : 1 / (8 * (P.M1 : ℝ) * P.D1) * (8 * (P.M1 : ℝ) * P.D1) = 1 :=
              one_div_mul_cancel (by positivity)
            rw [hs] at hm
            have h2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ (1 / 4) * P.Ψ H by positivity)
            linarith only [h2]
    have hpack : ((F.card : ℝ) + 1) * ℓ + ∑ p ∈ F, (p.2 - p.1) ≤
        (α + P.Ψ (naiveHeight (α : ℂ))) - (α + P.c * P.Ψ (naiveHeight (α : ℂ))) := by
      have h1 : ((F.card : ℝ) + 1) * ℓ ≤ ((P.M1 : ℝ) + 1) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hF_card 1) hℓ_pos.le
      have h2 : ((P.M1 : ℝ) + 1) * ℓ = (1 / 4) * P.Ψ H := by
        dsimp only [ℓ, PruningParams.κ]
        have hpos : (0 : ℝ) < (P.M1 : ℝ) + 1 := by positivity
        field_simp [hpos.ne']
      have hl := hcand_len α hα2
      linarith only [hl, hsum_F, h1, h2, hΨH_pos]
    obtain ⟨x, hx_lo, hx_hi, hx_disj⟩ :=
      exists_subinterval_avoiding_open_intervals F.card F rfl hF_lt _ _ ℓ hℓ_pos hpack
    exact ⟨x, hx_lo, hx_hi, fun β hβ => hx_disj (toPair β) (Finset.mem_image_of_mem toPair hβ)⟩
  choose leftJ_sub hleftJ_sub using fun α : R3 => hpick α.1 α.2
  let leftJ : ℝ → ℝ := fun α => if h : α ∈ R3 then leftJ_sub ⟨α, h⟩ else 0
  have hJ_sub : ∀ α ∈ R3, Set.Icc (leftJ α) (leftJ α + ℓ) ⊆ candidateInterval P.Ψ P.c α := by
    intro α hα y hy
    have hspec := hleftJ_sub ⟨α, hα⟩
    simp only [leftJ, hα, ↓reduceDIte] at hy ⊢
    exact ⟨hspec.1.trans hy.1, hy.2.trans hspec.2.1⟩
  refine ⟨R3, leftJ, Finset.filter_subset _ _, ?_, hJ_sub, ?_⟩
  · have hsum : R3.card + B3.card = R2.card := Finset.card_filter_add_card_filter_not _
    have hdiff : (R2.card : ℝ) - (R3.card : ℝ) = (B3.card : ℝ) := by
      have : (R3.card : ℝ) + (B3.card : ℝ) = (R2.card : ℝ) := by exact_mod_cast hsum
      linarith only [this]
    rw [hdiff]; exact hB3_le
  · intro α hα β hβd hβgt hβle
    have hα2 : α ∈ R2 := (Finset.mem_filter.mp hα).1
    by_cases hinter : (candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β).Nonempty
    · have hinter_ab : (forbiddenBall P.Ψ P.c β ∩ Set.Icc a b).Nonempty := by
        obtain ⟨x, hx1, hx2⟩ := hinter
        exact ⟨x, hx2, hcand_sub_ab α hα2 hx1⟩
      have hβ_med : β ∈ medFin := hmed_fin.mem_toFinset.mpr ⟨hβd, hβgt, hβle, hinter_ab⟩
      have hβ_hit : β ∈ hitMed α := Finset.mem_filter.mpr ⟨hβ_med, hinter⟩
      have hspec := hleftJ_sub ⟨α, hα⟩
      simp only [leftJ, hα, ↓reduceDIte]
      exact hspec.2.2 β hβ_hit
    · rw [Set.not_nonempty_iff_eq_empty] at hinter
      rw [Set.disjoint_left]
      intro x hxJ hxB
      have : x ∈ candidateInterval P.Ψ P.c α ∩ forbiddenBall P.Ψ P.c β :=
        ⟨hJ_sub α hα hxJ, hxB⟩
      simp [hinter] at this

/-- Step 4 of Proposition 3.1: Markov pruning for invariant `(I2)` above height `H`. -/
private lemma step4_prune_tail_markov (P : PruningParams)
    {a b H Δ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hH_ge1 : 1 ≤ H) (hH_ba : 1 ≤ H * (b - a))
    (hΔ_pos : 0 < Δ) (hcΨH_le_ba : P.c * P.Ψ H ≤ b - a) (h2cΨH_lt_Δ : 2 * P.c * P.Ψ H < Δ)
    {R3 : Finset ℝ} {leftJ : ℝ → ℝ}
    (hJ_ab : ∀ α ∈ R3, Set.Icc (leftJ α) (leftJ α + P.κ * P.Ψ H) ⊆ Set.Icc a b)
    (hJ_sep : ∀ α ∈ R3, ∀ α' ∈ R3, α ≠ α' →
      ∀ x ∈ Set.Icc (leftJ α) (leftJ α + P.κ * P.Ψ H),
      ∀ y ∈ Set.Icc (leftJ α') (leftJ α' + P.κ * P.Ψ H), Δ ≤ |x - y|) :
    let ℓ : ℝ := P.κ * P.Ψ H
    ∃ R_star : Finset ℝ, R_star ⊆ R3 ∧
      (R3.card : ℝ) - (R_star.card : ℝ) ≤ (1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a) ∧
      (∀ α ∈ R_star,
        Summable (fun β : HighTailSet P.n P.Ψ P.c (leftJ α) (leftJ α + ℓ) H =>
          2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))) ∧
        (∑' β : HighTailSet P.n P.Ψ P.c (leftJ α) (leftJ α + ℓ) H,
          2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))) ≤ P.δ0 * ℓ) := by
  classical
  intro ℓ
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hH_pos : 0 < H := by linarith only [hH_ge1]
  have hΨH_pos : 0 < P.Ψ H := P.hΨ.1 H hH_ge1
  have hℓ_pos : 0 < ℓ := mul_pos P.κ_pos hΨH_pos
  have hC_pos : 0 < localCountConst P.n := P.localCountConst_pos
  have hA_pos : 0 < P.A := lt_trans zero_lt_one P.hA_gt
  have hexp_lo : -1 ≤ a - (b - a) := by linarith only [ha0, hb1]
  have hexp_hi : b + (b - a) ≤ 2 := by linarith only [ha0, hb1]
  have hB_r : ∀ r : ℕ,
      ((RealAlgDegLeH P.n ((2 : ℝ) ^ (r + 1) * H) ∩ Set.Icc (a - (b - a)) (b + (b - a))).ncard : ℝ) ≤
        (6 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * H ^ (P.n + 1) * (b - a)) *
          (2 : ℝ) ^ (r * (P.n + 1)) := by
    intro r
    have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hHr : 1 ≤ (2 : ℝ) ^ (r + 1) * H := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ (r + 1) * H := mul_le_mul h2r hH_ge1 zero_le_one (by positivity)
    have hlen_exp : (b + (b - a)) - (a - (b - a)) = 3 * (b - a) := by ring
    have hcor := lemma_2_4_cor P.n P.hn (a - (b - a)) (b + (b - a)) ((2 : ℝ) ^ (r + 1) * H)
      (by linarith only [hab]) hexp_lo hexp_hi hHr (by
        rw [hlen_exp]
        have h1 : H ≤ (2 : ℝ) ^ (r + 1) * H := le_mul_of_one_le_left hH_pos.le h2r
        have h2 : H * (b - a) ≤ ((2 : ℝ) ^ (r + 1) * H) * (b - a) :=
          mul_le_mul_of_nonneg_right h1 hba_pos.le
        have h3 : 0 ≤ ((2 : ℝ) ^ (r + 1) * H) * (b - a) := by positivity
        linarith only [hH_ba, h2, h3])
    rw [hlen_exp] at hcor
    have hrhs : 2 * localCountConst P.n * ((2 : ℝ) ^ (r + 1) * H) ^ (P.n + 1) * (3 * (b - a)) =
        (6 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * H ^ (P.n + 1) * (b - a)) * (2 : ℝ) ^ (r * (P.n + 1)) := by
      rw [mul_pow, ← pow_mul, show (r + 1) * (P.n + 1) = (P.n + 1) + r * (P.n + 1) by ring, pow_add]
      ring
    linarith only [hcor, hrhs]
  obtain ⟨hSall_summ, hSall_le0⟩ := tail_sum_bound_general (n := P.n) P.hn P.hΨ P.hA P.c_pos hab.le
    hH_ge1 hexp_lo hexp_hi hcΨH_le_ba hB_r
  have hSall_le : (∑' β : HighTailSet P.n P.Ψ P.c a b H, 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))) ≤
      12 * P.c * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * H ^ (P.n + 1) * (b - a) * P.Ψ H := by
    have heq : 2 * P.c * (6 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * H ^ (P.n + 1) * (b - a)) * (P.A * P.Ψ H) =
        12 * P.c * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * H ^ (P.n + 1) * (b - a) * P.Ψ H := by ring
    exact hSall_le0.trans_eq heq
  let S_all := HighTailSet P.n P.Ψ P.c a b H
  let tailSum (α : ℝ) : ℝ :=
    ∑' β : HighTailSet P.n P.Ψ P.c (leftJ α) (leftJ α + ℓ) H, 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))
  have htail_summ : ∀ α ∈ R3,
      Summable (fun β : HighTailSet P.n P.Ψ P.c (leftJ α) (leftJ α + ℓ) H =>
        2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))) := by
    intro α hα
    let f : HighTailSet P.n P.Ψ P.c (leftJ α) (leftJ α + ℓ) H → S_all := fun β =>
      ⟨β.1, β.2.1, β.2.2.1, β.2.2.2.mono (Set.inter_subset_inter_right _ (hJ_ab α hα))⟩
    have hf_inj : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun z : S_all => z.1) h)
    have hcomp := (hSall_summ : Summable (fun β : S_all => 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)))).comp_injective hf_inj
    exact hcomp
  have htail_nn : ∀ α ∈ R3, 0 ≤ tailSum α := fun _ _ =>
    tsum_nonneg fun β => mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le)
      (P.hΨ.1 _ (hH_ge1.trans β.2.2.1.le)).le
  have hsum_tails_le : ∑ α ∈ R3, tailSum α ≤
      12 * P.c * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * H ^ (P.n + 1) * (b - a) * P.Ψ H := by
    let ind (α : ℝ) (β : S_all) : ℝ :=
      if (forbiddenBall P.Ψ P.c β.1 ∩ Set.Icc (leftJ α) (leftJ α + ℓ)).Nonempty
      then 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) else 0
    have hind_summ : ∀ α ∈ R3, Summable (ind α) := by
      intro α _
      refine Summable.of_nonneg_of_le (fun β => ?_) (fun β => ?_) hSall_summ
      · dsimp only [ind]; split_ifs
        · exact mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le) (P.hΨ.1 _ (hH_ge1.trans β.2.2.1.le)).le
        · exact le_rfl
      · dsimp only [ind]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le) (P.hΨ.1 _ (hH_ge1.trans β.2.2.1.le)).le
    have htsum_eq : ∀ α ∈ R3, tailSum α = ∑' β : S_all, ind α β := by
      intro α hα
      let f : HighTailSet P.n P.Ψ P.c (leftJ α) (leftJ α + ℓ) H → S_all := fun β =>
        ⟨β.1, β.2.1, β.2.2.1, β.2.2.2.mono (Set.inter_subset_inter_right _ (hJ_ab α hα))⟩
      have hf_inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : S_all => z.1) h)
      have hsymm := hf_inj.tsum_eq (f := ind α) (fun β hne => by
        rw [Function.mem_support] at hne
        dsimp only [ind] at hne
        split_ifs at hne with h
        · exact ⟨⟨β.1, β.2.1, β.2.2.1, h⟩, rfl⟩
        · exact (hne rfl).elim)
      dsimp only [tailSum]; rw [← hsymm]
      congr 1; ext β; simp only [ind, f, β.2.2.2, ↓reduceIte]
    have hstep : ∑ α ∈ R3, tailSum α ≤ ∑' β : S_all, 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) := by
      calc ∑ α ∈ R3, tailSum α
          = ∑ α ∈ R3, ∑' β : S_all, ind α β := Finset.sum_congr rfl htsum_eq
        _ = ∑' β : S_all, ∑ α ∈ R3, ind α β := (Summable.tsum_finsetSum hind_summ).symm
        _ ≤ ∑' β : S_all, 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) := by
            apply (summable_sum hind_summ).tsum_le_tsum _ hSall_summ
            intro β
            have hΨ_le : P.Ψ (naiveHeight (β.1 : ℂ)) ≤ P.Ψ H :=
              P.hΨ.2 hH_ge1 (hH_ge1.trans β.2.2.1.le) β.2.2.1.le
            have hdiam : (β.1 + P.c * P.Ψ (naiveHeight (β.1 : ℂ))) -
                (β.1 - P.c * P.Ψ (naiveHeight (β.1 : ℂ))) < Δ := by
              have h1 := mul_le_mul_of_nonneg_left hΨ_le (show 0 ≤ 2 * P.c by linarith only [P.c_pos])
              linarith only [h1, h2cΨH_lt_Δ]
            have hlr : β.1 - P.c * P.Ψ (naiveHeight (β.1 : ℂ)) ≤
                β.1 + P.c * P.Ψ (naiveHeight (β.1 : ℂ)) := by
              linarith only [mul_nonneg P.c_pos.le (P.hΨ.1 _ (hH_ge1.trans β.2.2.1.le)).le]
            let hitF := R3.filter (fun α => (forbiddenBall P.Ψ P.c β.1 ∩ Set.Icc (leftJ α) (leftJ α + ℓ)).Nonempty)
            have hhit_le1 : hitF.card ≤ 1 := Finset.card_le_one.mpr fun α hα α' hα' => by
              have ⟨hαF, hαi⟩ := Finset.mem_filter.mp hα
              have ⟨hα'F, hα'i⟩ := Finset.mem_filter.mp hα'
              exact subsingleton_separated_intersecting_open (L := leftJ) (R := fun x => leftJ x + ℓ)
                hΔ_pos hlr hdiam hJ_sep hαF hα'F (by rwa [Set.inter_comm]) (by rwa [Set.inter_comm])
            have hsum_eq : ∑ α ∈ R3, ind α β =
                (hitF.card : ℝ) * (2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))) := by
              simp [ind, hitF, Finset.sum_ite]
            rw [hsum_eq]
            have hnn : 0 ≤ 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) :=
              mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le) (P.hΨ.1 _ (hH_ge1.trans β.2.2.1.le)).le
            have hcard_r : (hitF.card : ℝ) ≤ 1 := by exact_mod_cast hhit_le1
            calc (hitF.card : ℝ) * (2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)))
                ≤ 1 * (2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ))) := mul_le_mul_of_nonneg_right hcard_r hnn
              _ = 2 * P.c * P.Ψ (naiveHeight (β.1 : ℂ)) := one_mul _
    exact hstep.trans hSall_le
  let R_star : Finset ℝ := R3.filter (fun α => tailSum α ≤ P.δ0 * ℓ)
  let B4 : Finset ℝ := R3.filter (fun α => ¬(tailSum α ≤ P.δ0 * ℓ))
  refine ⟨R_star, Finset.filter_subset _ _, ?_, ?_⟩
  · have hsum : R_star.card + B4.card = R3.card := Finset.card_filter_add_card_filter_not _
    have hdiff : (R3.card : ℝ) - (R_star.card : ℝ) = (B4.card : ℝ) := by
      have : (R_star.card : ℝ) + (B4.card : ℝ) = (R3.card : ℝ) := by exact_mod_cast hsum
      linarith only [this]
    rw [hdiff]
    have hδℓ_pos : 0 < P.δ0 * ℓ := mul_pos P.δ0_pos hℓ_pos
    have hmarkov : (P.δ0 * ℓ) * (B4.card : ℝ) ≤ ∑ α ∈ R3, tailSum α := by
      calc (P.δ0 * ℓ) * (B4.card : ℝ)
          = ∑ _α ∈ B4, (P.δ0 * ℓ) := by simp [mul_comm]
        _ ≤ ∑ α ∈ B4, tailSum α := by
            apply Finset.sum_le_sum; intro α hα; exact (lt_of_not_ge (Finset.mem_filter.mp hα).2).le
        _ ≤ ∑ α ∈ R3, tailSum α :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun α hα _ => htail_nn α hα)
    have hc_bound := mul_le_mul_of_nonneg_right P.c_le_tail
      (show 0 ≤ 192 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A by positivity)
    have hsimp : P.c1' * P.δ0 * P.κ / (192 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A) *
        (192 * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A) = P.c1' * P.δ0 * P.κ :=
      div_mul_cancel₀ _ (by positivity)
    rw [hsimp] at hc_bound
    have hmul_rhs :
        12 * P.c * localCountConst P.n * (2 : ℝ) ^ (P.n + 1) * P.A * H ^ (P.n + 1) * (b - a) * P.Ψ H ≤
        (P.δ0 * ℓ) * ((1 / 16) * P.c1' * H ^ (P.n + 1) * (b - a)) := by
      have hfactor : 0 ≤ H ^ (P.n + 1) * (b - a) * P.Ψ H := by positivity
      have h1 := mul_le_mul_of_nonneg_right hc_bound hfactor
      dsimp only [ℓ]
      linarith only [h1]
    exact le_of_mul_le_mul_left ((hmarkov.trans hsum_tails_le).trans hmul_rhs) hδℓ_pos
  · intro α hα
    exact ⟨htail_summ α (Finset.mem_filter.mp hα).1, (Finset.mem_filter.mp hα).2⟩

/-- **Proposition 3.1 (Inductive Child Selection)** (manuscript pp. 11–14):
Given an interval `[a, b]` satisfying invariants `(I1)–(I3)` at height `Hprev` and the
Corollary 2.3 regular-system hypothesis on the concentric half-interval
`Ĩ = [a + (b - a) / 4, b - (b - a) / 4]`, there exists `T_star : ℕ` such that for every
`T ≥ T_star`, setting `H := 2^n · T^{1/(n+1)}`, `ℓ := κ · Ψ(H)`, and
`Δ := (c₂ / 2) · H^{-(n+1)}`, there exist a finite set `R_star : Finset ℝ` and left endpoints
`leftJ : ℝ → ℝ` satisfying `(P1)–(P4)`. -/
theorem proposition_3_1_inductive_child_selection (P : PruningParams)
    (a b Hprev : ℝ)
    (hinv : SatisfiesInvariants P.n P.Ψ P.c P.δ0 P.κ a b Hprev)
    (hreg : ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      let H : ℝ := (2 : ℝ) ^ P.n * (T : ℝ) ^ ((1 : ℝ) / ((P.n : ℝ) + 1))
      ∃ R : Finset ℝ,
        (∀ α ∈ R, α ∈ RealAlgDeg P.n) ∧
        (∀ α ∈ R, (naiveHeight (α : ℂ) : ℝ) ≤ H) ∧
        (∀ α ∈ R, α ∈ Set.Icc (a + (b - a) / 4) (b - (b - a) / 4)) ∧
        (∀ α ∈ R, ∀ α' ∈ R, α ≠ α' → P.c2 * H ^ (-((P.n : ℝ) + 1)) ≤ |α - α'|) ∧
        P.c1' * H ^ (P.n + 1) * (b - a) ≤ (R.card : ℝ)) :
    ∃ T_star : ℕ, ∀ T : ℕ, T_star ≤ T →
      let H : ℝ := (2 : ℝ) ^ P.n * (T : ℝ) ^ ((1 : ℝ) / ((P.n : ℝ) + 1))
      let ℓ : ℝ := P.κ * P.Ψ H
      let Δ : ℝ := (P.c2 / 2) * H ^ (-((P.n : ℝ) + 1))
      ∃ (R_star : Finset ℝ) (leftJ : ℝ → ℝ),
        (∀ α ∈ R_star,
          α ∈ RealAlgDeg P.n ∧
          P.ε0 * H ≤ (naiveHeight (α : ℂ) : ℝ) ∧
          (naiveHeight (α : ℂ) : ℝ) ≤ H ∧
          Set.Icc (leftJ α) (leftJ α + ℓ) ⊆ candidateInterval P.Ψ P.c α ∧
          candidateInterval P.Ψ P.c α ⊆ Set.Icc a b) ∧
        (∀ α ∈ R_star, ∀ α' ∈ R_star, α ≠ α' →
          ∀ x ∈ Set.Icc (leftJ α) (leftJ α + ℓ),
          ∀ y ∈ Set.Icc (leftJ α') (leftJ α' + ℓ),
          Δ ≤ |x - y|) ∧
        ((1 / 2) * P.c1' * H ^ (P.n + 1) * (b - a) ≤ (R_star.card : ℝ)) ∧
        (∀ α ∈ R_star,
          SatisfiesInvariants P.n P.Ψ P.c P.δ0 P.κ (leftJ α) (leftJ α + ℓ) H) := by
  classical
  obtain ⟨ha0, hab, hb1, hI1, ⟨hI2_summ, hI2_le⟩, _hI3⟩ := hinv
  obtain ⟨T0, hT0⟩ := hreg
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hA_pos : 0 < P.A := lt_trans zero_lt_one P.hA_gt
  have hD0_pos : 0 < P.D0 := lt_of_lt_of_le zero_lt_one P.D0_ge_one
  have hD1_pos : 0 < P.D1 := lt_of_lt_of_le zero_lt_one P.D1_ge_one
  have hDmax_pos : 0 < max P.D0 P.D1 := lt_of_lt_of_le hD0_pos (le_max_left _ _)
  have hH_tend : Tendsto (fun T : ℕ => (2 : ℝ) ^ P.n * (T : ℝ) ^ ((1 : ℝ) / ((P.n : ℝ) + 1)))
      atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have hdecay : Tendsto (fun H : ℝ => H ^ (P.n + 1) * P.Ψ H) atTop (nhds 0) :=
    lemma_2_6_i_tendsto_zero P.hΨ ⟨P.A, hA_pos, P.hA⟩
  have hΨ_tend : Tendsto P.Ψ atTop (nhds 0) :=
    squeeze_zero'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH; exact (P.hΨ.1 H hH).le)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH; exact le_mul_of_one_le_left (P.hΨ.1 H hH).le (one_le_pow₀ hH))
      hdecay
  have hev_fix : ∀ᶠ H' : ℝ in atTop, 1 ≤ H' ∧ P.c * P.Ψ H' ≤ b - a := by
    filter_upwards [hΨ_tend.eventually (gt_mem_nhds (div_pos hba_pos P.c_pos)), eventually_ge_atTop (1 : ℝ)]
      with H' h1 h2
    exact ⟨h2, (mul_lt_mul_of_pos_left h1 P.c_pos).le.trans_eq (mul_div_cancel₀ _ P.c_pos.ne')⟩
  obtain ⟨H_fix0, hH_fix0⟩ := eventually_atTop.mp hev_fix
  let H_fix : ℝ := max H_fix0 1
  have hH_fix_ge1 : 1 ≤ H_fix := le_max_right _ _
  have hH_fix_bound : P.c * P.Ψ H_fix ≤ b - a := (hH_fix0 H_fix (le_max_left _ _)).2
  let N_fix : ℝ := ((RealAlgDegLeH P.n H_fix ∩ Set.Icc (-1) 2).ncard : ℝ)
  let hH_thresh : ℝ :=
    max (max (max ((2 : ℝ) ^ doublingExp P.ε0) ((2 : ℝ) ^ doublingExp P.ε1)) 2)
        (max (1 / (P.ε1 * (b - a))) (1 / (P.ε0 * (b - a))))
  have hev_H : ∀ᶠ H : ℝ in atTop,
      hH_thresh ≤ H ∧
      H ^ (P.n + 1) * P.Ψ H < P.c2 / (4 * max P.D0 P.D1) ∧
      P.D0 * P.Ψ H ≤ (b - a) / 4 ∧
      P.D1 * P.Ψ H ≤ b - a ∧
      N_fix ≤ (P.c1' / 16) * H ^ (P.n + 1) * (b - a) := by
    filter_upwards [eventually_ge_atTop hH_thresh,
      hdecay.eventually (gt_mem_nhds (div_pos P.c2_pos (by positivity : 0 < 4 * max P.D0 P.D1))),
      hΨ_tend.eventually (gt_mem_nhds (div_pos hba_pos (by positivity : 0 < 4 * P.D0))),
      hΨ_tend.eventually (gt_mem_nhds (div_pos hba_pos hD1_pos)),
      (tendsto_pow_atTop (Nat.succ_ne_zero P.n)).eventually_ge_atTop
        (N_fix / ((P.c1' / 16) * (b - a)))] with H h1 h2 h3 h4 h5
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_left h3 hD0_pos
      have hs : P.D0 * ((b - a) / (4 * P.D0)) = (b - a) / 4 := by field_simp [hD0_pos.ne']
      linarith only [this, hs]
    · have := mul_lt_mul_of_pos_left h4 hD1_pos
      have hs : P.D1 * ((b - a) / P.D1) = b - a := by field_simp [hD1_pos.ne']
      linarith only [this, hs]
    · have hpos : 0 < (P.c1' / 16) * (b - a) := mul_pos (div_pos P.c1'_pos (by norm_num)) hba_pos
      have h5' : N_fix ≤ H ^ (P.n + 1) * ((P.c1' / 16) * (b - a)) := (div_le_iff₀ hpos).mp h5
      linarith only [h5']
  obtain ⟨T_star, hT_star⟩ := eventually_atTop.mp ((eventually_ge_atTop T0).and (hH_tend.eventually hev_H))
  refine ⟨T_star, fun T hT => ?_⟩
  obtain ⟨hT_ge0, hH_ge, hH_decay, hD0_Ψ, hD1_Ψ, hN_fix_le⟩ := hT_star T hT
  set H : ℝ := (2 : ℝ) ^ P.n * (T : ℝ) ^ ((1 : ℝ) / ((P.n : ℝ) + 1))
  set ℓ : ℝ := P.κ * P.Ψ H
  set Δ : ℝ := (P.c2 / 2) * H ^ (-((P.n : ℝ) + 1))
  have hH_2pow0 : (2 : ℝ) ^ doublingExp P.ε0 ≤ H :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hH_ge
  have hH_2pow1 : (2 : ℝ) ^ doublingExp P.ε1 ≤ H :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hH_ge
  have hH_ge1 : (1 : ℝ) ≤ H := by
    have : (2 : ℝ) ≤ H := ((le_max_right _ _).trans (le_max_left _ _)).trans hH_ge
    linarith only [this]
  have hH_pos : 0 < H := by linarith only [hH_ge1]
  have hH_ε1_ba : 1 ≤ (P.ε1 * H) * (b - a) := by
    have h1 : 1 / (P.ε1 * (b - a)) ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH_ge
    have := (div_le_iff₀ (mul_pos P.ε1_pos hba_pos)).mp h1; linarith only [this]
  have hH_ε0_ba : 1 ≤ (P.ε0 * H) * (b - a) := by
    have h1 : 1 / (P.ε0 * (b - a)) ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH_ge
    have := (div_le_iff₀ (mul_pos P.ε0_pos hba_pos)).mp h1; linarith only [this]
  have hH_ba : 1 ≤ H * (b - a) := by
    calc (1 : ℝ) ≤ (P.ε0 * H) * (b - a) := hH_ε0_ba
      _ ≤ (1 * H) * (b - a) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right P.ε0_lt_one.le hH_pos.le) hba_pos.le
      _ = H * (b - a) := by ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hε0H_ge1 : 1 ≤ P.ε0 * H := by
    have hinv : 1 / P.ε0 ≤ (2 : ℝ) ^ doublingExp P.ε0 := by
      calc 1 / P.ε0 = Real.exp (Real.log (1 / P.ε0)) := (Real.exp_log (div_pos one_pos P.ε0_pos)).symm
        _ ≤ Real.exp ((doublingExp P.ε0 : ℝ) * Real.log 2) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp (Nat.le_ceil _))
        _ = (2 : ℝ) ^ doublingExp P.ε0 := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    exact ((div_le_iff₀ P.ε0_pos).mp (hinv.trans hH_2pow0)).trans_eq (mul_comm _ _)
  have hε1H_ge1 : 1 ≤ P.ε1 * H := by
    have hinv : 1 / P.ε1 ≤ (2 : ℝ) ^ doublingExp P.ε1 := by
      calc 1 / P.ε1 = Real.exp (Real.log (1 / P.ε1)) := (Real.exp_log (div_pos one_pos P.ε1_pos)).symm
        _ ≤ Real.exp ((doublingExp P.ε1 : ℝ) * Real.log 2) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp (Nat.le_ceil _))
        _ = (2 : ℝ) ^ doublingExp P.ε1 := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    exact ((div_le_iff₀ P.ε1_pos).mp (hinv.trans hH_2pow1)).trans_eq (mul_comm _ _)
  have hdoub0 : P.Ψ (P.ε0 * H) ≤ P.D0 * P.Ψ H :=
    lemma_2_6_ii P.hΨ P.hD_ge P.hD P.ε0_pos P.ε0_lt_one hH_2pow0
  have hdoub1 : P.Ψ (P.ε1 * H) ≤ P.D1 * P.Ψ H :=
    lemma_2_6_ii P.hΨ P.hD_ge P.hD P.ε1_pos P.ε1_lt_one hH_2pow1
  have hΨH_pos : 0 < P.Ψ H := P.hΨ.1 H hH_ge1
  have hℓ_pos : 0 < ℓ := mul_pos P.κ_pos hΨH_pos
  have hrpow_eq : H ^ (-((P.n : ℝ) + 1)) = (H ^ (P.n + 1))⁻¹ := by
    rw [Real.rpow_neg hH_pos.le]; congr 1
    rw [show (P.n : ℝ) + 1 = ((P.n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; rw [hrpow_eq]; have := P.c2_pos; positivity
  have hinvΔ : 1 / Δ = (2 / P.c2) * H ^ (P.n + 1) := by
    dsimp only [Δ]; rw [hrpow_eq]; field_simp [P.c2_pos.ne', (pow_pos hH_pos (P.n + 1)).ne']
  have hDmax_Ψ_lt : max P.D0 P.D1 * P.Ψ H < Δ / 2 := by
    have h1 : H ^ (P.n + 1) * (max P.D0 P.D1 * P.Ψ H) < P.c2 / 4 := by
      have h2 := mul_lt_mul_of_pos_left hH_decay hDmax_pos
      have hs : max P.D0 P.D1 * (P.c2 / (4 * max P.D0 P.D1)) = P.c2 / 4 := by field_simp [hDmax_pos.ne']
      linarith only [h2, hs]
    have h3 : max P.D0 P.D1 * P.Ψ H < (P.c2 / 4) * (H ^ (P.n + 1))⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ (pow_pos hH_pos (P.n + 1))]; linarith only [h1]
    dsimp only [Δ]; rw [hrpow_eq]; linarith only [h3]
  have hD0_Ψ_lt_Δ : P.D0 * P.Ψ H < Δ / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hΨH_pos.le) hDmax_Ψ_lt
  have hD1_Ψ_lt_Δ : P.D1 * P.Ψ H < Δ / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hΨH_pos.le) hDmax_Ψ_lt
  have hcΨH_le_ba : P.c * P.Ψ H ≤ b - a := by
    have hΨ_le : P.Ψ H ≤ b - a := by
      have := mul_le_mul_of_nonneg_right P.D1_ge_one hΨH_pos.le; linarith only [this, hD1_Ψ]
    calc P.c * P.Ψ H ≤ 1 * (b - a) := mul_le_mul (by linarith only [P.c_le_quarter]) hΨ_le hΨH_pos.le zero_le_one
      _ = b - a := one_mul _
  have h2cΨH_lt_Δ : 2 * P.c * P.Ψ H < Δ := by
    have hΨ_lt : P.Ψ H < Δ / 2 := by
      have := mul_le_mul_of_nonneg_right P.D0_ge_one hΨH_pos.le; linarith only [this, hD0_Ψ_lt_Δ]
    have h1 := mul_le_mul_of_nonneg_right (show 2 * P.c ≤ 1 by linarith only [P.c_le_quarter]) hΨH_pos.le
    linarith only [h1, hΨ_lt, hΔ_pos]
  obtain ⟨R, hR_deg, hR_ht, hR_in, hR_sep, hR_card⟩ := hT0 T hT_ge0
  let R1 : Finset ℝ := R.filter (fun α => P.ε0 * H ≤ (naiveHeight (α : ℂ) : ℝ))
  have ⟨hloss1, hcand_sub_ab, hcand_sep, hcand_len⟩ :=
    step1_prune_height_floor P ha0 hab hb1 hH_ge1 hε0H_ge1 hH_ε0_ba hΔ_pos hdoub0 hD0_Ψ hD0_Ψ_lt_Δ
      hR_deg hR_ht hR_in (fun α hα α' hα' hne => by have := hR_sep α hα α' hα' hne; dsimp only [Δ]; linarith only [this])
  obtain ⟨R2, hR2_sub, hloss2, hR2_low⟩ :=
    step2_prune_low_balls P ha0 hab hb1 hH_pos hε1H_ge1 hH_ε1_ba hΔ_pos hinvΔ
      hH_fix_ge1 hH_fix_bound le_rfl hN_fix_le hI2_summ hI2_le hcand_sep
  obtain ⟨R3, leftJ, hR3_sub, hloss3, hJ_sub, hR3_med⟩ :=
    step3_prune_med_and_pack P ha0 hab hb1 hH_ge1 hε1H_ge1 hH_ba hΔ_pos hdoub1 hD1_Ψ hD1_Ψ_lt_Δ
      (fun α hα => hcand_sub_ab α (hR2_sub hα))
      (fun α hα α' hα' hne => hcand_sep α (hR2_sub hα) α' (hR2_sub hα') hne)
      (fun α hα => hcand_len α (hR2_sub hα))
  have hJ_ab : ∀ α ∈ R3, Set.Icc (leftJ α) (leftJ α + ℓ) ⊆ Set.Icc a b :=
    fun α hα => (hJ_sub α hα).trans (hcand_sub_ab α (hR2_sub (hR3_sub hα)))
  have hJ_sep : ∀ α ∈ R3, ∀ α' ∈ R3, α ≠ α' →
      ∀ x ∈ Set.Icc (leftJ α) (leftJ α + ℓ),
      ∀ y ∈ Set.Icc (leftJ α') (leftJ α' + ℓ), Δ ≤ |x - y| :=
    fun α hα α' hα' hne x hx y hy =>
      hcand_sep α (hR2_sub (hR3_sub hα)) α' (hR2_sub (hR3_sub hα')) hne x (hJ_sub α hα hx) y (hJ_sub α' hα' hy)
  obtain ⟨R_star, hRstar_sub, hloss4, hRstar_I2⟩ :=
    step4_prune_tail_markov P ha0 hab hb1 hH_ge1 hH_ba hΔ_pos hcΨH_le_ba h2cΨH_lt_Δ hJ_ab hJ_sep
  refine ⟨R_star, leftJ, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have hα3 : α ∈ R3 := hRstar_sub hα
    have hα1 : α ∈ R1 := hR2_sub (hR3_sub hα3)
    have hαR : α ∈ R := (Finset.mem_filter.mp hα1).1
    exact ⟨hR_deg α hαR, (Finset.mem_filter.mp hα1).2, hR_ht α hαR, hJ_sub α hα3, hcand_sub_ab α hα1⟩
  · intro α hα α' hα' hne
    exact hJ_sep α (hRstar_sub hα) α' (hRstar_sub hα') hne
  · linarith only [hR_card, hloss1, hloss2, hloss3, hloss4,
      mul_nonneg (mul_nonneg P.c1'_pos.le (pow_nonneg hH_pos.le (P.n + 1))) hba_pos.le]
  · intro α hα
    have hα3 : α ∈ R3 := hRstar_sub hα
    have hα2 : α ∈ R2 := hR3_sub hα3
    have hleft_mem : leftJ α ∈ Set.Icc a b := hJ_ab α hα3 ⟨le_rfl, by linarith only [hℓ_pos]⟩
    have hright_mem : leftJ α + ℓ ∈ Set.Icc a b := hJ_ab α hα3 ⟨by linarith only [hℓ_pos], le_rfl⟩
    refine ⟨ha0.trans hleft_mem.1, by linarith only [hℓ_pos], hright_mem.2.trans hb1, ?_, ?_, fun _ => by ring⟩
    · intro β hβd hβle
      by_cases h1 : (naiveHeight (β : ℂ) : ℝ) ≤ Hprev
      · exact (hI1 β hβd h1).mono_left (hJ_ab α hα3)
      · have hgt : Hprev < (naiveHeight (β : ℂ) : ℝ) := lt_of_not_ge h1
        by_cases h2 : (naiveHeight (β : ℂ) : ℝ) ≤ P.ε1 * H
        · by_cases hinter : (forbiddenBall P.Ψ P.c β ∩ Set.Icc a b).Nonempty
          · exact (hR2_low α hα2 β hβd hgt h2 hinter).mono_left (hJ_sub α hα3)
          · rw [Set.not_nonempty_iff_eq_empty] at hinter
            rw [Set.disjoint_left]; intro x hxJ hxB
            have : x ∈ forbiddenBall P.Ψ P.c β ∩ Set.Icc a b := ⟨hxB, hJ_ab α hα3 hxJ⟩
            simp [hinter] at this
        · exact hR3_med α hα3 β hβd (lt_of_not_ge h2) hβle
    · have hI2 := hRstar_I2 α hα
      exact ⟨hI2.1, by simpa only [add_sub_cancel_left] using hI2.2⟩

end ExactOrderAlgebraic
