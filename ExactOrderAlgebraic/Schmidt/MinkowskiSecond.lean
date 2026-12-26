import ExactOrderAlgebraic.Schmidt.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Minkowski's Second Theorem, Mahler's Upper Bound, and Davenport's Lemma

Formalizes the remaining geometry-of-numbers theorems for Schmidt's Subspace Theorem
(Schmidt 1980, Ch. IV):
1. Successive minima positivity, Minkowski's First Theorem upper bound, and attainment by
   `m` linearly independent integer vectors `v_0, ..., v_{m-1} ∈ ℤ^m`.
2. Minkowski's Second Theorem for symmetric parallelepipeds:
   `(∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i) ≤ |M.det|`.
3. Mahler's Upper Transference Bound:
   `succMin M A k * succMin (dualMatrix M) (fun i => (A i)⁻¹) (Fin.rev k) ≤ (Nat.factorial m : ℝ)`.
4. Davenport's Lemma / pivot lower bound and balanced rescaling factors.
-/

open Matrix MeasureTheory Set ENNReal
open scoped BigOperators Pointwise

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ## Section 1: Finiteness of lattice points and successive minima realization -/

/-- For invertible `M` and any bound `r`, the set of integer vectors in
`r • parallelepiped M A` is finite. -/
lemma finite_intVec_in_parallelepiped {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) (r : ℝ) :
    {v : Fin m → ℤ | ∀ i : Fin m, |(M.mulVec (intVecToReal v)) i| ≤ r * A i}.Finite := by
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let B : ℝ := Finset.univ.sum fun i : Fin m =>
    (Finset.univ.sup' (by
      exact ⟨i, Finset.mem_univ i⟩) (fun j : Fin m => |M⁻¹ j i|)) * (max r 0 * A i)
  let N : ℤ := ⌈B⌉
  refine (Set.Finite.pi fun _ : Fin m => Set.finite_Icc (-N) N).subset ?_
  intro v hv j _
  have hv_eq : intVecToReal v = M⁻¹.mulVec (M.mulVec (intVecToReal v)) := by
    rw [mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]
  have hbound : |(v j : ℝ)| ≤ B := by
    have h1 : (v j : ℝ) = ∑ i : Fin m, M⁻¹ j i * (M.mulVec (intVecToReal v)) i := by
      have := congrFun hv_eq j
      simpa [intVecToReal, mulVec, dotProduct] using this
    rw [h1]
    calc |∑ i : Fin m, M⁻¹ j i * (M.mulVec (intVecToReal v)) i|
        ≤ ∑ i : Fin m, |M⁻¹ j i * (M.mulVec (intVecToReal v)) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |M⁻¹ j i| * |(M.mulVec (intVecToReal v)) i| := by
          apply Finset.sum_congr rfl; intro i _; exact abs_mul _ _
      _ ≤ ∑ i : Fin m,
            (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j' : Fin m => |M⁻¹ j' i|) *
            (max r 0 * A i) := by
          apply Finset.sum_le_sum; intro i _
          apply mul_le_mul
          · exact Finset.le_sup' (fun j' : Fin m => |M⁻¹ j' i|) (Finset.mem_univ j)
          · calc |(M.mulVec (intVecToReal v)) i|
                ≤ r * A i := hv i
              _ ≤ max r 0 * A i := mul_le_mul_of_nonneg_right (le_max_left r 0) (hA i).le
          · exact abs_nonneg _
          · exact (abs_nonneg (M⁻¹ j i)).trans
              (Finset.le_sup' (fun j' : Fin m => |M⁻¹ j' i|) (Finset.mem_univ j))
  have hN : B ≤ (N : ℝ) := Int.le_ceil B
  have habs : |(v j : ℝ)| ≤ (N : ℝ) := hbound.trans hN
  rw [abs_le] at habs
  constructor
  · exact_mod_cast habs.1
  · exact_mod_cast habs.2

/-- For invertible `M` and positive `A`, the first successive minimum is strictly positive. -/
theorem succMin_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) {A : Fin m → ℝ} (hA : ∀ i, 0 < A i) (k : Fin m) :
    0 < succMin M A k := by
  have h0_le : succMin M A ⟨0, k.pos⟩ ≤ succMin M A k :=
    succMin_mono M hA (Nat.zero_le k.1)
  refine lt_of_lt_of_le ?_ h0_le
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let S : Set (Fin m → ℤ) :=
    {v | v ≠ 0 ∧ ∀ i : Fin m, |(M.mulVec (intVecToReal v)) i| ≤ 1 * A i}
  have hS_fin : S.Finite :=
    (finite_intVec_in_parallelepiped hdet A hA 1).subset (fun _ hv => hv.2)
  have hpos_of_ne : ∀ v : Fin m → ℤ, v ≠ 0 →
      0 < Finset.univ.sup' ⟨⟨0, k.pos⟩, Finset.mem_univ _⟩
        (fun i : Fin m => |(M.mulVec (intVecToReal v)) i| / A i) := by
    intro v hv
    have hMv : M.mulVec (intVecToReal v) ≠ 0 := by
      intro h0
      apply intVecToReal_ne_zero hv
      rw [← one_mulVec (intVecToReal v), ← nonsing_inv_mul M hM, ← mulVec_mulVec, h0, mulVec_zero]
    have hex : ∃ i : Fin m, (M.mulVec (intVecToReal v)) i ≠ 0 := by
      by_contra h; push Not at h; exact hMv (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have hpos_i0 : 0 < |(M.mulVec (intVecToReal v)) i0| / A i0 :=
      div_pos (abs_pos.mpr hi0) (hA i0)
    exact lt_of_lt_of_le hpos_i0
      (Finset.le_sup' (fun i : Fin m => |(M.mulVec (intVecToReal v)) i| / A i)
        (Finset.mem_univ i0))
  by_cases hne : S.Nonempty
  · let F := hS_fin.toFinset
    have hF_ne : F.Nonempty := hS_fin.toFinset_nonempty.mpr hne
    let g : (Fin m → ℤ) → ℝ := fun v =>
      Finset.univ.sup' ⟨⟨0, k.pos⟩, Finset.mem_univ _⟩
        (fun i : Fin m => |(M.mulVec (intVecToReal v)) i| / A i)
    let c : ℝ := F.inf' hF_ne g
    have hc_pos : 0 < c := by
      rw [Finset.lt_inf'_iff]
      intro v hv
      exact hpos_of_ne v ((hS_fin.mem_toFinset.mp hv).1)
    have hmin_pos : 0 < min 1 c := lt_min one_pos hc_pos
    refine lt_of_lt_of_le hmin_pos ?_
    apply le_csInf (succMin_set_nonempty M hA ⟨0, k.pos⟩)
    intro lam ⟨hlam_pos, v, hv_li, hv_bd⟩
    by_cases hle1 : lam ≤ 1
    · have hv0_ne : v 0 ≠ 0 := by
        intro h0
        have := hv_li.ne_zero 0
        apply this
        ext j; simp [intVecToReal, h0]
      have hv0_mem : v 0 ∈ F := by
        rw [hS_fin.mem_toFinset]
        exact ⟨hv0_ne, fun i => (hv_bd 0 i).trans (mul_le_mul_of_nonneg_right hle1 (hA i).le)⟩
      have hgle : g (v 0) ≤ lam := by
        apply Finset.sup'_le
        intro i _
        exact (div_le_iff₀ (hA i)).mpr (hv_bd 0 i)
      exact (min_le_right 1 c).trans ((Finset.inf'_le g hv0_mem).trans hgle)
    · exact (min_le_left 1 c).trans (le_of_not_ge hle1)
  · refine lt_of_lt_of_le one_pos ?_
    apply le_csInf (succMin_set_nonempty M hA ⟨0, k.pos⟩)
    intro lam ⟨_, v, hv_li, hv_bd⟩
    by_contra hlt
    push Not at hlt
    have hv0_ne : v 0 ≠ 0 := by
      intro h0
      have := hv_li.ne_zero 0
      apply this
      ext j; simp [intVecToReal, h0]
    exact hne ⟨v 0, hv0_ne, fun i =>
      (hv_bd 0 i).trans (mul_le_mul_of_nonneg_right hlt.le (hA i).le)⟩

/-- Upper bound on the first successive minimum from Minkowski's First Theorem. -/
theorem succMin_zero_le_first {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hdet : M.det ≠ 0)
    {A : Fin m → ℝ} (hA : ∀ i, 0 < A i) :
    succMin M A ⟨0, hm⟩ ≤ (|M.det| / ∏ i : Fin m, A i) ^ (1 / (m : ℝ)) := by
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hprod_pos : 0 < ∏ i : Fin m, A i := Finset.prod_pos fun i _ => hA i
  have hratio_pos : 0 < |M.det| / ∏ i : Fin m, A i := div_pos (abs_pos.mpr hdet) hprod_pos
  set c : ℝ := (|M.det| / ∏ i : Fin m, A i) ^ (1 / (m : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hratio_pos _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let lam : ℝ := c + ε
  have hlam_pos : 0 < lam := by linarith
  have hvol : |M.det| < ∏ i : Fin m, (lam * A i) := by
    have hpow : c ^ m = |M.det| / ∏ i : Fin m, A i := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp [one_div, inv_mul_cancel₀ hm_ne]
    have hlt_pow : c ^ m < lam ^ m :=
      pow_lt_pow_left₀ (by linarith : c < lam) hc_pos.le hm.ne'
    have hprod_eq : ∏ i : Fin m, (lam * A i) = lam ^ m * ∏ i : Fin m, A i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    rw [hpow, div_lt_iff₀ hprod_pos] at hlt_pow
    exact hlt_pow
  obtain ⟨v, hv_ne, hv_bd⟩ := minkowski_first_theorem_parallelepiped hM
    (fun i => mul_pos hlam_pos (hA i)) hvol
  have hv_li : LinearIndependent ℝ (fun _ : Fin 1 => intVecToReal v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    fin_cases j
    have h := hg
    rw [Fin.sum_univ_one] at h
    exact (smul_eq_zero.mp h).resolve_right (intVecToReal_ne_zero hv_ne)
  apply csInf_le ⟨0, fun _ ht => ht.1.le⟩
  exact ⟨hlam_pos, fun _ => v, hv_li, fun _ i => hv_bd i⟩

/-- Each successive minimum `succMin M A k` is attained by `k + 1` linearly independent
integer vectors. -/
theorem succMin_attained {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) {A : Fin m → ℝ} (hA : ∀ i, 0 < A i) (k : Fin m) :
    ∃ v : Fin (k.1 + 1) → (Fin m → ℤ),
      LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
      ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ succMin M A k * A i := by
  let r : ℝ := succMin M A k + 1
  let T : Set (Fin m → ℤ) :=
    {w | ∀ i : Fin m, |(M.mulVec (intVecToReal w)) i| ≤ r * A i}
  have hT_fin : T.Finite := finite_intVec_in_parallelepiped hdet A hA r
  let _ : Fintype T := hT_fin.fintype
  have hgood_nonempty : ∀ n : ℕ, ∃ v : Fin (k.1 + 1) → T,
      LinearIndependent ℝ (fun j => intVecToReal (v j).1) ∧
      ∀ j i, |(M.mulVec (intVecToReal (v j).1)) i| ≤
        (succMin M A k + 1 / ((n : ℝ) + 1)) * A i := by
    intro n
    have hlt : succMin M A k < succMin M A k + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨lam, ⟨_, v, hv_li, hv_bd⟩, hlam_lt⟩ :=
      exists_lt_of_csInf_lt (succMin_set_nonempty M hA k) hlt
    have hmem : ∀ j, v j ∈ T := fun j i => by
      have h1 : lam ≤ r := by
        have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      exact (hv_bd j i).trans (mul_le_mul_of_nonneg_right h1 (hA i).le)
    refine ⟨fun j => ⟨v j, hmem j⟩, hv_li, fun j i => ?_⟩
    exact (hv_bd j i).trans (mul_le_mul_of_nonneg_right hlam_lt.le (hA i).le)
  choose seq hseq_li hseq_bd using hgood_nonempty
  obtain ⟨v, hv_inf⟩ := Finite.exists_infinite_fiber seq
  have hmem_fib : ∀ N : ℕ, ∃ n ≥ N, seq n = v := by
    intro N
    by_contra h
    push Not at h
    have hsub : (seq ⁻¹' {v}) ⊆ Finset.range N := by
      intro n hn
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact h n (Nat.le_of_not_lt hge) hn
    exact hv_inf.not_finite ((Finset.finite_toSet (Finset.range N)).subset hsub)
  obtain ⟨n0, _, hn0⟩ := hmem_fib 0
  refine ⟨fun j => (v j).1, ?_, ?_⟩
  · rw [← hn0]; exact hseq_li n0
  · intro j i
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (A i / ε)
    obtain ⟨n, hn_ge, hseq_eq⟩ := hmem_fib N
    have hbd := hseq_bd n j i
    rw [hseq_eq] at hbd
    have hfrac : 1 / ((n : ℝ) + 1) * A i ≤ ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
      rw [one_div, inv_mul_le_iff₀ hpos]
      have : A i / ε < (n : ℝ) + 1 := hN.trans (by linarith)
      have := (div_lt_iff₀ hε).mp this
      linarith
    calc |(M.mulVec (intVecToReal (v j).1)) i|
        ≤ (succMin M A k + 1 / ((n : ℝ) + 1)) * A i := hbd
      _ = succMin M A k * A i + 1 / ((n : ℝ) + 1) * A i := by ring
      _ ≤ succMin M A k * A i + ε := by linarith

/-- Simultaneous realization of all `m` successive minima by `m` linearly independent
integer vectors `v_0, ..., v_{m-1} ∈ ℤ^m`. -/
theorem exists_succMin_basis {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) {A : Fin m → ℝ} (hA : ∀ i, 0 < A i) :
    ∃ v : Fin m → (Fin m → ℤ),
      LinearIndependent ℝ (fun k => intVecToReal (v k)) ∧
      ∀ k i, |(M.mulVec (intVecToReal (v k))) i| ≤ succMin M A k * A i := by
  suffices h : ∀ t : ℕ, (ht : t ≤ m) →
      ∃ v : Fin t → (Fin m → ℤ),
        LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
        ∀ j : Fin t, ∀ i : Fin m,
          |(M.mulVec (intVecToReal (v j))) i| ≤ succMin M A ⟨j.1, lt_of_lt_of_le j.2 ht⟩ * A i by
    exact h m le_rfl
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => j.elim0⟩
  | succ t ih =>
    intro ht
    have ht_lt : t < m := Nat.lt_of_succ_le ht
    obtain ⟨v, hv_li, hv_bd⟩ := ih ht_lt.le
    obtain ⟨w, hw_li, hw_bd⟩ := succMin_attained hdet hA ⟨t, ht_lt⟩
    let S : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range fun j => intVecToReal (v j))
    have hex : ∃ a : Fin (t + 1), intVecToReal (w a) ∉ S := by
      by_contra hall
      push Not at hall
      let T : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range fun a => intVecToReal (w a))
      have hsub : T ≤ S := Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hall a)
      have hdimT : Module.finrank ℝ T = t + 1 := by rw [finrank_span_eq_card hw_li]; simp
      have hdimS : Module.finrank ℝ S = t := by rw [finrank_span_eq_card hv_li]; simp
      have hle := Submodule.finrank_mono hsub
      omega
    obtain ⟨a0, ha0⟩ := hex
    let v' : Fin (t + 1) → (Fin m → ℤ) := Fin.snoc v (w a0)
    have hv'_li : LinearIndependent ℝ (fun j => intVecToReal (v' j)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : ∑ j : Fin t, g j.castSucc • intVecToReal (v j) +
          g (Fin.last t) • intVecToReal (w a0) = 0 := by
        rw [Fin.sum_univ_castSucc] at hg
        simpa [v', Fin.snoc_castSucc, Fin.snoc_last] using hg
      have hglast : g (Fin.last t) = 0 := by
        by_contra hne
        apply ha0
        have heq : intVecToReal (w a0) =
            -(g (Fin.last t))⁻¹ • ∑ j : Fin t, g j.castSucc • intVecToReal (v j) := by
          have h1 : g (Fin.last t) • intVecToReal (w a0) =
              -∑ j : Fin t, g j.castSucc • intVecToReal (v j) :=
            eq_neg_of_add_eq_zero_right hsplit
          calc intVecToReal (w a0)
              = (g (Fin.last t))⁻¹ • (g (Fin.last t) • intVecToReal (w a0)) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (g (Fin.last t))⁻¹ • (-∑ j : Fin t, g j.castSucc • intVecToReal (v j)) := by
                rw [h1]
            _ = -(g (Fin.last t))⁻¹ • ∑ j : Fin t, g j.castSucc • intVecToReal (v j) := by
                rw [smul_neg, neg_smul]
        rw [heq]
        refine Submodule.smul_mem S _ (Submodule.sum_mem S fun j _ => ?_)
        exact Submodule.smul_mem S _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hglast, zero_smul, add_zero] at hsplit
      intro j
      refine Fin.lastCases ?_ ?_ j
      · exact hglast
      · intro j0
        exact Fintype.linearIndependent_iff.mp hv_li (fun j => g j.castSucc) hsplit j0
    refine ⟨v', hv'_li, fun j i => ?_⟩
    refine Fin.lastCases ?_ ?_ j
    · simpa [v', Fin.snoc_last] using hw_bd a0 i
    · intro j0
      simpa [v', Fin.snoc_castSucc] using hv_bd j0 i

/-- For any `k : Fin m` and any `μ < succMin M A k`, if `v : Fin m → (Fin m → ℤ)` is a
linearly independent family with `∀ j i, |(M *ᵥ v j) i| ≤ succMin M A j * A i`, and
`succMin M A j ≤ μ` for all `j < k`, then NO integer vector `w` outside
`span {v_0, ..., v_{k-1}}` can satisfy `∀ i, |(M *ᵥ w) i| ≤ μ * A i`. -/
lemma mem_span_of_le_lt_succMin {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {A : Fin m → ℝ} (hA : ∀ i, 0 < A i)
    {v : Fin m → (Fin m → ℤ)}
    (hv_li : LinearIndependent ℝ (fun j => intVecToReal (v j)))
    (hv_bd : ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ succMin M A j * A i)
    (k : Fin m) {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < succMin M A k)
    (hprev : ∀ j : Fin k.1, succMin M A ⟨j.1, lt_trans j.2 k.2⟩ ≤ μ)
    {w : Fin m → ℤ} (hw : ∀ i, |(M.mulVec (intVecToReal w)) i| ≤ μ * A i) :
    intVecToReal w ∈ Submodule.span ℝ
      (Set.range fun j : Fin k.1 => intVecToReal (v ⟨j.1, lt_trans j.2 k.2⟩)) := by
  by_contra hnot
  let vsub : Fin (k.1 + 1) → (Fin m → ℤ) :=
    Fin.snoc (fun j : Fin k.1 => v ⟨j.1, lt_trans j.2 k.2⟩) w
  have hvsub_li : LinearIndependent ℝ (fun j => intVecToReal (vsub j)) := by
    have hv'_li : LinearIndependent ℝ
        (fun j : Fin k.1 => intVecToReal (v ⟨j.1, lt_trans j.2 k.2⟩)) :=
      hv_li.comp (fun j : Fin k.1 => ⟨j.1, lt_trans j.2 k.2⟩)
        (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : ∑ j : Fin k.1, g j.castSucc • intVecToReal (v ⟨j.1, lt_trans j.2 k.2⟩) +
        g (Fin.last k.1) • intVecToReal w = 0 := by
      rw [Fin.sum_univ_castSucc] at hg
      simpa [vsub, Fin.snoc_castSucc, Fin.snoc_last] using hg
    have hglast : g (Fin.last k.1) = 0 := by
      by_contra hne
      apply hnot
      have heq : intVecToReal w = -(g (Fin.last k.1))⁻¹ •
          ∑ j : Fin k.1, g j.castSucc • intVecToReal (v ⟨j.1, lt_trans j.2 k.2⟩) := by
        have h1 := eq_neg_of_add_eq_zero_right hsplit
        calc intVecToReal w
            = (g (Fin.last k.1))⁻¹ • (g (Fin.last k.1) • intVecToReal w) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (g (Fin.last k.1))⁻¹ •
              (-∑ j : Fin k.1, g j.castSucc • intVecToReal (v ⟨j.1, lt_trans j.2 k.2⟩)) := by
              rw [h1]
          _ = -(g (Fin.last k.1))⁻¹ •
              ∑ j : Fin k.1, g j.castSucc • intVecToReal (v ⟨j.1, lt_trans j.2 k.2⟩) := by
              rw [smul_neg, neg_smul]
      rw [heq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hglast, zero_smul, add_zero] at hsplit
    intro j
    refine Fin.lastCases ?_ ?_ j
    · exact hglast
    · intro j0
      exact Fintype.linearIndependent_iff.mp hv'_li (fun j => g j.castSucc) hsplit j0
  have hle : succMin M A k ≤ μ := by
    apply csInf_le ⟨0, fun _ ht => ht.1.le⟩
    refine ⟨hμ_pos, vsub, hvsub_li, fun j i => ?_⟩
    refine Fin.lastCases ?_ ?_ j
    · simpa [vsub, Fin.snoc_last] using hw i
    · intro j0
      simpa [vsub, Fin.snoc_castSucc] using
        (hv_bd ⟨j0.1, lt_trans j0.2 k.2⟩ i).trans
          (mul_le_mul_of_nonneg_right (hprev j0) (hA i).le)
  linarith

/-- For any `k : Fin m` and any integer vector `w` strictly inside
`succMin M A k • parallelepiped M A`, `w` lies in `span {v_0, ..., v_{k-1}}`. -/
lemma mem_span_of_forall_lt_succMin {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {A : Fin m → ℝ} (hA : ∀ i, 0 < A i)
    {v : Fin m → (Fin m → ℤ)}
    (hv_li : LinearIndependent ℝ (fun j => intVecToReal (v j)))
    (hv_bd : ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ succMin M A j * A i)
    (k : Fin m) {w : Fin m → ℤ}
    (hw : ∀ i, |(M.mulVec (intVecToReal w)) i| < succMin M A k * A i) :
    intVecToReal w ∈ Submodule.span ℝ
      (Set.range fun j : Fin k.1 => intVecToReal (v ⟨j.1, lt_trans j.2 k.2⟩)) := by
  let S : Finset (Fin m) := Finset.univ.filter fun j => succMin M A j = succMin M A k
  have hS_ne : S.Nonempty := ⟨k, by simp [S]⟩
  let k' : Fin m := S.min' hS_ne
  have hk'_eq : succMin M A k' = succMin M A k := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hk'_le : k' ≤ k := Finset.min'_le S k (by simp [S])
  have hpos_k : 0 < succMin M A k := by
    have := (abs_nonneg _).trans_lt (hw k)
    exact pos_of_mul_pos_left this (hA k).le
  let maxr : ℝ := Finset.univ.sup' ⟨k, Finset.mem_univ k⟩
    (fun i : Fin m => |(M.mulVec (intVecToReal w)) i| / A i)
  have hmaxr_lt : maxr < succMin M A k' := by
    rw [hk'_eq]
    refine (Finset.sup'_lt_iff ⟨k, Finset.mem_univ k⟩).mpr fun i _ => ?_
    exact (div_lt_iff₀ (hA i)).mpr (hw i)
  let base : ℝ := max maxr (succMin M A k' / 2)
  let μ : ℝ := if h : 0 < k'.1 then
    max base (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun j : Fin k'.1 => succMin M A ⟨j.1, lt_trans j.2 k'.2⟩))
    else base
  have hbase_lt : base < succMin M A k' :=
    max_lt hmaxr_lt (by rw [hk'_eq]; linarith)
  have hbase_pos : 0 < base :=
    lt_of_lt_of_le (by rw [hk'_eq]; linarith) (le_max_right _ _)
  have hμ_lt : μ < succMin M A k' := by
    dsimp only [μ]
    split_ifs with h
    · apply max_lt hbase_lt
      refine (Finset.sup'_lt_iff ⟨⟨0, h⟩, Finset.mem_univ _⟩).mpr fun j _ => ?_
      have hle : succMin M A ⟨j.1, lt_trans j.2 k'.2⟩ ≤ succMin M A k' :=
        succMin_mono M hA (Nat.le_of_lt j.2)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hmem : (⟨j.1, lt_trans j.2 k'.2⟩ : Fin m) ∈ S := by
        simp [S, heq, hk'_eq]
      have hge : k' ≤ ⟨j.1, lt_trans j.2 k'.2⟩ := Finset.min'_le S _ hmem
      exact absurd j.2 (not_lt_of_ge hge)
    · exact hbase_lt
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    split_ifs
    · exact lt_of_lt_of_le hbase_pos (le_max_left _ _)
    · exact hbase_pos
  have hmaxr_le_μ : maxr ≤ μ := by
    dsimp only [μ]
    split_ifs
    · exact (le_max_left maxr _).trans (le_max_left _ _)
    · exact le_max_left maxr _
  have hmem_k' : intVecToReal w ∈ Submodule.span ℝ
      (Set.range fun j : Fin k'.1 => intVecToReal (v ⟨j.1, lt_trans j.2 k'.2⟩)) :=
    mem_span_of_le_lt_succMin hA hv_li hv_bd k' hμ_pos hμ_lt (fun j => by
      dsimp only [μ]
      have hpos_k' : 0 < k'.1 := lt_of_le_of_lt (Nat.zero_le _) j.2
      split_ifs
      · exact (Finset.le_sup' (fun j0 : Fin k'.1 => succMin M A ⟨j0.1, lt_trans j0.2 k'.2⟩)
          (Finset.mem_univ j)).trans (le_max_right _ _))
      (fun i => by
        have hle : |(M.mulVec (intVecToReal w)) i| / A i ≤ maxr :=
          Finset.le_sup' (fun i0 : Fin m => |(M.mulVec (intVecToReal w)) i0| / A i0)
            (Finset.mem_univ i)
        exact (div_le_iff₀ (hA i)).mp (hle.trans hmaxr_le_μ))
  refine Submodule.span_mono ?_ hmem_k'
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk'_le⟩, rfl⟩

/-! ## Section 2: Minkowski's Second Theorem for parallelepipeds -/

/-- The centroid of a set `A ⊆ ℝ^k` lies in `A` whenever `A` is open, convex, bounded,
and nonempty. -/
private lemma centroid_mem_of_isOpen_convex {k : ℕ} {A : Set (Fin k → ℝ)}
    (hopen : IsOpen A) (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A)
    (hne : A.Nonempty) :
    (volume A).toReal⁻¹ • ∫ u in A, u ∈ A := by
  have hpos : 0 < volume A := hopen.measure_pos volume hne
  have hfin : volume A ≠ ⊤ := hbdd.measure_lt_top.ne
  have hreal_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hpos.ne' hfin
  set c : Fin k → ℝ := (volume A).toReal⁻¹ • ∫ u in A, u
  by_contra hc_not
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hconv hopen hc_not
  have hint_u : IntegrableOn (fun u : Fin k → ℝ => u) A volume := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin k → ℝ)
    refine IntegrableOn.of_bound hbdd.measure_lt_top
      (continuous_id.aestronglyMeasurable) R ?_
    exact (ae_restrict_iff' hopen.measurableSet).mpr
      (Filter.Eventually.of_forall fun u hu => by simpa [Metric.mem_closedBall] using hR hu)
  have hint_fu : IntegrableOn (fun u : Fin k → ℝ => f u) A volume :=
    f.integrable_comp hint_u
  have hint_fc : IntegrableOn (fun _ : Fin k → ℝ => f c) A volume :=
    integrableOn_const hfin
  have hpos_int : 0 < ∫ u in A, (f u - f c) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : A ⊆ Function.support (fun u => f u - f c) := fun u hu =>
        ne_of_gt (sub_pos.mpr (hf u hu))
      exact lt_of_lt_of_le hpos (measure_mono (Set.subset_inter hsub subset_rfl))
    · exact (ae_restrict_iff' hopen.measurableSet).mpr
        (Filter.Eventually.of_forall fun u hu => (sub_pos.mpr (hf u hu)).le)
    · exact hint_fu.sub hint_fc
  have hzero_int : ∫ u in A, (f u - f c) = 0 := by
    rw [integral_sub hint_fu hint_fc, f.integral_comp_comm hint_u, setIntegral_const]
    have hsmul : ∫ u in A, u = (volume A).toReal • c := by
      dsimp only [c]
      rw [smul_smul, mul_inv_cancel₀ hreal_pos.ne', one_smul]
    rw [hsmul, map_smul, smul_eq_mul, smul_eq_mul, Measure.real, sub_self]
  linarith

/-- Splitting equivalence `(Fin k → ℝ) × (Fin (m - k) → ℝ) ≃ᵐ (Fin m → ℝ)`. -/
private noncomputable def splitEquiv {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    ((Fin k → ℝ) × (Fin (m - k) → ℝ)) ≃ᵐ (Fin m → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (m - k) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ)
      ((finSumFinEquiv (m := k) (n := m - k)).trans (finCongr (Nat.add_sub_cancel' hk))))

private lemma splitEquiv_apply {m k : ℕ} (hk : k ≤ m)
    (p : (Fin k → ℝ) × (Fin (m - k) → ℝ)) (i : Fin m) :
    splitEquiv k hk p i =
      if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩ := by
  unfold splitEquiv
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  let f : Fin k ⊕ Fin (m - k) ≃ Fin m :=
    (finSumFinEquiv (m := k) (n := m - k)).trans (finCongr (Nat.add_sub_cancel' hk))
  by_cases hi : i.1 < k
  · simp only [hi, ↓reduceDIte]
    have hsymm : f.symm i = Sum.inl ⟨i.1, hi⟩ := by
      apply f.injective; simp only [Equiv.apply_symm_apply]; ext
      simp [f, finSumFinEquiv_apply_left, finCongr]
    change (Sum.elim p.1 p.2) (f.symm i) = p.1 ⟨i.1, hi⟩
    rw [hsymm]; rfl
  · simp only [hi, ↓reduceDIte]
    have hsymm : f.symm i = Sum.inr ⟨i.1 - k, by omega⟩ := by
      apply f.injective; simp only [Equiv.apply_symm_apply]; ext
      simp [f, finSumFinEquiv_apply_right, finCongr]; omega
    change (Sum.elim p.1 p.2) (f.symm i) = p.2 ⟨i.1 - k, by omega⟩
    rw [hsymm]; rfl

private lemma splitEquiv_symm_fst {m k : ℕ} (hk : k ≤ m)
    (z : Fin m → ℝ) (j : Fin k) :
    ((splitEquiv k hk).symm z).1 j = z ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  have := congrFun ((splitEquiv k hk).apply_symm_apply z) ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  rw [splitEquiv_apply hk] at this
  simp only [j.2, ↓reduceDIte] at this
  exact this

private lemma splitEquiv_symm_snd {m k : ℕ} (hk : k ≤ m)
    (z : Fin m → ℝ) (j : Fin (m - k)) :
    ((splitEquiv k hk).symm z).2 j = z ⟨k + j.1, by omega⟩ := by
  have := congrFun ((splitEquiv k hk).apply_symm_apply z) ⟨k + j.1, by omega⟩
  rw [splitEquiv_apply hk] at this
  simp only [show ¬(k + j.1 < k) by omega, ↓reduceDIte] at this
  convert this using 2
  ext; dsimp; omega

private lemma splitEquiv_add {m k : ℕ} (hk : k ≤ m)
    (p q : (Fin k → ℝ) × (Fin (m - k) → ℝ)) :
    splitEquiv k hk (p + q) = splitEquiv k hk p + splitEquiv k hk q := by
  ext i; simp only [splitEquiv_apply hk, Pi.add_apply]; split_ifs <;> rfl

private lemma splitEquiv_smul {m k : ℕ} (hk : k ≤ m) (r : ℝ)
    (p : (Fin k → ℝ) × (Fin (m - k) → ℝ)) :
    splitEquiv k hk (r • p) = r • splitEquiv k hk p := by
  ext i; simp only [splitEquiv_apply hk, Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

private lemma splitEquiv_sub {m k : ℕ} (hk : k ≤ m)
    (p q : (Fin k → ℝ) × (Fin (m - k) → ℝ)) :
    splitEquiv k hk (p - q) = splitEquiv k hk p - splitEquiv k hk q := by
  ext i; simp only [splitEquiv_apply hk, Pi.sub_apply]; split_ifs <;> rfl

/-- `splitEquiv` preserves Lebesgue volume. -/
private lemma splitEquiv_measurePreserving {m k : ℕ} (hk : k ≤ m) :
    MeasurePreserving (splitEquiv k hk) (volume.prod volume) volume := by
  unfold splitEquiv
  have h1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (m - k) => ℝ)).symm
      (volume.prod volume) (Measure.pi fun _ : Fin k ⊕ Fin (m - k) => (volume : Measure ℝ)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (m - k) => (volume : Measure ℝ))).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ)
        ((finSumFinEquiv (m := k) (n := m - k)).trans (finCongr (Nat.add_sub_cancel' hk))))
      (Measure.pi fun _ : Fin k ⊕ Fin (m - k) => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure ℝ)) _
  exact h2.comp h1

/-- Coordinates `i ≥ k` of `splitEquiv k hk (u, w)` agree with those of `splitEquiv k hk (u', w)`. -/
private lemma splitEquiv_eq_of_ge {m k : ℕ} (hk : k ≤ m)
    (u u' : Fin k → ℝ) (w : Fin (m - k) → ℝ) (i : Fin m) (hi : k ≤ i.1) :
    splitEquiv k hk (u, w) i = splitEquiv k hk (u', w) i := by
  simp only [splitEquiv_apply hk, show ¬(i.1 < k) by omega, ↓reduceDIte]

/-- Fixing coordinates `i ≥ k` is equivalent to fixing the second component of `splitEquiv`. -/
private lemma splitEquiv_snd_eq {m k : ℕ} (hk : k ≤ m)
    {x y : Fin m → ℝ} (h : ∀ i : Fin m, k ≤ i.1 → x i = y i) :
    ((splitEquiv k hk).symm x).2 = ((splitEquiv k hk).symm y).2 := by
  ext j
  rw [splitEquiv_symm_snd hk, splitEquiv_symm_snd hk]
  exact h ⟨k + j.1, by omega⟩ (by dsimp; omega)

/-- Slice of a set `S ⊆ ℝ^m` at fixed tail coordinates `w : Fin (m - k) → ℝ`. -/
private def sliceAt {m k : ℕ} (hk : k ≤ m) (S : Set (Fin m → ℝ))
    (w : Fin (m - k) → ℝ) : Set (Fin k → ℝ) :=
  {u | splitEquiv k hk (u, w) ∈ S}

/-- Centroid of the slice `sliceAt hk S w` (or `0` when the slice has measure `0`). -/
private noncomputable def sliceCentroid {m k : ℕ} (hk : k ≤ m) (S : Set (Fin m → ℝ))
    (w : Fin (m - k) → ℝ) : Fin k → ℝ :=
  if volume (sliceAt hk S w) = 0 then 0
  else (volume (sliceAt hk S w)).toReal⁻¹ • ∫ u in sliceAt hk S w, u

/-- Measurability of the slice centroid for a bounded measurable set `S`. -/
private lemma measurable_sliceCentroid {m k : ℕ} (hk : k ≤ m) {S : Set (Fin m → ℝ)}
    (hS_meas : MeasurableSet S) (_hS_bdd : Bornology.IsBounded S) :
    Measurable (sliceCentroid hk S) := by
  let e := splitEquiv k hk
  let T : Set ((Fin k → ℝ) × (Fin (m - k) → ℝ)) := e ⁻¹' S
  have hT_meas : MeasurableSet T := e.measurable hS_meas
  have hvol_meas : Measurable (fun w : Fin (m - k) → ℝ => volume (sliceAt hk S w)) := by
    have heq : (fun w => volume (sliceAt hk S w)) =
        (fun w => ∫⁻ u : Fin k → ℝ, T.indicator 1 (u, w) ∂volume) := by
      funext w
      have hslice_meas : MeasurableSet (sliceAt hk S w) :=
        hT_meas.preimage (measurable_id.prodMk measurable_const)
      rw [← MeasureTheory.lintegral_indicator_one hslice_meas]
      rfl
    rw [heq]
    exact (measurable_const.indicator hT_meas).lintegral_prod_left'
  have hint_meas : Measurable (fun w : Fin (m - k) → ℝ => ∫ u in sliceAt hk S w, u) := by
    have heq : (fun w => ∫ u in sliceAt hk S w, u) =
        (fun w => ∫ u : Fin k → ℝ, T.indicator Prod.fst (u, w) ∂volume) := by
      funext w
      have hslice_meas : MeasurableSet (sliceAt hk S w) :=
        hT_meas.preimage (measurable_id.prodMk measurable_const)
      rw [← MeasureTheory.integral_indicator hslice_meas]
      rfl
    rw [heq]
    exact ((measurable_fst.indicator hT_meas).stronglyMeasurable).integral_prod_left
      (f := fun u w => T.indicator Prod.fst (u, w)) |>.measurable
  have h1 : Measurable (fun w => (volume (sliceAt hk S w)).toReal⁻¹ •
      ∫ u in sliceAt hk S w, u) :=
    (hvol_meas.ennreal_toReal.inv).smul hint_meas
  exact Measurable.ite (hvol_meas (measurableSet_singleton 0)) measurable_const h1

/-- One step of the slice-shrinking transformation: shrinks the first `k` coordinates
around each slice centroid by factor `α ∈ (0, 1]`. -/
private def shrinkSet {m k : ℕ} (hk : k ≤ m) (α : ℝ) (S : Set (Fin m → ℝ)) :
    Set (Fin m → ℝ) :=
  {x | let p := (splitEquiv k hk).symm x
       splitEquiv k hk (sliceCentroid hk S p.2 + α⁻¹ • (p.1 - sliceCentroid hk S p.2), p.2) ∈ S}

/-- Key step lemma for Minkowski's Second Theorem:
shrinking the first `k` coordinates by `α ∈ (0, 1]` preserves measurability, boundedness,
slice openness/convexity, is contained in `S`, multiplies volume by `α ^ k`, and scales
differences of points in the same `w`-slice by `α`. -/
private lemma shrinkSet_props {m k : ℕ} (hk : k ≤ m) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {S : Set (Fin m → ℝ)} (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hS_slice_open : ∀ w : Fin (m - k) → ℝ, IsOpen (sliceAt hk S w))
    (hS_slice_conv : ∀ w : Fin (m - k) → ℝ, Convex ℝ (sliceAt hk S w)) :
    let S' := shrinkSet hk α S
    MeasurableSet S' ∧
    Bornology.IsBounded S' ∧
    S' ⊆ S ∧
    (∀ w : Fin (m - k) → ℝ, IsOpen (sliceAt hk S' w)) ∧
    (∀ w : Fin (m - k) → ℝ, Convex ℝ (sliceAt hk S' w)) ∧
    volume S' = ENNReal.ofReal (α ^ k) * volume S ∧
    (∀ x y, x ∈ S' → y ∈ S' → (∀ i : Fin m, k ≤ i.1 → x i = y i) →
      ∃ x0 y0, x0 ∈ S ∧ y0 ∈ S ∧ x - y = α • (x0 - y0) ∧
        (∀ i : Fin m, k ≤ i.1 → x0 i = x i ∧ y0 i = y i)) := by
  set e := splitEquiv k hk
  set c := sliceCentroid hk S
  have hc_meas : Measurable c := measurable_sliceCentroid hk hS_meas hS_bdd
  let S' := shrinkSet hk α S
  have hS'_sub : S' ⊆ S := by
    intro x hx
    set p := e.symm x
    set u := c p.2 + α⁻¹ • (p.1 - c p.2)
    have hu_mem : u ∈ sliceAt hk S p.2 := hx
    have hne : (sliceAt hk S p.2).Nonempty := ⟨u, hu_mem⟩
    have hbdd_slice : Bornology.IsBounded (sliceAt hk S p.2) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)]
      obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ) |>.mp hS_bdd
      refine ⟨R, fun v hv => ?_⟩
      have hmem := hR hv
      rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (e (v, p.2)) |>.trans hmem)).mpr fun j => ?_
      have hj := norm_le_pi_norm (e (v, p.2)) ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      have heq : e (v, p.2) ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = v j := by
        rw [splitEquiv_apply hk]
        simp only [j.2, ↓reduceDIte]
      rw [heq] at hj
      exact hj.trans hmem
    have hvol_pos : volume (sliceAt hk S p.2) ≠ 0 :=
      ((hS_slice_open p.2).measure_pos volume hne).ne'
    have hc_mem : c p.2 ∈ sliceAt hk S p.2 := by
      dsimp only [c, sliceCentroid]
      rw [ite_eq_right_iff.mpr fun h => absurd h hvol_pos]
      exact centroid_mem_of_isOpen_convex (hS_slice_open p.2) (hS_slice_conv p.2) hbdd_slice hne
    have hp1_eq : p.1 = α • u + (1 - α) • c p.2 := by
      dsimp only [u]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hα_pos.ne']
      ring
    have hp1_mem : p.1 ∈ sliceAt hk S p.2 := by
      rw [hp1_eq]
      exact hS_slice_conv p.2 hu_mem hc_mem hα_pos.le (by linarith) (by ring)
    have : e (p.1, p.2) ∈ S := hp1_mem
    simpa [p] using this
  have hS'_meas : MeasurableSet S' := by
    let φ : (Fin m → ℝ) → (Fin m → ℝ) := fun x =>
      let p := e.symm x
      e (c p.2 + α⁻¹ • (p.1 - c p.2), p.2)
    have hφ : Measurable φ := by
      refine e.measurable.comp (Measurable.prodMk ?_ (measurable_snd.comp e.symm.measurable))
      exact (hc_meas.comp (measurable_snd.comp e.symm.measurable)).add
        (((measurable_fst.comp e.symm.measurable).sub
          (hc_meas.comp (measurable_snd.comp e.symm.measurable))).const_smul α⁻¹)
    exact hφ hS_meas
  have hS'_slice_eq : ∀ w, sliceAt hk S' w =
      (fun u => c w + α⁻¹ • (u - c w)) ⁻¹' (sliceAt hk S w) := by
    intro w; ext u
    simp [S', shrinkSet, sliceAt, c]
  have hS'_slice_open : ∀ w, IsOpen (sliceAt hk S' w) := fun w => by
    rw [hS'_slice_eq w]
    exact (hS_slice_open w).preimage (by fun_prop)
  have hS'_slice_conv : ∀ w, Convex ℝ (sliceAt hk S' w) := fun w => by
    rw [hS'_slice_eq w]
    intro u hu v hv a b ha hb hab
    have : c w + α⁻¹ • ((a • u + b • v) - c w) =
        a • (c w + α⁻¹ • (u - c w)) + b • (c w + α⁻¹ • (v - c w)) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc c w j + α⁻¹ * (a * u j + b * v j - c w j)
          = (a + b) * c w j + α⁻¹ * (a * u j + b * v j - (a + b) * c w j) := by
            rw [hab, one_mul]
        _ = a * (c w j + α⁻¹ * (u j - c w j)) + b * (c w j + α⁻¹ * (v j - c w j)) := by ring
    change c w + α⁻¹ • ((a • u + b • v) - c w) ∈ sliceAt hk S w
    rw [this]
    exact hS_slice_conv w hu hv ha hb hab
  have hvol_eq : volume S' = ENNReal.ofReal (α ^ k) * volume S := by
    have hmp := splitEquiv_measurePreserving hk
    have hS'_pre : volume S' = (volume.prod volume) (e ⁻¹' S') :=
      (hmp.measure_preimage hS'_meas.nullMeasurableSet).symm
    have hS_pre : volume S = (volume.prod volume) (e ⁻¹' S) :=
      (hmp.measure_preimage hS_meas.nullMeasurableSet).symm
    rw [hS'_pre, hS_pre, Measure.prod_apply_symm (e.measurable hS'_meas),
      Measure.prod_apply_symm (e.measurable hS_meas), ← lintegral_const_mul' _ _
        (ENNReal.ofReal_ne_top)]
    congr 1; ext w
    have hslice_img : sliceAt hk S' w =
        (fun u : Fin k → ℝ => c w + α • (u - c w)) '' (sliceAt hk S w) := by
      rw [hS'_slice_eq w]; ext u; constructor
      · intro hu
        refine ⟨c w + α⁻¹ • (u - c w), hu, ?_⟩
        ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [hα_pos.ne']; ring
      · rintro ⟨v, hv, rfl⟩
        have : c w + α⁻¹ • ((c w + α • (v - c w)) - c w) = v := by
          ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [hα_pos.ne']; ring
        rw [Set.mem_preimage, this]; exact hv
    change volume (sliceAt hk S' w) = ENNReal.ofReal (α ^ k) * volume (sliceAt hk S w)
    rw [hslice_img]
    have hrew : (fun u : Fin k → ℝ => c w + α • (u - c w)) '' (sliceAt hk S w) =
        ((1 - α) • c w) +ᵥ (α • (sliceAt hk S w)) := by
      ext y; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨α • u, ⟨u, hu, rfl⟩, ?_⟩
        ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨u, hu, ?_⟩
        ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hrew, measure_vadd, Measure.addHaar_smul, Module.finrank_fin_fun,
      abs_of_pos (pow_pos hα_pos k)]
  have hdiff : ∀ x y, x ∈ S' → y ∈ S' → (∀ i : Fin m, k ≤ i.1 → x i = y i) →
      ∃ x0 y0, x0 ∈ S ∧ y0 ∈ S ∧ x - y = α • (x0 - y0) ∧
        (∀ i : Fin m, k ≤ i.1 → x0 i = x i ∧ y0 i = y i) := by
    intro x y hx hy hge
    set px := e.symm x
    set py := e.symm y
    have hws : px.2 = py.2 := splitEquiv_snd_eq hk hge
    set ux := c px.2 + α⁻¹ • (px.1 - c px.2)
    set uy := c py.2 + α⁻¹ • (py.1 - c py.2)
    refine ⟨e (ux, px.2), e (uy, py.2), hx, hy, ?_, fun i hi => ?_⟩
    · have hsub : px - py = α • ((ux, px.2) - (uy, py.2)) := by
        ext j
        · simp only [Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
            smul_eq_mul, ux, uy, hws]
          field_simp [hα_pos.ne']; ring
        · simp only [Prod.snd_sub, Prod.smul_snd, hws, sub_self, smul_zero]
      calc x - y = e px - e py := by simp [px, py]
        _ = e (px - py) := (splitEquiv_sub hk px py).symm
        _ = e (α • ((ux, px.2) - (uy, py.2))) := by rw [hsub]
        _ = α • e ((ux, px.2) - (uy, py.2)) := splitEquiv_smul hk α _
        _ = α • (e (ux, px.2) - e (uy, py.2)) := by rw [splitEquiv_sub hk]
    · constructor
      · calc e (ux, px.2) i = e (px.1, px.2) i := splitEquiv_eq_of_ge hk ux px.1 px.2 i hi
          _ = x i := by simp [px]
      · calc e (uy, py.2) i = e (py.1, py.2) i := splitEquiv_eq_of_ge hk uy py.1 py.2 i hi
          _ = y i := by simp [py]
  exact ⟨hS'_meas, hS_bdd.subset hS'_sub, hS'_sub, hS'_slice_open, hS'_slice_conv, hvol_eq, hdiff⟩

/-- Packing bound: a measurable set `T ⊆ ℝ^m` with no two distinct points differing by a
nonzero integer vector has Lebesgue measure at most `1`. -/
private lemma volume_le_one_of_packing {m : ℕ} {T : Set (Fin m → ℝ)}
    (hT_meas : MeasurableSet T)
    (hpack : ∀ x ∈ T, ∀ y ∈ T, (∀ j : Fin m, ∃ z : ℤ, (z : ℝ) = x j - y j) → x = y) :
    volume T ≤ 1 := by
  let F : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1
  have hF_meas : MeasurableSet F := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hF_vol : volume F = 1 := by rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ico]
  let piece : (Fin m → ℤ) → Set (Fin m → ℝ) := fun z =>
    (-intVecToReal z) +ᵥ (T ∩ (intVecToReal z +ᵥ F))
  have hpiece_sub : ∀ z, piece z ⊆ F := by
    rintro z _ ⟨x, ⟨_, y, hy, rfl⟩, rfl⟩
    simpa [vadd_eq_add] using hy
  have hpiece_meas : ∀ z, MeasurableSet (piece z) := fun z => by
    have h1 : MeasurableSet (intVecToReal z +ᵥ F) := by
      have : intVecToReal z +ᵥ F = (fun x => x - intVecToReal z) ⁻¹' F := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; simpa [vadd_eq_add] using hy
        · intro hx; exact ⟨x - intVecToReal z, hx, by simp [vadd_eq_add]⟩
      rw [this]
      exact hF_meas.preimage (measurable_id.sub_const _)
    have h2 : piece z = (fun x => x + intVecToReal z) ⁻¹' (T ∩ (intVecToReal z +ᵥ F)) := by
      ext x; simp [piece, Set.mem_vadd_set, vadd_eq_add, add_comm]
    rw [h2]
    exact (hT_meas.inter h1).preimage (measurable_id.add_const _)
  have hpiece_disj : Pairwise (Function.onFun Disjoint piece) := by
    intro z z' hne
    refine Set.disjoint_left.mpr fun u hu hu' => hne ?_
    obtain ⟨x, ⟨hxT, _⟩, hx_eq⟩ := hu
    obtain ⟨x', ⟨hx'T, _⟩, hx'_eq⟩ := hu'
    have hdiff_eq : x - x' = intVecToReal z - intVecToReal z' := by
      ext j
      have h1 := congrFun hx_eq j
      have h2 := congrFun hx'_eq j
      simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at h1 h2
      simp only [Pi.sub_apply]
      linarith
    have hxeq : x = x' := hpack x hxT x' hx'T fun j => ⟨z j - z' j, by
      have h := congrFun hdiff_eq j
      simp only [Pi.sub_apply, intVecToReal] at h
      push_cast; exact h.symm⟩
    ext j
    have hreal : intVecToReal z j = intVecToReal z' j := by
      have := congrFun hdiff_eq j
      rw [hxeq, sub_self] at this
      simp only [Pi.zero_apply, Pi.sub_apply] at this
      linarith
    exact Int.cast_injective hreal
  have hunion_cov : T ⊆ ⋃ z : Fin m → ℤ, (intVecToReal z +ᵥ F) := by
    intro x _
    let z : Fin m → ℤ := fun j => ⌊x j⌋
    refine Set.mem_iUnion.mpr ⟨z, x - intVecToReal z, ?_, by simp [vadd_eq_add]⟩
    intro j _
    change 0 ≤ x j - (⌊x j⌋ : ℝ) ∧ x j - (⌊x j⌋ : ℝ) < 1
    exact ⟨by linarith [Int.floor_le (x j)], by linarith [Int.lt_floor_add_one (x j)]⟩
  have hvol_union_le : volume (⋃ z : Fin m → ℤ, piece z) ≤ 1 := by
    rw [← hF_vol]
    exact measure_mono (Set.iUnion_subset hpiece_sub)
  calc volume T
      ≤ volume (⋃ z : Fin m → ℤ, T ∩ (intVecToReal z +ᵥ F)) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hunion_cov hx)
        exact Set.mem_iUnion.mpr ⟨z, hx, hz⟩
    _ ≤ ∑' z : Fin m → ℤ, volume (T ∩ (intVecToReal z +ᵥ F)) := measure_iUnion_le _
    _ = ∑' z : Fin m → ℤ, volume (piece z) := by
        congr 1; ext z; simp [piece, measure_vadd]
    _ = volume (⋃ z : Fin m → ℤ, piece z) :=
        (measure_iUnion hpiece_disj hpiece_meas).symm
    _ ≤ 1 := hvol_union_le

/-- **Minkowski's Second Theorem for symmetric parallelepipeds** (Schmidt 1980, Ch. IV, Thm. 4A):
for any invertible `M : Matrix (Fin m) (Fin m) ℝ` and positive `A : Fin m → ℝ`,
`(∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i) ≤ |M.det|`. -/
theorem minkowski_second_theorem_parallelepiped {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) :
    (∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i) ≤ |M.det| := by
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨v, hv_li, hv_bd⟩ := exists_succMin_basis hdet hA
  let lam : Fin m → ℝ := succMin M A
  have hlam_pos : ∀ k, 0 < lam k := succMin_pos hdet hA
  have hlam_mono : ∀ {j k : Fin m}, j ≤ k → lam j ≤ lam k := fun h => succMin_mono M hA h
  -- Basis matrix `P` whose columns are `v_0, ..., v_{m-1}`
  let P : Matrix (Fin m) (Fin m) ℝ := fun i j => intVecToReal (v j) i
  have hP_det : P.det ≠ 0 := by
    intro h0
    have hker : ∃ g : Fin m → ℝ, g ≠ 0 ∧ P.mulVec g = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨g, hg_ne, hPg⟩ := hker
    have hsum : ∑ j : Fin m, g j • intVecToReal (v j) = 0 := by
      ext i
      have := congrFun hPg i
      simpa [P, mulVec, dotProduct, mul_comm] using this
    exact hg_ne (funext fun j => Fintype.linearIndependent_iff.mp hv_li g hsum j)
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  -- Open parallelepiped `K` in `v`-coordinates
  let MP : Matrix (Fin m) (Fin m) ℝ := M * P
  have hMP_det : MP.det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hdet hP_det
  let K : Set (Fin m → ℝ) := {x | ∀ i : Fin m, |(MP.mulVec x) i| < A i}
  have hK_open : IsOpen K := by
    have : K = ⋂ i : Fin m, {x | |(MP.mulVec x) i| < A i} := by ext x; simp [K]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    exact ((continuous_apply i).comp (Matrix.toLin' MP).continuous_of_finiteDimensional).abs
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab i
    have hlin : (MP.mulVec (a • x + b • y)) i = a * (MP.mulVec x) i + b * (MP.mulVec y) i := by
      rw [mulVec_add, mulVec_smul, mulVec_smul]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    calc |a * (MP.mulVec x) i + b * (MP.mulVec y) i|
        ≤ a * |(MP.mulVec x) i| + b * |(MP.mulVec y) i| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * A i + b * A i := by
          by_cases ha0 : a = 0
          · subst ha0; simp at hab; subst hab; simpa using hy i
          · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * |(MP.mulVec x) i| < a * A i := mul_lt_mul_of_pos_left (hx i) hap
            have h2 : b * |(MP.mulVec y) i| ≤ b * A i := mul_le_mul_of_nonneg_left (hy i).le hb
            linarith
      _ = A i := by rw [← add_mul, hab, one_mul]
  have hK_symm : ∀ x ∈ K, -x ∈ K := fun x hx i => by simpa [mulVec_neg] using hx i
  have hK_bdd : Bornology.IsBounded K := by
    have hMP_unit : IsUnit MP.det := isUnit_iff_ne_zero.mpr hMP_det
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ)]
    refine ⟨Finset.univ.sum fun i : Fin m =>
      (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j : Fin m => |MP⁻¹ j i|) * A i, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((abs_nonneg (MP⁻¹ i i)).trans
        (Finset.le_sup' (fun j' : Fin m => |MP⁻¹ j' i|) (Finset.mem_univ i))) (hA i).le)]
    intro j
    have heq : x = MP⁻¹.mulVec (MP.mulVec x) := by
      rw [mulVec_mulVec, nonsing_inv_mul MP hMP_unit, one_mulVec]
    have h1 : x j = ∑ i : Fin m, MP⁻¹ j i * (MP.mulVec x) i := by
      have := congrFun heq j; simpa [mulVec, dotProduct] using this
    rw [Real.norm_eq_abs, h1]
    calc |∑ i : Fin m, MP⁻¹ j i * (MP.mulVec x) i|
        ≤ ∑ i : Fin m, |MP⁻¹ j i| * |(MP.mulVec x) i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          apply Finset.sum_congr rfl; intro i _; exact abs_mul _ _
      _ ≤ ∑ i : Fin m,
            (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j' : Fin m => |MP⁻¹ j' i|) * A i := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul (Finset.le_sup' (fun j' : Fin m => |MP⁻¹ j' i|) (Finset.mem_univ j))
            (hx i).le (abs_nonneg _)
            ((abs_nonneg (MP⁻¹ j i)).trans
              (Finset.le_sup' (fun j' : Fin m => |MP⁻¹ j' i|) (Finset.mem_univ j)))
  -- Downward induction on `k` (`1 ≤ k ≤ m`): construct `S_k`
  let ratio : ℕ → ℝ := fun j =>
    if h : 0 < j ∧ j < m then lam ⟨j - 1, by omega⟩ / lam ⟨j, h.2⟩ else 1
  have hratio_pos : ∀ j, 0 < ratio j := fun j => by
    dsimp only [ratio]; split_ifs with h
    · exact div_pos (hlam_pos _) (hlam_pos _)
    · exact one_pos
  have hind : ∀ d : ℕ, (hd : d < m) →
      let k := m - d
      ∃ S : Set (Fin m → ℝ),
        MeasurableSet S ∧
        Bornology.IsBounded S ∧
        (∀ w : Fin (m - k) → ℝ, IsOpen (sliceAt (by omega : k ≤ m) S w)) ∧
        (∀ w : Fin (m - k) → ℝ, Convex ℝ (sliceAt (by omega : k ≤ m) S w)) ∧
        volume S = ENNReal.ofReal
          ((∏ j ∈ Finset.Ico k m, ratio j ^ j) * (lam ⟨m - 1, by omega⟩ / 2) ^ m) * volume K ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ j : Fin m, k - 1 ≤ j.1 →
          (∀ i : Fin m, j.1 < i.1 → x i = y i) →
          x - y ∈ (lam j) • K) := by
    intro d
    induction d with
    | zero =>
      intro _
      let k := m - 0
      let r : ℝ := lam ⟨m - 1, by omega⟩ / 2
      have hr_pos : 0 < r := by have := hlam_pos ⟨m - 1, by omega⟩; positivity
      have hsmul_open : IsOpen (r • K) :=
        (Homeomorph.smulOfNeZero r hr_pos.ne').isOpenMap K hK_open
      have hsmul_bdd : Bornology.IsBounded (r • K) := by
        obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : Fin m → ℝ)
        refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := r * R)).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hR hx) hr_pos.le
      refine ⟨r • K, hsmul_open.measurableSet, hsmul_bdd, ?_, ?_, ?_, ?_⟩
      · intro w
        have hcont : Continuous (fun u : Fin k → ℝ => splitEquiv k (by omega) (u, w)) := by
          refine continuous_pi fun i => ?_
          simp_rw [splitEquiv_apply (by omega : k ≤ m)]
          split_ifs <;> fun_prop
        exact hsmul_open.preimage hcont
      · intro w u hu v hv a b ha hb hab
        have hlin : splitEquiv k (by omega) (a • u + b • v, w) =
            a • splitEquiv k (by omega) (u, w) + b • splitEquiv k (by omega) (v, w) := by
          have := splitEquiv_add (by omega : k ≤ m) (a • u, a • w) (b • v, b • w)
          rw [show (a • u, a • w) + (b • v, b • w) = (a • u + b • v, w) by
            ext j <;> simp [← add_mul, hab]] at this
          rw [this, show (a • u, a • w) = a • (u, w) from rfl,
            show (b • v, b • w) = b • (v, w) from rfl,
            splitEquiv_smul, splitEquiv_smul]
        change splitEquiv k (by omega) (a • u + b • v, w) ∈ r • K
        rw [hlin]
        exact (hK_conv.smul r) hu hv ha hb hab
      · rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hr_pos m)]
        simp [r]
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ j hj _
        have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        refine ⟨(1 / 2 : ℝ) • (x - y), ?_, ?_⟩
        · have : (1 / 2 : ℝ) • (x - y) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-y) := by
            simp [smul_add, smul_neg, sub_eq_add_neg]
          rw [this]
          exact hK_conv hx (hK_symm y hy) (by norm_num) (by norm_num) (by norm_num)
        · ext i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r]
          ring
    | succ d ih =>
      intro hd
      obtain ⟨S, hS_meas, hS_bdd, hS_open, hS_conv, hS_vol, hS_diff⟩ := ih (by omega)
      set k := m - (d + 1)
      have hk_lt : k < m := by omega
      have hk_pos : 0 < k := by omega
      have hk_le : k ≤ m := hk_lt.le
      have hsucc_eq : m - d = k + 1 := by omega
      -- Slice openness/convexity for `k` follows from `k + 1`
      have hS_open_k : ∀ w : Fin (m - k) → ℝ, IsOpen (sliceAt hk_le S w) := by
        intro w
        let emb : (Fin k → ℝ) → (Fin (m - d) → ℝ) := fun u =>
          ((splitEquiv (m - d) (by omega)).symm (splitEquiv k hk_le (u, w))).1
        let w' : Fin (m - (m - d)) → ℝ :=
          ((splitEquiv (m - d) (by omega)).symm (splitEquiv k hk_le (0, w))).2
        have hcont : Continuous emb := by
          refine continuous_pi fun j => ?_
          have h1 : ∀ u : Fin k → ℝ, emb u j =
              splitEquiv k hk_le (u, w) ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩ :=
            fun u => splitEquiv_symm_fst (by omega : m - d ≤ m) _ j
          simp_rw [h1, splitEquiv_apply hk_le]
          split_ifs <;> fun_prop
        have heq_slice : sliceAt hk_le S w = emb ⁻¹' (sliceAt (by omega : m - d ≤ m) S w') := by
          ext u
          have hw_eq : ((splitEquiv (m - d) (by omega)).symm (splitEquiv k hk_le (u, w))).2 = w' :=
            splitEquiv_snd_eq (by omega : m - d ≤ m) (fun i hi =>
              splitEquiv_eq_of_ge hk_le u 0 w i (by omega))
          change splitEquiv k hk_le (u, w) ∈ S ↔ splitEquiv (m - d) (by omega) (emb u, w') ∈ S
          rw [← hw_eq]
          simp [emb]
        rw [heq_slice]
        exact (hS_open w').preimage hcont
      have hS_conv_k : ∀ w : Fin (m - k) → ℝ, Convex ℝ (sliceAt hk_le S w) := by
        intro w u hu v hv a b ha hb hab
        let w' : Fin (m - (m - d)) → ℝ :=
          ((splitEquiv (m - d) (by omega)).symm (splitEquiv k hk_le (0, w))).2
        let emb : (Fin k → ℝ) → (Fin (m - d) → ℝ) := fun u =>
          ((splitEquiv (m - d) (by omega)).symm (splitEquiv k hk_le (u, w))).1
        have heq_slice : ∀ z : Fin k → ℝ,
            z ∈ sliceAt hk_le S w ↔ emb z ∈ sliceAt (by omega : m - d ≤ m) S w' := by
          intro z
          have hw_eq : ((splitEquiv (m - d) (by omega)).symm (splitEquiv k hk_le (z, w))).2 = w' :=
            splitEquiv_snd_eq (by omega : m - d ≤ m) (fun i hi =>
              splitEquiv_eq_of_ge hk_le z 0 w i (by omega))
          change splitEquiv k hk_le (z, w) ∈ S ↔ splitEquiv (m - d) (by omega) (emb z, w') ∈ S
          rw [← hw_eq]; simp [emb]
        rw [heq_slice] at hu hv ⊢
        have hlin_emb : emb (a • u + b • v) = a • emb u + b • emb v := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            emb, splitEquiv_symm_fst (by omega : m - d ≤ m)]
          have hlin := splitEquiv_add hk_le (a • u, a • w) (b • v, b • w)
          rw [show (a • u, a • w) + (b • v, b • w) = (a • u + b • v, w) by
            ext l <;> simp [← add_mul, hab]] at hlin
          have hlin2 := congrFun hlin ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩
          simp only [Pi.add_apply] at hlin2
          rw [hlin2, show (a • u, a • w) = a • (u, w) from rfl,
            show (b • v, b • w) = b • (v, w) from rfl,
            splitEquiv_smul, splitEquiv_smul]
          simp [Pi.smul_apply, smul_eq_mul]
        rw [hlin_emb]
        exact hS_conv w' hu hv ha hb hab
      set α : ℝ := lam ⟨k - 1, by omega⟩ / lam ⟨k, hk_lt⟩
      have hα_eq : α = ratio k := by
        dsimp only [α, ratio]
        split_ifs with h
        · rfl
        · exact absurd ⟨hk_pos, hk_lt⟩ h
      have hα_pos : 0 < α := div_pos (hlam_pos ⟨k - 1, by omega⟩) (hlam_pos ⟨k, hk_lt⟩)
      have hα_le : α ≤ 1 := (div_le_one (hlam_pos ⟨k, hk_lt⟩)).mpr
        (hlam_mono (by change k - 1 ≤ k; omega))
      obtain ⟨hS'_meas, hS'_bdd, hS'_sub, hS'_open, hS'_conv, hS'_vol, hS'_diff⟩ :=
        shrinkSet_props hk_le hα_pos hα_le hS_meas hS_bdd hS_open_k hS_conv_k
      refine ⟨shrinkSet hk_le α S, hS'_meas, hS'_bdd, hS'_open, hS'_conv, ?_, ?_⟩
      · rw [hS'_vol, hS_vol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hIco : Finset.Ico k m = insert k (Finset.Ico (m - d) m) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp; omega), ← hα_eq]
        ring
      · intro x hx y hy j hj hgt
        by_cases hjeq : j.1 = k - 1
        · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext hjeq
          rw [hj_eq]
          obtain ⟨x0, y0, hx0, hy0, hxy, hx0_ge⟩ :=
            hS'_diff x y hx hy (fun i hi => hgt i (by omega))
          have hmem_k : x0 - y0 ∈ lam ⟨k, hk_lt⟩ • K :=
            hS_diff x0 hx0 y0 hy0 ⟨k, hk_lt⟩ (by dsimp only; omega) fun i hi => by
              have hpair := hx0_ge i (by dsimp only at hi; omega)
              rw [hpair.1, hpair.2]
              exact hgt i (by dsimp only at hi ⊢; omega)
          rw [hxy]
          obtain ⟨u, hu, heq_u⟩ := hmem_k
          refine ⟨u, hu, ?_⟩
          rw [← heq_u, smul_smul]
          dsimp only [α]
          field_simp [(hlam_pos ⟨k, hk_lt⟩).ne']
        · exact hS_diff x (hS'_sub hx) y (hS'_sub hy) j (by omega) hgt
  -- Apply `hind` at `d = m - 1` (so `k = 1`)
  obtain ⟨S1, hS1_meas, _, _, _, hS1_vol, hS1_diff⟩ := hind (m - 1) (by omega)
  -- Map `S1` back to `ℤ^m`-coordinates via `P`
  let T : Set (Fin m → ℝ) := (Matrix.toLin' P) '' S1
  have hT_meas : MeasurableSet T := by
    have heq : T = (Matrix.toLin' P⁻¹) ⁻¹' S1 := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        change P⁻¹.mulVec (P.mulVec y) ∈ S1
        rwa [mulVec_mulVec, nonsing_inv_mul P hP_unit, one_mulVec]
      · intro hx
        refine ⟨P⁻¹.mulVec x, hx, ?_⟩
        change P.mulVec (P⁻¹.mulVec x) = x
        rw [mulVec_mulVec, mul_nonsing_inv P hP_unit, one_mulVec]
    rw [heq]
    exact hS1_meas.preimage (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional.measurable
  -- Verify packing property: no two distinct points of `T` differ by a nonzero integer vector
  have hT_pack : ∀ x ∈ T, ∀ y ∈ T, (∀ j : Fin m, ∃ z : ℤ, (z : ℝ) = x j - y j) → x = y := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hint
    by_contra hne
    have hab_ne : a - b ≠ 0 := by
      intro h0
      apply hne
      have : a = b := sub_eq_zero.mp h0
      rw [this]
    -- Choose largest index `j : Fin m` such that `(a - b) j ≠ 0`
    let nz : Finset (Fin m) := Finset.univ.filter fun j => (a - b) j ≠ 0
    have hnz_ne : nz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hab_ne; ext j
      by_contra hj
      have : j ∈ nz := by simp [nz]; exact hj
      simp [hempty] at this
    let j : Fin m := nz.max' hnz_ne
    have hj_ne : (a - b) j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz_ne)).2
    have hgt_eq : ∀ i : Fin m, j.1 < i.1 → a i = b i := by
      intro i hi
      by_contra hneq
      have hmem : i ∈ nz := by simp [nz, sub_ne_zero.mpr hneq]
      have hle : i ≤ j := Finset.le_max' nz i hmem
      exact absurd hi (not_lt_of_ge hle)
    have hdiff_mem : a - b ∈ lam j • K := hS1_diff a ha b hb j (by omega) hgt_eq
    obtain ⟨u, hu, heq_u⟩ := hdiff_mem
    let w : Fin m → ℤ := fun l => Classical.choose (hint l)
    have hw_eq : intVecToReal w = P.mulVec (a - b) := by
      ext l
      have h1 : (w l : ℝ) = P.mulVec a l - P.mulVec b l := Classical.choose_spec (hint l)
      change (w l : ℝ) = (P.mulVec (a - b)) l
      rw [mulVec_sub]; exact h1
    have hw_lt : ∀ i : Fin m, |(M.mulVec (intVecToReal w)) i| < lam j * A i := by
      intro i
      rw [hw_eq, mulVec_mulVec, show M * P = MP from rfl, ← heq_u, mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hlam_pos j)]
      exact mul_lt_mul_of_pos_left (hu i) (hlam_pos j)
    have hw_span : intVecToReal w ∈ Submodule.span ℝ
        (Set.range fun l : Fin j.1 => intVecToReal (v ⟨l.1, lt_trans l.2 j.2⟩)) :=
      mem_span_of_forall_lt_succMin hA hv_li hv_bd j hw_lt
    -- Express `intVecToReal w = ∑_{l < j} c_l • v_l` and compare with `P.mulVec (a - b)`
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_span
    obtain ⟨c, hc⟩ := hw_span
    let c' : Fin m → ℝ := fun l => if h : l.1 < j.1 then c ⟨l.1, h⟩ else 0
    have hP_eq : P.mulVec (a - b) = P.mulVec c' := by
      rw [← hw_eq, ← hc]
      ext i
      rw [Finsupp.sum_fintype _ _ (by intro _; simp)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P, mulVec, dotProduct, c']
      have hsum1 : ∑ l : Fin m, intVecToReal (v l) i * (if h : l.1 < j.1 then c ⟨l.1, h⟩ else 0) =
          ∑ l : Fin j.1, c l * intVecToReal (v ⟨l.1, lt_trans l.2 j.2⟩) i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m => l.1 < j.1)]
        have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin m => ¬l.1 < j.1),
            intVecToReal (v l) i * (if h : l.1 < j.1 then c ⟨l.1, h⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun l hl => by simp [(Finset.mem_filter.mp hl).2]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun l hl => (⟨l.1, (Finset.mem_filter.mp hl).2⟩ : Fin j.1))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l _ => ⟨⟨l.1, lt_trans l.2 j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
          (fun l hl => by
            have hlt : l.1 < j.1 := (Finset.mem_filter.mp hl).2
            simp [hlt, mul_comm])
      exact hsum1.symm
    have hcoeff_eq : a - b = c' := by
      calc a - b = P⁻¹.mulVec (P.mulVec (a - b)) := by
            rw [mulVec_mulVec, nonsing_inv_mul P hP_unit, one_mulVec]
        _ = P⁻¹.mulVec (P.mulVec c') := by rw [hP_eq]
        _ = c' := by rw [mulVec_mulVec, nonsing_inv_mul P hP_unit, one_mulVec]
    have h0 : (a - b) j = 0 := by rw [hcoeff_eq]; simp [c']
    exact hj_ne h0
  -- Compare volumes: `volume T ≤ 1`
  have hT_vol_le : volume T ≤ 1 := volume_le_one_of_packing hT_meas hT_pack
  have hT_vol_eq : volume T = ENNReal.ofReal |P.det| * volume S1 := by
    rw [Measure.addHaar_image_linearMap volume (Matrix.toLin' P) S1, LinearMap.det_toLin']
  -- Compute `volume K` from `parallelepiped_volume`
  have hK_vol : volume K = ENNReal.ofReal (|MP.det|⁻¹ * ∏ i : Fin m, (2 * A i)) := by
    have hK_sub : K ⊆ parallelepiped MP A := fun x hx i => (hx i).le
    have hK_eq_ae : volume K = volume (parallelepiped MP A) := by
      refine le_antisymm (measure_mono hK_sub) ?_
      have hsub_union : parallelepiped MP A ⊆ K ∪ ⋃ i : Fin m, {x | |(MP.mulVec x) i| = A i} := by
        intro x hx
        by_cases hall : ∀ i, |(MP.mulVec x) i| < A i
        · exact Or.inl hall
        · push Not at hall
          obtain ⟨i, hi⟩ := hall
          exact Or.inr (Set.mem_iUnion.mpr ⟨i, le_antisymm (hx i) hi⟩)
      have hzero : volume (⋃ i : Fin m, {x | |(MP.mulVec x) i| = A i}) = 0 := by
        refine measure_iUnion_null fun i => ?_
        have hsub : {x : Fin m → ℝ | |(MP.mulVec x) i| = A i} ⊆
            {x | (MP.mulVec x) i = A i} ∪ {x | (MP.mulVec x) i = -A i} := by
          intro x hx; exact eq_or_eq_neg_of_abs_eq hx
        have hhyp : ∀ c : ℝ, volume {x : Fin m → ℝ | (MP.mulVec x) i = c} = 0 := by
          intro c
          have hMP_unit : IsUnit MP.det := isUnit_iff_ne_zero.mpr hMP_det
          have himg : {x | (MP.mulVec x) i = c} =
              (Matrix.toLin' MP⁻¹) '' {y : Fin m → ℝ | y i = c} := by
            ext x; constructor
            · intro hx
              refine ⟨MP.mulVec x, hx, ?_⟩
              rw [Matrix.toLin'_apply, mulVec_mulVec, nonsing_inv_mul MP hMP_unit, one_mulVec]
            · rintro ⟨y, hy, rfl⟩
              change (MP.mulVec (MP⁻¹.mulVec y)) i = c
              rw [mulVec_mulVec, mul_nonsing_inv MP hMP_unit, one_mulVec]
              exact hy
          rw [himg, Measure.addHaar_image_linearMap volume (Matrix.toLin' MP⁻¹)]
          have hy0 : volume {y : Fin m → ℝ | y i = c} = 0 := by
            have hmem : {y : Fin m → ℝ | y i = c} =
                Set.pi Set.univ fun j : Fin m => if j = i then {c} else Set.univ := by
              ext y; simp [eq_comm]
            rw [hmem, MeasureTheory.volume_pi_pi]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
          simp [hy0]
        exact measure_mono_null hsub (measure_union_null (hhyp (A i)) (hhyp (-A i)))
      calc volume (parallelepiped MP A)
          ≤ volume (K ∪ ⋃ i : Fin m, {x | |(MP.mulVec x) i| = A i}) := measure_mono hsub_union
        _ ≤ volume K + volume (⋃ i : Fin m, {x | |(MP.mulVec x) i| = A i}) :=
            measure_union_le _ _
        _ = volume K := by rw [hzero, add_zero]
    rw [hK_eq_ae, parallelepiped_volume (isUnit_iff_ne_zero.mpr hMP_det) (fun i => (hA i).le)]
  -- Telescope the product factor in `hS1_vol`
  have htel : (∏ j ∈ Finset.Ico (m - (m - 1)) m, ratio j ^ j) *
      (lam ⟨m - 1, by omega⟩ / 2) ^ m =
      (∏ k : Fin m, lam k) / (2 : ℝ) ^ m := by
    have h1 : m - (m - 1) = 1 := by omega
    rw [h1]
    have haux : ∀ n : ℕ, (hn : 1 ≤ n) → (hnm : n ≤ m) →
        (∏ j ∈ Finset.Ico 1 n, ratio j ^ j) * lam ⟨n - 1, by omega⟩ ^ n =
        ∏ k : Fin n, lam ⟨k.1, by omega⟩ := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _ hnm
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.prod_insert (by simp), Fin.prod_univ_castSucc]
          have hih := ih (by omega) (by omega)
          have hlam_ne : lam ⟨n, by omega⟩ ≠ 0 := (hlam_pos ⟨n, by omega⟩).ne'
          have hr_n : ratio n = lam ⟨n - 1, by omega⟩ / lam ⟨n, by omega⟩ := by
            dsimp only [ratio]
            split_ifs with h
            · rfl
            · omega
          rw [hr_n]
          calc (lam ⟨n - 1, by omega⟩ / lam ⟨n, by omega⟩) ^ n *
                (∏ j ∈ Finset.Ico 1 n, ratio j ^ j) * lam ⟨n, by omega⟩ ^ (n + 1)
              = ((∏ j ∈ Finset.Ico 1 n, ratio j ^ j) *
                  lam ⟨n - 1, by omega⟩ ^ n) * lam ⟨n, by omega⟩ := by
                rw [div_pow, pow_succ]; field_simp [hlam_ne]
            _ = (∏ k : Fin n, lam ⟨k.1, by omega⟩) * lam ⟨n, by omega⟩ := by rw [hih]
    have hres := haux m hm le_rfl
    rw [div_pow, ← mul_div_assoc, hres]
  -- Combine everything and cancel `|P.det|` and `2 ^ m`
  have hfac1_nn : 0 ≤ (∏ k : Fin m, lam k) / (2 : ℝ) ^ m :=
    div_nonneg (Finset.prod_nonneg fun k _ => (hlam_pos k).le) (by positivity)
  rw [hT_vol_eq, hS1_vol, htel, hK_vol,
    ← ENNReal.ofReal_mul hfac1_nn, ← ENNReal.ofReal_mul (abs_nonneg P.det)] at hT_vol_le
  have hle_real : |P.det| * ((∏ k : Fin m, lam k) / (2 : ℝ) ^ m *
      (|MP.det|⁻¹ * ∏ i : Fin m, (2 * A i))) ≤ 1 := by
    rw [← ENNReal.ofReal_one] at hT_vol_le
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp hT_vol_le
  have hprod_2A : ∏ i : Fin m, (2 * A i) = (2 : ℝ) ^ m * ∏ i : Fin m, A i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet_MP : |MP.det| = |M.det| * |P.det| := by rw [show MP = M * P from rfl, det_mul, abs_mul]
  rw [hprod_2A, hdet_MP] at hle_real
  have hP_pos : 0 < |P.det| := abs_pos.mpr hP_det
  have hM_pos : 0 < |M.det| := abs_pos.mpr hdet
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsimp : (∏ k : Fin m, lam k) * (∏ i : Fin m, A i) / |M.det| ≤ 1 := by
    have heq : |P.det| * ((∏ k : Fin m, lam k) / (2 : ℝ) ^ m *
        ((|M.det| * |P.det|)⁻¹ * ((2 : ℝ) ^ m * ∏ i : Fin m, A i))) =
        (∏ k : Fin m, lam k) * (∏ i : Fin m, A i) / |M.det| := by
      field_simp [hP_pos.ne', hM_pos.ne', h2_pos.ne']
    linarith
  exact (div_le_one hM_pos).mp hsimp

/-! ## Section 3: Mahler's Upper Transference Bound -/

/-- Cofactor vector associated with deleting column `j` of a matrix `V`:
`dotProduct (cofactorVec V j) x = det (V.updateCol j x)`. -/
private def cofactorVec {m : ℕ} (V : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) : Fin m → ℤ :=
  fun r => (V.adjugate j r)

private lemma int_adjugate_cast {m : ℕ} (V : Matrix (Fin m) (Fin m) ℤ) (j r : Fin m) :
    ((V.adjugate j r : ℤ) : ℝ) = (V.map (Int.cast : ℤ → ℝ)).adjugate j r := by
  have h := congrFun (congrFun (RingHom.map_adjugate (Int.castRingHom ℝ) V) j) r
  simpa [Matrix.map_apply] using h

/-- **Mahler's Upper Transference Bound** (Schmidt 1980, Ch. IV, Thm. 5A):
for any invertible `M : Matrix (Fin m) (Fin m) ℝ`, positive `A : Fin m → ℝ`, and `k : Fin m`,
`succMin M A k * succMin (dualMatrix M) (fun i => (A i)⁻¹) (Fin.rev k) ≤ (Nat.factorial m : ℝ)`. -/
theorem mahler_upper_bound {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) (k : Fin m) :
    succMin M A k * succMin (dualMatrix M) (fun i => (A i)⁻¹) (Fin.rev k) ≤
      (Nat.factorial m : ℝ) := by
  obtain ⟨v, hv_li, hv_bd⟩ := exists_succMin_basis hdet hA
  let lam : Fin m → ℝ := succMin M A
  have hlam_pos : ∀ j, 0 < lam j := succMin_pos hdet hA
  have hlam_mono : ∀ {j l : Fin m}, j ≤ l → lam j ≤ lam l := fun h => succMin_mono M hA h
  -- Integer matrix `V` with columns `v_0, ..., v_{m-1}`
  let V : Matrix (Fin m) (Fin m) ℤ := fun i j => v j i
  let VR : Matrix (Fin m) (Fin m) ℝ := V.map (Int.cast : ℤ → ℝ)
  have hVR_det : VR.det ≠ 0 := by
    intro h0
    obtain ⟨g, hg_ne, hVg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin m, g j • intVecToReal (v j) = 0 := by
      ext i
      have h := congrFun hVg i
      simp only [VR, V, mulVec, dotProduct, Pi.zero_apply] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intVecToReal, Pi.zero_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun c _ => ?_
      change g c * (v c i : ℝ) = (v c i : ℝ) * g c
      ring
    exact hg_ne (funext fun j => Fintype.linearIndependent_iff.mp hv_li g hsum j)
  -- Dual basis vectors `w j := cofactorVec V j` satisfy `⟨w j, v l⟩ = δ_{jl} * det V`
  let w : Fin m → (Fin m → ℤ) := fun j => cofactorVec V j
  have hpair : ∀ j l : Fin m,
      dotProduct (intVecToReal (w j)) (intVecToReal (v l)) = if j = l then VR.det else 0 := by
    intro j l
    have h1 : intVecToReal (w j) = fun r => VR.adjugate j r := by
      ext r; exact int_adjugate_cast V j r
    rw [h1]
    have hmul : (VR.adjugate * VR) j l = if j = l then VR.det else 0 := by
      rw [Matrix.adjugate_mul]; simp [Matrix.smul_apply, Matrix.one_apply]
    rw [← hmul]
    rfl
  -- Linear independence of `w`
  have hw_li : LinearIndependent ℝ (fun j => intVecToReal (w j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    have hdot : dotProduct (∑ j : Fin m, g j • intVecToReal (w j)) (intVecToReal (v l)) = 0 := by
      rw [hg, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    simp_rw [smul_dotProduct, smul_eq_mul, hpair] at hdot
    rw [Finset.sum_eq_single l] at hdot
    · simp only [↓reduceIte] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hVR_det
    · intro j _ hj; simp [hj]
    · intro h0; exact absurd (Finset.mem_univ l) h0
  -- Bound `|((dualMatrix M).mulVec (w j)) r|` via Leibniz formula and Minkowski's Second Theorem
  have hmink := minkowski_second_theorem_parallelepiped hm M hdet A hA
  have hw_bd : ∀ j r : Fin m,
      |((dualMatrix M).mulVec (intVecToReal (w j))) r| ≤
        (Nat.factorial m : ℝ) * (lam j)⁻¹ * (A r)⁻¹ := by
    intro j r
    -- Direct identity using `Matrix.adjugate (M * VR) = VR.adjugate * M.adjugate`:
    have hdirect : ((dualMatrix M).mulVec (intVecToReal (w j))) r =
        M.det⁻¹ * (M * VR).adjugate j r := by
      have h1 : intVecToReal (w j) = fun s => VR.adjugate j s := by
        ext s; exact int_adjugate_cast V j s
      have h2 : M⁻¹ = M.det⁻¹ • M.adjugate := by
        rw [Matrix.inv_def M, Ring.inverse_eq_inv']
      rw [h1, dualMatrix, h2]
      simp only [mulVec, dotProduct, Matrix.adjugate_mul_distrib, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hdirect, abs_mul, abs_inv]
    -- Expand `|(M * VR).adjugate j r|` using Leibniz formula
    have hadj_bd : |(M * VR).adjugate j r| ≤
        (Nat.factorial m : ℝ) * (∏ l ∈ Finset.univ.erase j, lam l) *
          (∏ s ∈ Finset.univ.erase r, A s) := by
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
              ∏ l : Fin m, ((M * VR).updateRow r (Pi.single j 1)) (σ l) l|
          ≤ ∑ σ : Equiv.Perm (Fin m),
              |Equiv.Perm.sign σ •
                ∏ l : Fin m, ((M * VR).updateRow r (Pi.single j 1)) (σ l) l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin m),
              (∏ l ∈ Finset.univ.erase j, lam l) * (∏ s ∈ Finset.univ.erase r, A s) := by
            apply Finset.sum_le_sum; intro σ _
            rw [Units.smul_def, zsmul_eq_mul, abs_mul,
              show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
              one_mul, Finset.abs_prod]
            by_cases hσj : σ j = r
            · have hsplit := Finset.mul_prod_erase Finset.univ
                (fun l => |((M * VR).updateRow r (Pi.single j 1)) (σ l) l|) (Finset.mem_univ j)
              rw [← hsplit, hσj, Matrix.updateRow_self]
              simp only [Pi.single_eq_same, abs_one, one_mul]
              have hprod_le : ∏ l ∈ Finset.univ.erase j,
                    |((M * VR).updateRow r (Pi.single j 1)) (σ l) l| ≤
                  ∏ l ∈ Finset.univ.erase j, (lam l * A (σ l)) := by
                gcongr with l hl
                have hne : σ l ≠ r := fun he => (Finset.mem_erase.mp hl).1 (σ.injective (he.trans hσj.symm))
                rw [Matrix.updateRow_ne hne]
                exact hv_bd l (σ l)
              refine hprod_le.trans_eq ?_
              rw [Finset.prod_mul_distrib]
              congr 1
              refine Finset.prod_bij (fun l _ => σ l)
                (fun l hl => Finset.mem_erase.mpr
                  ⟨fun he => (Finset.mem_erase.mp hl).1 (σ.injective (he.trans hσj.symm)),
                    Finset.mem_univ _⟩)
                (fun _ _ _ _ h => σ.injective h)
                (fun s hs => ⟨σ.symm s, Finset.mem_erase.mpr
                  ⟨fun he => (Finset.mem_erase.mp hs).1 (by rw [← hσj, ← he]; simp),
                    Finset.mem_univ _⟩, by simp⟩)
                (fun _ _ => rfl)
            · have hzero : ∃ l : Fin m, σ l = r ∧ l ≠ j :=
                ⟨σ.symm r, by simp, fun he => hσj (by rw [← he]; simp)⟩
              obtain ⟨l0, hl0, hl0_ne⟩ := hzero
              have : ∏ l : Fin m, |((M * VR).updateRow r (Pi.single j 1)) (σ l) l| = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ l0) (by
                  rw [hl0, Matrix.updateRow_self, Pi.single_eq_of_ne hl0_ne, abs_zero])
              rw [this]
              exact mul_nonneg (Finset.prod_nonneg fun l _ => (hlam_pos l).le)
                (Finset.prod_nonneg fun s _ => (hA s).le)
        _ = (Nat.factorial m : ℝ) * (∏ l ∈ Finset.univ.erase j, lam l) *
              (∏ s ∈ Finset.univ.erase r, A s) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
    calc |M.det|⁻¹ * |(M * VR).adjugate j r|
        ≤ |M.det|⁻¹ * ((Nat.factorial m : ℝ) * (∏ l ∈ Finset.univ.erase j, lam l) *
            (∏ s ∈ Finset.univ.erase r, A s)) := by
          gcongr
      _ = (Nat.factorial m : ℝ) * ((∏ l : Fin m, lam l) * (∏ s : Fin m, A s) / |M.det|) *
            (lam j)⁻¹ * (A r)⁻¹ := by
          have hj_s := Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ j)
          have hr_s := Finset.mul_prod_erase Finset.univ A (Finset.mem_univ r)
          rw [← hj_s, ← hr_s]
          field_simp [(hlam_pos j).ne', (hA r).ne', abs_ne_zero.mpr hdet]
      _ ≤ (Nat.factorial m : ℝ) * 1 * (lam j)⁻¹ * (A r)⁻¹ := by
          have hdiv : (∏ l : Fin m, lam l) * (∏ s : Fin m, A s) / |M.det| ≤ 1 :=
            (div_le_one (abs_pos.mpr hdet)).mpr hmink
          have hAr : 0 ≤ (A r)⁻¹ := (inv_pos.mpr (hA r)).le
          have hlamj : 0 ≤ (lam j)⁻¹ := (inv_pos.mpr (hlam_pos j)).le
          gcongr
      _ = (Nat.factorial m : ℝ) * (lam j)⁻¹ * (A r)⁻¹ := by ring
  -- Apply the definition of `succMin (dualMatrix M) A⁻¹ (Fin.rev k)` using `w_{m-1}, ..., w_k`
  let emb : Fin ((Fin.rev k).1 + 1) → Fin m := fun a =>
    ⟨k.1 + a.1, by have := a.2; simp only [Fin.val_rev] at this; omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [emb] at this; omega)
  have hmu_le : succMin (dualMatrix M) (fun i => (A i)⁻¹) (Fin.rev k) ≤
      (Nat.factorial m : ℝ) * (lam k)⁻¹ := by
    apply csInf_le ⟨0, fun _ ht => ht.1.le⟩
    refine ⟨mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (inv_pos.mpr (hlam_pos k)),
      w ∘ emb, hw_li.comp emb hemb_inj, fun a r => ?_⟩
    calc |((dualMatrix M).mulVec (intVecToReal (w (emb a)))) r|
        ≤ (Nat.factorial m : ℝ) * (lam (emb a))⁻¹ * (A r)⁻¹ := hw_bd (emb a) r
      _ ≤ (Nat.factorial m : ℝ) * (lam k)⁻¹ * (A r)⁻¹ := by
          have hle : lam k ≤ lam (emb a) := hlam_mono (by change k.1 ≤ k.1 + a.1; omega)
          have hinv : (lam (emb a))⁻¹ ≤ (lam k)⁻¹ := inv_anti₀ (hlam_pos k) hle
          have hAr : 0 ≤ (A r)⁻¹ := (inv_pos.mpr (hA r)).le
          gcongr
  calc lam k * succMin (dualMatrix M) (fun i => (A i)⁻¹) (Fin.rev k)
      ≤ lam k * ((Nat.factorial m : ℝ) * (lam k)⁻¹) :=
        mul_le_mul_of_nonneg_left hmu_le (hlam_pos k).le
    _ = (Nat.factorial m : ℝ) := by field_simp [(hlam_pos k).ne']

/-! ## Section 4: Davenport's Lemma and Balanced Rescaling -/

/-- **Davenport pivot lower bound** (key step of Schmidt 1980, Ch. IV, Lemma 8A):
given invertible `M`, positive `A`, and `v_0, ..., v_{m-1} ∈ ℤ^m` attaining the successive
minima `λ_k = succMin M A k`, there exists a permutation `σ : Equiv.Perm (Fin m)` such that
`λ_k * A (σ k) ≤ m! * |(M *ᵥ v_k) (σ k)|` for every `k : Fin m`. -/
theorem davenport_pivot_lower_bound {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hdet : M.det ≠ 0)
    {A : Fin m → ℝ} (hA : ∀ i, 0 < A i)
    {v : Fin m → (Fin m → ℤ)}
    (hv_li : LinearIndependent ℝ (fun j => intVecToReal (v j)))
    (hv_bd : ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ succMin M A j * A i) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m,
      succMin M A k * A (σ k) ≤
        (Nat.factorial m : ℝ) * |(M.mulVec (intVecToReal (v k))) (σ k)| := by
  let V : Matrix (Fin m) (Fin m) ℤ := fun i j => v j i
  let VR : Matrix (Fin m) (Fin m) ℝ := V.map (Int.cast : ℤ → ℝ)
  have hV_ne : V.det ≠ 0 := by
    intro h0
    have hVR0 : VR.det = 0 := by
      have : VR.det = (V.det : ℝ) := by simp [VR, Int.cast_det]
      rw [this, h0, Int.cast_zero]
    obtain ⟨g, hg_ne, hVg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hVR0
    have hsum : ∑ j : Fin m, g j • intVecToReal (v j) = 0 := by
      ext i
      have h := congrFun hVg i
      simp only [VR, V, mulVec, dotProduct, Pi.zero_apply] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intVecToReal, Pi.zero_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun c _ => ?_
      change g c * (v c i : ℝ) = (v c i : ℝ) * g c
      ring
    exact hg_ne (funext fun j => Fintype.linearIndependent_iff.mp hv_li g hsum j)
  have hV_ge1 : (1 : ℝ) ≤ |VR.det| := by
    have : VR.det = (V.det : ℝ) := by simp [VR, Int.cast_det]
    rw [this, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hV_ne
  have hMV_ge : |M.det| ≤ |(M * VR).det| := by
    rw [det_mul, abs_mul]
    calc |M.det| = |M.det| * 1 := (mul_one _).symm
      _ ≤ |M.det| * |VR.det| := mul_le_mul_of_nonneg_left hV_ge1 (abs_nonneg _)
  -- By Leibniz formula, some permutation `σ` has `∏ k, |(M * VR) (σ k) k| ≥ |det M| / m!`
  have hex_perm : ∃ σ : Equiv.Perm (Fin m),
      |M.det| ≤ (Nat.factorial m : ℝ) * ∏ k : Fin m, |(M * VR) (σ k) k| := by
    by_contra hall
    push Not at hall
    have hsum_lt : |(M * VR).det| < |M.det| := by
      rw [Matrix.det_apply]
      calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ k : Fin m, (M * VR) (σ k) k|
          ≤ ∑ σ : Equiv.Perm (Fin m), |∏ k : Fin m, (M * VR) (σ k) k| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            apply Finset.sum_congr rfl; intro σ _
            rw [Units.smul_def, zsmul_eq_mul, abs_mul,
              show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]
        _ = ∑ σ : Equiv.Perm (Fin m), ∏ k : Fin m, |(M * VR) (σ k) k| := by
            apply Finset.sum_congr rfl; intro σ _; exact Finset.abs_prod _ _
        _ < ∑ _σ : Equiv.Perm (Fin m), |M.det| / (Nat.factorial m : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_univ 1⟩ fun σ _ => ?_
            have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
            exact (lt_div_iff₀' hfac_pos).mpr (hall σ)
        _ = |M.det| := by
            have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := by positivity
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp [hfac_ne]
    linarith
  obtain ⟨σ, hσ⟩ := hex_perm
  have hmink := minkowski_second_theorem_parallelepiped hm M hdet A hA
  refine ⟨σ, fun k => ?_⟩
  have hlam_pos : ∀ j, 0 < succMin M A j := succMin_pos hdet hA
  have hother : ∏ j ∈ Finset.univ.erase k, |(M * VR) (σ j) j| ≤
      ∏ j ∈ Finset.univ.erase k, (succMin M A j * A (σ j)) := by
    gcongr with j _
    exact hv_bd j (σ j)
  have hsplit_lhs := Finset.mul_prod_erase Finset.univ
    (fun j => |(M * VR) (σ j) j|) (Finset.mem_univ k)
  have hsplit_rhs := Finset.mul_prod_erase Finset.univ
    (fun j => succMin M A j * A (σ j)) (Finset.mem_univ k)
  have hprod_eq : ∏ j : Fin m, (succMin M A j * A (σ j)) =
      (∏ j : Fin m, succMin M A j) * (∏ i : Fin m, A i) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp σ A
  have hineq : (succMin M A k * A (σ k)) *
      (∏ j ∈ Finset.univ.erase k, (succMin M A j * A (σ j))) ≤
      (Nat.factorial m : ℝ) * |(M * VR) (σ k) k| *
      (∏ j ∈ Finset.univ.erase k, (succMin M A j * A (σ j))) := by
    calc (succMin M A k * A (σ k)) *
          (∏ j ∈ Finset.univ.erase k, (succMin M A j * A (σ j)))
        = ∏ j : Fin m, (succMin M A j * A (σ j)) := hsplit_rhs
      _ = (∏ j : Fin m, succMin M A j) * (∏ i : Fin m, A i) := hprod_eq
      _ ≤ |M.det| := hmink
      _ ≤ (Nat.factorial m : ℝ) * ∏ j : Fin m, |(M * VR) (σ j) j| := hσ
      _ = (Nat.factorial m : ℝ) *
            (|(M * VR) (σ k) k| * ∏ j ∈ Finset.univ.erase k, |(M * VR) (σ j) j|) := by
          rw [← hsplit_lhs]
      _ = (Nat.factorial m : ℝ) * |(M * VR) (σ k) k| *
            ∏ j ∈ Finset.univ.erase k, |(M * VR) (σ j) j| := by ring
      _ ≤ (Nat.factorial m : ℝ) * |(M * VR) (σ k) k| *
            ∏ j ∈ Finset.univ.erase k, (succMin M A j * A (σ j)) := by
          gcongr
  have hpos_other : 0 < ∏ j ∈ Finset.univ.erase k, (succMin M A j * A (σ j)) :=
    Finset.prod_pos fun j _ => mul_pos (hlam_pos j) (hA (σ j))
  exact le_of_mul_le_mul_right hineq hpos_other

/-- **Davenport's Lemma** (rescaled parallelepiped bounds, Schmidt 1980, Ch. IV, Lemma 8A):
given invertible `M`, positive `A`, and positive scaling factors `ρ : Fin m → ℝ`,
for any `k : Fin m` the successive minima of `parallelepiped (diagonal ρ * M) A` satisfy
`(min_i ρ_i) * succMin M A k ≤ succMin (diagonal ρ * M) A k ≤ (max_i ρ_i) * succMin M A k`,
and if `∏ i, ρ i = 1`, then `(∏ k, succMin (diagonal ρ * M) A k) * (∏ i, A i) ≤ |M.det|`. -/
theorem davenport_lemma {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    (ρ : Fin m → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ_prod : ∏ i : Fin m, ρ i = 1) :
    let M' := Matrix.diagonal ρ * M
    let ρmin := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ ρ
    let ρmax := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ ρ
    (∀ k : Fin m, ρmin * succMin M A k ≤ succMin M' A k ∧
      succMin M' A k ≤ ρmax * succMin M A k) ∧
    (∏ k : Fin m, succMin M' A k) * (∏ i : Fin m, A i) ≤ |M.det| := by
  intro M' ρmin ρmax
  have hρmin_pos : 0 < ρmin := (Finset.lt_inf'_iff _).mpr fun i _ => hρ i
  have hρmax_pos : 0 < ρmax :=
    lt_of_lt_of_le (hρ ⟨0, hm⟩) (Finset.le_sup' ρ (Finset.mem_univ _))
  have hM'_mulVec : ∀ x i, (M'.mulVec x) i = ρ i * (M.mulVec x) i := by
    intro x i; dsimp only [M']; rw [← mulVec_mulVec, Matrix.mulVec_diagonal]
  have hM'_det : |M'.det| = |M.det| := by
    rw [show M' = Matrix.diagonal ρ * M from rfl, det_mul, Matrix.det_diagonal, hρ_prod, one_mul]
  constructor
  · intro k
    constructor
    · -- Lower bound: `ρmin * succMin M A k ≤ succMin M' A k`
      have hdiv : succMin M A k ≤ ρmin⁻¹ * succMin M' A k := by
        rw [← div_eq_inv_mul]
        refine (le_div_iff₀' hρmin_pos).mpr ?_
        apply le_csInf (succMin_set_nonempty M' hA k)
        intro μ ⟨hμ_pos, v, hv_li, hv_bd⟩
        have hle : succMin M A k ≤ μ / ρmin := by
          apply csInf_le ⟨0, fun _ ht => ht.1.le⟩
          refine ⟨div_pos hμ_pos hρmin_pos, v, hv_li, fun j i => ?_⟩
          have h1 : ρ i * |(M.mulVec (intVecToReal (v j))) i| ≤ μ * A i := by
            have := hv_bd j i
            rw [hM'_mulVec, abs_mul, abs_of_pos (hρ i)] at this
            exact this
          have h2 : ρmin * |(M.mulVec (intVecToReal (v j))) i| ≤ μ * A i :=
            (mul_le_mul_of_nonneg_right (Finset.inf'_le ρ (Finset.mem_univ i))
              (abs_nonneg _)).trans h1
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀' hρmin_pos).mpr h2
        exact (le_div_iff₀' hρmin_pos).mp hle
      calc ρmin * succMin M A k ≤ ρmin * (ρmin⁻¹ * succMin M' A k) :=
            mul_le_mul_of_nonneg_left hdiv hρmin_pos.le
        _ = succMin M' A k := by field_simp [hρmin_pos.ne']
    · -- Upper bound: `succMin M' A k ≤ ρmax * succMin M A k`
      have hdiv : ρmax⁻¹ * succMin M' A k ≤ succMin M A k := by
        apply le_csInf (succMin_set_nonempty M hA k)
        intro lam ⟨hlam_pos, v, hv_li, hv_bd⟩
        have hle : succMin M' A k ≤ ρmax * lam := by
          apply csInf_le ⟨0, fun _ ht => ht.1.le⟩
          refine ⟨mul_pos hρmax_pos hlam_pos, v, hv_li, fun j i => ?_⟩
          rw [hM'_mulVec, abs_mul, abs_of_pos (hρ i)]
          calc ρ i * |(M.mulVec (intVecToReal (v j))) i|
              ≤ ρmax * (lam * A i) := mul_le_mul (Finset.le_sup' ρ (Finset.mem_univ i))
                (hv_bd j i) (abs_nonneg _) hρmax_pos.le
            _ = ρmax * lam * A i := by ring
        calc ρmax⁻¹ * succMin M' A k ≤ ρmax⁻¹ * (ρmax * lam) :=
              mul_le_mul_of_nonneg_left hle (inv_pos.mpr hρmax_pos).le
          _ = lam := by field_simp [hρmax_pos.ne']
      calc succMin M' A k = ρmax * (ρmax⁻¹ * succMin M' A k) := by field_simp [hρmax_pos.ne']
        _ ≤ ρmax * succMin M A k := mul_le_mul_of_nonneg_left hdiv hρmax_pos.le
  · have hM'_ne : M'.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hM'_det; exact hdet (abs_eq_zero.mp hM'_det.symm)
    simpa [hM'_det] using minkowski_second_theorem_parallelepiped hm M' hM'_ne A hA

/-- **Balanced rescaling factors for Schmidt's Subspace Theorem**:
given `M` with `|det M| = 1` and `A = 1`, setting
`ρ_k = (succMin M 1 k)⁻¹ * (∏ j, succMin M 1 j) ^ (1 / m)` gives `ρ_k > 0`,
`∏ k, ρ_k = 1`, and `ρ_k * succMin M 1 k = (∏ j, succMin M 1 j) ^ (1 / m) ≤ 1` for all `k`. -/
theorem exists_balanced_rescaling {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : |M.det| = 1) :
    ∃ ρ : Fin m → ℝ, (∀ i, 0 < ρ i) ∧ (∏ i : Fin m, ρ i = 1) ∧
      ∀ k : Fin m, ρ k * succMin M (fun _ => 1) k ≤ 1 := by
  have hdet_ne : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet
  have hA : ∀ _ : Fin m, (0 : ℝ) < 1 := fun _ => one_pos
  have hlam_pos : ∀ k : Fin m, 0 < succMin M (fun _ => 1) k := succMin_pos hdet_ne hA
  set P : ℝ := ∏ j : Fin m, succMin M (fun _ => 1) j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => hlam_pos j
  have hP_le1 : P ≤ 1 := by
    have := minkowski_second_theorem_parallelepiped hm M hdet_ne (fun _ => 1) hA
    simpa [P, hdet] using this
  set g : ℝ := P ^ (1 / (m : ℝ))
  have hg_pos : 0 < g := Real.rpow_pos_of_pos hP_pos _
  have hg_le1 : g ≤ 1 := Real.rpow_le_one hP_pos.le hP_le1 (by positivity)
  refine ⟨fun i => (succMin M (fun _ => 1) i)⁻¹ * g,
    fun i => mul_pos (inv_pos.mpr (hlam_pos i)) hg_pos, ?_, ?_⟩
  · rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hg_pow : g ^ m = P := by
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp [one_div, inv_mul_cancel₀ hm_ne]
    rw [hg_pow, inv_mul_cancel₀ hP_pos.ne']
  · intro k
    have hmul : (succMin M (fun _ => 1) k)⁻¹ * g * succMin M (fun _ => 1) k = g := by
      field_simp [(hlam_pos k).ne']
    rw [hmul]
    exact hg_le1

end Schmidt

end ExactOrderAlgebraic
