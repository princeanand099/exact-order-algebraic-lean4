import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometry of Numbers for Schmidt's Subspace Theorem

Formalizes the geometry-of-numbers primitives needed for Schmidt's Subspace Theorem
(Schmidt 1980, Ch. II & Ch. VI):
- Symmetric parallelepipeds `parallelepiped M A = {x ∈ ℝ^m | ∀ i, |(M *ᵥ x) i| ≤ A i}`
- Dual (inverse-transpose) matrix `dualMatrix M = (M⁻¹)ᵀ` and dual parameters `A⁻¹`
- Successive minima `succMin M A k`
- Volume calculation and Minkowski's First Theorem for parallelepipeds
- Pairing inequality and Mahler's lower transference bound:
  `1 ≤ m * λ_k(M, A) * λ_{m+1-k}(M*, A⁻¹)`
-/

open Matrix MeasureTheory Set ENNReal
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-- The symmetric convex parallelepiped `{x ∈ ℝ^m | ∀ i, |(M *ᵥ x) i| ≤ A i}`. -/
def parallelepiped {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (A : Fin m → ℝ) :
    Set (Fin m → ℝ) :=
  {x | ∀ i : Fin m, |(M.mulVec x) i| ≤ A i}

/-- The dual (inverse-transpose) matrix `(M⁻¹)ᵀ`. -/
noncomputable def dualMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (M⁻¹)ᵀ

/-- Real cast of an integer vector. -/
def intVecToReal {m : ℕ} (v : Fin m → ℤ) : Fin m → ℝ :=
  fun j => (v j : ℝ)

lemma intVecToReal_ne_zero {m : ℕ} {v : Fin m → ℤ} (hv : v ≠ 0) :
    intVecToReal v ≠ 0 := by
  intro h0
  have : ∃ j, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨j, hj⟩ := this
  have := congrFun h0 j
  simp [intVecToReal] at this
  exact hj this

/-- Pairing invariance under `M` and `dualMatrix M = (M⁻¹)ᵀ`:
`∑ i, (M *ᵥ x) i * (dualMatrix M *ᵥ y) i = ∑ j, x j * y j`. -/
lemma dotProduct_mulVec_dualMatrix {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) (x y : Fin m → ℝ) :
    dotProduct (M.mulVec x) ((dualMatrix M).mulVec y) = dotProduct x y := by
  unfold dualMatrix
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    Matrix.nonsing_inv_mul M hM, one_mulVec]

/-- Elementary pairing lower bound: if `v, w ∈ ℤ^m` have nonzero dot product and
`|(M *ᵥ v) i| ≤ λ * A i` and `|(M* *ᵥ w) i| ≤ μ * (A i)⁻¹`, then `1 ≤ m * λ * μ`. -/
lemma one_le_mul_succMin_dual {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) {A : Fin m → ℝ} (hA : ∀ i, 0 < A i)
    {lam mu : ℝ} {v w : Fin m → ℤ}
    (hvw : dotProduct v w ≠ 0)
    (hv : ∀ i, |(M.mulVec (intVecToReal v)) i| ≤ lam * A i)
    (hw : ∀ i, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤ mu * (A i)⁻¹) :
    (1 : ℝ) ≤ (m : ℝ) * lam * mu := by
  have hcast_ne : dotProduct (intVecToReal v) (intVecToReal w) ≠ 0 := by
    have : dotProduct (intVecToReal v) (intVecToReal w) = ((dotProduct v w : ℤ) : ℝ) := by
      simp [dotProduct, intVecToReal]
    rw [this]
    exact Int.cast_ne_zero.mpr hvw
  have hge1 : (1 : ℝ) ≤ |dotProduct (intVecToReal v) (intVecToReal w)| := by
    have : dotProduct (intVecToReal v) (intVecToReal w) = ((dotProduct v w : ℤ) : ℝ) := by
      simp [dotProduct, intVecToReal]
    rw [this, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hvw
  have hlam_nn : 0 ≤ lam := by
    by_cases hm : m = 0
    · subst hm; exfalso; exact hvw (by simp [dotProduct])
    · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      have h := (abs_nonneg _).trans (hv i0)
      exact nonneg_of_mul_nonneg_left h (hA i0)
  have hmu_nn : 0 ≤ mu := by
    by_cases hm : m = 0
    · subst hm; exfalso; exact hvw (by simp [dotProduct])
    · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      have h := (abs_nonneg _).trans (hw i0)
      exact nonneg_of_mul_nonneg_left h (inv_pos.mpr (hA i0))
  calc (1 : ℝ) ≤ |dotProduct (intVecToReal v) (intVecToReal w)| := hge1
    _ = |dotProduct (M.mulVec (intVecToReal v)) ((dualMatrix M).mulVec (intVecToReal w))| := by
        rw [dotProduct_mulVec_dualMatrix hM]
    _ = |∑ i : Fin m, (M.mulVec (intVecToReal v)) i *
          ((dualMatrix M).mulVec (intVecToReal w)) i| := rfl
    _ ≤ ∑ i : Fin m, |(M.mulVec (intVecToReal v)) i| *
          |((dualMatrix M).mulVec (intVecToReal w)) i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        apply Finset.sum_congr rfl; intro i _; exact abs_mul _ _
    _ ≤ ∑ i : Fin m, (lam * A i) * (mu * (A i)⁻¹) := by
        apply Finset.sum_le_sum; intro i _
        have hAi_pos : 0 < A i := hA i
        exact mul_le_mul (hv i) (hw i) (abs_nonneg _) (by positivity)
    _ = ∑ _i : Fin m, lam * mu := by
        apply Finset.sum_congr rfl; intro i _
        have hAi : A i ≠ 0 := (hA i).ne'
        field_simp [hAi]
    _ = (m : ℝ) * lam * mu := by simp [mul_assoc]

/-- Dimension-counting lemma: if `v : Fin k → (Fin m → ℤ)` and `w : Fin l → (Fin m → ℤ)`
are linearly independent (over `ℝ`) with `m < k + l`, then some pair `(a, b)` has
`dotProduct (v a) (w b) ≠ 0`. -/
lemma exists_dotProduct_ne_zero_of_lt_add {m k l : ℕ}
    (hkl : m < k + l)
    {v : Fin k → (Fin m → ℤ)} {w : Fin l → (Fin m → ℤ)}
    (hv : LinearIndependent ℝ (fun a => intVecToReal (v a)))
    (hw : LinearIndependent ℝ (fun b => intVecToReal (w b))) :
    ∃ (a : Fin k) (b : Fin l), dotProduct (v a) (w b) ≠ 0 := by
  by_contra h
  push Not at h
  let Sv : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range fun a => intVecToReal (v a))
  let Sw : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range fun b => intVecToReal (w b))
  have hdv : Module.finrank ℝ Sv = k := by
    rw [finrank_span_eq_card hv]; simp
  have hdw : Module.finrank ℝ Sw = l := by
    rw [finrank_span_eq_card hw]; simp
  -- Every `x ∈ Sv` is orthogonal to every `y ∈ Sw`
  have horth : ∀ x ∈ Sv, ∀ y ∈ Sw, dotProduct x y = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, rfl⟩
        have : dotProduct (intVecToReal (v a)) (intVecToReal (w b)) =
            ((dotProduct (v a) (w b) : ℤ) : ℝ) := by simp [dotProduct, intVecToReal]
        rw [this, h a b, Int.cast_zero]
      · simp
      · intro y1 y2 _ _ h1 h2; rw [dotProduct_add, h1, h2, add_zero]
      · intro r y _ hy'; rw [dotProduct_smul, hy', smul_zero]
    · intro y _; simp
    · intro x1 x2 _ _ h1 h2 y hy; rw [add_dotProduct, h1 y hy, h2 y hy, add_zero]
    · intro r x _ hx' y hy; rw [smul_dotProduct, hx' y hy, smul_zero]
  -- Hence `Sv ⊓ Sw = ⊥`
  have hinf : Sv ⊓ Sw = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxv, hxw⟩
    have h0 : dotProduct x x = 0 := horth x hxv x hxw
    ext j
    have hsum : ∑ i : Fin m, x i ^ 2 = 0 := by simpa [dotProduct, sq] using h0
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp hsum j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq
  -- Contradiction by Grassmann's formula
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Sv Sw
  rw [hinf, finrank_bot, add_zero, hdv, hdw] at hgrass
  have hle : Module.finrank ℝ ↥(Sv ⊔ Sw) ≤ m := by
    refine (Submodule.finrank_le _).trans_eq ?_
    simp
  omega

/-- The `k`-th successive minimum (1-indexed: `k.1 + 1`) of the parallelepiped
`parallelepiped M A` with respect to `ℤ^m`. -/
noncomputable def succMin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (A : Fin m → ℝ)
    (k : Fin m) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ ∃ v : Fin (k.1 + 1) → (Fin m → ℤ),
    LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
    ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ lam * A i}

/-- The set defining `succMin M A k` is nonempty when `A i > 0` for all `i`. -/
lemma succMin_set_nonempty {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {A : Fin m → ℝ}
    (hA : ∀ i, 0 < A i) (k : Fin m) :
    {lam : ℝ | 0 < lam ∧ ∃ v : Fin (k.1 + 1) → (Fin m → ℤ),
      LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
      ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ lam * A i}.Nonempty := by
  let v : Fin (k.1 + 1) → (Fin m → ℤ) :=
    fun j => Pi.single ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ 1
  have hv_li : LinearIndependent ℝ (fun j => intVecToReal (v j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := congrFun hg ⟨j.1, lt_of_lt_of_le j.2 k.2⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single j] at h
    · simpa [v, intVecToReal, Pi.single_apply] using h
    · intro b _ hb
      have hne : j.1 ≠ b.1 := fun he => hb (Fin.ext he.symm)
      have hne' : (⟨j.1, lt_of_lt_of_le j.2 k.2⟩ : Fin m) ≠ ⟨b.1, lt_of_lt_of_le b.2 k.2⟩ := by
        intro he; exact hne (congrArg (fun x : Fin m => x.1) he)
      simp [v, intVecToReal, hne']
    · intro h0; exact absurd (Finset.mem_univ j) h0
  let B : ℝ := Finset.univ.sup' (by
    exact ⟨(⟨0, Nat.succ_pos k.1⟩, ⟨0, k.pos⟩), Finset.mem_univ _⟩)
    (fun p : Fin (k.1 + 1) × Fin m => |(M.mulVec (intVecToReal (v p.1))) p.2| / A p.2)
  refine ⟨max 1 B, by positivity, v, hv_li, fun j i => ?_⟩
  have hle : |(M.mulVec (intVecToReal (v j))) i| / A i ≤ max 1 B :=
    (Finset.le_sup'
      (fun p : Fin (k.1 + 1) × Fin m => |(M.mulVec (intVecToReal (v p.1))) p.2| / A p.2)
      (Finset.mem_univ (j, i))).trans (le_max_right _ _)
  exact (div_le_iff₀ (hA i)).mp hle

/-- Successive minima are monotone non-decreasing: `k ≤ l → succMin M A k ≤ succMin M A l`. -/
lemma succMin_mono {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {A : Fin m → ℝ}
    (hA : ∀ i, 0 < A i) {k l : Fin m} (hkl : k ≤ l) :
    succMin M A k ≤ succMin M A l := by
  apply csInf_le_csInf
  · refine ⟨0, fun lam hlam => hlam.1.le⟩
  · exact succMin_set_nonempty M hA l
  · intro lam ⟨hpos, v, hv_li, hv_bd⟩
    let emb : Fin (k.1 + 1) → Fin (l.1 + 1) :=
      fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hkl)⟩
    have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (congrArg (fun x : Fin (l.1 + 1) => x.1) h)
    exact ⟨hpos, v ∘ emb, hv_li.comp emb hemb_inj, fun j i => hv_bd (emb j) i⟩

/-- **Mahler's lower transference bound** (using pairing and Grassmann dimension counting):
for any `k : Fin m` and its complementary index `k' := ⟨m - 1 - k.1, _⟩`,
`1 ≤ m * succMin M A k * succMin (dualMatrix M) (fun i => (A i)⁻¹) k'`. -/
theorem mahler_lower_bound {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) {A : Fin m → ℝ} (hA : ∀ i, 0 < A i)
    (k : Fin m) :
    (1 : ℝ) ≤ (m : ℝ) * succMin M A k *
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨m - 1 - k.1, by omega⟩ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := k.2.trans_le' (Nat.zero_le _)
    exact_mod_cast this
  let k' : Fin m := ⟨m - 1 - k.1, by omega⟩
  have hAinv : ∀ i, 0 < (A i)⁻¹ := fun i => inv_pos.mpr (hA i)
  have hbound : ∀ lam ∈ {lam : ℝ | 0 < lam ∧ ∃ v : Fin (k.1 + 1) → (Fin m → ℤ),
      LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
      ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ lam * A i},
      ∀ mu ∈ {mu : ℝ | 0 < mu ∧ ∃ w : Fin (k'.1 + 1) → (Fin m → ℤ),
        LinearIndependent ℝ (fun j => intVecToReal (w j)) ∧
        ∀ j i, |((dualMatrix M).mulVec (intVecToReal (w j))) i| ≤ mu * (A i)⁻¹},
      (1 : ℝ) ≤ (m : ℝ) * lam * mu := by
    intro lam ⟨_, v, hv_li, hv_bd⟩ mu ⟨_, w, hw_li, hw_bd⟩
    have hlt : m < (k.1 + 1) + (k'.1 + 1) := by dsimp [k']; omega
    obtain ⟨a, b, hab⟩ := exists_dotProduct_ne_zero_of_lt_add hlt hv_li hw_li
    exact one_le_mul_succMin_dual hM hA hab (hv_bd a) (hw_bd b)
  have h1 : ∀ lam ∈ {lam : ℝ | 0 < lam ∧ ∃ v : Fin (k.1 + 1) → (Fin m → ℤ),
      LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
      ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ lam * A i},
      (1 : ℝ) / ((m : ℝ) * lam) ≤ succMin (dualMatrix M) (fun i => (A i)⁻¹) k' := by
    intro lam hlam
    apply le_csInf (succMin_set_nonempty (dualMatrix M) hAinv k')
    intro mu hmu
    have := hbound lam hlam mu hmu
    have hmlam : 0 < (m : ℝ) * lam := mul_pos hm_pos hlam.1
    rw [div_le_iff₀ hmlam]
    linarith
  have hlam_nn : 0 ≤ succMin M A k :=
    le_csInf (succMin_set_nonempty M hA k) (fun lam hlam => hlam.1.le)
  have hmu_nn : 0 ≤ succMin (dualMatrix M) (fun i => (A i)⁻¹) k' :=
    le_csInf (succMin_set_nonempty (dualMatrix M) hAinv k') (fun mu hmu => hmu.1.le)
  by_cases hmu0 : succMin (dualMatrix M) (fun i => (A i)⁻¹) k' = 0
  · exfalso
    obtain ⟨lam, hlam⟩ := succMin_set_nonempty M hA k
    have := h1 lam hlam
    rw [hmu0] at this
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) * lam) := div_pos one_pos (mul_pos hm_pos hlam.1)
    linarith
  · have hmu_pos : 0 < succMin (dualMatrix M) (fun i => (A i)⁻¹) k' :=
      lt_of_le_of_ne hmu_nn (Ne.symm hmu0)
    have h2 : (1 : ℝ) / ((m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) k') ≤
        succMin M A k := by
      apply le_csInf (succMin_set_nonempty M hA k)
      intro lam hlam
      have := h1 lam hlam
      have hmlam : 0 < (m : ℝ) * lam := mul_pos hm_pos hlam.1
      have hmmu : 0 < (m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) k' :=
        mul_pos hm_pos hmu_pos
      rw [div_le_iff₀ hmlam] at this
      rw [div_le_iff₀ hmmu]
      linarith
    have hmmu : 0 < (m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) k' :=
      mul_pos hm_pos hmu_pos
    rw [div_le_iff₀ hmmu] at h2
    linarith

/-- Parallelepipeds are convex and symmetric. -/
lemma parallelepiped_convex {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (A : Fin m → ℝ) :
    Convex ℝ (parallelepiped M A) := by
  intro x hx y hy a b ha hb hab i
  have hlin : (M.mulVec (a • x + b • y)) i = a * (M.mulVec x) i + b * (M.mulVec y) i := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  calc |a * (M.mulVec x) i + b * (M.mulVec y) i|
      ≤ |a * (M.mulVec x) i| + |b * (M.mulVec y) i| := abs_add_le _ _
    _ = a * |(M.mulVec x) i| + b * |(M.mulVec y) i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * A i + b * A i := by
        gcongr
        · exact hx i
        · exact hy i
    _ = A i := by rw [← add_mul, hab, one_mul]

lemma parallelepiped_symm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (A : Fin m → ℝ) :
    ∀ x ∈ parallelepiped M A, -x ∈ parallelepiped M A := by
  intro x hx i
  simpa [mulVec_neg] using hx i

/-- Exact Lebesgue volume of a symmetric parallelepiped
`{x ∈ ℝ^m | ∀ i, |(M *ᵥ x) i| ≤ A i}` when `det M ≠ 0` and `∀ i, 0 ≤ A i`. -/
theorem parallelepiped_volume {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) {A : Fin m → ℝ} (hA : ∀ i, 0 ≤ A i) :
    volume (parallelepiped M A) =
      ENNReal.ofReal (|M.det|⁻¹ * ∏ i : Fin m, (2 * A i)) := by
  let B : Set (Fin m → ℝ) := Set.pi Set.univ fun i => Set.Icc (-(A i)) (A i)
  have himg : parallelepiped M A = (Matrix.toLin' M⁻¹) '' B := by
    ext x
    constructor
    · intro hx
      refine ⟨M.mulVec x, ?_, ?_⟩
      · intro i _
        exact abs_le.mp (hx i)
      · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
    · rintro ⟨y, hy, rfl⟩ i
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
      exact abs_le.mpr (hy i (Set.mem_univ i))
  rw [himg, MeasureTheory.Measure.addHaar_image_linearMap volume (Matrix.toLin' M⁻¹) B]
  rw [LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv]
  have hvolB : volume B = ENNReal.ofReal (∏ i : Fin m, (2 * A i)) := by
    rw [MeasureTheory.volume_pi_pi]
    simp_rw [Real.volume_Icc, show ∀ i : Fin m, A i - -A i = 2 * A i by intro i; ring]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hA i])]
  rw [hvolB, ← ENNReal.ofReal_mul (by positivity)]

/-- **Minkowski's First Theorem for symmetric parallelepipeds**:
if `det M ≠ 0`, `∀ i, 0 < A i`, and `|det M| < ∏ i, A i`, then there exists a nonzero
integer vector `v : Fin m → ℤ` with `∀ i, |(M *ᵥ v) i| ≤ A i`. -/
theorem minkowski_first_theorem_parallelepiped {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) {A : Fin m → ℝ} (hA : ∀ i, 0 < A i)
    (hvol : |M.det| < ∏ i : Fin m, A i) :
    ∃ v : Fin m → ℤ, v ≠ 0 ∧ ∀ i : Fin m, |(M.mulVec (intVecToReal v)) i| ≤ A i := by
  let L : AddSubgroup (Fin m → ℝ) :=
    { carrier := {x | ∀ j : Fin m, ∃ z : ℤ, (z : ℝ) = x j}
      add_mem' := fun ha hb j => by
        obtain ⟨za, hza⟩ := ha j; obtain ⟨zb, hzb⟩ := hb j
        exact ⟨za + zb, by push_cast; rw [hza, hzb]; rfl⟩
      zero_mem' := fun _ => ⟨0, by simp⟩
      neg_mem' := fun ha j => by
        obtain ⟨za, hza⟩ := ha j
        exact ⟨-za, by push_cast; rw [hza]; rfl⟩ }
  let F : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1
  have hF_meas : MeasurableSet F :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have : Countable L := by
    refine Function.Injective.countable (f := fun (y : L) (j : Fin m) => ⌊y.1 j⌋) ?_
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    ext j
    have hj := congrFun h j
    obtain ⟨za, hza⟩ := ha j
    obtain ⟨zb, hzb⟩ := hb j
    dsimp only at hj ⊢
    rw [← hza, ← hzb, Int.floor_intCast, Int.floor_intCast] at hj
    rw [← hza, ← hzb, hj]
  have hF_fund : MeasureTheory.IsAddFundamentalDomain L F volume := by
    refine ⟨hF_meas.nullMeasurableSet, ?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      refine ⟨⟨fun j => -(⌊x j⌋ : ℝ), fun j => ⟨-⌊x j⌋, by push_cast; rfl⟩⟩, ?_⟩
      intro j _
      change (-(⌊x j⌋ : ℝ) + x j) ∈ Set.Ico (0 : ℝ) 1
      constructor
      · have := Int.floor_le (x j); linarith
      · have := Int.lt_floor_add_one (x j); linarith
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      apply Disjoint.aedisjoint
      apply Set.disjoint_left.mpr
      intro x hxa hxb
      apply hab
      ext j
      obtain ⟨za, hza⟩ := ha j
      obtain ⟨zb, hzb⟩ := hb j
      rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hxa hxb
      have h1 := hxa j (Set.mem_univ j)
      have h2 := hxb j (Set.mem_univ j)
      simp only [Set.mem_Ico] at h1 h2
      change 0 ≤ -a j + x j ∧ -a j + x j < 1 at h1
      change 0 ≤ -b j + x j ∧ -b j + x j < 1 at h2
      have hdiff : ((zb - za : ℤ) : ℝ) = (-a j + x j) - (-b j + x j) := by
        rw [← hza, ← hzb]; push_cast; ring
      have hlt : |((zb - za : ℤ) : ℝ)| < 1 := by
        rw [hdiff, abs_lt]
        constructor <;> linarith
      have hz0 : zb - za = 0 := by
        exact_mod_cast (by
          have := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt : |zb - za| < 1)
          exact this)
      have hzeq : zb = za := sub_eq_zero.mp hz0
      dsimp only
      rw [← hza, ← hzb, hzeq]
  have hF_vol : volume F = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ico]
  have hvol_lt : volume F * (2 : ℝ≥0∞) ^ (Module.finrank ℝ (Fin m → ℝ)) <
      volume (parallelepiped M A) := by
    rw [hF_vol, one_mul, Module.finrank_fin_fun,
      parallelepiped_volume hM (fun i => (hA i).le)]
    have h2 : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    rw [h2]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
    have hdet_pos : 0 < |M.det| := abs_pos.mpr hM.ne_zero
    calc (2 : ℝ) ^ m
        = (2 : ℝ) ^ m * (|M.det|⁻¹ * |M.det|) := by field_simp [hdet_pos.ne']
      _ < (2 : ℝ) ^ m * (|M.det|⁻¹ * ∏ i : Fin m, A i) := by gcongr
      _ = |M.det|⁻¹ * ((2 : ℝ) ^ m * ∏ i : Fin m, A i) := by ring
      _ = |M.det|⁻¹ * ∏ i : Fin m, (2 * A i) := by
          congr 1
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨⟨x, hxL⟩, hx_ne, hx_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hF_fund (parallelepiped_symm M A) (parallelepiped_convex M A) hvol_lt
  have hcoord : ∀ j : Fin m, ∃ z : ℤ, (z : ℝ) = x j := hxL
  let v : Fin m → ℤ := fun j => Classical.choose (hcoord j)
  have hv_eq : intVecToReal v = x := by
    ext j; exact Classical.choose_spec (hcoord j)
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    apply hx_ne
    ext j
    have : x j = 0 := by rw [← hv_eq, hv0]; simp [intVecToReal]
    exact this
  · rw [hv_eq]
    exact hx_mem

end Schmidt

end ExactOrderAlgebraic
