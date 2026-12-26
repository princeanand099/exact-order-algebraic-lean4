import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# Reduction of the Linear Form Theorem to Schmidt's Subspace Theorem

Proves that Schmidt's Subspace Theorem implies the Linear Form Theorem:
if `α : Fin m → ℝ` are `ℚ`-algebraic and `ℚ`-linearly independent (`m ≥ 1`), and `ε > 0`,
then there are only finitely many `x : Fin m → ℤ`, `x ≠ 0`, such that
`|∑ i, x i * α i| < (max_i |x i|)^{-(m-1)-ε}`.

The proof is by induction on `m`: eliminating one variable in each proper rational subspace
preserves `ℚ`-linear independence and reduces `m` to `m - 1`.
-/

namespace ExactOrderAlgebraic

namespace Schmidt

/-- The `ℓ^∞` height `max_j |x_j|` of an integer vector `x : Fin m → ℤ`. -/
def vecHeight {m : ℕ} (x : Fin m → ℤ) : ℕ :=
  Finset.univ.sup fun j => (x j).natAbs

lemma vecHeight_pos_of_ne_zero {m : ℕ} {x : Fin m → ℤ} (hx : x ≠ 0) : 0 < vecHeight x := by
  have ⟨j, hj⟩ : ∃ j : Fin m, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hj)
    (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ j))

lemma natAbs_le_vecHeight {m : ℕ} (x : Fin m → ℤ) (j : Fin m) :
    (x j).natAbs ≤ vecHeight x :=
  Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ j)

lemma abs_cast_le_vecHeight {m : ℕ} (x : Fin m → ℤ) (j : Fin m) :
    |(x j : ℝ)| ≤ (vecHeight x : ℝ) := by
  have h : ((x j).natAbs : ℝ) ≤ (vecHeight x : ℝ) := Nat.cast_le.mpr (natAbs_le_vecHeight x j)
  rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at h

/-- Every proper `ℚ`-subspace of `ℚ^m` is annihilated by a nonzero integer vector. -/
lemma exists_ne_zero_int_annihilator {m : ℕ} {T : Submodule ℚ (Fin m → ℚ)} (hT : T ≠ ⊤) :
    ∃ c : Fin m → ℤ, c ≠ 0 ∧ ∀ y ∈ T, ∑ j : Fin m, (c j : ℚ) * y j = 0 := by
  have hmem : ∃ v : Fin m → ℚ, v ∉ T := by
    by_contra h
    push Not at h
    exact hT (eq_top_iff.mpr fun v _ => h v)
  obtain ⟨v, hv⟩ := hmem
  have hv_ne : T.mkQ v ≠ 0 := by
    intro h0; exact hv ((Submodule.Quotient.mk_eq_zero T).mp h0)
  let S1 : Submodule ℚ ((Fin m → ℚ) ⧸ T) := Submodule.span ℚ {T.mkQ v}
  obtain ⟨S2, hcompl⟩ := Submodule.exists_isCompl S1
  let f1 : S1 →ₗ[ℚ] ℚ :=
    (LinearEquiv.toSpanNonzeroSingleton ℚ ((Fin m → ℚ) ⧸ T) (T.mkQ v) hv_ne).symm.toLinearMap
  let ψ : ((Fin m → ℚ) ⧸ T) →ₗ[ℚ] ℚ := f1.comp (Submodule.projectionOnto S1 S2 hcompl)
  let φ : (Fin m → ℚ) →ₗ[ℚ] ℚ := ψ.comp T.mkQ
  have hφ_bot : Submodule.map φ T = ⊥ := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_bot, φ, LinearMap.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h0 : T.mkQ y = 0 := by rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr hy]
      rw [h0, map_zero]
    · rintro rfl; exact ⟨0, T.zero_mem, map_zero _⟩
  have hφ_ne : φ v ≠ 0 := by
    have hproj : Submodule.projectionOnto S1 S2 hcompl (T.mkQ v) =
        ⟨T.mkQ v, Submodule.mem_span_singleton_self _⟩ := by
      exact Submodule.projectionOnto_apply_left hcompl ⟨T.mkQ v, Submodule.mem_span_singleton_self _⟩
    have hfv : ψ (T.mkQ v) = 1 := by
      change f1 (Submodule.projectionOnto S1 S2 hcompl (T.mkQ v)) = 1
      rw [hproj]
      dsimp only [f1, LinearEquiv.coe_coe]
      apply (LinearEquiv.toSpanNonzeroSingleton ℚ ((Fin m → ℚ) ⧸ T) (T.mkQ v) hv_ne).injective
      rw [LinearEquiv.apply_symm_apply]
      ext
      simp [LinearEquiv.toSpanNonzeroSingleton]
      change T.mkQ v = (1 : ℚ) • T.mkQ v
      rw [one_smul]
    change ψ (T.mkQ v) ≠ 0
    rw [hfv]; exact one_ne_zero
  let q : Fin m → ℚ := fun j => φ (Pi.single j 1)
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hφ_ne
    have : φ v = ∑ j : Fin m, v j * q j := by
      have hv_eq : v = ∑ j : Fin m, v j • Pi.single j (1 : ℚ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hv_eq, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, smul_eq_mul]
    rw [this]
    simp [h0]
  let den : ℕ := Finset.univ.lcm fun j : Fin m => (q j).den
  have hden_pos : 0 < den := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨j, _, hj⟩ := h0
    exact (q j).den_nz hj
  let c : Fin m → ℤ := fun j => ((den : ℚ) * q j).num
  have hc_cast : ∀ j : Fin m, (c j : ℚ) = (den : ℚ) * q j := by
    intro j
    have hdvd : (q j).den ∣ den := Finset.dvd_lcm (Finset.mem_univ j)
    have hmul : (den : ℚ) * q j = (((den / (q j).den : ℕ) * (q j).num : ℤ) : ℚ) := by
      have hdiv : (den : ℚ) = ((den / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      calc (den : ℚ) * q j
          = ((den / (q j).den : ℕ) : ℚ) * (((q j).den : ℚ) * q j) := by rw [hdiv]; ring
        _ = ((den / (q j).den : ℕ) : ℚ) * ((q j).num : ℚ) := by
              congr 1
              have := congrArg (fun r : ℚ => ((q j).den : ℚ) * r) (Rat.num_div_den (q j)).symm
              simp at this ⊢
        _ = (((den / (q j).den : ℕ) * (q j).num : ℤ) : ℚ) := by push_cast; rfl
    dsimp [c]
    rw [hmul, Rat.num_intCast]
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hq_ne
    ext j
    have h := hc_cast j
    rw [h0, Pi.zero_apply, Int.cast_zero] at h
    have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hden_ne
  refine ⟨c, hc_ne, fun y hy => ?_⟩
  have hφy : φ y = 0 := by
    have : φ y ∈ Submodule.map φ T := ⟨y, hy, rfl⟩
    rw [hφ_bot] at this
    simpa using this
  have hsum : ∑ j : Fin m, q j * y j = 0 := by
    have hy_eq : y = ∑ j : Fin m, y j • Pi.single j (1 : ℚ) := by
      ext k; simp [Pi.single_apply]
    have := hφy
    rw [hy_eq, map_sum] at this
    simpa [q, map_smul, smul_eq_mul, mul_comm] using this
  calc ∑ j : Fin m, (c j : ℚ) * y j
      = ∑ j : Fin m, (den : ℚ) * (q j * y j) := by
        apply Finset.sum_congr rfl; intro j _; rw [hc_cast j, mul_assoc]
    _ = (den : ℚ) * ∑ j : Fin m, q j * y j := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hsum, mul_zero]

/-- **Reduction from Subspace Theorem to Linear Form Theorem.**
Given Schmidt's Subspace Theorem for all dimensions `m ≥ 2`, the linear-form theorem
holds for all `m ≥ 1`. -/
theorem schmidt_linear_form_of_subspace_theorem
    (h_sub : ∀ (m : ℕ), 2 ≤ m →
      ∀ (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ),
      LinearIndependent ℝ L →
      (∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) →
      ∀ (ε : ℝ), 0 < ε →
      ∃ (S : Finset (Submodule ℚ (Fin m → ℚ))),
        (∀ T ∈ S, T ≠ ⊤) ∧
        ∀ x : Fin m → ℤ, x ≠ 0 →
          |∏ i : Fin m, L i (fun j => (x j : ℝ))| <
            (vecHeight x : ℝ) ^ (-ε) →
          ∃ T ∈ S, (fun j => (x j : ℚ)) ∈ T) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (α : Fin m → ℝ),
      (∀ i, IsAlgebraic ℚ (α i)) → LinearIndependent ℚ α →
      ∀ (ε : ℝ), 0 < ε →
      {x : Fin m → ℤ | x ≠ 0 ∧
        |∑ i, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-((m : ℝ) - 1) - ε)}.Finite := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  induction k with
  | zero =>
    intro α _ hα_li ε hε
    have hα0 : α 0 ≠ 0 := hα_li.ne_zero 0
    let M : ℕ := ⌈|α 0|⁻¹⌉₊
    refine ((Set.finite_Icc (-(M : ℤ)) (M : ℤ)).image (fun z _ => z)).subset ?_
    intro x ⟨hx_ne, hx_lt⟩
    have hx0_ne : x 0 ≠ 0 := by
      intro h0; apply hx_ne; ext j; fin_cases j; exact h0
    have hH : vecHeight x = (x 0).natAbs := by
      unfold vecHeight
      simp
    have hpos : (0 : ℝ) < ((x 0).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr hx0_ne
    have h1 : (1 : ℝ) ≤ ((x 0).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr hx0_ne
    have habs : |(x 0 : ℝ)| * |α 0| < 1 := by
      rw [hH] at hx_lt
      simp only [Fin.sum_univ_one, Nat.cast_one, sub_self, neg_zero, zero_sub] at hx_lt
      rw [abs_mul] at hx_lt
      refine hx_lt.trans_le ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have hle : |(x 0 : ℝ)| ≤ (M : ℝ) := by
      have hα_pos : 0 < |α 0| := abs_pos.mpr hα0
      have : |(x 0 : ℝ)| < |α 0|⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ hα_pos]
        exact habs
      exact this.le.trans (Nat.le_ceil _)
    refine ⟨x 0, ?_, by ext j; fin_cases j; rfl⟩
    have hnat : ((x 0).natAbs : ℝ) ≤ (M : ℝ) := by
      rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hnat' : (x 0).natAbs ≤ M := Nat.cast_le.mp hnat
    constructor <;> omega
  | succ k ih =>
    intro α hα_alg hα_li ε hε
    let m := k + 2
    -- Construct the `m` linear forms `L 0 x = ∑ α_j x_j`, `L i x = x_i` for `i ≥ 1`.
    let L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ := fun i =>
      if i = 0 then
        { toFun := fun x => ∑ j : Fin m, α j * x j
          map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring }
      else
        LinearMap.proj i
    have hL_li : LinearIndependent ℝ L := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hα0_ne : α 0 ≠ 0 := hα_li.ne_zero 0
      have hg0 : g 0 = 0 := by
        have h := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] ℝ => f (Pi.single 0 1)) hg
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          smul_eq_mul] at h
        rw [Finset.sum_eq_single (0 : Fin m)] at h
        · have h' : g 0 * α 0 = 0 := by simpa [L, Pi.single_apply] using h
          exact (mul_eq_zero.mp h').resolve_right hα0_ne
        · intro i _ hi
          simp [L, hi]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      intro i
      by_cases hi : i = 0
      · exact hi ▸ hg0
      · have h := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] ℝ => f (Pi.single i 1)) hg
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          smul_eq_mul] at h
        rw [Finset.sum_eq_single i] at h
        · simpa [L, hi, Pi.single_apply] using h
        · intro b _ hb
          by_cases hb0 : b = 0
          · simp [hb0, hg0]
          · simp [L, hb0, hb.symm]
        · intro h0; exact absurd (Finset.mem_univ i) h0
    have hL_alg : ∀ i j : Fin m, IsAlgebraic ℚ (L i (Pi.single j 1)) := by
      intro i j
      by_cases hi : i = 0
      · subst hi
        simpa [L, Pi.single_apply] using hα_alg j
      · by_cases hij : i = j
        · subst hij
          simpa [L, hi, Pi.single_apply] using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 1)
        · simpa [L, hi, Pi.single_apply, hij] using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 0)
    -- Apply Schmidt's Subspace Theorem
    obtain ⟨S, hS_proper, hS_cover⟩ := h_sub m (by omega) L hL_li hL_alg ε hε
    -- Cover the solution set by the union over proper subspaces `T ∈ S`
    have hsub_union :
        {x : Fin m → ℤ | x ≠ 0 ∧
          |∑ i, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-((m : ℝ) - 1) - ε)} ⊆
        ⋃ T ∈ S, {x : Fin m → ℤ | x ≠ 0 ∧
          (fun j => (x j : ℚ)) ∈ T ∧
          |∑ i, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-((m : ℝ) - 1) - ε)} := by
      intro x ⟨hx_ne, hx_lt⟩
      have hH_pos : (0 : ℝ) < (vecHeight x : ℝ) := by
        exact_mod_cast vecHeight_pos_of_ne_zero hx_ne
      have hprod_lt : |∏ i : Fin m, L i (fun j => (x j : ℝ))| < (vecHeight x : ℝ) ^ (-ε) := by
        rw [Fin.prod_univ_succ, abs_mul]
        have hL0 : L 0 (fun j => (x j : ℝ)) = ∑ j : Fin m, (x j : ℝ) * α j := by
          simp only [L, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hL0]
        have hrest : |∏ i : Fin (k + 1), L i.succ (fun j => (x j : ℝ))| ≤
            (vecHeight x : ℝ) ^ (k + 1) := by
          rw [Finset.abs_prod]
          calc ∏ i : Fin (k + 1), |L i.succ (fun j => (x j : ℝ))|
              ≤ ∏ _i : Fin (k + 1), (vecHeight x : ℝ) := by
                gcongr with i _
                have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
                simpa [L, hne] using abs_cast_le_vecHeight x i.succ
            _ = (vecHeight x : ℝ) ^ (k + 1) := by simp
        calc |∑ j : Fin m, (x j : ℝ) * α j| * |∏ i : Fin (k + 1), L i.succ (fun j => (x j : ℝ))|
            ≤ |∑ j : Fin m, (x j : ℝ) * α j| * (vecHeight x : ℝ) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
          _ < (vecHeight x : ℝ) ^ (-((m : ℝ) - 1) - ε) * (vecHeight x : ℝ) ^ (k + 1) := by
              gcongr
          _ = (vecHeight x : ℝ) ^ (-ε) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hH_pos]
              congr 1; dsimp [m]; push_cast; ring
      obtain ⟨T, hT_mem, hxT⟩ := hS_cover x hx_ne hprod_lt
      exact Set.mem_iUnion₂.mpr ⟨T, hT_mem, hx_ne, hxT, hx_lt⟩
    refine (S.finite_toSet.biUnion fun T hT => ?_).subset hsub_union
    -- For a fixed proper subspace `T`, eliminate one coordinate `r` and apply `ih`.
    obtain ⟨c, hc_ne, hc_ann⟩ := exists_ne_zero_int_annihilator (hS_proper T hT)
    obtain ⟨r, hr_ne⟩ : ∃ r : Fin m, c r ≠ 0 := by
      by_contra h; push Not at h; exact hc_ne (funext h)
    let β : Fin (k + 1) → ℝ := fun i =>
      (c r : ℝ) * α (r.succAbove i) - (c (r.succAbove i) : ℝ) * α r
    have hβ_alg : ∀ i : Fin (k + 1), IsAlgebraic ℚ (β i) := by
      intro i
      have h1 : IsIntegral ℚ ((c r : ℝ) * α (r.succAbove i)) :=
        (isIntegral_intCast (c r)).mul (hα_alg (r.succAbove i)).isIntegral
      have h2 : IsIntegral ℚ ((c (r.succAbove i) : ℝ) * α r) :=
        (isIntegral_intCast (c (r.succAbove i))).mul (hα_alg r).isIntegral
      exact (h1.sub h2).isAlgebraic
    have hβ_li : LinearIndependent ℚ β := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : ∑ j : Fin m,
          (if hj : j = r then -(∑ i : Fin (k + 1), g i * (c (r.succAbove i) : ℚ))
           else g (if hlt : j.1 < r.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩) * (c r : ℚ)) • α j = 0 := by
        rw [Fin.sum_univ_succAbove _ r]
        simp only [↓reduceDIte]
        have hpart : ∑ i : Fin (k + 1),
            (if hj : r.succAbove i = r then -(∑ l : Fin (k + 1), g l * (c (r.succAbove l) : ℚ))
             else g (if hlt : (r.succAbove i).1 < r.1 then ⟨(r.succAbove i).1, by omega⟩ else ⟨(r.succAbove i).1 - 1, by omega⟩) * (c r : ℚ)) • α (r.succAbove i) =
            ∑ i : Fin (k + 1), (g i * (c r : ℚ)) * α (r.succAbove i) := by
          apply Finset.sum_congr rfl; intro i _
          have hne : r.succAbove i ≠ r := Fin.succAbove_ne r i
          rw [dite_eq_right hne]
          have hidx : (if hlt : (r.succAbove i).1 < r.1 then ⟨(r.succAbove i).1, by omega⟩
              else ⟨(r.succAbove i).1 - 1, by omega⟩ : Fin (k + 1)) = i := by
            ext
            by_cases hlt : i.1 < r.1
            · have : (r.succAbove i).1 = i.1 := by simp [Fin.succAbove, Fin.lt_def, hlt]
              simp [this, hlt]
            · have : (r.succAbove i).1 = i.1 + 1 := by simp [Fin.succAbove, Fin.lt_def, hlt]
              have hnot : ¬ (i.1 + 1 < r.1) := by omega
              simp [this, hnot]
          rw [hidx, Rat.smul_def]
          push_cast; rfl
        rw [hpart]
        have hrew : (-(∑ i : Fin (k + 1), g i * (c (r.succAbove i) : ℚ))) • α r +
            ∑ i : Fin (k + 1), (g i * (c r : ℚ)) * α (r.succAbove i) =
            ∑ i : Fin (k + 1), g i • β i := by
          simp only [β, Rat.smul_def, mul_sub, Finset.sum_sub_distrib]
          push_cast
          rw [neg_mul, Finset.sum_mul, sub_eq_add_neg, add_comm]
          congr 1
          · apply Finset.sum_congr rfl; intro i _; ring
          · congr 1; apply Finset.sum_congr rfl; intro i _; ring
        rw [hrew, hg]
      have hzero := (Fintype.linearIndependent_iff.mp hα_li) _ hsum
      intro i
      have hi := hzero (r.succAbove i)
      have hne : r.succAbove i ≠ r := Fin.succAbove_ne r i
      have hidx : (if hlt : (r.succAbove i).1 < r.1 then ⟨(r.succAbove i).1, by omega⟩
          else ⟨(r.succAbove i).1 - 1, by omega⟩ : Fin (k + 1)) = i := by
        ext
        by_cases hlt : i.1 < r.1
        · have : (r.succAbove i).1 = i.1 := by simp [Fin.succAbove, Fin.lt_def, hlt]
          simp [this, hlt]
        · have : (r.succAbove i).1 = i.1 + 1 := by simp [Fin.succAbove, Fin.lt_def, hlt]
          have hnot : ¬ (i.1 + 1 < r.1) := by omega
          simp [this, hnot]
      rw [dite_eq_right hne, hidx] at hi
      exact (mul_eq_zero.mp hi).resolve_right (Int.cast_ne_zero.mpr hr_ne)
    -- Apply induction hypothesis to `β`
    let Y_fin : Set (Fin (k + 1) → ℤ) :=
      {y : Fin (k + 1) → ℤ | y ≠ 0 ∧
        |∑ i, (y i : ℝ) * β i| < (vecHeight y : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) - 1) - ε)}
    have hY_fin : Y_fin.Finite := ih β hβ_alg hβ_li ε hε
    -- Also the small `y` with `vecHeight y ≤ (c r).natAbs` are finite
    let M : ℕ := (c r).natAbs
    let Y_small : Set (Fin (k + 1) → ℤ) :=
      Set.pi Set.univ fun _ => Set.Icc (-(M : ℤ)) (M : ℤ)
    have hY_small_fin : Y_small.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
    -- Map `x ↦ (fun i => x (r.succAbove i))` is injective on `T ∩ ℤ^m`
    let proj : (Fin m → ℤ) → (Fin (k + 1) → ℤ) := fun x i => x (r.succAbove i)
    let A : Set (Fin m → ℤ) := {x : Fin m → ℤ | x ≠ 0 ∧
      (fun j => (x j : ℚ)) ∈ T ∧
      |∑ i, (x i : ℝ) * α i| < (vecHeight x : ℝ) ^ (-((m : ℝ) - 1) - ε)}
    have hproj_inj : Set.InjOn proj A := by
      intro x1 hx1 x2 hx2 hproj_eq
      have hlin1 := hc_ann _ hx1.2.1
      have hlin2 := hc_ann _ hx2.2.1
      rw [Fin.sum_univ_succAbove _ r] at hlin1 hlin2
      have htail : ∑ i : Fin (k + 1), (c (r.succAbove i) : ℚ) * (x1 (r.succAbove i) : ℚ) =
          ∑ i : Fin (k + 1), (c (r.succAbove i) : ℚ) * (x2 (r.succAbove i) : ℚ) := by
        apply Finset.sum_congr rfl; intro i _
        have := congrFun hproj_eq i
        dsimp [proj] at this
        rw [this]
      have hr_eq_q : (c r : ℚ) * (x1 r : ℚ) = (c r : ℚ) * (x2 r : ℚ) := by linarith
      have hr_eq : x1 r = x2 r :=
        Int.cast_injective ((mul_left_cancel₀ (Int.cast_ne_zero.mpr hr_ne)) hr_eq_q)
      ext j
      by_cases hj : j = r
      · exact hj ▸ hr_eq
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj
        exact hi ▸ congrFun hproj_eq i
    have hmaps : proj '' A ⊆ Y_small ∪ Y_fin := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hle : vecHeight (proj x) ≤ M
      · left
        intro i _
        have := (natAbs_le_vecHeight (proj x) i).trans hle
        constructor <;> omega
      · right
        have hM_lt : M < vecHeight (proj x) := lt_of_not_ge hle
        have hpy_ne : proj x ≠ 0 := by
          intro h0
          have : vecHeight (proj x) = 0 := by simp [vecHeight, h0]
          omega
        refine ⟨hpy_ne, ?_⟩
        -- Express `∑ y_i β_i = c_r * ∑ x_j α_j`
        have hann := hc_ann _ hx.2.1
        rw [Fin.sum_univ_succAbove _ r] at hann
        have hann_r : (c r : ℝ) * (x r : ℝ) =
            -∑ i : Fin (k + 1), (c (r.succAbove i) : ℝ) * (x (r.succAbove i) : ℝ) := by
          have : ((c r : ℚ) * (x r : ℚ) : ℝ) =
              (-(∑ i : Fin (k + 1), (c (r.succAbove i) : ℚ) * (x (r.succAbove i) : ℚ)) : ℝ) := by
            exact_mod_cast (by linarith : (c r : ℚ) * (x r : ℚ) =
              -∑ i : Fin (k + 1), (c (r.succAbove i) : ℚ) * (x (r.succAbove i) : ℚ))
          push_cast at this
          exact this
        have hlin_eq : ∑ i : Fin (k + 1), (proj x i : ℝ) * β i =
            (c r : ℝ) * ∑ j : Fin m, (x j : ℝ) * α j := by
          rw [Fin.sum_univ_succAbove _ r, mul_add]
          rw [show (c r : ℝ) * ((x r : ℝ) * α r) = ((c r : ℝ) * (x r : ℝ)) * α r by ring,
            hann_r, neg_mul, Finset.sum_mul, Finset.mul_sum]
          simp only [proj, β, mul_sub, Finset.sum_sub_distrib]
          rw [sub_eq_add_neg, add_comm]
          congr 1
          · congr 1; apply Finset.sum_congr rfl; intro i _; ring
          · apply Finset.sum_congr rfl; intro i _; ring
        rw [hlin_eq, abs_mul]
        have hH_le : (vecHeight (proj x) : ℝ) ≤ (vecHeight x : ℝ) := by
          exact_mod_cast (Finset.sup_le fun i _ => natAbs_le_vecHeight x (r.succAbove i))
        have hpy_pos : (0 : ℝ) < (vecHeight (proj x) : ℝ) := by
          exact_mod_cast vecHeight_pos_of_ne_zero hpy_ne
        have hcr_le : |(c r : ℝ)| ≤ (vecHeight (proj x) : ℝ) := by
          have : (M : ℝ) ≤ (vecHeight (proj x) : ℝ) := Nat.cast_le.mpr hM_lt.le
          dsimp [M] at this
          rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at this
        calc |(c r : ℝ)| * |∑ j : Fin m, (x j : ℝ) * α j|
            < |(c r : ℝ)| * (vecHeight x : ℝ) ^ (-((m : ℝ) - 1) - ε) := by
              have hcr_pos : 0 < |(c r : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hr_ne)
              exact mul_lt_mul_of_pos_left hx.2.2 hcr_pos
          _ ≤ (vecHeight (proj x) : ℝ) * (vecHeight (proj x) : ℝ) ^ (-((m : ℝ) - 1) - ε) := by
              apply mul_le_mul hcr_le
              · exact Real.rpow_le_rpow_of_nonpos hpy_pos hH_le (by dsimp [m]; push_cast; linarith)
              · exact Real.rpow_nonneg (by positivity) _
              · exact hpy_pos.le
          _ = (vecHeight (proj x) : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) - 1) - ε) := by
              rw [show (vecHeight (proj x) : ℝ) * (vecHeight (proj x) : ℝ) ^ (-((m : ℝ) - 1) - ε) =
                (vecHeight (proj x) : ℝ) ^ (1 : ℝ) * (vecHeight (proj x) : ℝ) ^ (-((m : ℝ) - 1) - ε)
                by rw [Real.rpow_one]]
              rw [← Real.rpow_add hpy_pos]
              congr 1; dsimp [m]; push_cast; ring
    exact Set.Finite.of_finite_image ((hY_small_fin.union hY_fin).subset hmaps) hproj_inj

end Schmidt

end ExactOrderAlgebraic
