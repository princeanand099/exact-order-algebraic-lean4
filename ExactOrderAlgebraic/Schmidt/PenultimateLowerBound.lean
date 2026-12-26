import ExactOrderAlgebraic.Schmidt.MultiBlockRothsLemma
import ExactOrderAlgebraic.Schmidt.MultiBlockIndex
import ExactOrderAlgebraic.Schmidt.PenultimateMin
import ExactOrderAlgebraic.Schmidt.SubspaceFinal
import ExactOrderAlgebraic.Schmidt.SubspaceComplete
import ExactOrderAlgebraic.Schmidt.CompoundDescent
import ExactOrderAlgebraic.Schmidt.CompoundBody
import ExactOrderAlgebraic.Schmidt.SubspaceTheorem
import ExactOrderAlgebraic.Schmidt.MinkowskiSecond
import ExactOrderAlgebraic.Schmidt.IndexTheorem

/-!
# Penultimate Minimum Bounds, Primitive Dual Normals, and Unconditional `m = 2` Case
(Schmidt 1972/1980, Ch. VI, §§7–12)

Builds on `MultiBlockRothsLemma`, `MultiBlockIndex`, `PenultimateMin`, `SubspaceFinal`,
`SubspaceComplete`, and `CompoundDescent` to provide:

1. **`minkowski_second_lower_bound`**:
   Elementary Leibniz/Hadamard lower bound complementary to
   `MinkowskiSecond.minkowski_second_theorem_parallelepiped`:
   `|M.det| ≤ m! * (∏ k, succMin M A k) * (∏ i, A i)`.
2. **`succMin_last_ge_of_first_le`** and **`succMin_dual_first_min_le_of_first_min_le`**:
   When `m ≥ 2`, `|M.det| = 1`, `∏ A i = 1`, and `succMin M A 0 ≤ Q ^ (-δ)`,
   forces `succMin M A ⟨m - 1, _⟩ ≥ (m!)^(-1/(m-1)) * Q^(δ/(m-1))` and
   `succMin (dualMatrix M) A⁻¹ 0 ≤ (m!)^(m/(m-1)) * Q^(-δ/(m-1))`.
3. **`exists_primitive_int_vec`**:
   Extracts a primitive integer vector `w'` (`∀ q prime, ∃ j, ¬ (q ∣ w' j)`)
   proportional to any nonzero `w : Fin m → ℤ`, preserving orthogonality and
   weakly reducing dual norm and height.
4. **`exists_primitive_dual_normal_of_solution`**:
   For all sufficiently large `Q` (`m * (m!)^(m/(m-1)) < Q^(δ + δ/(m-1))`),
   every nonzero `x ∈ ℤ^m` inside `Q^(-δ) • Π(M, A)` is orthogonal to a primitive
   nonzero integer vector `w` satisfying
   `|(dualMatrix M *ᵥ w) i| ≤ (m!)^(m/(m-1)) * Q^(-δ/(m-1)) * (A i)⁻¹`.
5. **`multi_block_linearForm_not_dvd_of_scales`**:
   Connects primitive dual normals from `exists_primitive_dual_normal_of_solution`
   to `MultiBlockRothsLemma.multi_block_linearForm_not_dvd`.
6. **`h_norm_dual_dim2`** and **`schmidt_subspace_theorem_dim2`**:
   Unconditional proof of the exact `h_norm_dual` hypothesis of
   `SubspaceComplete.schmidt_subspace_theorem_of_normalized_dual_normals` for `m = 2`,
   yielding the unconditional 2-dimensional Schmidt Subspace Theorem.
7. **`schmidt_subspace_theorem_of_dual_normals_ge3`**:
   Closes the `m = 2` case unconditionally inside the general `m ≥ 2` reduction chain,
   leaving only `m ≥ 3` as the sole hypothesis.
-/

open Matrix MvPolynomial
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 1. Minkowski Second Lower Bound and Dual-Minimum Consequence -/

/-- Complementary lower bound to `MinkowskiSecond.minkowski_second_theorem_parallelepiped`:
for any invertible `M : Matrix (Fin m) (Fin m) ℝ` and positive `A : Fin m → ℝ`,
`|M.det| ≤ m! * (∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i)`. -/
theorem minkowski_second_lower_bound {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) :
    |M.det| ≤ (Nat.factorial m : ℝ) *
      (∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i) := by
  obtain ⟨v, hv_li, hv_bd⟩ := exists_succMin_basis hdet hA
  let V : Matrix (Fin m) (Fin m) ℤ := fun i j => v j i
  let Vr : Matrix (Fin m) (Fin m) ℝ := fun i j => intVecToReal (v j) i
  have hVr_cast : ∀ i j, Vr i j = (V i j : ℝ) := fun _ _ => rfl
  have hVr_det_ne : Vr.det ≠ 0 := by
    intro h0
    obtain ⟨g, hg_ne, hVg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin m, g j • intVecToReal (v j) = 0 := by
      ext i
      have := congrFun hVg i
      simpa [Vr, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using this
    exact hg_ne (funext (Fintype.linearIndependent_iff.mp hv_li g hsum))
  have hV_det_ne : V.det ≠ 0 := by
    intro h0
    apply hVr_det_ne
    have hmap : Vr = (Int.castRingHom ℝ).mapMatrix V := by ext i j; simp [hVr_cast]
    rw [hmap, ← RingHom.map_det, h0, map_zero]
  have hV_det_ge1 : (1 : ℝ) ≤ |Vr.det| := by
    have hmap : Vr = (Int.castRingHom ℝ).mapMatrix V := by ext i j; simp [hVr_cast]
    rw [hmap, ← RingHom.map_det]
    have h1 : (1 : ℤ) ≤ |V.det| := Int.one_le_abs hV_det_ne
    simpa [Int.coe_castRingHom] using (Int.cast_le (R := ℝ).mpr h1)
  have hMV_entry : ∀ i j : Fin m, |(M * Vr) i j| ≤ succMin M A j * A i := by
    intro i j
    have : (M * Vr) i j = (M.mulVec (intVecToReal (v j))) i := rfl
    rw [this]
    exact hv_bd j i
  have hleib : |(M * Vr).det| ≤ (Nat.factorial m : ℝ) *
      (∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i) := by
    rw [Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, (M * Vr) (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, (M * Vr) (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, |(M * Vr) (σ i) i| := by
          apply Finset.sum_congr rfl; intro σ _
          rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
          have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
      _ ≤ ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, (succMin M A i * A (σ i)) := by
          apply Finset.sum_le_sum; intro σ _
          have haux : ∀ s : Finset (Fin m),
              ∏ i ∈ s, |(M * Vr) (σ i) i| ≤ ∏ i ∈ s, (succMin M A i * A (σ i)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hMV_entry (σ a) a) ih
                (Finset.prod_nonneg fun i _ => abs_nonneg _)
                (mul_nonneg (succMin_pos hdet hA a).le (hA (σ a)).le)
          exact haux Finset.univ
      _ = ∑ _σ : Equiv.Perm (Fin m),
            (∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i) := by
          apply Finset.sum_congr rfl; intro σ _
          rw [Finset.prod_mul_distrib]
          congr 1
          exact Equiv.prod_comp σ A
      _ = (Nat.factorial m : ℝ) *
            ((∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = (Nat.factorial m : ℝ) *
            (∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i) := by ring
  calc |M.det| = |M.det| * 1 := (mul_one _).symm
    _ ≤ |M.det| * |Vr.det| := mul_le_mul_of_nonneg_left hV_det_ge1 (abs_nonneg _)
    _ = |(M * Vr).det| := by rw [← abs_mul, Matrix.det_mul]
    _ ≤ (Nat.factorial m : ℝ) *
          (∏ k : Fin m, succMin M A k) * (∏ i : Fin m, A i) := hleib

/-- If `m ≥ 2`, `|M.det| = 1`, `∏ A i = 1`, `Q > 0`, and `succMin M A 0 ≤ Q ^ (-δ)`,
then the last successive minimum satisfies
`Q ^ (δ / (m - 1)) ≤ (m! : ℝ) ^ (1 / (m - 1)) * succMin M A ⟨m - 1, _⟩`. -/
theorem succMin_last_ge_of_first_le {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (habs : |M.det| = 1)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) (hAprod : ∏ i : Fin m, A i = 1)
    {Q δ : ℝ} (hQ : 0 < Q)
    (h0 : succMin M A ⟨0, by omega⟩ ≤ Q ^ (-δ)) :
    Q ^ (δ / ((m - 1 : ℕ) : ℝ)) ≤
      (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * succMin M A ⟨m - 1, by omega⟩ := by
  have hdet : M.det ≠ 0 := by intro h0'; rw [h0', abs_zero] at habs; norm_num at habs
  have hlow := minkowski_second_lower_bound M hdet A hA
  rw [habs, hAprod, mul_one] at hlow
  let last : Fin m := ⟨m - 1, by omega⟩
  have hprod_le : ∏ k : Fin m, succMin M A k ≤ Q ^ (-δ) * succMin M A last ^ (m - 1) := by
    let z : Fin m := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
    have herase_le : ∏ k ∈ Finset.univ.erase z, succMin M A k ≤
        ∏ _k ∈ Finset.univ.erase z, succMin M A last := by
      have haux : ∀ s : Finset (Fin m),
          ∏ k ∈ s, succMin M A k ≤ ∏ _k ∈ s, succMin M A last := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hstep : succMin M A a ≤ succMin M A last :=
            succMin_monotone hdet hA (show a ≤ last by change a.1 ≤ m - 1; omega)
          exact mul_le_mul hstep ih
            (Finset.prod_nonneg fun k _ => (succMin_pos hdet hA k).le)
            (succMin_pos hdet hA last).le
      exact haux _
    have hcard : (Finset.univ.erase z).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_const, hcard] at herase_le
    exact mul_le_mul h0 herase_le
      (Finset.prod_nonneg fun k _ => (succMin_pos hdet hA k).le)
      (Real.rpow_pos_of_pos hQ _).le
  have hpow : Q ^ δ ≤ (Nat.factorial m : ℝ) * succMin M A last ^ (m - 1) := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) * Q ^ (-δ) * succMin M A last ^ (m - 1) := by
      calc (1 : ℝ) ≤ (Nat.factorial m : ℝ) * ∏ k : Fin m, succMin M A k := hlow
        _ ≤ (Nat.factorial m : ℝ) * (Q ^ (-δ) * succMin M A last ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = (Nat.factorial m : ℝ) * Q ^ (-δ) * succMin M A last ^ (m - 1) := by ring
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hQ δ).le
    rw [mul_one] at hmul
    have hcancel : Q ^ δ * Q ^ (-δ) = 1 := by
      rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero]
    calc Q ^ δ
        ≤ Q ^ δ * ((Nat.factorial m : ℝ) * Q ^ (-δ) * succMin M A last ^ (m - 1)) := hmul
      _ = (Nat.factorial m : ℝ) * (Q ^ δ * Q ^ (-δ)) * succMin M A last ^ (m - 1) := by ring
      _ = (Nat.factorial m : ℝ) * succMin M A last ^ (m - 1) := by rw [hcancel, mul_one]
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  have hlast_pos : 0 < succMin M A last := succMin_pos hdet hA last
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos hQ δ).le hpow
    (show (0 : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) by positivity)
  rw [← Real.rpow_mul hQ.le,
    show δ * (1 / ((m - 1 : ℕ) : ℝ)) = δ / ((m - 1 : ℕ) : ℝ) by ring,
    Real.mul_rpow hfact_pos.le (pow_nonneg hlast_pos.le _),
    ← Real.rpow_natCast, ← Real.rpow_mul hlast_pos.le,
    show ((m - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ)) = 1 by field_simp [hm1_pos.ne'],
    Real.rpow_one] at hr
  exact hr

/-- Dual consequence: if `m ≥ 2`, `|M.det| = 1`, `∏ A i = 1`, `Q > 0`, and
`succMin M A 0 ≤ Q ^ (-δ)`, then the first dual minimum satisfies
`succMin (dualMatrix M) A⁻¹ 0 ≤ (m! : ℝ) ^ (m / (m - 1)) * Q ^ (-δ / (m - 1))`. -/
theorem succMin_dual_first_min_le_of_first_min_le {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (habs : |M.det| = 1)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) (hAprod : ∏ i : Fin m, A i = 1)
    {Q δ : ℝ} (hQ : 0 < Q)
    (h0 : succMin M A ⟨0, by omega⟩ ≤ Q ^ (-δ)) :
    succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ ≤
      (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
        Q ^ (-δ / ((m - 1 : ℕ) : ℝ)) := by
  have hdet : M.det ≠ 0 := by intro h0'; rw [h0', abs_zero] at habs; norm_num at habs
  have hlast := succMin_last_ge_of_first_le hm M habs A hA hAprod hQ h0
  have hup := (mahler_dual_first_min_bounds (by omega) M hdet A hA).2
  have hdual_pos : 0 < succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ := by
    have hdd : (dualMatrix M).det ≠ 0 := by rw [dualMatrix_det]; exact inv_ne_zero hdet
    exact succMin_pos hdd (fun i => inv_pos.mpr (hA i)) _
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hmul : Q ^ (δ / ((m - 1 : ℕ) : ℝ)) *
      succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ ≤
      (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * (Nat.factorial m : ℝ) := by
    calc Q ^ (δ / ((m - 1 : ℕ) : ℝ)) *
            succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩
        ≤ ((Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * succMin M A ⟨m - 1, by omega⟩) *
            succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ :=
          mul_le_mul_of_nonneg_right hlast hdual_pos.le
      _ = (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
            (succMin M A ⟨m - 1, by omega⟩ *
              succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩) := by ring
      _ ≤ (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * (Nat.factorial m : ℝ) :=
          mul_le_mul_of_nonneg_left hup (Real.rpow_pos_of_pos hfact_pos _).le
  have hpow_comb : (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * (Nat.factorial m : ℝ) =
      (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
    calc (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * (Nat.factorial m : ℝ)
        = (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) * (Nat.factorial m : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (Nat.factorial m : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ) + 1) :=
          (Real.rpow_add hfact_pos _ _).symm
      _ = (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
          congr 1
          have hmeq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
          field_simp [hm1_pos.ne']
          linarith
  rw [hpow_comb] at hmul
  have hcancel : Q ^ (-δ / ((m - 1 : ℕ) : ℝ)) * Q ^ (δ / ((m - 1 : ℕ) : ℝ)) = 1 := by
    rw [← Real.rpow_add hQ, show -δ / ((m - 1 : ℕ) : ℝ) + δ / ((m - 1 : ℕ) : ℝ) = 0 by ring,
      Real.rpow_zero]
  calc succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩
      = Q ^ (-δ / ((m - 1 : ℕ) : ℝ)) *
          (Q ^ (δ / ((m - 1 : ℕ) : ℝ)) *
            succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Q ^ (-δ / ((m - 1 : ℕ) : ℝ)) *
          (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos hQ _).le
    _ = (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
          Q ^ (-δ / ((m - 1 : ℕ) : ℝ)) := mul_comm _ _

/-! ### 2. Primitive Integer Vector Extraction & Dual Normal Upgrade -/

/-- Any nonzero integer vector `w : Fin m → ℤ` has a primitive positive-gcd divisor `w'`
such that `∀ q prime, ∃ j, ¬ (q ∣ w' j)`, `w' j ∣ w j`, `|w' j| ≤ |w j|`, and
`dotProduct x w' = 0 ↔ dotProduct x w = 0` for all `x`. -/
theorem exists_primitive_int_vec {m : ℕ} {w : Fin m → ℤ} (hw : w ≠ 0) :
    ∃ (g : ℕ) (w' : Fin m → ℤ),
      1 ≤ g ∧
      w' ≠ 0 ∧
      (∀ j : Fin m, w j = (g : ℤ) * w' j) ∧
      (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w' j)) ∧
      (∀ x : Fin m → ℤ, dotProduct x w' = 0 ↔ dotProduct x w = 0) := by
  classical
  let g : ℕ := Finset.univ.gcd fun j : Fin m => (w j).natAbs
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    apply hw; ext j
    have hd : g ∣ (w j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
    rw [hg0, zero_dvd_iff] at hd
    exact Int.natAbs_eq_zero.mp hd
  have hg_dvd : ∀ j : Fin m, (g : ℤ) ∣ w j := fun j =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j))
  let w' : Fin m → ℤ := fun j => w j / (g : ℤ)
  have hmul : ∀ j : Fin m, w j = (g : ℤ) * w' j := fun j =>
    (Int.mul_ediv_cancel' (hg_dvd j)).symm
  have hw'_ne : w' ≠ 0 := by
    intro h0; apply hw; ext j; rw [hmul j, congrFun h0 j, Pi.zero_apply, mul_zero]
  have hprim : ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w' j) := by
    intro q hq
    by_contra hall; push Not at hall
    have hqg_dvd : q * g ∣ g := by
      apply Finset.dvd_gcd
      intro j _
      obtain ⟨k, hk⟩ := hall j
      have h1 : w j = ((q * g : ℕ) : ℤ) * k := by
        rw [hmul j, hk]; push_cast; ring
      exact Int.natCast_dvd.mp ⟨k, h1⟩
    have hq_le1 : q ≤ 1 := by
      have hle := Nat.le_of_dvd hg_pos hqg_dvd
      have := Nat.mul_le_mul_right g (show 1 ≤ q by exact hq.pos)
      nlinarith
    exact not_lt_of_ge hq_le1 hq.one_lt
  have horth : ∀ x : Fin m → ℤ, dotProduct x w' = 0 ↔ dotProduct x w = 0 := by
    intro x
    have hdot : dotProduct x w = (g : ℤ) * dotProduct x w' := by
      simp only [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [hmul j]; ring
    rw [hdot, mul_eq_zero]
    simp [hg_pos.ne']
  exact ⟨g, w', hg_pos, hw'_ne, hmul, hprim, horth⟩

/-- **Upgraded dual-normal extraction for any solution `x` at a large scale `Q`**:
if `m ≥ 2`, `|M.det| = 1`, `∏ A i = 1`, `Q > 0`,
`m * (m!)^(m/(m-1)) < Q^(δ + δ/(m-1))`, and `x ≠ 0` satisfies
`∀ i, |(M.mulVec (intVecToReal x)) i| ≤ Q ^ (-δ) * A i`, then there exists a
**primitive** nonzero integer vector `w : Fin m → ℤ` orthogonal to `x` such that
`∀ i, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤ (m!)^(m/(m-1)) * Q^(-δ/(m-1)) * (A i)⁻¹`. -/
theorem exists_primitive_dual_normal_of_solution {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (habs : |M.det| = 1)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) (hAprod : ∏ i : Fin m, A i = 1)
    {Q δ : ℝ} (hQ : 0 < Q)
    (hQlarge : (m : ℝ) * (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) <
      Q ^ (δ + δ / ((m - 1 : ℕ) : ℝ)))
    {x : Fin m → ℤ} (hx_ne : x ≠ 0)
    (hx : ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ Q ^ (-δ) * A i) :
    ∃ w : Fin m → ℤ, w ≠ 0 ∧
      (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w j)) ∧
      (∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
        (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
          Q ^ (-δ / ((m - 1 : ℕ) : ℝ)) * (A i)⁻¹) ∧
      dotProduct x w = 0 := by
  have hdet : M.det ≠ 0 := by intro h0'; rw [h0', abs_zero] at habs; norm_num at habs
  have h0_le : succMin M A ⟨0, by omega⟩ ≤ Q ^ (-δ) := by
    have hmem : Q ^ (-δ) ∈
        {lam : ℝ | 0 < lam ∧ ∃ v : Fin 1 → (Fin m → ℤ),
          LinearIndependent ℝ (fun j => intVecToReal (v j)) ∧
          ∀ j i, |(M.mulVec (intVecToReal (v j))) i| ≤ lam * A i} := by
      refine ⟨Real.rpow_pos_of_pos hQ _, fun _ => x, ?_, fun _ i => hx i⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 := congrFun hc
      fin_cases j
      have hc0 := hc
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc0
      rcases smul_eq_zero.mp hc0 with hc_z | hx_z
      · exact hc_z
      · exfalso; apply hx_ne; ext k
        have := congrFun hx_z k
        simp only [intVecToReal, Pi.zero_apply, Int.cast_eq_zero] at this
        exact this
    exact csInf_le ⟨0, fun _ h => h.1.le⟩ hmem
  have hdual_le := succMin_dual_first_min_le_of_first_min_le hm M habs A hA hAprod hQ h0_le
  have hdual_lt : (m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ < Q ^ δ := by
    calc (m : ℝ) * succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩
        ≤ (m : ℝ) * ((Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
            Q ^ (-δ / ((m - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hdual_le (Nat.cast_nonneg _)
      _ = ((m : ℝ) * (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ))) *
            Q ^ (-δ / ((m - 1 : ℕ) : ℝ)) := by ring
      _ < Q ^ (δ + δ / ((m - 1 : ℕ) : ℝ)) * Q ^ (-δ / ((m - 1 : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_right hQlarge (Real.rpow_pos_of_pos hQ _)
      _ = Q ^ δ := by
          rw [← Real.rpow_add hQ]; congr 1; ring
  obtain ⟨w0, hw0_ne, hw0_bd, hw0_orth⟩ :=
    exists_orthogonal_normal_of_small_dual_min (by omega) M hdet A hA hQ hdual_lt hx
  obtain ⟨g, w, hg_ge1, hw_ne, hmul, hprim, horth⟩ := exists_primitive_int_vec hw0_ne
  refine ⟨w, hw_ne, hprim, ?_, (horth x).mpr hw0_orth⟩
  intro i
  have hscale : (g : ℝ) * |((dualMatrix M).mulVec (intVecToReal w)) i| =
      |((dualMatrix M).mulVec (intVecToReal w0)) i| := by
    have hv : intVecToReal w0 = (g : ℝ) • intVecToReal w := by
      ext j; simp [intVecToReal, hmul j]
    rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g)]
  have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge1
  calc |((dualMatrix M).mulVec (intVecToReal w)) i|
      = 1 * |((dualMatrix M).mulVec (intVecToReal w)) i| := (one_mul _).symm
    _ ≤ (g : ℝ) * |((dualMatrix M).mulVec (intVecToReal w)) i| :=
        mul_le_mul_of_nonneg_right hg_r (abs_nonneg _)
    _ = |((dualMatrix M).mulVec (intVecToReal w0)) i| := hscale
    _ ≤ succMin (dualMatrix M) (fun i => (A i)⁻¹) ⟨0, by omega⟩ * (A i)⁻¹ := hw0_bd i
    _ ≤ ((Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
          Q ^ (-δ / ((m - 1 : ℕ) : ℝ))) * (A i)⁻¹ :=
        mul_le_mul_of_nonneg_right hdual_le (inv_pos.mpr (hA i)).le

/-! ### 3. Unconditional `m = 2` Proof of `h_norm_dual` and Schmidt Subspace Theorem -/

/-- For `m = 2`, if `L_norm : Fin 2 → ℝ` is `ℚ`-linearly dependent and nonzero,
there is a nonzero integer vector `w : Fin 2 → ℤ` and a nonzero real `r` such that
`∑ j, L_norm j * y j = r * ∑ j, (w j : ℝ) * y j`. -/
private lemma exists_int_normal_of_not_li_dim2 {α : Fin 2 → ℝ}
    (hne : α ≠ 0) (hdep : ¬ LinearIndependent ℚ α) :
    ∃ (w : Fin 2 → ℤ) (r : ℝ), w ≠ 0 ∧ r ≠ 0 ∧
      ∀ y : Fin 2 → ℝ, ∑ j : Fin 2, α j * y j = r * ∑ j : Fin 2, (w j : ℝ) * y j := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨q, hq_sum, i0, hqi0⟩ := hdep
  let den : ℕ := (q 0).den * (q 1).den
  have hden_pos : 0 < den := Nat.mul_pos (q 0).pos (q 1).pos
  let w : Fin 2 → ℤ := fun j => ((den : ℚ) * q j).num
  have hw_cast : ∀ j : Fin 2, (w j : ℚ) = (den : ℚ) * q j := by
    intro j
    have hdvd : (q j).den ∣ den := by
      fin_cases j
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
    have hmul : (den : ℚ) * q j = (((den / (q j).den : ℕ) * (q j).num : ℤ) : ℚ) := by
      have hdiv : (den : ℚ) = ((den / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      calc (den : ℚ) * q j
          = ((den / (q j).den : ℕ) : ℚ) * (((q j).den : ℚ) * q j) := by rw [hdiv]; ring
        _ = ((den / (q j).den : ℕ) : ℚ) * ((q j).num : ℚ) := by
            congr 1
            have := congrArg (fun x : ℚ => ((q j).den : ℚ) * x) (Rat.num_div_den (q j)).symm
            simp at this ⊢
        _ = (((den / (q j).den : ℕ) * (q j).num : ℤ) : ℚ) := by push_cast; rfl
    dsimp [w]; rw [hmul, Rat.num_intCast]
  have hw_ne : w ≠ 0 := by
    intro h0
    have := congrFun h0 i0
    have hcast := hw_cast i0
    rw [this, Pi.zero_apply, Int.cast_zero] at hcast
    have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    exact hqi0 ((mul_eq_zero.mp hcast.symm).resolve_left hden_ne)
  have hrel : (w 0 : ℝ) * α 0 + (w 1 : ℝ) * α 1 = 0 := by
    rw [Fin.sum_univ_two] at hq_sum
    have hq_r : (q 0 : ℝ) * α 0 + (q 1 : ℝ) * α 1 = 0 := by
      simpa [Rat.smul_def] using hq_sum
    have hw0 : (w 0 : ℝ) = (den : ℝ) * (q 0 : ℝ) := by exact_mod_cast hw_cast 0
    have hw1 : (w 1 : ℝ) = (den : ℝ) * (q 1 : ℝ) := by exact_mod_cast hw_cast 1
    rw [hw0, hw1]; linarith [mul_eq_zero_of_right (den : ℝ) hq_r]
  -- Pick a nonzero coordinate of `w`
  have ⟨j0, hj0⟩ : ∃ j0 : Fin 2, w j0 ≠ 0 := by
    by_contra h; push Not at h; exact hw_ne (funext h)
  -- Wait: `w 0 * α 0 + w 1 * α 1 = 0` gives `α = r * (w 1, -w 0)`!
  let u : Fin 2 → ℤ := fun j => if j = 0 then -w 1 else w 0
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hw_ne; ext j; fin_cases j
    · simpa [u] using congrFun h0 1
    · have := congrFun h0 0; simp [u] at this; exact this
  by_cases hw0 : w 0 ≠ 0
  · let r : ℝ := α 1 / (w 0 : ℝ)
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hα1 : α 1 = 0 := (div_eq_zero_iff.mp hr0).resolve_right (Int.cast_ne_zero.mpr hw0)
      have hα0 : α 0 = 0 := by
        rw [hα1, mul_zero, add_zero] at hrel
        exact (mul_eq_zero.mp hrel).resolve_left (Int.cast_ne_zero.mpr hw0)
      exact hne (funext fun j => by fin_cases j <;> assumption)
    refine ⟨u, r, hu_ne, hr_ne, fun y => ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [u, r]
    have hw0_r : (w 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw0
    field_simp [hw0_r]
    push_cast
    linear_combination hrel * y 0
  · push Not at hw0
    have hw1 : w 1 ≠ 0 := by
      intro h1; exact hw_ne (funext fun j => by fin_cases j <;> assumption)
    let r : ℝ := -α 0 / (w 1 : ℝ)
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hα0 : α 0 = 0 := by
        have := (div_eq_zero_iff.mp hr0).resolve_right (Int.cast_ne_zero.mpr hw1)
        linarith
      have hα1 : α 1 = 0 := by
        rw [hα0, mul_zero, zero_add] at hrel
        exact (mul_eq_zero.mp hrel).resolve_left (Int.cast_ne_zero.mpr hw1)
      exact hne (funext fun j => by fin_cases j <;> assumption)
    refine ⟨u, r, hu_ne, hr_ne, fun y => ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [u, r]
    have hw1_r : (w 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw1
    field_simp [hw1_r]
    push_cast
    linear_combination hrel * y 1

/-- **Unconditional `m = 2` case of `h_norm_dual`** (exact predicate required by
`SubspaceComplete.schmidt_subspace_theorem_of_normalized_dual_normals`). -/
theorem h_norm_dual_dim2 :
    ∀ (L : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      LinearIndependent ℝ L →
      (∀ i j : Fin 2, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j)) →
      ∀ (c : Fin 2 → ℝ), (∑ i : Fin 2, c i = 0) →
        ∀ (δ : ℝ), 0 < δ →
        ∃ (W : Finset (Fin 2 → ℤ)) (H1 : ℕ),
          (∀ w ∈ W, w ≠ 0) ∧
          ∀ x : Fin 2 → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
            (∀ i : Fin 2, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
            ∃ w ∈ W, dotProduct x w = 0 := by
  intro L hL_indep hM_alg c hc δ hδ
  have hc_sum : c 0 + c 1 = 0 := by simpa [Fin.sum_univ_two] using hc
  let M := normalizedLinearFormMatrix L
  have hM_abs : |M.det| = 1 := abs_det_normalizedLinearFormMatrix (by omega) hL_indep
  have hM_det : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hM_abs; norm_num at hM_abs
  set s : ℝ := |(linearFormMatrix L).det| ^ (-(1 : ℝ) / (2 : ℝ))
  have hs_pos : 0 < s := by
    have hdet_ne := linearFormMatrix_det_ne_zero hL_indep
    exact Real.rpow_pos_of_pos (abs_pos.mpr hdet_ne) _
  have hM_eval : ∀ i x, |M.mulVec (intVecToReal x) i| = s * |L i (intVecToReal x)| := by
    intro i x
    have h1 : M.mulVec (intVecToReal x) i = s * L i (intVecToReal x) := by
      change ∑ j : Fin 2, (s * L i (Pi.single j 1)) * (x j : ℝ) = s * L i (intVecToReal x)
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      have hx_eq : intVecToReal x = ∑ j : Fin 2, (x j : ℝ) • Pi.single j (1 : ℝ) := by
        ext k; simp [intVecToReal, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [hx_eq, map_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [h1, abs_mul, abs_of_pos hs_pos]
  -- Pick `H_s` so that `s < Q ^ (δ / 2)` for all `Q ≥ H_s`
  let H_s : ℕ := max 2 (⌈s ^ (2 / δ)⌉₊ + 1)
  have hs_pow : ∀ Q : ℕ, H_s ≤ Q → s < (Q : ℝ) ^ (δ / 2) := by
    intro Q hQ
    have h1 : s ^ (2 / δ) < (Q : ℝ) := by
      calc s ^ (2 / δ) ≤ (⌈s ^ (2 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        _ < ((⌈s ^ (2 / δ)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
        _ ≤ (H_s : ℝ) := by exact_mod_cast le_max_right _ _
        _ ≤ (Q : ℝ) := by exact_mod_cast hQ
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (show (0 : ℝ) < δ / 2 by linarith)
    rw [← Real.rpow_mul hs_pos.le] at h2
    have he : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
    rwa [he, Real.rpow_one] at h2
  have hM_bd : ∀ x : Fin 2 → ℤ, H_s ≤ vecHeight x →
      (∀ i : Fin 2, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
      ∀ i : Fin 2, |M.mulVec (intVecToReal x) i| ≤ (vecHeight x : ℝ) ^ (c i - δ / 2) := by
    intro x hH hbd i
    have hQpos : (0 : ℝ) < (vecHeight x : ℝ) := by
      have : 2 ≤ H_s := le_max_left _ _; exact_mod_cast (show 0 < vecHeight x by omega)
    rw [hM_eval i x]
    calc s * |L i (intVecToReal x)|
        ≤ (vecHeight x : ℝ) ^ (δ / 2) * (vecHeight x : ℝ) ^ (c i - δ) :=
          mul_le_mul (hs_pow _ hH).le (hbd i) (abs_nonneg _) (Real.rpow_pos_of_pos hQpos _).le
      _ = (vecHeight x : ℝ) ^ (c i - δ / 2) := by
          rw [← Real.rpow_add hQpos]; congr 1; ring
  have hM_bd_lt : ∀ x : Fin 2 → ℤ, H_s ≤ vecHeight x →
      (∀ i : Fin 2, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
      ∀ i : Fin 2, |M.mulVec (intVecToReal x) i| < (vecHeight x : ℝ) ^ (c i - δ / 2) := by
    intro x hH hbd i
    have hQpos : (0 : ℝ) < (vecHeight x : ℝ) := by
      have : 2 ≤ H_s := le_max_left _ _; exact_mod_cast (show 0 < vecHeight x by omega)
    rw [hM_eval i x]
    calc s * |L i (intVecToReal x)|
        ≤ s * (vecHeight x : ℝ) ^ (c i - δ) :=
          mul_le_mul_of_nonneg_left (hbd i) hs_pos.le
      _ < (vecHeight x : ℝ) ^ (δ / 2) * (vecHeight x : ℝ) ^ (c i - δ) :=
          mul_lt_mul_of_pos_right (hs_pow _ hH) (Real.rpow_pos_of_pos hQpos _)
      _ = (vecHeight x : ℝ) ^ (c i - δ / 2) := by
          rw [← Real.rpow_add hQpos]; congr 1; ring
  -- Helper for `|c i| < 1`: inverse matrix bound rules out all large solutions
  by_cases hlt1 : max (c 0) (c 1) < 1
  · let C_inv : ℝ := max 1 (∑ i : Fin 2, |M⁻¹ 0 i| + ∑ i : Fin 2, |M⁻¹ 1 i|)
    have hC_pos : 0 < C_inv := by linarith [le_max_left (1 : ℝ) (∑ i : Fin 2, |M⁻¹ 0 i| + ∑ i : Fin 2, |M⁻¹ 1 i|)]
    let gap : ℝ := 1 - (max (c 0) (c 1) - δ / 2)
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    let H1 : ℕ := max H_s (⌈C_inv ^ (1 / gap)⌉₊ + 1)
    refine ⟨∅, H1, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
    intro x hx_ne hH hbd
    exfalso
    have hHs : H_s ≤ vecHeight x := (le_max_left _ _).trans hH
    have hM_x := hM_bd x hHs hbd
    have hQpos : (0 : ℝ) < (vecHeight x : ℝ) := by
      have : 2 ≤ H_s := le_max_left _ _; exact_mod_cast (show 0 < vecHeight x by omega)
    have hQge1 : (1 : ℝ) ≤ (vecHeight x : ℝ) := by
      have : 2 ≤ H_s := le_max_left _ _; exact_mod_cast (show 1 ≤ vecHeight x by omega)
    have hcoord_bd : ∀ j : Fin 2, |(x j : ℝ)| ≤ C_inv * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2) := by
      intro j
      have hx_eq : (x j : ℝ) = (M⁻¹.mulVec (M.mulVec (intVecToReal x))) j := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det),
          Matrix.one_mulVec]; rfl
      rw [hx_eq]
      change |∑ i : Fin 2, M⁻¹ j i * (M.mulVec (intVecToReal x)) i| ≤ _
      calc |∑ i : Fin 2, M⁻¹ j i * (M.mulVec (intVecToReal x)) i|
          ≤ ∑ i : Fin 2, |M⁻¹ j i * (M.mulVec (intVecToReal x)) i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 2, |M⁻¹ j i| * |M.mulVec (intVecToReal x) i| := by
            apply Finset.sum_congr rfl; intro i _; exact abs_mul _ _
        _ ≤ ∑ i : Fin 2, |M⁻¹ j i| * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2) := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_left
            · exact (hM_x i).trans (Real.rpow_le_rpow_of_exponent_le hQge1
                (by fin_cases i
                    · change c 0 - δ / 2 ≤ max (c 0) (c 1) - δ / 2
                      linarith [le_max_left (c 0) (c 1)]
                    · change c 1 - δ / 2 ≤ max (c 0) (c 1) - δ / 2
                      linarith [le_max_right (c 0) (c 1)]))
            · exact abs_nonneg _
        _ = (∑ i : Fin 2, |M⁻¹ j i|) * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ C_inv * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hQpos _).le
            refine le_trans ?_ (le_max_right 1 _)
            fin_cases j
            · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
            · exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hH_le : (vecHeight x : ℝ) ≤ C_inv * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2) := by
      obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j : Fin 2 => (x j).natAbs)
      have hvh : (vecHeight x : ℝ) = |(x j0 : ℝ)| := by
        change ((Finset.univ.sup fun j : Fin 2 => (x j).natAbs : ℕ) : ℝ) = _
        rw [hj0, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      calc (vecHeight x : ℝ) = |(x j0 : ℝ)| := hvh
        _ ≤ C_inv * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2) := hcoord_bd j0
    have hC_lt : C_inv < (vecHeight x : ℝ) ^ gap := by
      have h1 : C_inv ^ (1 / gap) < (vecHeight x : ℝ) := by
        calc C_inv ^ (1 / gap) ≤ (⌈C_inv ^ (1 / gap)⌉₊ : ℝ) := Nat.le_ceil _
          _ < ((⌈C_inv ^ (1 / gap)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
          _ ≤ (H1 : ℝ) := by exact_mod_cast le_max_right _ _
          _ ≤ (vecHeight x : ℝ) := by exact_mod_cast hH
      have h2 := Real.rpow_lt_rpow (by positivity) h1 hgap_pos
      rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hgap_pos.ne', Real.rpow_one] at h2
      exact h2
    have hlt_H : C_inv * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2) < (vecHeight x : ℝ) := by
      calc C_inv * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2)
          < (vecHeight x : ℝ) ^ gap * (vecHeight x : ℝ) ^ (max (c 0) (c 1) - δ / 2) :=
            mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hQpos _)
        _ = (vecHeight x : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hQpos]; congr 1; dsimp [gap]; ring
        _ = (vecHeight x : ℝ) := Real.rpow_one _
    linarith
  · -- One of `c 0, c 1` is `≥ 1`, so the other is `≤ -1`
    push Not at hlt1
    have hex_le : ∃ i_small : Fin 2, c i_small ≤ -1 := by
      rcases le_max_iff.mp hlt1 with h0 | h1
      · exact ⟨1, by linarith⟩
      · exact ⟨0, by linarith⟩
    obtain ⟨i_small, hi_small⟩ := hex_le
    let α : Fin 2 → ℝ := fun j => M i_small j
    have hα_ne : α ≠ 0 := by
      intro h0
      have : M.det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero i_small
        intro j; exact congrFun h0 j
      exact hM_det this
    by_cases hα_li : LinearIndependent ℚ α
    · have hfin := schmidt_linear_form_dim2 α (fun j => hM_alg i_small j) hα_li (ε := δ / 2) (by linarith)
      let B : ℕ := hfin.toFinset.sup vecHeight
      refine ⟨∅, max H_s (B + 1), fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
      intro x hx_ne hH hbd
      exfalso
      have hHs : H_s ≤ vecHeight x := (le_max_left _ _).trans hH
      have hQge1 : (1 : ℝ) ≤ (vecHeight x : ℝ) := by
        have : 2 ≤ H_s := le_max_left _ _; exact_mod_cast (show 1 ≤ vecHeight x by omega)
      have hmem : x ∈ {y : Fin 2 → ℤ | y ≠ 0 ∧
          |∑ j : Fin 2, (y j : ℝ) * α j| < (vecHeight y : ℝ) ^ (-1 - δ / 2)} := by
        refine ⟨hx_ne, ?_⟩
        have heq_sum : ∑ j : Fin 2, (x j : ℝ) * α j = M.mulVec (intVecToReal x) i_small := by
          simp [Matrix.mulVec, dotProduct, α, intVecToReal, mul_comm]
        rw [heq_sum]
        exact (hM_bd_lt x hHs hbd i_small).trans_le
          (Real.rpow_le_rpow_of_exponent_le hQge1 (by linarith))
      have hle_B : vecHeight x ≤ B :=
        Finset.le_sup (f := vecHeight) (hfin.mem_toFinset.mpr hmem)
      have : B + 1 ≤ vecHeight x := (le_max_right _ _).trans hH
      omega
    · obtain ⟨w, r, hw_ne, hr_ne, hw_eq⟩ := exists_int_normal_of_not_li_dim2 hα_ne hα_li
      let H_w : ℕ := max H_s (⌈(|r|⁻¹) ^ (2 / δ)⌉₊ + 1)
      refine ⟨{w}, H_w, by intro w' hw'; simp at hw'; rwa [hw'], ?_⟩
      intro x _ hH hbd
      refine ⟨w, Finset.mem_singleton_self w, ?_⟩
      have hHs : H_s ≤ vecHeight x := (le_max_left _ _).trans hH
      have hQpos : (0 : ℝ) < (vecHeight x : ℝ) := by
        have : 2 ≤ H_s := le_max_left _ _; exact_mod_cast (show 0 < vecHeight x by omega)
      have hQge1 : (1 : ℝ) ≤ (vecHeight x : ℝ) := by
        have : 2 ≤ H_s := le_max_left _ _; exact_mod_cast (show 1 ≤ vecHeight x by omega)
      have hdot_lt1 : |((dotProduct x w : ℤ) : ℝ)| < 1 := by
        have hsum_eq : ∑ j : Fin 2, α j * (x j : ℝ) = M.mulVec (intVecToReal x) i_small := by
          simp [Matrix.mulVec, dotProduct, α, intVecToReal]
        have hrel := hw_eq (intVecToReal x)
        change ∑ j : Fin 2, α j * (x j : ℝ) = r * ∑ j : Fin 2, (w j : ℝ) * (x j : ℝ) at hrel
        have hdot_r : ((dotProduct x w : ℤ) : ℝ) = ∑ j : Fin 2, (w j : ℝ) * (x j : ℝ) := by
          simp [dotProduct, mul_comm]
        have habs_eq : |r| * |((dotProduct x w : ℤ) : ℝ)| = |M.mulVec (intVecToReal x) i_small| := by
          rw [← abs_mul, hdot_r, ← hrel, hsum_eq]
        have hbd1 : |M.mulVec (intVecToReal x) i_small| ≤ (vecHeight x : ℝ) ^ (-δ / 2) := by
          exact (hM_bd x hHs hbd i_small).trans
            (Real.rpow_le_rpow_of_exponent_le hQge1 (by linarith))
        have hinv_lt : |r|⁻¹ < (vecHeight x : ℝ) ^ (δ / 2) := by
          have h1 : (|r|⁻¹) ^ (2 / δ) < (vecHeight x : ℝ) := by
            calc (|r|⁻¹) ^ (2 / δ) ≤ (⌈(|r|⁻¹) ^ (2 / δ)⌉₊ : ℝ) := Nat.le_ceil _
              _ < ((⌈(|r|⁻¹) ^ (2 / δ)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
              _ ≤ (H_w : ℝ) := by exact_mod_cast le_max_right _ _
              _ ≤ (vecHeight x : ℝ) := by exact_mod_cast hH
          have h2 := Real.rpow_lt_rpow (by positivity) h1 (show (0 : ℝ) < δ / 2 by linarith)
          rw [← Real.rpow_mul (by positivity : 0 ≤ |r|⁻¹),
            show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one] at h2
          exact h2
        calc |((dotProduct x w : ℤ) : ℝ)|
            = |r|⁻¹ * (|r| * |((dotProduct x w : ℤ) : ℝ)|) := by
              rw [← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hr_ne).ne', one_mul]
          _ = |r|⁻¹ * |M.mulVec (intVecToReal x) i_small| := by rw [habs_eq]
          _ ≤ |r|⁻¹ * (vecHeight x : ℝ) ^ (-δ / 2) :=
              mul_le_mul_of_nonneg_left hbd1 (inv_pos.mpr (abs_pos.mpr hr_ne)).le
          _ < (vecHeight x : ℝ) ^ (δ / 2) * (vecHeight x : ℝ) ^ (-δ / 2) :=
              mul_lt_mul_of_pos_right hinv_lt (Real.rpow_pos_of_pos hQpos _)
          _ = 1 := by
              rw [← Real.rpow_add hQpos, show δ / 2 + -δ / 2 = 0 by ring, Real.rpow_zero]
      by_contra hne0
      have hge1 : (1 : ℝ) ≤ |((dotProduct x w : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |dotProduct x w| := Int.one_le_abs hne0
        exact_mod_cast this
      linarith

/-! ### 4. Unconditional `m = 2` Subspace Theorem, `m ≥ 3` Reduction & Multi-Block Extraction -/

/-- **Unconditional 2-dimensional Schmidt Subspace Theorem** (direct consequence of
`h_norm_dual_dim2` and `SubspaceTheorem.schmidt_subspace_theorem_of_finite_dual_normals`). -/
theorem schmidt_subspace_theorem_dim2
    (L : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (hL_indep : LinearIndependent ℝ L)
    (hL_alg : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Submodule ℚ (Fin 2 → ℚ))),
      (∀ T ∈ S, T ≠ ⊤) ∧
      ∀ x : Fin 2 → ℤ, x ≠ 0 →
        |∏ i : Fin 2, L i (fun j => (x j : ℝ))| <
          (vecHeight x : ℝ) ^ (-ε) →
        ∃ T ∈ S, (fun j => (x j : ℚ)) ∈ T := by
  have hM_alg : ∀ i j : Fin 2, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j) :=
    isAlgebraic_normalizedLinearFormMatrix (by omega) hL_indep hL_alg
  exact schmidt_subspace_theorem_of_finite_dual_normals 2 (by omega) L hL_indep ε hε
    (h_norm_dual_dim2 L hL_indep hM_alg)

/-- **Reduction of `schmidt_subspace_theorem` to `m ≥ 3` only**:
closes `m = 2` unconditionally via `h_norm_dual_dim2`, and wires the `m ≥ 3`
normalized dual-normals hypothesis into
`SubspaceComplete.schmidt_subspace_theorem_of_normalized_dual_normals`. -/
theorem schmidt_subspace_theorem_of_dual_normals_ge3
    (h_norm_dual_ge3 : ∀ (m : ℕ), 3 ≤ m →
      ∀ (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ),
        LinearIndependent ℝ L →
        (∀ i j : Fin m, IsAlgebraic ℚ (normalizedLinearFormMatrix L i j)) →
        ∀ (c : Fin m → ℝ), (∑ i : Fin m, c i = 0) →
          ∀ (δ : ℝ), 0 < δ →
          ∃ (W : Finset (Fin m → ℤ)) (H1 : ℕ),
            (∀ w ∈ W, w ≠ 0) ∧
            ∀ x : Fin m → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
              (∀ i : Fin m, |L i (intVecToReal x)| ≤ (vecHeight x : ℝ) ^ (c i - δ)) →
              ∃ w ∈ W, dotProduct x w = 0) :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (L : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ),
      LinearIndependent ℝ L →
      (∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) →
      ∀ (ε : ℝ), 0 < ε →
      ∃ (S : Finset (Submodule ℚ (Fin m → ℚ))),
        (∀ T ∈ S, T ≠ ⊤) ∧
        ∀ x : Fin m → ℤ, x ≠ 0 →
          |∏ i : Fin m, L i (fun j => (x j : ℝ))| <
            (vecHeight x : ℝ) ^ (-ε) →
          ∃ T ∈ S, (fun j => (x j : ℚ)) ∈ T := by
  refine schmidt_subspace_theorem_of_normalized_dual_normals ?_
  intro m hm
  by_cases hm2 : m = 2
  · subst hm2; exact h_norm_dual_dim2
  · exact h_norm_dual_ge3 m (by omega)

/-- **Multi-block rapid-growth primitive dual-normal extraction**:
if the finite dual-normals property fails for a unit-determinant matrix `M` (`m ≥ 2`),
exponents `c` (`∑ c i = 0`), and `δ > 0`, then for every `p ≥ 1`, `Q₀ ≥ 2` sufficiently
large, and growth exponent `ρ > 1`, there exist a `p`-tuple of solutions `x : Fin p → (Fin m → ℤ)`
with rapidly growing heights `Q h = vecHeight (x h)` (`Q₀ ≤ Q 0`, `Q h ^ ρ ≤ Q (h + 1)`)
and **primitive** nonzero integer dual normals `w : Fin p → (Fin m → ℤ)` orthogonal to `x h`
satisfying `|(M* *ᵥ w h) i| ≤ (m!)^(m/(m-1)) * (Q h)^(-δ/(m-1)) * (Q h)^(-c i)`. -/
theorem exists_multi_block_normals_of_not_finite_dual_normals {m : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (habs : |M.det| = 1)
    {c : Fin m → ℝ} (hc : ∑ i : Fin m, c i = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hnot : ¬ ∃ (W : Finset (Fin m → ℤ)) (H1 : ℕ),
      (∀ w ∈ W, w ≠ 0) ∧
      ∀ x : Fin m → ℤ, x ≠ 0 → H1 ≤ vecHeight x →
        (∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤
          (vecHeight x : ℝ) ^ (c i - δ)) →
        ∃ w ∈ W, dotProduct x w = 0)
    {p : ℕ} (hp : 1 ≤ p) {Q₀ ρ : ℝ} (hQ₀ : 2 ≤ Q₀) (hρ : 1 < ρ)
    (hQ₀_large : (m : ℝ) * (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) <
      Q₀ ^ (δ + δ / ((m - 1 : ℕ) : ℝ))) :
    ∃ (x w : Fin p → (Fin m → ℤ)),
      (∀ h : Fin p, x h ≠ 0) ∧
      Q₀ ≤ (vecHeight (x ⟨0, hp⟩) : ℝ) ∧
      (∀ (h : Fin p) (hh : h.val + 1 < p),
        (vecHeight (x h) : ℝ) ^ ρ ≤ (vecHeight (x ⟨h.val + 1, hh⟩) : ℝ)) ∧
      (∀ h : Fin p, w h ≠ 0) ∧
      (∀ h : Fin p, ∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w h j)) ∧
      (∀ h : Fin p, dotProduct (x h) (w h) = 0) ∧
      (∀ (h : Fin p) (i : Fin m),
        |((dualMatrix M).mulVec (intVecToReal (w h))) i| ≤
          (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
            (vecHeight (x h) : ℝ) ^ (-δ / ((m - 1 : ℕ) : ℝ)) *
            ((vecHeight (x h) : ℝ) ^ (c i))⁻¹) := by
  classical
  have hunb_x := exists_unbounded_scales_of_not_finite_dual_normals hnot
  let S : Set ℝ := {q : ℝ | ∃ x : Fin m → ℤ, x ≠ 0 ∧ (vecHeight x : ℝ) = q ∧
    ∀ i : Fin m, |(M.mulVec (intVecToReal x)) i| ≤ (vecHeight x : ℝ) ^ (c i - δ)}
  have hunb_S : ∀ R : ℝ, ∃ q ∈ S, R ≤ q := by
    intro R
    obtain ⟨x, hx_ne, hx_R, hx_bd⟩ := hunb_x R
    exact ⟨(vecHeight x : ℝ), ⟨x, hx_ne, rfl, hx_bd⟩, hx_R⟩
  obtain ⟨Q, hQ_mem, hQ0_le, hQ_grow⟩ := exists_rapid_growth_scales hunb_S hp hQ₀ hρ
  let x : Fin p → (Fin m → ℤ) := fun h => (hQ_mem h).choose
  have hx_ne : ∀ h, x h ≠ 0 := fun h => (hQ_mem h).choose_spec.1
  have hx_Q : ∀ h, (vecHeight (x h) : ℝ) = Q h := fun h => (hQ_mem h).choose_spec.2.1
  have hx_bd : ∀ h i, |(M.mulVec (intVecToReal (x h))) i| ≤
      (vecHeight (x h) : ℝ) ^ (c i - δ) := fun h => (hQ_mem h).choose_spec.2.2
  have hQ_ge_Q0 : ∀ h : Fin p, Q₀ ≤ Q h := by
    have hstep : ∀ j : ℕ, (hj : j < p) → Q₀ ≤ Q ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero => intro _; exact hQ0_le
      | succ j ihj =>
        intro hj
        have h1 := ihj (by omega)
        have h2 := hQ_grow ⟨j, by omega⟩ hj
        have hge1 : 1 ≤ Q ⟨j, by omega⟩ := by linarith
        have hself : Q ⟨j, by omega⟩ ≤ Q ⟨j, by omega⟩ ^ ρ := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hρ.le
        exact h1.trans (hself.trans h2)
    intro h; exact hstep h.val h.isLt
  have hhexp_pos : 0 < δ + δ / ((m - 1 : ℕ) : ℝ) := by
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    positivity
  have hdw : ∀ h : Fin p, ∃ w0 : Fin m → ℤ, w0 ≠ 0 ∧
      (∀ q : ℕ, q.Prime → ∃ j : Fin m, ¬ ((q : ℤ) ∣ w0 j)) ∧
      (∀ i : Fin m, |((dualMatrix M).mulVec (intVecToReal w0)) i| ≤
        (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
          (vecHeight (x h) : ℝ) ^ (-δ / ((m - 1 : ℕ) : ℝ)) *
          ((vecHeight (x h) : ℝ) ^ (c i))⁻¹) ∧
      dotProduct (x h) w0 = 0 := by
    intro h
    have hQh_pos : 0 < Q h := by linarith [hQ_ge_Q0 h]
    have hQ_pos' : 0 < (vecHeight (x h) : ℝ) := by rw [hx_Q h]; exact hQh_pos
    have hA_pos : ∀ i : Fin m, 0 < (vecHeight (x h) : ℝ) ^ (c i) :=
      fun i => Real.rpow_pos_of_pos hQ_pos' _
    have hA_prod : ∏ i : Fin m, (vecHeight (x h) : ℝ) ^ (c i) = 1 :=
      prod_rpow_eq_one_of_sum_eq_zero hQ_pos' hc
    have hQ_large : (m : ℝ) * (Nat.factorial m : ℝ) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) <
        (vecHeight (x h) : ℝ) ^ (δ + δ / ((m - 1 : ℕ) : ℝ)) := by
      rw [hx_Q h]
      exact hQ₀_large.trans_le (Real.rpow_le_rpow (by linarith) (hQ_ge_Q0 h) hhexp_pos.le)
    have hx_rew : ∀ i : Fin m, |(M.mulVec (intVecToReal (x h))) i| ≤
        (vecHeight (x h) : ℝ) ^ (-δ) * (vecHeight (x h) : ℝ) ^ (c i) := by
      intro i
      have hmul : (vecHeight (x h) : ℝ) ^ (-δ) * (vecHeight (x h) : ℝ) ^ (c i) =
          (vecHeight (x h) : ℝ) ^ (c i - δ) := by
        rw [← Real.rpow_add hQ_pos']; congr 1; ring
      rw [hmul]; exact hx_bd h i
    exact exists_primitive_dual_normal_of_solution hm M habs _ hA_pos hA_prod
      hQ_pos' hQ_large (hx_ne h) hx_rew
  let w : Fin p → (Fin m → ℤ) := fun h => (hdw h).choose
  refine ⟨x, w, hx_ne, by rwa [hx_Q], fun h hh => by rw [hx_Q, hx_Q]; exact hQ_grow h hh,
    fun h => (hdw h).choose_spec.1,
    fun h => (hdw h).choose_spec.2.1,
    fun h => (hdw h).choose_spec.2.2.2,
    fun h i => (hdw h).choose_spec.2.2.1 i⟩

end Schmidt

end ExactOrderAlgebraic
