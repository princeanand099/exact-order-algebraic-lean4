import ExactOrderAlgebraic.Beresnevich.MinkowskiAndProp1
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Beresnevich (1999) Proposition 1

Elementary proof of the measure bound on
`B_{n,I}(Q, ε) = {x ∈ I : ∃ P ∈ ℤ[X] \ {0}, deg P ≤ n, H(P) ≤ Q, |P(x)| ≤ ε, |P'(x)| ≥ 2|I|⁻¹}`:
its Lebesgue measure is at most `C(n) * ε * Q^n * |I|`.
-/

open scoped Polynomial ENNReal
open MeasureTheory

namespace ExactOrderAlgebraic.Beresnevich

/-! ### 1. Partitioning an interval where `R'` is monotonic and of constant sign -/

/-- If a continuous function `f` has no zeros on an open interval `(u, v)`, then it is
either strictly positive everywhere on `(u, v)` or strictly negative everywhere on `(u, v)`. -/
private lemma continuous_no_zero_const_sign {f : ℝ → ℝ} {u v : ℝ}
    (hcont : ContinuousOn f (Set.Ioo u v))
    (hnozero : ∀ x ∈ Set.Ioo u v, f x ≠ 0) :
    (∀ x ∈ Set.Ioo u v, 0 < f x) ∨ (∀ x ∈ Set.Ioo u v, f x < 0) := by
  by_cases hemp : (Set.Ioo u v).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hemp
    rcases lt_or_gt_of_ne (hnozero x₀ hx₀) with hneg | hpos
    · right
      intro x hx
      by_contra hge; push Not at hge
      have hgt : 0 < f x := lt_of_le_of_ne hge (Ne.symm (hnozero x hx))
      have hsub : Set.uIcc x₀ x ⊆ Set.Ioo u v := by
        intro y hy
        rw [Set.mem_uIcc] at hy
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hx₀.1, hx.1], by linarith [hx₀.2, hx.2]⟩
      have h0 : (0 : ℝ) ∈ Set.Icc (f x₀) (f x) := ⟨hneg.le, hgt.le⟩
      rcases le_total x₀ x with hle | hle
      · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hle (hcont.mono (by
          intro y hy; exact hsub (Set.Icc_subset_uIcc hy))) h0
        exact hnozero c (hsub (Set.Icc_subset_uIcc hc)) hfc
      · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hle (hcont.mono (by
          intro y hy; exact hsub (Set.Icc_subset_uIcc' hy))) h0
        exact hnozero c (hsub (Set.Icc_subset_uIcc' hc)) hfc
    · left
      intro x hx
      by_contra hle; push Not at hle
      have hlt : f x < 0 := lt_of_le_of_ne hle (hnozero x hx)
      have hsub : Set.uIcc x₀ x ⊆ Set.Ioo u v := by
        intro y hy
        rw [Set.mem_uIcc] at hy
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hx₀.1, hx.1], by linarith [hx₀.2, hx.2]⟩
      have h0 : (0 : ℝ) ∈ Set.Icc (f x) (f x₀) := ⟨hlt.le, hpos.le⟩
      rcases le_total x₀ x with hle' | hle'
      · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hle' (hcont.mono (by
          intro y hy; exact hsub (Set.Icc_subset_uIcc hy))) h0
        exact hnozero c (hsub (Set.Icc_subset_uIcc hc)) hfc
      · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hle' (hcont.mono (by
          intro y hy; exact hsub (Set.Icc_subset_uIcc' hy))) h0
        exact hnozero c (hsub (Set.Icc_subset_uIcc' hc)) hfc
  · left; intro x hx; exact absurd ⟨x, hx⟩ hemp

/-- Sum of `|R'(α)|⁻¹` over consecutive roots of `R + a₀` on a subinterval `[u, v]`
where `R'` has constant sign and `|R'|` is monotone. -/
private lemma sum_inv_abs_deriv_on_interval (R : ℤ[X]) {u v : ℝ} (huv : u ≤ v)
    {Ilen : ℝ} (hIlen : 0 < Ilen)
    (habs_mono : MonotoneOn (fun x => |derivR R x|) (Set.Icc u v) ∨
      AntitoneOn (fun x => |derivR R x|) (Set.Icc u v))
    (hsign : (∀ x ∈ Set.Ioo u v, 0 < derivR R x) ∨ (∀ x ∈ Set.Ioo u v, derivR R x < 0))
    (Z : Finset ℝ)
    (hZ_mem : ∀ α ∈ Z, α ∈ Set.Icc u v)
    (hZ_int : ∀ α ∈ Z, ∃ a₀ : ℤ, evalR R α + (a₀ : ℝ) = 0)
    (hZ_lb : ∀ α ∈ Z, Ilen⁻¹ ≤ |derivR R α|) :
    ∑ α ∈ Z, |derivR R α|⁻¹ ≤ (v - u) + Ilen := by
  by_cases hZ_empty : Z.card = 0
  · rw [Finset.card_eq_zero.mp hZ_empty]; simp; linarith
  · let L : List ℝ := Z.sort (· ≤ ·)
    have hL_len : L.length = Z.card := Finset.length_sort _
    have hL_sorted : L.Pairwise (· < ·) := by
      have hnd : L.Nodup := Finset.sort_nodup _ _
      have hs : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      exact (hs.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have hL_mem : ∀ i : Fin L.length, L[i] ∈ Z := by
      intro i
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
    have hsum_eq : ∑ α ∈ Z, |derivR R α|⁻¹ = ∑ i : Fin L.length, |derivR R L[i]|⁻¹ := by
      have hmap : (L.map (fun α => |derivR R α|⁻¹)).sum = ∑ α ∈ Z, |derivR R α|⁻¹ := by
        have hperm : L.toFinset = Z := by ext x; simp [L]
        rw [← hperm, List.sum_toFinset _ (Finset.sort_nodup _ _)]
      rw [← hmap, ← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) (fun i _ _ => by simp)
    rw [hsum_eq]
    -- Helper: for any adjacent pair i, i+1, `1 ≤ |R'(η)| * (L[i+1] - L[i])` for some η ∈ (L[i], L[i+1])
    have hpair : ∀ (j : ℕ) (hj : j + 1 < L.length),
        ∃ η ∈ Set.Ioo L[j] L[j + 1], 1 ≤ |derivR R η| * (L[j + 1] - L[j]) := by
      intro j hj
      have hlt : L[j] < L[j + 1] := List.pairwise_iff_getElem.mp hL_sorted j (j + 1) (by omega) hj (by omega)
      have hmem1 := hL_mem ⟨j, by omega⟩
      have hmem2 := hL_mem ⟨j + 1, hj⟩
      obtain ⟨a₁, ha₁⟩ := hZ_int L[j] hmem1
      obtain ⟨a₂, ha₂⟩ := hZ_int L[j + 1] hmem2
      have hcont : ContinuousOn (evalR R) (Set.Icc L[j] L[j + 1]) :=
        (R.map (Int.castRingHom ℝ)).continuous.continuousOn
      obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope (evalR R) hlt hcont
        (fun z _ => (hasDerivAt_evalR R z).differentiableAt.differentiableWithinAt)
      rw [(hasDerivAt_evalR R η).deriv] at hslope
      have hdiff_ne : a₁ ≠ a₂ := by
        intro heq
        subst heq
        have hReq : evalR R L[j + 1] - evalR R L[j] = 0 := by linarith
        have hpos_sub : 0 < L[j + 1] - L[j] := sub_pos.mpr hlt
        rw [hReq, zero_div] at hslope
        have hη_in : η ∈ Set.Ioo u v :=
          ⟨lt_of_le_of_lt (hZ_mem _ hmem1).1 hη.1, lt_of_lt_of_le hη.2 (hZ_mem _ hmem2).2⟩
        rcases hsign with hp | hn
        · linarith [hp η hη_in]
        · linarith [hn η hη_in]
      have hge1 : (1 : ℝ) ≤ |evalR R L[j + 1] - evalR R L[j]| := by
        have h1 : evalR R L[j + 1] - evalR R L[j] = ((a₁ - a₂ : ℤ) : ℝ) := by push_cast; linarith
        rw [h1]
        have : (1 : ℤ) ≤ |a₁ - a₂| := Int.one_le_abs (sub_ne_zero.mpr hdiff_ne)
        exact_mod_cast this
      refine ⟨η, hη, ?_⟩
      have hpos_sub : 0 < L[j + 1] - L[j] := sub_pos.mpr hlt
      have heq_mul : evalR R L[j + 1] - evalR R L[j] = derivR R η * (L[j + 1] - L[j]) := by
        field_simp [ne_of_gt hpos_sub] at hslope; linarith
      rw [heq_mul, abs_mul, abs_of_pos hpos_sub] at hge1
      exact hge1
    set k := L.length
    have hk_pos : 0 < k := by omega
    rcases habs_mono with hmono | hanti
    · -- Non-decreasing |R'|: pull out i = 0, bound i = j + 1 by L[j+1] - L[j]
      have hterm0 : |derivR R L[0]|⁻¹ ≤ Ilen := by
        have := hZ_lb L[0] (hL_mem ⟨0, hk_pos⟩)
        have hinv := inv_anti₀ (inv_pos.mpr hIlen) this
        rwa [inv_inv] at hinv
      have hrest : ∀ (j : ℕ) (hj : j + 1 < k),
          |derivR R L[j + 1]|⁻¹ ≤ L[j + 1] - L[j] := by
        intro j hj
        obtain ⟨η, hη, h1⟩ := hpair j hj
        have hη_in : η ∈ Set.Icc u v :=
          ⟨(hZ_mem _ (hL_mem ⟨j, by omega⟩)).1.trans hη.1.le,
           hη.2.le.trans (hZ_mem _ (hL_mem ⟨j + 1, hj⟩)).2⟩
        have hle : |derivR R η| ≤ |derivR R L[j + 1]| :=
          hmono hη_in (hZ_mem _ (hL_mem ⟨j + 1, hj⟩)) hη.2.le
        have hpos : 0 < |derivR R L[j + 1]| := lt_of_lt_of_le (inv_pos.mpr hIlen)
          (hZ_lb _ (hL_mem ⟨j + 1, hj⟩))
        have h1' : 1 ≤ |derivR R L[j + 1]| * (L[j + 1] - L[j]) :=
          h1.trans (mul_le_mul_of_nonneg_right hle (by linarith [hη.1, hη.2]))
        exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
      have htelescope : ∑ j ∈ Finset.range (k - 1),
          (if hj : j + 1 < k then L[j + 1] - L[j] else 0) =
          L[k - 1] - L[0] := by
        have hgen : ∀ m : ℕ, (hm : m < k) →
            ∑ j ∈ Finset.range m, (if hj : j + 1 < k then L[j + 1] - L[j] else 0) =
              L[m] - L[0] := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hm]
            ring
        exact hgen (k - 1) (by omega)
      calc ∑ i : Fin k, |derivR R L[i]|⁻¹
          = ∑ i ∈ Finset.range k, (if hi : i < k then |derivR R L[i]|⁻¹ else 0) :=
              Finset.sum_fin_eq_sum_range (fun i : Fin k => |derivR R L[i]|⁻¹)
        _ = |derivR R L[0]|⁻¹ +
              ∑ j ∈ Finset.range (k - 1), (if hj : j + 1 < k then |derivR R L[j + 1]|⁻¹ else 0) := by
              have hsplit : Finset.range k = insert 0 ((Finset.range (k - 1)).image (· + 1)) := by
                ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
                constructor
                · intro hx
                  by_cases hx0 : x = 0
                  · exact Or.inl hx0
                  · exact Or.inr ⟨x - 1, by omega, by omega⟩
                · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
              conv_lhs => rw [hsplit]
              rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
              simp [hk_pos]
        _ ≤ Ilen + ∑ j ∈ Finset.range (k - 1),
              (if hj : j + 1 < k then L[j + 1] - L[j] else 0) := by
              apply add_le_add hterm0
              apply Finset.sum_le_sum; intro j _
              split_ifs with hj
              · exact hrest j hj
              · rfl
        _ = Ilen + (L[k - 1] - L[0]) := by rw [htelescope]
        _ ≤ (v - u) + Ilen := by
              have hlo : u ≤ L[0] := (hZ_mem _ (hL_mem ⟨0, hk_pos⟩)).1
              have hhi : L[k - 1] ≤ v := (hZ_mem _ (hL_mem ⟨k - 1, by omega⟩)).2
              linarith
    · -- Non-increasing |R'|: pull out i = k - 1, bound i = j by L[j+1] - L[j]
      have hterm_last : |derivR R L[k - 1]|⁻¹ ≤ Ilen := by
        have := hZ_lb L[k - 1] (hL_mem ⟨k - 1, by omega⟩)
        have hinv := inv_anti₀ (inv_pos.mpr hIlen) this
        rwa [inv_inv] at hinv
      have hrest : ∀ (j : ℕ) (hj : j + 1 < k),
          |derivR R L[j]|⁻¹ ≤ L[j + 1] - L[j] := by
        intro j hj
        obtain ⟨η, hη, h1⟩ := hpair j hj
        have hη_in : η ∈ Set.Icc u v :=
          ⟨(hZ_mem _ (hL_mem ⟨j, by omega⟩)).1.trans hη.1.le,
           hη.2.le.trans (hZ_mem _ (hL_mem ⟨j + 1, hj⟩)).2⟩
        have hle : |derivR R η| ≤ |derivR R L[j]| :=
          hanti (hZ_mem _ (hL_mem ⟨j, by omega⟩)) hη_in hη.1.le
        have hpos : 0 < |derivR R L[j]| := lt_of_lt_of_le (inv_pos.mpr hIlen)
          (hZ_lb _ (hL_mem ⟨j, by omega⟩))
        have h1' : 1 ≤ |derivR R L[j]| * (L[j + 1] - L[j]) :=
          h1.trans (mul_le_mul_of_nonneg_right hle (by linarith [hη.1, hη.2]))
        exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
      have htelescope : ∑ j ∈ Finset.range (k - 1),
          (if hj : j + 1 < k then L[j + 1] - L[j] else 0) =
          L[k - 1] - L[0] := by
        have hgen : ∀ m : ℕ, (hm : m < k) →
            ∑ j ∈ Finset.range m, (if hj : j + 1 < k then L[j + 1] - L[j] else 0) =
              L[m] - L[0] := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hm]
            ring
        exact hgen (k - 1) (by omega)
      calc ∑ i : Fin k, |derivR R L[i]|⁻¹
          = ∑ i ∈ Finset.range k, (if hi : i < k then |derivR R L[i]|⁻¹ else 0) :=
              Finset.sum_fin_eq_sum_range (fun i : Fin k => |derivR R L[i]|⁻¹)
        _ = (∑ j ∈ Finset.range (k - 1), (if hj : j < k then |derivR R L[j]|⁻¹ else 0)) +
              |derivR R L[k - 1]|⁻¹ := by
              have hsplit : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
                ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
              conv_lhs => rw [hsplit]
              rw [Finset.sum_insert (by simp), add_comm]
              simp [show k - 1 < k by omega]
        _ ≤ (∑ j ∈ Finset.range (k - 1), (if hj : j + 1 < k then L[j + 1] - L[j] else 0)) +
              Ilen := by
              apply add_le_add _ hterm_last
              apply Finset.sum_le_sum; intro j hj_mem
              have hj1 : j + 1 < k := by rw [Finset.mem_range] at hj_mem; omega
              rw [dite_eq_left (by omega), dite_eq_left hj1]
              exact hrest j hj1
        _ = (L[k - 1] - L[0]) + Ilen := by rw [htelescope]
        _ ≤ (v - u) + Ilen := by
              have hlo : u ≤ L[0] := (hZ_mem _ (hL_mem ⟨0, hk_pos⟩)).1
              have hhi : L[k - 1] ≤ v := (hZ_mem _ (hL_mem ⟨k - 1, by omega⟩)).2
              linarith

/-! ### 2. Measure bound for a fixed non-constant part `R` -/

/-- For a fixed `R ∈ ℤ[X]` with `R.natDegree ≤ n` and `R ≠ 0`, the sum of
`|derivR R α|⁻¹` over all roots `α ∈ [a, b]` of `R + a₀` (`a₀ ∈ ℤ`, `|a₀| ≤ Q`)
with `|derivR R α| ≥ (b - a)⁻¹` is at most `(2 * n) * (b - a)`. -/
lemma measure_fixed_R_le (R : ℤ[X]) {n Q : ℕ} (hn : 1 ≤ n) (hR_deg : R.natDegree ≤ n)
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hR_const : Polynomial.derivative R ≠ 0) :
    let Z : Finset ℝ :=
      (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).biUnion (fun a₀ =>
        ((R + Polynomial.C a₀).map (Int.castRingHom ℝ)).roots.toFinset.filter
          (fun α => α ∈ Set.Icc a b ∧ (b - a)⁻¹ ≤ |derivR R α|))
    volume (⋃ α ∈ Z, Set.Icc (α - 4 * ε / |derivR R α|) (α + 4 * ε / |derivR R α|)) ≤
      ENNReal.ofReal (32 * (n : ℝ) * ε * (b - a)) := by
  intro Z
  have hIlen : 0 < b - a := sub_pos.mpr hab
  let d1R : ℝ[X] := (Polynomial.derivative R).map (Int.castRingHom ℝ)
  let d2R : ℝ[X] := (Polynomial.derivative (Polynomial.derivative R)).map (Int.castRingHom ℝ)
  have hd1_ne : d1R ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hR_const
  let pts : Finset ℝ :=
    ({a, b} : Finset ℝ) ∪
    (d1R.roots.toFinset.filter (· ∈ Set.Ioo a b)) ∪
    (d2R.roots.toFinset.filter (· ∈ Set.Ioo a b))
  let W : List ℝ := pts.sort (· ≤ ·)
  have hW_sorted : W.Pairwise (· < ·) := by
    have hnd : W.Nodup := Finset.sort_nodup _ _
    have hs : W.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    exact (hs.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hW_len_le : W.length ≤ 2 * n + 2 := by
    rw [Finset.length_sort]
    have h1 : d1R.roots.toFinset.card ≤ n := by
      calc d1R.roots.toFinset.card
          ≤ d1R.roots.card := Multiset.toFinset_card_le _
        _ ≤ d1R.natDegree := Polynomial.card_roots' _
        _ ≤ (Polynomial.derivative R).natDegree := Polynomial.natDegree_map_le
        _ ≤ R.natDegree := (Polynomial.natDegree_derivative_le R).trans (Nat.sub_le _ _)
        _ ≤ n := hR_deg
    have h2 : d2R.roots.toFinset.card ≤ n := by
      calc d2R.roots.toFinset.card
          ≤ d2R.roots.card := Multiset.toFinset_card_le _
        _ ≤ d2R.natDegree := Polynomial.card_roots' _
        _ ≤ (Polynomial.derivative (Polynomial.derivative R)).natDegree := Polynomial.natDegree_map_le
        _ ≤ (Polynomial.derivative R).natDegree :=
            (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)
        _ ≤ R.natDegree := (Polynomial.natDegree_derivative_le R).trans (Nat.sub_le _ _)
        _ ≤ n := hR_deg
    calc pts.card
        ≤ ({a, b} : Finset ℝ).card +
            (d1R.roots.toFinset.filter (· ∈ Set.Ioo a b)).card +
            (d2R.roots.toFinset.filter (· ∈ Set.Ioo a b)).card := by
            calc pts.card
                ≤ (({a, b} : Finset ℝ) ∪ (d1R.roots.toFinset.filter (· ∈ Set.Ioo a b))).card +
                    (d2R.roots.toFinset.filter (· ∈ Set.Ioo a b)).card := Finset.card_union_le _ _
              _ ≤ ({a, b} : Finset ℝ).card +
                    (d1R.roots.toFinset.filter (· ∈ Set.Ioo a b)).card +
                    (d2R.roots.toFinset.filter (· ∈ Set.Ioo a b)).card := by
                  have h := Finset.card_union_le
                    ({a, b} : Finset ℝ) (d1R.roots.toFinset.filter (· ∈ Set.Ioo a b))
                  omega
      _ ≤ 2 + d1R.roots.toFinset.card + d2R.roots.toFinset.card := by
            have hc2 : ({a, b} : Finset ℝ).card ≤ 2 := Finset.card_le_two
            have hf1 := Finset.card_filter_le d1R.roots.toFinset (· ∈ Set.Ioo a b)
            have hf2 := Finset.card_filter_le d2R.roots.toFinset (· ∈ Set.Ioo a b)
            omega
      _ ≤ 2 * n + 2 := by omega
  have hW_mem_Icc : ∀ x ∈ W, x ∈ Set.Icc a b := by
    intro x hx
    rw [Finset.mem_sort] at hx
    simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter] at hx
    rcases hx with ((rfl | rfl) | ⟨_, h⟩) | ⟨_, h⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨h.1.le, h.2.le⟩
    · exact ⟨h.1.le, h.2.le⟩
  have hW_ge2 : 2 ≤ W.length := by
    rw [Finset.length_sort]
    have ha_in : a ∈ pts := by simp [pts]
    have hb_in : b ∈ pts := by simp [pts]
    have hsub : ({a, b} : Finset ℝ) ⊆ pts := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair (ne_of_lt hab)).symm
      _ ≤ pts.card := Finset.card_le_card hsub
  have hW_first : W[0]'(by omega) = a := by
    have ha_in : a ∈ W := (Finset.mem_sort (· ≤ ·)).mpr (by simp [pts])
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha_in
    have hle : W[0]'(by omega) ≤ a := by
      have : W[0]'(by omega) ≤ W[i] := by
        by_cases hi0 : i = 0
        · subst hi0; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hW_sorted 0 i (by omega) hi (by omega)).le
      linarith
    exact le_antisymm hle (hW_mem_Icc _ (List.getElem_mem (by omega))).1
  have hW_last : W[W.length - 1]'(by omega) = b := by
    have hb_in : b ∈ W := (Finset.mem_sort (· ≤ ·)).mpr (by simp [pts])
    obtain ⟨i, hi, hib⟩ := List.mem_iff_getElem.mp hb_in
    have hle : b ≤ W[W.length - 1]'(by omega) := by
      have : W[i] ≤ W[W.length - 1]'(by omega) := by
        by_cases hil : i = W.length - 1
        · subst hil; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hW_sorted i (W.length - 1) hi (by omega) (by omega)).le
      linarith
    exact le_antisymm (hW_mem_Icc _ (List.getElem_mem (by omega))).2 hle
  -- Cover Z by the intervals [W[j], W[j+1]]
  let Zsub (j : ℕ) : Finset ℝ :=
    if hj : j + 1 < W.length then Z.filter (fun α => α ∈ Set.Icc W[j] W[j + 1]) else ∅
  have hZ_cover : Z ⊆ (Finset.range (W.length - 1)).biUnion Zsub := by
    intro α hα
    have hα_in : α ∈ Set.Icc W[0] W[W.length - 1] := by
      rw [hW_first, hW_last]
      simp only [Z, Finset.mem_biUnion, Finset.mem_filter] at hα
      rcases hα with ⟨_, _, h⟩
      exact h.2.1
    -- Find j such that W[j] ≤ α ≤ W[j+1]
    have hex : ∃ j ∈ Finset.range (W.length - 1),
        ∃ hj : j + 1 < W.length, α ∈ Set.Icc W[j] W[j + 1] := by
      have hgen : ∀ m : ℕ, (hm : m < W.length) → W[0] ≤ α → α ≤ W[m] → 1 ≤ m →
          ∃ j < m, ∃ hj : j + 1 < W.length, α ∈ Set.Icc W[j] W[j + 1] := by
        intro m hm hlo hhi hm1
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; exact ⟨0, by omega, hm, hlo, hhi⟩
          · by_cases hle : α ≤ W[m]
            · obtain ⟨j, hjm, hj, hmem⟩ := ih (by omega) hlo hle (by omega)
              exact ⟨j, by omega, hj, hmem⟩
            · exact ⟨m, by omega, hm, (lt_of_not_ge hle).le, hhi⟩
      obtain ⟨j, hj_lt, hj, hmem⟩ := hgen (W.length - 1) (by omega) hα_in.1 hα_in.2 (by omega)
      exact ⟨j, Finset.mem_range.mpr hj_lt, hj, hmem⟩
    obtain ⟨j, hj_mem, hj, hα_sub⟩ := hex
    rw [Finset.mem_biUnion]
    exact ⟨j, hj_mem, by simp only [Zsub, dite_eq_left hj, Finset.mem_filter]; exact ⟨hα, hα_sub⟩⟩
  have hsum_Z_le : ∑ α ∈ Z, |derivR R α|⁻¹ ≤ (4 * n : ℝ) * (b - a) := by
    calc ∑ α ∈ Z, |derivR R α|⁻¹
        ≤ ∑ α ∈ (Finset.range (W.length - 1)).biUnion Zsub, |derivR R α|⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hZ_cover (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ Finset.range (W.length - 1), ∑ α ∈ Zsub j, |derivR R α|⁻¹ := by
          have : ∀ s : Finset ℕ,
              ∑ α ∈ s.biUnion Zsub, |derivR R α|⁻¹ ≤ ∑ j ∈ s, ∑ α ∈ Zsub j, |derivR R α|⁻¹ := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert j s hjs ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert hjs]
              calc ∑ α ∈ Zsub j ∪ s.biUnion Zsub, |derivR R α|⁻¹
                  ≤ ∑ α ∈ Zsub j, |derivR R α|⁻¹ + ∑ α ∈ s.biUnion Zsub, |derivR R α|⁻¹ := by
                    have h := Finset.sum_union_inter (s₁ := Zsub j) (s₂ := s.biUnion Zsub)
                      (f := fun α => |derivR R α|⁻¹)
                    have hnn : 0 ≤ ∑ α ∈ Zsub j ∩ s.biUnion Zsub, |derivR R α|⁻¹ :=
                      Finset.sum_nonneg (fun _ _ => by positivity)
                    linarith
                _ ≤ ∑ α ∈ Zsub j, |derivR R α|⁻¹ + ∑ j ∈ s, ∑ α ∈ Zsub j, |derivR R α|⁻¹ :=
                    add_le_add_right ih _
          exact this _
      _ ≤ ∑ j ∈ Finset.range (W.length - 1),
            ((if hj : j + 1 < W.length then W[j + 1] - W[j] else 0) + (b - a)) := by
          apply Finset.sum_le_sum
          intro j hj_mem
          have hj : j + 1 < W.length := by rw [Finset.mem_range] at hj_mem; omega
          simp only [Zsub, dite_eq_left hj]
          have hno1 : ∀ x ∈ Set.Ioo W[j] W[j + 1], derivR R x ≠ 0 := by
            intro x hx hz
            have hx_in_Ioo : x ∈ Set.Ioo a b :=
              ⟨lt_of_le_of_lt (hW_mem_Icc _ (List.getElem_mem (by omega))).1 hx.1,
               lt_of_lt_of_le hx.2 (hW_mem_Icc _ (List.getElem_mem hj)).2⟩
            have hx_pts : x ∈ pts := by
              simp only [pts, Finset.mem_union, Finset.mem_filter]
              left; right
              refine ⟨?_, hx_in_Ioo⟩
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hd1_ne, Polynomial.IsRoot.def]
              exact hz
            obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx_pts)
            by_cases h1 : i ≤ j
            · have : W[i] ≤ W[j] := by
                by_cases heq : i = j
                · subst heq; exact le_rfl
                · exact (List.pairwise_iff_getElem.mp hW_sorted i j hi (by omega) (by omega)).le
              linarith [hx.1, hix]
            · have : W[j + 1] ≤ W[i] := by
                by_cases heq : j + 1 = i
                · subst heq; exact le_rfl
                · exact (List.pairwise_iff_getElem.mp hW_sorted (j + 1) i hj hi (by omega)).le
              linarith [hx.2, hix]
          have hsign := continuous_no_zero_const_sign
            (Polynomial.derivative R |>.map (Int.castRingHom ℝ) |>.continuous.continuousOn) hno1
          -- `derivR R` is monotone or antitone on `[W[j], W[j+1]]`
          have hd1_mono : MonotoneOn (derivR R) (Set.Icc W[j] W[j + 1]) ∨
              AntitoneOn (derivR R) (Set.Icc W[j] W[j + 1]) := by
            by_cases hd2_zero : d2R = 0
            · left
              intro x hx y hy _
              have hconst : ∀ z, derivR (Polynomial.derivative R) z = 0 := by
                intro z; unfold derivR; change d2R.eval z = 0; simp [hd2_zero]
              have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                (f := derivR R) (f' := derivR (Polynomial.derivative R))
                (s := Set.Icc W[j] W[j + 1]) (C := 0)
                (fun z _ => (hasDerivAt_derivR R z).hasDerivWithinAt)
                (fun z _ => by simp [hconst z])
                (convex_Icc _ _) hx hy
              have : derivR R y - derivR R x = 0 := by
                rw [Real.norm_eq_abs, zero_mul] at hmv
                exact abs_nonpos_iff.mp hmv
              linarith
            · have hno2 : ∀ x ∈ Set.Ioo W[j] W[j + 1], derivR (Polynomial.derivative R) x ≠ 0 := by
                intro x hx hz
                have hx_in_Ioo : x ∈ Set.Ioo a b :=
                  ⟨lt_of_le_of_lt (hW_mem_Icc _ (List.getElem_mem (by omega))).1 hx.1,
                   lt_of_lt_of_le hx.2 (hW_mem_Icc _ (List.getElem_mem hj)).2⟩
                have hx_pts : x ∈ pts := by
                  simp only [pts, Finset.mem_union, Finset.mem_filter]
                  right
                  refine ⟨?_, hx_in_Ioo⟩
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots hd2_zero, Polynomial.IsRoot.def]
                  exact hz
                obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx_pts)
                by_cases h1 : i ≤ j
                · have : W[i] ≤ W[j] := by
                    by_cases heq : i = j
                    · subst heq; exact le_rfl
                    · exact (List.pairwise_iff_getElem.mp hW_sorted i j hi (by omega) (by omega)).le
                  linarith [hx.1, hix]
                · have : W[j + 1] ≤ W[i] := by
                    by_cases heq : j + 1 = i
                    · subst heq; exact le_rfl
                    · exact (List.pairwise_iff_getElem.mp hW_sorted (j + 1) i hj hi (by omega)).le
                  linarith [hx.2, hix]
              have hsign2 := continuous_no_zero_const_sign
                (d2R.continuous.continuousOn) hno2
              rcases hsign2 with hp2 | hn2
              · left
                exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
                  ((Polynomial.derivative R).map (Int.castRingHom ℝ)).continuous.continuousOn
                  (fun x _ => (hasDerivAt_derivR R x).differentiableAt.differentiableWithinAt)
                  (fun x hx => by
                    rw [interior_Icc] at hx
                    rw [(hasDerivAt_derivR R x).deriv]
                    exact (hp2 x hx).le)
              · right
                exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
                  ((Polynomial.derivative R).map (Int.castRingHom ℝ)).continuous.continuousOn
                  (fun x _ => (hasDerivAt_derivR R x).differentiableAt.differentiableWithinAt)
                  (fun x hx => by
                    rw [interior_Icc] at hx
                    rw [(hasDerivAt_derivR R x).deriv]
                    exact (hn2 x hx).le)
          -- Combine constant sign of `derivR R` on `(W[j], W[j+1])` with monotonicity of `derivR R`
          have habs_mono : MonotoneOn (fun x => |derivR R x|) (Set.Icc W[j] W[j + 1]) ∨
              AntitoneOn (fun x => |derivR R x|) (Set.Icc W[j] W[j + 1]) := by
            have hcont_d1 : Continuous (derivR R) :=
              ((Polynomial.derivative R).map (Int.castRingHom ℝ)).continuous
            rcases hsign with hp | hn
            · have hnn : ∀ x ∈ Set.Icc W[j] W[j + 1], 0 ≤ derivR R x := by
                intro x hx
                have hcl : Set.Icc W[j] W[j + 1] = closure (Set.Ioo W[j] W[j + 1]) :=
                  (closure_Ioo (ne_of_lt (List.pairwise_iff_getElem.mp hW_sorted j (j + 1)
                    (by omega) hj (by omega)))).symm
                have hx_cl : x ∈ closure (Set.Ioo W[j] W[j + 1]) := hcl ▸ hx
                exact (isClosed_le continuous_const hcont_d1).closure_subset_iff.mpr
                  (fun y hy => (hp y hy).le) hx_cl
              rcases hd1_mono with hm | ha
              · left; intro x hx y hy hxy
                dsimp only
                rw [abs_of_nonneg (hnn x hx), abs_of_nonneg (hnn y hy)]
                exact hm hx hy hxy
              · right; intro x hx y hy hxy
                dsimp only
                rw [abs_of_nonneg (hnn x hx), abs_of_nonneg (hnn y hy)]
                exact ha hx hy hxy
            · have hnp : ∀ x ∈ Set.Icc W[j] W[j + 1], derivR R x ≤ 0 := by
                intro x hx
                have hcl : Set.Icc W[j] W[j + 1] = closure (Set.Ioo W[j] W[j + 1]) :=
                  (closure_Ioo (ne_of_lt (List.pairwise_iff_getElem.mp hW_sorted j (j + 1)
                    (by omega) hj (by omega)))).symm
                have hx_cl : x ∈ closure (Set.Ioo W[j] W[j + 1]) := hcl ▸ hx
                exact (isClosed_le hcont_d1 continuous_const).closure_subset_iff.mpr
                  (fun y hy => (hn y hy).le) hx_cl
              rcases hd1_mono with hm | ha
              · right; intro x hx y hy hxy
                dsimp only
                rw [abs_of_nonpos (hnp x hx), abs_of_nonpos (hnp y hy)]
                exact neg_le_neg (hm hx hy hxy)
              · left; intro x hx y hy hxy
                dsimp only
                rw [abs_of_nonpos (hnp x hx), abs_of_nonpos (hnp y hy)]
                exact neg_le_neg (ha hx hy hxy)
          apply sum_inv_abs_deriv_on_interval R
            (List.pairwise_iff_getElem.mp hW_sorted j (j + 1) (by omega) hj (by omega)).le
            hIlen habs_mono hsign
          · intro α hα; exact (Finset.mem_filter.mp hα).2
          · intro α hα
            have hαZ := (Finset.mem_filter.mp hα).1
            simp only [Z, Finset.mem_biUnion, Finset.mem_filter] at hαZ
            rcases hαZ with ⟨a₀, _, hroot, _⟩
            refine ⟨a₀, ?_⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots
              ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr (by
                intro h0
                have := congr_arg Polynomial.derivative h0
                rw [map_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_zero] at this
                exact hR_const this)), Polynomial.IsRoot.def] at hroot
            simpa [evalR] using hroot
          · intro α hα
            have hαZ := (Finset.mem_filter.mp hα).1
            simp only [Z, Finset.mem_biUnion, Finset.mem_filter] at hαZ
            rcases hαZ with ⟨_, _, _, _, hlb⟩
            exact hlb
      _ = (b - a) + ((W.length - 1 : ℕ) : ℝ) * (b - a) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · have hgen : ∀ m : ℕ, (hm : m < W.length) →
                ∑ j ∈ Finset.range m, (if hj : j + 1 < W.length then W[j + 1] - W[j] else 0) =
                  W[m] - W[0] := by
              intro m hm
              induction m with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hm]; ring
            rw [hgen (W.length - 1) (by omega), hW_first, hW_last]
          · simp; ring
      _ ≤ (4 * n : ℝ) * (b - a) := by
          have hs : ((W.length - 1 : ℕ) : ℝ) ≤ (2 * n + 1 : ℝ) := by
            have : W.length - 1 ≤ 2 * n + 1 := by omega
            exact_mod_cast this
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
  calc volume (⋃ α ∈ Z, Set.Icc (α - 4 * ε / |derivR R α|) (α + 4 * ε / |derivR R α|))
      ≤ ∑ α ∈ Z, volume (Set.Icc (α - 4 * ε / |derivR R α|) (α + 4 * ε / |derivR R α|)) :=
        measure_biUnion_finset_le Z _
    _ = ∑ α ∈ Z, ENNReal.ofReal (8 * ε * |derivR R α|⁻¹) := by
        apply Finset.sum_congr rfl
        intro α _
        rw [Real.volume_Icc]
        congr 1; ring
    _ = ENNReal.ofReal (∑ α ∈ Z, 8 * ε * |derivR R α|⁻¹) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity)]
    _ = ENNReal.ofReal (8 * ε * ∑ α ∈ Z, |derivR R α|⁻¹) := by
        rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (8 * ε * ((4 * n : ℝ) * (b - a))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_Z_le (by positivity))
    _ = ENNReal.ofReal (32 * (n : ℝ) * ε * (b - a)) := by
        congr 1; ring

/-- **Beresnevich (1999), Proposition 1**:
For `I = [a, b] ⊆ [-1/2, 1/2]`, `Q ≥ 1`, `ε > 0` satisfying `4 * n^4 * Q * (b - a)^2 * ε ≤ 1`,
the measure of
`B_{n,I}(Q, ε) = {x ∈ [a, b] : ∃ P ∈ boundedPolys n Q, P ≠ 0, |P(x)| ≤ ε, |P'(x)| ≥ 2 * (b - a)⁻¹}`
is at most `4 * ε * (b - a) + 32 * n * (2 * Q + 1)^n * ε * (b - a)`. -/
theorem measure_B1_le {n Q : ℕ} (hn : 1 ≤ n) {a b ε : ℝ}
    (ha : -(1 / 2 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hε : 0 < ε)
    (hsmall : 4 * (n : ℝ) ^ 4 * (Q : ℝ) * (b - a) ^ 2 * ε ≤ 1) :
    volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ ε ∧ 2 * (b - a)⁻¹ ≤ |derivR P x|} ≤
      ENNReal.ofReal ((4 + 32 * (n : ℝ) * ((2 * Q + 1 : ℕ) : ℝ) ^ n) * ε * (b - a)) := by
  have hIlen : 0 < b - a := sub_pos.mpr hab
  let δ : ℝ := 2 * ε * (b - a)
  let Iend : Set ℝ := Set.Icc a (a + δ) ∪ Set.Icc (b - δ) b
  let Rset : Finset ℤ[X] :=
    ((boundedPolys n Q).filter (fun R => R.coeff 0 = 0 ∧ Polynomial.derivative R ≠ 0))
  let Zof (R : ℤ[X]) : Finset ℝ :=
    (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).biUnion (fun a₀ =>
      ((R + Polynomial.C a₀).map (Int.castRingHom ℝ)).roots.toFinset.filter
        (fun α => α ∈ Set.Icc a b ∧ (b - a)⁻¹ ≤ |derivR R α|))
  let Bmain : Set ℝ :=
    ⋃ R ∈ Rset, ⋃ α ∈ Zof R, Set.Icc (α - 4 * ε / |derivR R α|) (α + 4 * ε / |derivR R α|)
  have hsub : {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
      |evalR P x| ≤ ε ∧ 2 * (b - a)⁻¹ ≤ |derivR P x|} ⊆ Iend ∪ Bmain := by
    intro x ⟨hxI, P, hPmem, hPev, hPdv⟩
    by_cases hend : x ≤ a + δ ∨ b - δ ≤ x
    · left
      rcases hend with h1 | h2
      · exact Or.inl ⟨hxI.1, h1⟩
      · exact Or.inr ⟨h2, hxI.2⟩
    · right
      push Not at hend
      have hP_bd := mem_boundedPolys_iff.mp (Finset.mem_of_mem_erase hPmem)
      have hP_d_pos : 0 < |derivR P x| := lt_of_lt_of_le (by positivity) hPdv
      have hstep_le : 2 * ε / |derivR P x| ≤ δ := by
        rw [div_le_iff₀ hP_d_pos]
        have : 1 ≤ |derivR P x| * (b - a) := by
          have := mul_le_mul_of_nonneg_right hPdv hIlen.le
          rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hIlen), mul_one] at this
          linarith
        dsimp [δ]
        nlinarith
      have hsub_I : Set.Icc (x - 2 * ε / |derivR P x|) (x + 2 * ε / |derivR P x|) ⊆ Set.Icc a b := by
        intro y hy
        exact ⟨by linarith [hy.1, hend.1, hstep_le], by linarith [hy.2, hend.2, hstep_le]⟩
      have hsec : ∀ y ∈ Set.Icc (x - 2 * ε / |derivR P x|) (x + 2 * ε / |derivR P x|),
          |derivR (Polynomial.derivative P) y| ≤ (n : ℝ) ^ 4 * (Q : ℝ) := by
        intro y hy
        have hyI := hsub_I hy
        have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hyI.1, ha], by linarith [hyI.2, hb]⟩
        exact abs_secondDerivR_le P hP_bd.1 hP_bd.2 hy_abs
      have hsmall_x : (n : ℝ) ^ 4 * (Q : ℝ) * (2 * ε / |derivR P x|) ≤ |derivR P x| / 2 := by
        calc (n : ℝ) ^ 4 * (Q : ℝ) * (2 * ε / |derivR P x|)
            ≤ (n : ℝ) ^ 4 * (Q : ℝ) * (2 * ε * (b - a)) :=
              mul_le_mul_of_nonneg_left (by
                rw [div_le_iff₀ hP_d_pos]
                have h1 : 1 ≤ |derivR P x| * (b - a) := by
                  have := mul_le_mul_of_nonneg_right hPdv hIlen.le
                  rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hIlen), mul_one] at this
                  linarith
                nlinarith) (by positivity)
          _ ≤ (b - a)⁻¹ := by
              rw [← one_div, le_div_iff₀ hIlen]
              linarith
          _ ≤ |derivR P x| / 2 := by linarith
      obtain ⟨α, hα_near, hα_zero, hα_dv⟩ :=
        exists_root_near_of_small_eval_large_deriv P hε hPev hP_d_pos (by positivity) hsec hsmall_x
      let R : ℤ[X] := P - Polynomial.C (P.coeff 0)
      have hP_eq : P = R + Polynomial.C (P.coeff 0) := by simp [R]
      have hd_eq : ∀ z, derivR R z = derivR P z := by
        intro z; simp [derivR, R]
      have hR_dne : Polynomial.derivative R ≠ 0 := by
        intro h0
        have : derivR P x = 0 := by rw [← hd_eq x]; simp [derivR, h0]
        rw [this, abs_zero] at hP_d_pos
        exact lt_irrefl 0 hP_d_pos
      have hR_mem : R ∈ Rset := by
        simp only [Rset, Finset.mem_filter]
        refine ⟨mem_boundedPolys_iff.mpr ⟨?_, ?_⟩, by simp [R], hR_dne⟩
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hP_bd.1 (by simp))
        · rw [polyHeight_le_iff]
          intro j
          by_cases hj : j = 0
          · subst hj; simp [R]
          · simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hj, sub_zero]
            exact (polyHeight_le_iff P Q).mp hP_bd.2 j
      have hα_in_Z : α ∈ Zof R := by
        simp only [Zof, Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨P.coeff 0, ?_, ?_, hsub_I hα_near, ?_⟩
        · rw [Finset.mem_Icc]
          have := (polyHeight_le_iff P Q).mp hP_bd.2 0
          omega
        · rw [Multiset.mem_toFinset, Polynomial.mem_roots
            ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr (by
              rw [← hP_eq]; exact Finset.ne_of_mem_erase hPmem)), Polynomial.IsRoot.def, ← hP_eq]
          exact hα_zero
        · rw [hd_eq]; linarith
      have hα_dv_upper : |derivR R α| ≤ 2 * |derivR P x| := by
        rw [hd_eq]
        have hdiff : ∀ z ∈ Set.Icc (x - 2 * ε / |derivR P x|) (x + 2 * ε / |derivR P x|),
            HasDerivAt (derivR P) (derivR (Polynomial.derivative P) z) z :=
          fun z _ => hasDerivAt_derivR P z
        have hx_in : x ∈ Set.Icc (x - 2 * ε / |derivR P x|) (x + 2 * ε / |derivR P x|) :=
          ⟨by linarith [div_pos (by linarith : (0 : ℝ) < 2 * ε) hP_d_pos],
           by linarith [div_pos (by linarith : (0 : ℝ) < 2 * ε) hP_d_pos]⟩
        have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := derivR P) (f' := derivR (Polynomial.derivative P))
          (s := Set.Icc (x - 2 * ε / |derivR P x|) (x + 2 * ε / |derivR P x|))
          (fun z hz => (hdiff z hz).hasDerivWithinAt)
          (fun z hz => by simpa [Real.norm_eq_abs] using hsec z hz)
          (convex_Icc _ _) hx_in hα_near
        have hdist : |α - x| ≤ 2 * ε / |derivR P x| :=
          abs_le.mpr ⟨by linarith [hα_near.1], by linarith [hα_near.2]⟩
        have hbd : |derivR P α - derivR P x| ≤ |derivR P x| / 2 := by
          calc |derivR P α - derivR P x|
              = ‖derivR P α - derivR P x‖ := (Real.norm_eq_abs _).symm
            _ ≤ ((n : ℝ) ^ 4 * (Q : ℝ)) * ‖α - x‖ := hlip
            _ = ((n : ℝ) ^ 4 * (Q : ℝ)) * |α - x| := by rw [Real.norm_eq_abs]
            _ ≤ ((n : ℝ) ^ 4 * (Q : ℝ)) * (2 * ε / |derivR P x|) :=
                mul_le_mul_of_nonneg_left hdist (by positivity)
            _ ≤ |derivR P x| / 2 := hsmall_x
        have := abs_sub_abs_le_abs_sub (derivR P α) (derivR P x)
        linarith
      have hdist_x_α : |x - α| ≤ 4 * ε / |derivR R α| := by
        have h1 : |x - α| ≤ 2 * ε / |derivR P x| :=
          abs_le.mpr ⟨by linarith [hα_near.2], by linarith [hα_near.1]⟩
        have hα_pos : 0 < |derivR R α| :=
          lt_of_lt_of_le (half_pos hP_d_pos) (by rw [hd_eq]; exact hα_dv)
        have h2 : 2 * ε / |derivR P x| ≤ 4 * ε / |derivR R α| := by
          rw [div_le_div_iff₀ hP_d_pos hα_pos]
          nlinarith
        exact h1.trans h2
      refine Set.mem_biUnion hR_mem (Set.mem_biUnion hα_in_Z ?_)
      have habs := abs_le.mp hdist_x_α
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hIend_vol : volume Iend ≤ ENNReal.ofReal (4 * ε * (b - a)) := by
    calc volume Iend
        ≤ volume (Set.Icc a (a + δ)) + volume (Set.Icc (b - δ) b) := measure_union_le _ _
      _ = ENNReal.ofReal δ + ENNReal.ofReal δ := by
          simp [Real.volume_Icc]
      _ = ENNReal.ofReal (4 * ε * (b - a)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp [δ]; ring
  have hRset_card : Rset.card ≤ (2 * Q + 1) ^ n := by
    let F := (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(Q : ℤ)) (Q : ℤ))).image
      (fun c => ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j.val + 1))
    have hsubR : Rset ⊆ F := by
      intro R hR
      simp only [Rset, Finset.mem_filter] at hR
      have hbd := mem_boundedPolys_iff.mp hR.1
      rw [Finset.mem_image]
      refine ⟨fun j => R.coeff (j.val + 1), ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_Icc]
        have := (polyHeight_le_iff R Q).mp hbd.2 (j.val + 1)
        omega
      · symm
        conv_lhs => rw [R.as_sum_range_C_mul_X_pow]
        have hsub : Finset.range (R.natDegree + 1) ⊆ Finset.range (n + 1) :=
          Finset.range_mono (by omega)
        rw [Finset.sum_subset hsub (by
          intro j _ hj
          simp only [Finset.mem_range, not_lt] at hj
          have hlt : R.natDegree < j := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul])]
        rw [Finset.sum_range_succ', hR.2.1, map_zero, zero_mul, add_zero]
        rw [Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j hj
        rw [dite_eq_left (Finset.mem_range.mp hj)]
    calc Rset.card ≤ F.card := Finset.card_le_card hsubR
      _ ≤ (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(Q : ℤ)) (Q : ℤ))).card :=
          Finset.card_image_le
      _ = (2 * Q + 1) ^ n := by
          rw [Fintype.card_piFinset]
          have hc : (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).card = 2 * Q + 1 := by
            rw [Int.card_Icc]; omega
          simp [hc]
  have hBmain_vol : volume Bmain ≤
      ENNReal.ofReal (32 * (n : ℝ) * ((2 * Q + 1 : ℕ) : ℝ) ^ n * ε * (b - a)) := by
    calc volume Bmain
        ≤ ∑ R ∈ Rset, volume (⋃ α ∈ Zof R,
            Set.Icc (α - 4 * ε / |derivR R α|) (α + 4 * ε / |derivR R α|)) :=
          measure_biUnion_finset_le Rset _
      _ ≤ ∑ _R ∈ Rset, ENNReal.ofReal (32 * (n : ℝ) * ε * (b - a)) := by
          apply Finset.sum_le_sum
          intro R hR
          simp only [Rset, Finset.mem_filter] at hR
          exact measure_fixed_R_le R hn (mem_boundedPolys_iff.mp hR.1).1 hab hε hR.2.2
      _ = (Rset.card : ℝ≥0∞) * ENNReal.ofReal (32 * (n : ℝ) * ε * (b - a)) := by simp
      _ ≤ (((2 * Q + 1) ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (32 * (n : ℝ) * ε * (b - a)) := by
          gcongr
      _ = ENNReal.ofReal (32 * (n : ℝ) * ((2 * Q + 1 : ℕ) : ℝ) ^ n * ε * (b - a)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
  calc volume {x ∈ Set.Icc a b | ∃ P ∈ (boundedPolys n Q).erase 0,
          |evalR P x| ≤ ε ∧ 2 * (b - a)⁻¹ ≤ |derivR P x|}
      ≤ volume (Iend ∪ Bmain) := measure_mono hsub
    _ ≤ volume Iend + volume Bmain := measure_union_le _ _
    _ ≤ ENNReal.ofReal (4 * ε * (b - a)) +
          ENNReal.ofReal (32 * (n : ℝ) * ((2 * Q + 1 : ℕ) : ℝ) ^ n * ε * (b - a)) :=
        add_le_add hIend_vol hBmain_vol
    _ = ENNReal.ofReal ((4 + 32 * (n : ℝ) * ((2 * Q + 1 : ℕ) : ℝ) ^ n) * ε * (b - a)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end ExactOrderAlgebraic.Beresnevich
