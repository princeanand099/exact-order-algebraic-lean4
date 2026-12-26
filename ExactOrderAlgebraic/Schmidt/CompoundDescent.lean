import ExactOrderAlgebraic.Schmidt.CompoundBody
import ExactOrderAlgebraic.Schmidt.MultiBlockIndex
import ExactOrderAlgebraic.Schmidt.PenultimateMin
import ExactOrderAlgebraic.Schmidt.SubspaceTheorem
import ExactOrderAlgebraic.Schmidt.IndexTheorem
import ExactOrderAlgebraic.Schmidt.SubspaceReduction
import ExactOrderAlgebraic.Schmidt.DefsAndReduction
import ExactOrderAlgebraic.Schmidt.SiegelLemma
import ExactOrderAlgebraic.Schmidt.GeometryOfNumbers
import ExactOrderAlgebraic.Schmidt.MinkowskiSecond
import ExactOrderAlgebraic.Schmidt.RothsLemma
import ExactOrderAlgebraic.Schmidt.RothsLemmaFull
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Basic

/-!
# Compound-Body Descent, Sylvester–Franke Determinant, and Hodge–Star Duality
(Schmidt 1980, Ch. IV, §6 & Ch. VI, §§3–6)

Builds on `ExactOrderAlgebraic.Schmidt.CompoundBody` to prove:
1. **`wedgeVec_ne_zero_iff_linearIndependent`**: over any field `K`,
   `wedgeVec v ≠ 0 ↔ LinearIndependent K v` (plus `ℚ` and `ℝ` specializations).
2. **`det_compoundMatrix_eq_det_pow`**: the Sylvester–Franke determinant identity
   `(compoundMatrix (p := p) M).det = M.det ^ Nat.choose (m - 1) (p - 1)` for
   `M : Matrix (Fin m) (Fin m) ℝ` with `M.det ≠ 0` (and `1 ≤ p`), yielding
   **`abs_det_compoundMatrix_eq_one`** when `|M.det| = 1`.
3. **`compoundFirstMin`** and **`compound_first_min_upper_bound`**:
   `compoundFirstMin (p := p) M A ≤ p! * ∏ k : Fin p, succMin M A ⟨k.1, _⟩`.
4. **Hodge–star duality (`p = m - 1`)**:
   `hodgeEquiv (n : ℕ) : Fin (n + 1) ≃ ComboIdx (n + 1) n`,
   `compoundMatrix_hodge_eq_dualMatrix`:
   `compoundMatrix (p := n) M (hodgeEquiv n i) (hodgeEquiv n j) = (-1)^(i+j) * M.det * dualMatrix M i j`,
   `succMin_dual_le_compoundFirstMin`, and `one_le_last_succMin_mul_compoundFirstMin`.
-/

open Matrix Equiv
open scoped BigOperators

namespace ExactOrderAlgebraic

namespace Schmidt

/-! ### 0. Small Finite-Order Helpers -/

private lemma card_fin_le {p : ℕ} (k : Fin p) :
    (Finset.univ.filter fun j : Fin p => j ≤ k).card = k.1 + 1 := by
  have h : (Finset.univ.filter fun j : Fin p => j ≤ k).card = (Finset.range (k.1 + 1)).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
    · intro j1 _ j2 _ heq; exact Fin.ext heq
    · intro a ha
      have hlt : a < k.1 + 1 := Finset.mem_range.mp ha
      refine ⟨⟨a, lt_of_lt_of_le hlt k.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hlt⟩, rfl⟩
  rw [h, Finset.card_range]

private lemma card_fin_lt {p : ℕ} (k : Fin p) :
    (Finset.univ.filter fun j : Fin p => j < k).card = k.1 := by
  have h : (Finset.univ.filter fun j : Fin p => j < k).card = (Finset.range k.1).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j1 _ j2 _ heq; exact Fin.ext heq
    · intro a ha
      have hlt : a < k.1 := Finset.mem_range.mp ha
      refine ⟨⟨a, lt_trans hlt k.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [h, Finset.card_range]

private lemma strictMono_eq_of_image_eq {m p : ℕ} {f g : Fin p → Fin m}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hle : ∀ {f' g' : Fin p → Fin m}, StrictMono f' → StrictMono g' →
      Finset.univ.image f' = Finset.univ.image g' → ∀ k : Fin p, f' k ≤ g' k := by
    intro f' g' hf' hg' hfg k
    by_contra hlt; push Not at hlt
    let A := (Finset.univ.filter fun j : Fin p => j ≤ k).image g'
    let B := (Finset.univ.filter fun j : Fin p => j < k).image f'
    have hsub : A ⊆ B := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hmem : g' j ∈ Finset.univ.image f' :=
        hfg.symm ▸ Finset.mem_image_of_mem g' (Finset.mem_univ j)
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem
      refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩, hl⟩
      exact hf'.lt_iff_lt.mp (hl ▸ lt_of_le_of_lt (hg'.monotone (Finset.mem_filter.mp hj).2) hlt)
    have hcardA : A.card = k.1 + 1 := by
      rw [Finset.card_image_of_injective _ hg'.injective, card_fin_le]
    have hcardB : B.card = k.1 := by
      rw [Finset.card_image_of_injective _ hf'.injective, card_fin_lt]
    have := Finset.card_le_card hsub; omega
  exact funext fun k => le_antisymm (hle hf hg himg k) (hle hg hf himg.symm k)

/-! ### 1. Linear Independence Characterization of `wedgeVec` -/

/-- Over any field `K`, `wedgeVec v ≠ 0 ↔ LinearIndependent K v`. -/
theorem wedgeVec_ne_zero_iff_linearIndependent {K : Type*} [Field K] {m p : ℕ}
    (v : Fin p → Fin m → K) :
    wedgeVec v ≠ 0 ↔ LinearIndependent K v := by
  classical
  constructor
  · intro hne
    have hex : ∃ I : ComboIdx m p, wedgeVec v I ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨I, hI⟩ := hex
    let W : Matrix (Fin p) (Fin p) K := Matrix.of fun k l => v l (I.1 k)
    have hW_det : W.det ≠ 0 := hI
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : W.mulVec c = 0 := by
      ext k
      have hck := congrFun hc (I.1 k)
      simpa [W, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hck
    have hc0 : c = 0 := by
      have hinv : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hW_det)
      calc c = (1 : Matrix (Fin p) (Fin p) K).mulVec c := (Matrix.one_mulVec c).symm
        _ = (W⁻¹ * W).mulVec c := by rw [hinv]
        _ = W⁻¹.mulVec (W.mulVec c) := (Matrix.mulVec_mulVec c W⁻¹ W).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    intro l; exact congrFun hc0 l
  · intro hli
    let r : Fin m → (Fin p → K) := fun i l => v l i
    have hspan_top : Submodule.span K (Set.range r) = ⊤ := by
      by_contra hne_top
      let S := Submodule.span K (Set.range r)
      obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
      have hT_ne : T ≠ ⊥ := by
        intro hbot
        apply hne_top
        have := hcompl.sup_eq_top
        simpa [S, hbot] using this
      obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
      let bT := Module.Basis.ofVectorSpace K T
      have hcoeff_ne : ∃ ι, bT.repr ⟨u, hu_mem⟩ ι ≠ 0 := by
        by_contra h; push Not at h
        apply hu_ne
        have : (⟨u, hu_mem⟩ : T) = 0 := bT.repr.injective (by ext ι; simp [h ι])
        exact congrArg Subtype.val this
      obtain ⟨ι0, hι0⟩ := hcoeff_ne
      let projT : (Fin p → K) →ₗ[K] T :=
        Submodule.projectionOnto T S hcompl.symm
      let φ : (Fin p → K) →ₗ[K] K := (bT.coord ι0).comp projT
      have hφ_ne : φ ≠ 0 := by
        intro h0
        have hval := LinearMap.congr_fun h0 u
        have hpu : projT u = ⟨u, hu_mem⟩ :=
          Submodule.projectionOnto_apply_left hcompl.symm ⟨u, hu_mem⟩
        change bT.repr (projT u) ι0 = 0 at hval
        rw [hpu] at hval
        exact hι0 hval
      have hφ_zero : ∀ i : Fin m, φ (r i) = 0 := by
        intro i
        have hmem : r i ∈ S := Submodule.subset_span ⟨i, rfl⟩
        have hpr : projT (r i) = 0 :=
          Submodule.projectionOnto_apply_right hcompl.symm ⟨r i, hmem⟩
        simp [φ, hpr]
      let c : Fin p → K := fun l => φ (Pi.single l 1)
      have hc_eq : ∀ x : Fin p → K, φ x = ∑ l : Fin p, c l * x l := by
        intro x
        have hx : x = ∑ l : Fin p, x l • Pi.single l (1 : K) := by
          ext l; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hx]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro l _
        rw [map_smul, smul_eq_mul, mul_comm]
      have hcomb : ∑ l : Fin p, c l • v l = 0 := by
        ext i
        have := hφ_zero i
        rw [hc_eq (r i)] at this
        simpa [r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hc_zero : ∀ l : Fin p, c l = 0 :=
        Fintype.linearIndependent_iff.mp hli c hcomb
      apply hφ_ne
      apply LinearMap.ext; intro x
      rw [hc_eq x]
      simp [hc_zero]
    -- Extract a subset `s ⊆ Set.range r` forming a basis of `Fin p → K`.
    obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent K (Set.range r)
    rw [hspan_top] at hspan_s
    have hspan_range : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → (Fin p → K))) := by
      rw [Subtype.range_coe]; exact le_of_eq hspan_s.symm
    let b := Module.Basis.mk hli_s hspan_range
    have hs_fin : s.Finite := (Set.finite_range r).subset hs_sub
    let : Fintype s := hs_fin.fintype
    have hcard_s : Fintype.card s = p := by
      have h1 := Module.finrank_eq_card_basis b
      have h2 : Module.finrank K (Fin p → K) = p := Module.finrank_fin_fun K
      exact h1.symm.trans h2
    let e : Fin p ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    have hmem_range : ∀ k : Fin p, ∃ i : Fin m, r i = (e k).1 := fun k => hs_sub (e k).2
    choose f hf using hmem_range
    have hf_inj : Function.Injective f := by
      intro k1 k2 heq
      have : (e k1).1 = (e k2).1 := by rw [← hf k1, ← hf k2, heq]
      exact e.injective (Subtype.ext this)
    obtain ⟨⟨I, τ⟩, hfac, _⟩ := injective_factor_comboIdx f hf_inj
    intro hw0
    have hI0 : wedgeVec v I = 0 := congrFun hw0 I
    let Mf : Matrix (Fin p) (Fin p) K := Matrix.of fun k l => v l (f k)
    have hMf_det_ne : Mf.det ≠ 0 := by
      have hrows_li : LinearIndependent K (fun k : Fin p => Mf k) := by
        have hcomp : (fun k : Fin p => Mf k) = (fun x : s => x.1) ∘ e := by
          ext k l
          simp only [Mf, Function.comp_apply, Matrix.of_apply]
          have := congrFun (hf k) l
          simpa [r] using this
        rw [hcomp]
        exact hli_s.comp e e.injective
      intro hdet0
      have hdetT : Mfᵀ.det = 0 := by rw [Matrix.det_transpose, hdet0]
      obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
      have hcomb : ∑ k : Fin p, c k • Mf k = 0 := by
        ext l
        have := congrFun hc0 l
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using this
      have hc_all := Fintype.linearIndependent_iff.mp hrows_li c hcomb
      exact hc_ne (funext hc_all)
    have hMf_eq : Mf = (Matrix.of fun k l => v l (I.1 k)).submatrix τ id := by
      ext k l; simp [Mf, hfac]
    have hMf_det_zero : Mf.det = 0 := by
      rw [hMf_eq, Matrix.det_permute]
      change ((Equiv.Perm.sign τ : ℤ) : K) * wedgeVec v I = 0
      rw [hI0, mul_zero]
    exact hMf_det_ne hMf_det_zero

/-- Integer-vector specialization over `ℚ`. -/
theorem wedgeVec_ne_zero_iff_linearIndependent_rat {m p : ℕ}
    (v : Fin p → Fin m → ℤ) :
    wedgeVec (fun l j => (v l j : ℚ)) ≠ 0 ↔
      LinearIndependent ℚ (fun l j => (v l j : ℚ)) :=
  wedgeVec_ne_zero_iff_linearIndependent (fun l j => (v l j : ℚ))

/-- Integer-vector specialization over `ℝ`. -/
theorem wedgeVec_ne_zero_iff_linearIndependent_real {m p : ℕ}
    (v : Fin p → Fin m → ℤ) :
    wedgeVec (fun l => intVecToReal (v l)) ≠ 0 ↔
      LinearIndependent ℝ (fun l => intVecToReal (v l)) :=
  wedgeVec_ne_zero_iff_linearIndependent (fun l => intVecToReal (v l))

/-! ### 2. Sylvester–Franke Determinant Identity and `|det C_p(M)| = 1` -/

/-- Number of `ComboIdx m p` containing a fixed `i : Fin m` equals `Nat.choose (m - 1) (p - 1)`
when `1 ≤ p`. -/
lemma card_comboIdx_containing {m p : ℕ} (hp : 1 ≤ p) (i : Fin m) :
    (Finset.univ.filter fun I : ComboIdx m p => i ∈ Set.range I.1).card =
      Nat.choose (m - 1) (p - 1) := by
  classical
  let S := (Finset.univ.erase i).powersetCard (p - 1)
  have hS_card : S.card = Nat.choose (m - 1) (p - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [← hS_card]
  refine Finset.card_bij (fun I _ => (Finset.univ.image I.1).erase i) ?_ ?_ ?_
  · intro I hI
    have hi : i ∈ Finset.univ.image I.1 := by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hI).2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem hi, Finset.card_image_of_injective _ I.2.injective,
        Finset.card_univ, Fintype.card_fin]
  · intro I1 hI1 I2 hI2 heq
    have hi1 : i ∈ Finset.univ.image I1.1 := by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hI1).2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    have hi2 : i ∈ Finset.univ.image I2.1 := by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hI2).2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    have himg : Finset.univ.image I1.1 = Finset.univ.image I2.1 := by
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
    exact Subtype.ext (strictMono_eq_of_image_eq I1.2 I2.2 himg)
  · intro s hs
    obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
    have hi_not : i ∉ s := fun h => (Finset.mem_erase.mp (hs_sub h)).1 rfl
    let t := insert i s
    have ht_card : t.card = p := by
      rw [Finset.card_insert_of_notMem hi_not, hs_card]; omega
    let e : Fin p ≃o t := t.orderIsoOfFin ht_card
    let I : ComboIdx m p := ⟨fun k => (e k).1, fun _ _ hab => e.strictMono hab⟩
    have hI_mem : I ∈ Finset.univ.filter fun I : ComboIdx m p => i ∈ Set.range I.1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ I, ?_⟩
      exact ⟨e.symm ⟨i, Finset.mem_insert_self i s⟩, by simp [I]⟩
    refine ⟨I, hI_mem, ?_⟩
    have himg : Finset.univ.image I.1 = t := by
      ext x
      simp only [I, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact (e k).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    rw [himg, Finset.erase_insert hi_not]

/-- Determinant of the `p`-th compound of a diagonal matrix. -/
theorem det_compoundMatrix_diagonal {m p : ℕ} (hp : 1 ≤ p) (D : Fin m → ℝ) :
    (compoundMatrix (p := p) (Matrix.diagonal D)).det =
      (Matrix.diagonal D).det ^ Nat.choose (m - 1) (p - 1) := by
  classical
  rw [compoundMatrix_diagonal, Matrix.det_diagonal, Matrix.det_diagonal]
  calc ∏ I : ComboIdx m p, ∏ k : Fin p, D (I.1 k)
      = ∏ I : ComboIdx m p, ∏ i ∈ Finset.univ.image I.1, D i := by
        apply Finset.prod_congr rfl; intro I _
        exact (Finset.prod_image (fun a _ b _ h => I.2.injective h)).symm
    _ = ∏ I : ComboIdx m p, ∏ i : Fin m, (if i ∈ Set.range I.1 then D i else 1) := by
        apply Finset.prod_congr rfl; intro I _
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1; ext i; simp [Finset.mem_image]
    _ = ∏ i : Fin m, ∏ I : ComboIdx m p, (if i ∈ Set.range I.1 then D i else 1) := by
        rw [Finset.prod_comm]
    _ = ∏ i : Fin m, D i ^ Nat.choose (m - 1) (p - 1) := by
        apply Finset.prod_congr rfl; intro i _
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          card_comboIdx_containing hp i]
    _ = (∏ i : Fin m, D i) ^ Nat.choose (m - 1) (p - 1) := by
        rw [Finset.prod_pow]

private lemma transvection_entry_dichotomy {m : ℕ}
    (t : Matrix.TransvectionStruct (Fin m) ℝ) {a b : Fin m}
    (h : t.toMatrix a b ≠ 0) : a = b ∨ (a = t.i ∧ b = t.j) := by
  by_cases heq : a = b
  · exact Or.inl heq
  · right
    unfold Matrix.TransvectionStruct.toMatrix Matrix.transvection at h
    rw [Matrix.add_apply, Matrix.one_apply_ne heq, zero_add, Matrix.single_apply] at h
    by_contra hnot
    have hnot' : ¬ (t.i = a ∧ t.j = b) := fun ⟨h1, h2⟩ => hnot ⟨h1.symm, h2.symm⟩
    exact h (by rw [ite_eq_right]; exact fun hp => absurd hp hnot')

/-- Determinant of the `p`-th compound of a transvection matrix is `1`. -/
theorem det_compoundMatrix_transvection {m p : ℕ} (t : Matrix.TransvectionStruct (Fin m) ℝ) :
    (compoundMatrix (p := p) t.toMatrix).det = 1 := by
  classical
  let wt : ComboIdx m p → ℕ :=
    fun I => ∑ k : Fin p, if t.i.1 < t.j.1 then (I.1 k).1 else (m - 1 - (I.1 k).1)
  have hwt_lt : ∀ {I J : ComboIdx m p}, I ≠ J →
      (t.toMatrix.submatrix I.1 J.1).det ≠ 0 → wt I < wt J := by
    intro I J hne hdet_ne
    have hex_perm : ∃ σ : Equiv.Perm (Fin p),
        ∀ k : Fin p, t.toMatrix (I.1 (σ k)) (J.1 k) ≠ 0 := by
      by_contra h; push Not at h
      apply hdet_ne
      rw [Matrix.det_apply]
      apply Finset.sum_eq_zero; intro σ _
      obtain ⟨k, hk⟩ := h σ
      rw [Units.smul_def, Finset.prod_eq_zero (Finset.mem_univ k) hk, smul_zero]
    obtain ⟨σ, hσ⟩ := hex_perm
    have hstep : ∀ k : Fin p, I.1 (σ k) = J.1 k ∨ (I.1 (σ k) = t.i ∧ J.1 k = t.j) :=
      fun k => transvection_entry_dichotomy t (hσ k)
    have hex_swap : ∃ k0 : Fin p, I.1 (σ k0) = t.i ∧ J.1 k0 = t.j := by
      by_contra hno; push Not at hno
      have hall : ∀ k : Fin p, I.1 (σ k) = J.1 k := fun k =>
        (hstep k).resolve_right (fun h => hno k h.1 h.2)
      have himg : Finset.univ.image I.1 = Finset.univ.image J.1 := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨σ.symm a, by simpa using (hall (σ.symm a)).symm⟩
        · rintro ⟨b, rfl⟩
          exact ⟨σ b, hall b⟩
      exact hne (Subtype.ext (strictMono_eq_of_image_eq I.2 J.2 himg))
    obtain ⟨k0, hk0_i, hk0_j⟩ := hex_swap
    have hother : ∀ k : Fin p, k ≠ k0 → I.1 (σ k) = J.1 k := fun k hk =>
      (hstep k).resolve_right (fun ⟨_, hkj⟩ => hk (J.2.injective (hkj.trans hk0_j.symm)))
    have hwtI : wt I =
        ∑ k : Fin p, if t.i.1 < t.j.1 then (I.1 (σ k)).1 else (m - 1 - (I.1 (σ k)).1) :=
      (Equiv.sum_comp σ _).symm
    rw [hwtI]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
    · by_cases hk : k = k0
      · subst hk; rw [hk0_i, hk0_j]
        by_cases hlt : t.i.1 < t.j.1
        · simp [hlt, hlt.le]
        · simp [hlt]; omega
      · rw [hother k hk]
    · rw [hk0_i, hk0_j]
      by_cases hlt : t.i.1 < t.j.1
      · simp [hlt]
      · simp [hlt]
        have hgt : t.j.1 < t.i.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => t.hij (Fin.ext h.symm))
        omega
  have hdiag : ∀ I : ComboIdx m p, compoundMatrix t.toMatrix I I = 1 := by
    intro I
    change (t.toMatrix.submatrix I.1 I.1).det = 1
    rw [Matrix.det_apply]
    have hzero : ∀ σ : Equiv.Perm (Fin p), σ ≠ 1 →
        (∏ k : Fin p, (t.toMatrix.submatrix I.1 I.1) (σ k) k) = 0 := by
      intro σ hσ_ne
      by_contra hprod_ne
      have hall : ∀ k : Fin p, t.toMatrix (I.1 (σ k)) (I.1 k) ≠ 0 := fun k hk =>
        hprod_ne (Finset.prod_eq_zero (Finset.mem_univ k) hk)
      have hstep : ∀ k : Fin p, I.1 (σ k) = I.1 k ∨ (I.1 (σ k) = t.i ∧ I.1 k = t.j) :=
        fun k => transvection_entry_dichotomy t (hall k)
      have hex_k : ∃ k : Fin p, σ k ≠ k := by
        by_contra h; push Not at h; exact hσ_ne (Equiv.ext h)
      obtain ⟨k0, hk0⟩ := hex_k
      have hk0_pair : I.1 (σ k0) = t.i ∧ I.1 k0 = t.j :=
        (hstep k0).resolve_left (fun h => hk0 (I.2.injective h))
      have hfix : ∀ k : Fin p, k ≠ k0 → σ k = k := fun k hk =>
        I.2.injective ((hstep k).resolve_right (fun ⟨_, hkj⟩ =>
          hk (I.2.injective (hkj.trans hk0_pair.2.symm))))
      exact hk0 (σ.injective (hfix (σ k0) hk0))
    rw [Finset.sum_eq_single 1]
    · simp only [map_one, one_smul]
      apply Finset.prod_eq_one; intro k _
      change t.toMatrix (I.1 k) (I.1 k) = 1
      unfold Matrix.TransvectionStruct.toMatrix Matrix.transvection
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
      have hne : ¬ (t.i = I.1 k ∧ t.j = I.1 k) := fun ⟨h1, h2⟩ => t.hij (h1.trans h2.symm)
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne), add_zero]
    · intro σ _ hσ_ne
      rw [hzero σ hσ_ne, smul_zero]
    · simp
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single 1]
  · simp [hdiag]
  · intro σ _ hσ_ne
    by_contra hne0
    have hall_ne : ∀ I : ComboIdx m p, compoundMatrix t.toMatrix (σ I) I ≠ 0 := fun I hI =>
      hne0 (by
        have hp0 : (∏ J : ComboIdx m p, compoundMatrix t.toMatrix (σ J) J) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ I) hI
        rw [hp0, smul_zero])
    have hle_all : ∀ I : ComboIdx m p, wt (σ I) ≤ wt I := by
      intro I
      by_cases hfix : σ I = I
      · rw [hfix]
      · exact (hwt_lt hfix (hall_ne I)).le
    have hsum_eq : ∑ I : ComboIdx m p, wt (σ I) = ∑ I : ComboIdx m p, wt I :=
      Equiv.sum_comp σ wt
    have hall_eq : ∀ I : ComboIdx m p, wt (σ I) = wt I := by
      intro I
      by_contra hne_wt
      have hlt : wt (σ I) < wt I := lt_of_le_of_ne (hle_all I) hne_wt
      have hsum_lt : ∑ J : ComboIdx m p, wt (σ J) < ∑ J : ComboIdx m p, wt J :=
        Finset.sum_lt_sum (fun J _ => hle_all J) ⟨I, Finset.mem_univ I, hlt⟩
      exact lt_irrefl _ (hsum_eq ▸ hsum_lt)
    have hex_I : ∃ I : ComboIdx m p, σ I ≠ I := by
      by_contra h; push Not at h; exact hσ_ne (Equiv.ext h)
    obtain ⟨I0, hI0⟩ := hex_I
    exact lt_irrefl _ (hall_eq I0 ▸ hwt_lt hI0 (hall_ne I0))
  · simp

/-- **Sylvester–Franke determinant identity** (for `1 ≤ p` and invertible `M`):
`(compoundMatrix (p := p) M).det = M.det ^ Nat.choose (m - 1) (p - 1)`. -/
theorem det_compoundMatrix_eq_det_pow {m p : ℕ} (hp : 1 ≤ p)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0) :
    (compoundMatrix (p := p) M).det = M.det ^ Nat.choose (m - 1) (p - 1) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A => (compoundMatrix (p := p) A).det = A.det ^ Nat.choose (m - 1) (p - 1)) M hdet ?_ ?_ ?_
  · intro D _
    exact det_compoundMatrix_diagonal hp D
  · intro t
    rw [det_compoundMatrix_transvection, t.det, one_pow]
  · intro A B _ _ hA hB
    rw [compoundMatrix_mul, Matrix.det_mul, Matrix.det_mul, hA, hB, mul_pow]

/-- When `|M.det| = 1`, `|(compoundMatrix (p := p) M).det| = 1`. -/
theorem abs_det_compoundMatrix_eq_one {m p : ℕ} (hp : 1 ≤ p)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : |M.det| = 1) :
    |(compoundMatrix (p := p) M).det| = 1 := by
  have hne : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet
  rw [det_compoundMatrix_eq_det_pow hp M hne, abs_pow, hdet, one_pow]

/-! ### 3. Compound First Minimum and Mahler's Upper Bound -/

/-- The first successive minimum of the compound parallelepiped
`{(x_I) ∈ ℤ^{C(m, p)} : |(C_p(M) x)_I| ≤ λ * A_I}`. -/
noncomputable def compoundFirstMin {m p : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Fin m → ℝ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ ∃ x : ComboIdx m p → ℤ, x ≠ 0 ∧
    ∀ I : ComboIdx m p,
      |((compoundMatrix M).mulVec (fun J => (x J : ℝ))) I| ≤ lam * compoundBounds A I}

/-- **Mahler's compound-body first-minimum upper bound** (Schmidt 1980, Ch. IV, Theorem 6A):
`compoundFirstMin M A ≤ p! * ∏ k : Fin p, succMin M A ⟨k.1, _⟩`. -/
theorem compound_first_min_upper_bound {m p : ℕ} (hpm : p ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hdet : M.det ≠ 0)
    (A : Fin m → ℝ) (hA : ∀ i, 0 < A i) :
    compoundFirstMin (p := p) M A ≤
      (Nat.factorial p : ℝ) * ∏ k : Fin p, succMin M A ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ := by
  obtain ⟨vfull, hli_full, hbd_full⟩ := exists_succMin_basis hdet hA
  let ι : Fin p → Fin m := fun k => ⟨k.1, lt_of_lt_of_le k.2 hpm⟩
  let v : Fin p → (Fin m → ℤ) := fun k => vfull (ι k)
  let x : ComboIdx m p → ℤ := wedgeVec v
  have hv_li_real : LinearIndependent ℝ (fun k => intVecToReal (v k)) :=
    hli_full.comp ι (fun _ _ h => Fin.ext (by simpa [ι] using congrArg Fin.val h))
  have hx_real_ne : wedgeVec (fun k => intVecToReal (v k)) ≠ 0 :=
    (wedgeVec_ne_zero_iff_linearIndependent_real v).mpr hv_li_real
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hx_real_ne
    ext I
    have hI : x I = 0 := congrFun h0 I
    have hcast : ((x I : ℤ) : ℝ) = wedgeVec (fun k => intVecToReal (v k)) I := by
      unfold x wedgeVec; rw [Int.cast_det]; congr 1
    rw [← hcast, hI, Int.cast_zero]; rfl
  let B : Fin p → ℝ := fun k => succMin M A (ι k)
  have hB_pos : ∀ k, 0 < B k := fun k => succMin_pos hdet hA (ι k)
  let lam := (Nat.factorial p : ℝ) * ∏ k : Fin p, B k
  have hlam_pos : 0 < lam :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) (Finset.prod_pos fun k _ => hB_pos k)
  have hmem : lam ∈ {l : ℝ | 0 < l ∧ ∃ y : ComboIdx m p → ℤ, y ≠ 0 ∧
      ∀ I : ComboIdx m p,
        |((compoundMatrix M).mulVec (fun J => (y J : ℝ))) I| ≤ l * compoundBounds A I} := by
    refine ⟨hlam_pos, x, hx_ne, fun I => ?_⟩
    have heq_x : (fun J => (x J : ℝ)) = wedgeVec (fun k l => (v k l : ℝ)) := by
      ext J; unfold x wedgeVec; rw [Int.cast_det]; congr 1
    rw [heq_x]
    exact compound_wedgeVec_bound M A (fun i => (hA i).le) B (fun k => (hB_pos k).le) v
      (fun k i => hbd_full (ι k) i) I
  exact csInf_le ⟨0, fun l hl => hl.1.le⟩ hmem

/-! ### 4. Hodge–Star Duality (`p = m - 1`) and Compound Lower Bound -/

/-- Equivalence between `Fin (n + 1)` and `ComboIdx (n + 1) n` sending `i` to `i.succAbove`. -/
noncomputable def hodgeEquiv (n : ℕ) : Fin (n + 1) ≃ ComboIdx (n + 1) n where
  toFun i := ⟨i.succAbove, Fin.strictMono_succAbove i⟩
  invFun I :=
    have hcard : (Finset.univ \ Finset.univ.image I.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ I.2.injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    Classical.choose (Finset.card_eq_one.mp hcard)
  left_inv i := by
    classical
    dsimp only
    have hcard : (Finset.univ \ Finset.univ.image i.succAbove).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ,
        Finset.card_image_of_injective _ (Fin.strictMono_succAbove i).injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
    have hmem : i ∈ Finset.univ \ Finset.univ.image i.succAbove := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
      intro k hk
      exact Fin.succAbove_ne i k hk
    rw [hspec, Finset.mem_singleton] at hmem
    exact hmem.symm
  right_inv I := by
    classical
    dsimp only
    have hcard : (Finset.univ \ Finset.univ.image I.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ I.2.injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    let x := Classical.choose (Finset.card_eq_one.mp hcard)
    have hspec : Finset.univ \ Finset.univ.image I.1 = {x} :=
      Classical.choose_spec (Finset.card_eq_one.mp hcard)
    have himg : Finset.univ.image x.succAbove = Finset.univ.image I.1 := by
      ext y
      constructor
      · intro hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        by_contra hnot
        have hmem : x.succAbove k ∈ Finset.univ \ Finset.univ.image I.1 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hspec, Finset.mem_singleton] at hmem
        exact Fin.succAbove_ne x k hmem
      · intro hy
        have hne : y ≠ x := by
          intro rfl
          have hmem : x ∈ ({x} : Finset (Fin (n + 1))) := Finset.mem_singleton_self x
          rw [← hspec, Finset.mem_sdiff] at hmem
          exact hmem.2 hy
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    exact Subtype.ext (strictMono_eq_of_image_eq (Fin.strictMono_succAbove x) I.2 himg)

/-- Cofactor identity for `adjugate` on `Fin (n + 1)`. -/
lemma adjugate_apply_eq_cofactor {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) :
    M.adjugate j i = (-1 : ℝ) ^ (i.1 + j.1) * (M.submatrix i.succAbove j.succAbove).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.updateRow_self, Matrix.submatrix_updateRow_succAbove]
  · intro k _ hk
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hk]
  · simp

/-- **Hodge–star duality between the `n`-th compound matrix and `dualMatrix M`**
(for `M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` with `M.det ≠ 0`):
`compoundMatrix (p := n) M (hodgeEquiv n i) (hodgeEquiv n j) = (-1)^(i + j) * M.det * dualMatrix M i j`. -/
theorem compoundMatrix_hodge_eq_dualMatrix {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hdet : M.det ≠ 0)
    (i j : Fin (n + 1)) :
    compoundMatrix (p := n) M (hodgeEquiv n i) (hodgeEquiv n j) =
      (-1 : ℝ) ^ (i.1 + j.1) * M.det * dualMatrix M i j := by
  have hinv_eq : M⁻¹ = M.det⁻¹ • M.adjugate := by
    have hmul : M * (M.det⁻¹ • M.adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one M⁻¹).symm
      _ = M⁻¹ * (M * (M.det⁻¹ • M.adjugate)) := by rw [hmul]
      _ = (M⁻¹ * M) * (M.det⁻¹ • M.adjugate) := (Matrix.mul_assoc _ _ _).symm
      _ = M.det⁻¹ • M.adjugate := by
        rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  have hdual : dualMatrix M i j = M.det⁻¹ * M.adjugate j i := by
    change M⁻¹ j i = _
    rw [hinv_eq, Matrix.smul_apply, smul_eq_mul]
  rw [hdual, adjugate_apply_eq_cofactor]
  have hsign_sq : (-1 : ℝ) ^ (i.1 + j.1) * (-1 : ℝ) ^ (i.1 + j.1) = 1 := by
    rw [← mul_pow]; norm_num
  change (M.submatrix i.succAbove j.succAbove).det = _
  calc (M.submatrix i.succAbove j.succAbove).det
      = 1 * (M.submatrix i.succAbove j.succAbove).det := (one_mul _).symm
    _ = ((-1 : ℝ) ^ (i.1 + j.1) * (-1 : ℝ) ^ (i.1 + j.1)) *
          (M.submatrix i.succAbove j.succAbove).det := by rw [hsign_sq]
    _ = (-1 : ℝ) ^ (i.1 + j.1) * M.det *
          (M.det⁻¹ * ((-1 : ℝ) ^ (i.1 + j.1) * (M.submatrix i.succAbove j.succAbove).det)) := by
        field_simp [hdet]

/-- Compound bounds at `hodgeEquiv n i` equal `(∏ j, A j) * (A i)⁻¹`. -/
lemma compoundBounds_hodgeEquiv {n : ℕ} (A : Fin (n + 1) → ℝ) (hA : ∀ i, A i ≠ 0)
    (i : Fin (n + 1)) :
    compoundBounds A (hodgeEquiv n i) = (∏ j : Fin (n + 1), A j) * (A i)⁻¹ := by
  unfold compoundBounds hodgeEquiv
  dsimp only
  have hprod := Fin.prod_univ_succAbove A i
  have hne := hA i
  calc ∏ k : Fin n, A (i.succAbove k)
      = (A i * ∏ k : Fin n, A (i.succAbove k)) * (A i)⁻¹ := by field_simp [hne]
    _ = (∏ j : Fin (n + 1), A j) * (A i)⁻¹ := by rw [← hprod]

/-- **Exact Hodge–star equivalence between `succMin (dualMatrix M)` and `compoundFirstMin`**:
`succMin (dualMatrix M) (fun i => (A i)⁻¹) 0 ≤ |M.det|⁻¹ * (∏ j, A j) * compoundFirstMin M A`. -/
theorem succMin_dual_le_compoundFirstMin {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hdet : M.det ≠ 0)
    (A : Fin (n + 1) → ℝ) (hA : ∀ i, 0 < A i) :
    succMin (dualMatrix M) (fun i => (A i)⁻¹) 0 ≤
      |M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * compoundFirstMin (p := n) M A := by
  have hprod_pos : 0 < ∏ j : Fin (n + 1), A j := Finset.prod_pos fun j _ => hA j
  have hscale_pos : 0 < |M.det|⁻¹ * (∏ j : Fin (n + 1), A j) :=
    mul_pos (inv_pos.mpr (abs_pos.mpr hdet)) hprod_pos
  have hne_set : {lam : ℝ | 0 < lam ∧ ∃ x : ComboIdx (n + 1) n → ℤ, x ≠ 0 ∧
      ∀ I : ComboIdx (n + 1) n,
        |((compoundMatrix M).mulVec (fun J => (x J : ℝ))) I| ≤ lam * compoundBounds A I}.Nonempty := by
    let e : Fin n → Fin (n + 1) → ℤ := fun k => Pi.single k.castSucc 1
    let x : ComboIdx (n + 1) n → ℤ := wedgeVec e
    have he_li : LinearIndependent ℚ (fun k j => (e k j : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hk := congrFun hc k.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa [e, Pi.single_apply] using hk
      · intro b _ hb
        have : k.castSucc ≠ b.castSucc := fun h => hb (Fin.castSucc_injective n h).symm
        simp [e, Pi.single_eq_of_ne this]
      · simp
    have hx_ne : x ≠ 0 := by
      intro h0
      apply (wedgeVec_ne_zero_iff_linearIndependent_rat e).mpr he_li
      ext I
      have hI : x I = 0 := congrFun h0 I
      have hcast : ((x I : ℤ) : ℚ) = wedgeVec (fun k j => (e k j : ℚ)) I := by
        unfold x wedgeVec; rw [Int.cast_det]; congr 1
      rw [← hcast, hI, Int.cast_zero]; rfl
    let Bmax := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) =>
      ∑ j : Fin (n + 1), |M i j| / A i) + 1
    have hBmax_pos : 0 < Bmax := by
      have : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) =>
          ∑ j : Fin (n + 1), |M i j| / A i) :=
        le_trans (Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hA 0).le)
          (Finset.le_sup' (fun i : Fin (n + 1) => ∑ j : Fin (n + 1), |M i j| / A i) (Finset.mem_univ 0))
      linarith
    refine ⟨(Nat.factorial n : ℝ) * Bmax ^ n,
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hBmax_pos n), x, hx_ne, fun I => ?_⟩
    have heq_x : (fun J => (x J : ℝ)) = wedgeVec (fun k j => (e k j : ℝ)) := by
      ext J; unfold x wedgeVec; rw [Int.cast_det]; congr 1
    rw [heq_x]
    have hbd := compound_wedgeVec_bound M A (fun i => (hA i).le) (fun _ => Bmax) (fun _ => hBmax_pos.le)
      e (fun k i => ?_) I
    · simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hbd
    · have hmul : (M.mulVec (intVecToReal (e k))) i = M i k.castSucc := by
        simp [e, intVecToReal, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmul]
      have h1 : |M i k.castSucc| / A i ≤ ∑ j : Fin (n + 1), |M i j| / A i :=
        Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (hA i).le) (Finset.mem_univ _)
      have h2 : ∑ j : Fin (n + 1), |M i j| / A i ≤ Bmax := by
        have := Finset.le_sup' (fun i : Fin (n + 1) => ∑ j : Fin (n + 1), |M i j| / A i) (Finset.mem_univ i)
        linarith
      exact (div_le_iff₀ (hA i)).mp (le_trans h1 h2)
  have hgoal_div : succMin (dualMatrix M) (fun i => (A i)⁻¹) 0 /
      (|M.det|⁻¹ * (∏ j : Fin (n + 1), A j)) ≤ compoundFirstMin (p := n) M A := by
    refine le_csInf hne_set ?_
    rintro lam ⟨hlam_pos, x, hx_ne, hx_bd⟩
    let w : Fin (n + 1) → ℤ := fun j => (-1 : ℤ) ^ j.1 * x (hodgeEquiv n j)
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hx_ne
      ext I
      let j := (hodgeEquiv n).symm I
      have hj := congrFun h0 j
      simp only [w, Pi.zero_apply, mul_eq_zero] at hj
      have hsign_ne : (-1 : ℤ) ^ j.1 ≠ 0 := pow_ne_zero _ (by norm_num)
      have hx0 := hj.resolve_left hsign_ne
      simpa [j] using hx0
    have hw_li : LinearIndependent ℝ (fun _ : Fin 1 => intVecToReal w) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hk : c 0 • intVecToReal w = 0 := by simpa using hc
      have h0 : c 0 = 0 := (smul_eq_zero.mp hk).resolve_right (intVecToReal_ne_zero hw_ne)
      fin_cases k; exact h0
    have hw_bd : ∀ i : Fin (n + 1),
        |((dualMatrix M).mulVec (intVecToReal w)) i| ≤
          (|M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * lam) * (A i)⁻¹ := by
      intro i
      have heq_mul : ((compoundMatrix (p := n) M).mulVec (fun J => (x J : ℝ))) (hodgeEquiv n i) =
          (-1 : ℝ) ^ i.1 * M.det * ((dualMatrix M).mulVec (intVecToReal w)) i := by
        unfold Matrix.mulVec dotProduct
        rw [← Equiv.sum_comp (hodgeEquiv n)]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        dsimp only
        rw [compoundMatrix_hodge_eq_dualMatrix M hdet i j]
        simp only [w, intVecToReal, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [pow_add]
        ring
      have hbi := hx_bd (hodgeEquiv n i)
      rw [heq_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        compoundBounds_hodgeEquiv A (fun k => (hA k).ne') i] at hbi
      have hdet_pos : 0 < |M.det| := abs_pos.mpr hdet
      have := (le_div_iff₀' hdet_pos).mpr hbi
      calc |((dualMatrix M).mulVec (intVecToReal w)) i|
          ≤ (lam * ((∏ j : Fin (n + 1), A j) * (A i)⁻¹)) / |M.det| := this
        _ = (|M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * lam) * (A i)⁻¹ := by ring
    have hsucc_le : succMin (dualMatrix M) (fun i => (A i)⁻¹) 0 ≤
        |M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * lam :=
      csInf_le ⟨0, fun l hl => hl.1.le⟩
        ⟨mul_pos hscale_pos hlam_pos, fun _ => w, hw_li, fun _ i => hw_bd i⟩
    exact (div_le_iff₀' hscale_pos).mpr hsucc_le
  exact (div_le_iff₀' hscale_pos).mp hgoal_div

/-- **Mahler's compound-body first-minimum lower bound for `p = n = m - 1`**:
`1 ≤ (n + 1) * succMin M A ⟨n, _⟩ * (|M.det|⁻¹ * (∏ j, A j) * compoundFirstMin M A)`. -/
theorem one_le_last_succMin_mul_compoundFirstMin {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hdet : M.det ≠ 0)
    (A : Fin (n + 1) → ℝ) (hA : ∀ i, 0 < A i) :
    1 ≤ ((n + 1 : ℕ) : ℝ) * succMin M A ⟨n, Nat.lt_succ_self n⟩ *
      (|M.det|⁻¹ * (∏ j : Fin (n + 1), A j) * compoundFirstMin (p := n) M A) := by
  have h1 := mahler_lower_bound (isUnit_iff_ne_zero.mpr hdet) hA ⟨n, Nat.lt_succ_self n⟩
  have h2 := succMin_dual_le_compoundFirstMin M hdet A hA
  have hlam_pos : 0 < succMin M A ⟨n, Nat.lt_succ_self n⟩ :=
    succMin_pos hdet hA ⟨n, Nat.lt_succ_self n⟩
  have hidx : (⟨(n + 1) - 1 - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
  rw [hidx] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2
    (mul_nonneg (Nat.cast_nonneg _) hlam_pos.le))

end Schmidt

end ExactOrderAlgebraic
