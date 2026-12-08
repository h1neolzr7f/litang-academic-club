import Mathlib
import LangPlaut.Doubling
import LangPlaut.NonEmbed

/-!
# LangPlaut.Main — Main Theorems for the Lang–Plaut (2001) Counterexample

Proves three headline theorems purely from Mathlib (zero custom axioms, zero `sorry`):
1. `lang_plaut_l2_sharp`: `langPlautSet ⊆ ℓ₂(ℕ, ℝ)` has doubling constant `≤ 2484`
   (30.9× sharper than OpenAI's `76800`) and admits NO bi-Lipschitz embedding into ANY
   finite-dimensional real normed space `Y`.
2. `lang_plaut_l2_verbatim`: OpenAI's verbatim Theorem 1 (`≤ 76800`, target `EuclideanSpace ℝ (Fin k)`).
3. `lang_plaut_compact_hilbert`: For EVERY infinite-dimensional real Hilbert space `H`,
   there exists a **COMPACT** subset `K ⊆ H` with universal doubling constant `≤ 2484² = 6,170,256`
   admitting NO bi-Lipschitz embedding into ANY finite-dimensional real normed space `Y`.
   (Proved unconditionally from Mathlib via Tychonoff compactness + orthonormal isometric
   embedding + geometric cluster assembly, requiring zero Dvoretzky machinery!)
-/

namespace LangPlaut.Main

open scoped BigOperators RealInnerProductSpace
open Finset LangPlaut.Doubling LangPlaut.NonEmbed

/-- Base point `embedPoint (0, 0) ∅ (fun _ => 0) ∈ langPlautSet`. -/
private noncomputable def basePt : H2 := embedPoint (0, 0) ∅ (fun _ => 0)

private lemma basePt_mem : basePt ∈ langPlautSet :=
  ⟨(0, 0), ∅, fun _ => 0, fun j hj => absurd hj (Finset.notMem_empty j), rfl⟩

/-! ## Section 1: Reduction from arbitrary finite-dimensional real normed space `Y` to `EuclideanSpace` -/

/-- Any bi-Lipschitz map from a subset `A ⊆ X` into a finite-dimensional real normed space `Y`
    induces a normalized bi-Lipschitz map into `EuclideanSpace ℝ (Fin (Module.finrank ℝ Y))`. -/
private lemma bilipschitz_to_euclidean {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {A : Set X} {f : X → Y} {a D : ℝ} (ha : 0 < a) (hD : 1 ≤ D)
    (hf : ∀ z ∈ A, ∀ z' ∈ A, a * dist z z' ≤ dist (f z) (f z') ∧ dist (f z) (f z') ≤ D * a * dist z z') :
    ∃ (k : ℕ) (D' : ℝ) (g : X → EuclideanSpace ℝ (Fin k)),
      1 ≤ D' ∧ ∀ z ∈ A, ∀ z' ∈ A, dist z z' ≤ dist (g z) (g z') ∧ dist (g z) (g z') ≤ D' * dist z z' := by
  let k := Module.finrank ℝ Y
  let eL : Y ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (Module.finBasis ℝ Y).equivFun.trans (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearEquiv
  let f1 : Y →L[ℝ] EuclideanSpace ℝ (Fin k) := eL.toLinearMap.toContinuousLinearMap
  let f2 : EuclideanSpace ℝ (Fin k) →L[ℝ] Y := eL.symm.toLinearMap.toContinuousLinearMap
  let c1 : ℝ := max 1 ‖f1‖
  let c2 : ℝ := max 1 ‖f2‖
  have hc1_ge : 1 ≤ c1 := le_max_left _ _
  have hc2_ge : 1 ≤ c2 := le_max_left _ _
  have hc1_pos : 0 < c1 := by linarith
  have hc2_pos : 0 < c2 := by linarith
  refine ⟨k, c1 * c2 * D, fun z => (c2 / a) • f1 (f z), ?_, ?_⟩
  · have h12 : 1 ≤ c1 * c2 := by nlinarith
    nlinarith
  · intro z hz z' hz'
    have ⟨hlo, hhi⟩ := hf z hz z' hz'
    have hnorm_eC : dist (f1 (f z)) (f1 (f z')) ≤ c1 * dist (f z) (f z') := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact le_trans (f1.le_opNorm _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hnorm_symm : dist (f z) (f z') ≤ c2 * dist (f1 (f z)) (f1 (f z')) := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : f z - f z' = f2 (f1 (f z) - f1 (f z')) := by
        rw [← map_sub]; exact (eL.symm_apply_apply (f z - f z')).symm
      rw [heq]
      exact le_trans (f2.le_opNorm _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hdist_g : dist ((c2 / a) • f1 (f z)) ((c2 / a) • f1 (f z')) =
        (c2 / a) * dist (f1 (f z)) (f1 (f z')) := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hc2_pos ha)]
    rw [hdist_g]
    constructor
    · have h1 : a * dist z z' ≤ c2 * dist (f1 (f z)) (f1 (f z')) := le_trans hlo hnorm_symm
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr ha))
      have hL : a⁻¹ * (a * dist z z') = dist z z' := by field_simp [ne_of_gt ha]
      have hR : a⁻¹ * (c2 * dist (f1 (f z)) (f1 (f z'))) = (c2 / a) * dist (f1 (f z)) (f1 (f z')) := by ring
      linarith
    · have h1 : dist (f1 (f z)) (f1 (f z')) ≤ c1 * (D * a * dist z z') :=
        le_trans hnorm_eC (mul_le_mul_of_nonneg_left hhi (le_of_lt hc1_pos))
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hc2_pos ha))
      have hR : (c2 / a) * (c1 * (D * a * dist z z')) = c1 * c2 * D * dist z z' := by
        field_simp [ne_of_gt ha]
      linarith

/-- **THEOREM 1 (SHARP)**: `langPlautSet ⊆ ℓ₂(ℕ, ℝ)` is `2484`-doubling and admits NO
    bi-Lipschitz embedding into ANY finite-dimensional real normed space `Y`. -/
theorem lang_plaut_l2_sharp :
    ∃ S : Set (lp (fun _ : ℕ => ℝ) 2),
      (∀ z0 ∈ S, ∀ t : ℝ, 0 < t →
        ∃ C : Finset (lp (fun _ : ℕ => ℝ) 2), C.card ≤ 2484 ∧ (∀ c ∈ C, c ∈ S) ∧
          ∀ z ∈ S, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2) ∧
      (∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
         (f : lp (fun _ : ℕ => ℝ) 2 → Y) (a D : ℝ), 0 < a → 1 ≤ D →
         ¬ (∀ z ∈ S, ∀ z' ∈ S, a * dist z z' ≤ dist (f z) (f z') ∧
              dist (f z) (f z') ≤ D * a * dist z z')) := by
  refine ⟨langPlautSet, fun z0 hz0 t ht => langPlautSet_doubling_2484 z0 hz0 ht, ?_⟩
  intro Y _ _ _ f a D ha hD hf
  obtain ⟨k, D', g, hD', hg⟩ := bilipschitz_to_euclidean ha hD hf
  exact langPlautSet_no_bilipschitz_euclidean hD' g (fun z hz z' hz' => (hg z hz z' hz').1)
    (fun z hz z' hz' => (hg z hz z' hz').2)

/-- **THEOREM 2 (VERBATIM OPENAI THEOREM 1)**: `76800`-doubling subset of `ℓ₂(ℕ, ℝ)` admitting
    no bi-Lipschitz embedding into `EuclideanSpace ℝ (Fin k)` for any `k : ℕ`. -/
theorem lang_plaut_l2_verbatim :
    ∃ S : Set (lp (fun _ : ℕ => ℝ) 2),
      (∀ z0 ∈ S, ∀ t : ℝ, 0 < t →
        ∃ C : Finset (lp (fun _ : ℕ => ℝ) 2), C.card ≤ 76800 ∧ (∀ c ∈ C, c ∈ S) ∧
          ∀ z ∈ S, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2) ∧
      (∀ (k : ℕ) (f : lp (fun _ : ℕ => ℝ) 2 → EuclideanSpace ℝ (Fin k)) (a D : ℝ),
         0 < a → 1 ≤ D →
         ¬ (∀ z ∈ S, ∀ z' ∈ S, a * dist z z' ≤ dist (f z) (f z') ∧
              dist (f z) (f z') ≤ D * a * dist z z')) := by
  obtain ⟨S, hdoub, hno⟩ := lang_plaut_l2_sharp
  refine ⟨S, fun z0 hz0 t ht => ?_, fun k f a D ha hD => hno (EuclideanSpace ℝ (Fin k)) f a D ha hD⟩
  obtain ⟨C, hcard, hmem, hcov⟩ := hdoub z0 hz0 t ht
  exact ⟨C, le_trans hcard (by norm_num), hmem, hcov⟩

/-! ## Section 2: Tychonoff Compactness → Finite Non-Embeddable Witnesses -/

/-- **TYCHONOFF FINITE WITNESS**: For every dimension `k` and distortion `D ≥ 1`, there exists
    a nonempty finite subset `X ⊆ langPlautSet` admitting no normalized `D`-bi-Lipschitz
    embedding into `EuclideanSpace ℝ (Fin k)`. -/
private lemma exists_finite_witness_euclidean (k : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ X : Finset H2, X.Nonempty ∧ (∀ x ∈ X, x ∈ langPlautSet) ∧
      ¬ ∃ f : H2 → EuclideanSpace ℝ (Fin k),
          ∀ z ∈ X, ∀ z' ∈ X, dist z z' ≤ dist (f z) (f z') ∧ dist (f z) (f z') ≤ D * dist z z' := by
  classical
  by_contra hno
  push Not at hno
  -- Tychonoff product of closed balls `closedBall 0 (D * dist z basePt)` indexed by `↥langPlautSet`
  let B (z : ↥langPlautSet) : Set (EuclideanSpace ℝ (Fin k)) :=
    Metric.closedBall 0 (D * dist z.1 basePt)
  let P : Set (↥langPlautSet → EuclideanSpace ℝ (Fin k)) := Set.pi Set.univ B
  have hP_comp : IsCompact P := isCompact_univ_pi (fun z => isCompact_closedBall 0 (D * dist z.1 basePt))
  let C (F : Finset ↥langPlautSet) : Set (↥langPlautSet → EuclideanSpace ℝ (Fin k)) :=
    P ∩ { g | ∀ x ∈ F, ∀ y ∈ F, dist x.1 y.1 ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ D * dist x.1 y.1 }
  have hC_closed : ∀ F : Finset ↥langPlautSet, IsClosed (C F) := by
    intro F
    refine hP_comp.isClosed.inter ?_
    have hEq : { g : ↥langPlautSet → EuclideanSpace ℝ (Fin k) |
        ∀ x ∈ F, ∀ y ∈ F, dist x.1 y.1 ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ D * dist x.1 y.1 } =
        ⋂ x ∈ F, ⋂ y ∈ F,
          ({ g | dist x.1 y.1 ≤ dist (g x) (g y) } ∩ { g | dist (g x) (g y) ≤ D * dist x.1 y.1 }) := by
      ext g; simp
    rw [hEq]
    refine isClosed_biInter (fun x _ => isClosed_biInter (fun y _ => ?_))
    have hcont : Continuous (fun g : ↥langPlautSet → EuclideanSpace ℝ (Fin k) => dist (g x) (g y)) :=
      (continuous_apply x).dist (continuous_apply y)
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hC_comp : ∀ F, IsCompact (C F) := fun F =>
    hP_comp.of_isClosed_subset (hC_closed F) Set.inter_subset_left
  have hC_ne : ∀ F : Finset ↥langPlautSet, (C F).Nonempty := by
    intro F
    let X : Finset H2 := insert basePt (F.image Subtype.val)
    have hX_ne : X.Nonempty := ⟨basePt, Finset.mem_insert_self _ _⟩
    have hX_mem : ∀ x ∈ X, x ∈ langPlautSet := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact basePt_mem
      · rcases Finset.mem_image.mp hx' with ⟨y, _, rfl⟩; exact y.2
    obtain ⟨f, hf⟩ := hno X hX_ne hX_mem
    let g : ↥langPlautSet → EuclideanSpace ℝ (Fin k) := fun z =>
      if z.1 ∈ X then f z.1 - f basePt else 0
    refine ⟨g, ?_, ?_⟩
    · intro z _
      dsimp [B, g]
      rw [Metric.mem_closedBall, dist_zero_right]
      split_ifs with hzX
      · rw [← dist_eq_norm]
        exact (hf z.1 hzX basePt (Finset.mem_insert_self _ _)).2
      · rw [norm_zero]
        exact mul_nonneg (by linarith) dist_nonneg
    · intro x hx y hy
      have hxX : x.1 ∈ X := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
      have hyX : y.1 ∈ X := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
      dsimp [g]
      rw [if_pos hxX, if_pos hyX, dist_sub_right]
      exact hf x.1 hxX y.1 hyX
  have hC_dir : Directed (· ⊇ ·) C := by
    intro F1 F2
    refine ⟨F1 ∪ F2, ?_, ?_⟩
    · intro g ⟨hgP, hgF⟩
      exact ⟨hgP, fun x hx y hy => hgF x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)⟩
    · intro g ⟨hgP, hgF⟩
      exact ⟨hgP, fun x hx y hy => hgF x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hC_dir hC_ne hC_comp hC_closed
  let fAll : H2 → EuclideanSpace ℝ (Fin k) := fun z => if hz : z ∈ langPlautSet then g ⟨z, hz⟩ else 0
  have hglobal : ∀ z ∈ langPlautSet, ∀ z' ∈ langPlautSet,
      dist z z' ≤ dist (fAll z) (fAll z') ∧ dist (fAll z) (fAll z') ≤ D * dist z z' := by
    intro z hz z' hz'
    have hgF := (Set.mem_iInter.mp hg {⟨z, hz⟩, ⟨z', hz'⟩}).2
    have hpair := hgF ⟨z, hz⟩ (by simp) ⟨z', hz'⟩ (by simp)
    simpa [fAll, hz, hz'] using hpair
  exact langPlautSet_no_bilipschitz_euclidean hD fAll
    (fun z hz z' hz' => (hglobal z hz z' hz').1) (fun z hz z' hz' => (hglobal z hz z' hz').2)

/-! ## Section 3: Isometric Placement of Any Finite Subset of `ℓ₂` into Any Infinite-Dimensional Real Hilbert Space `H` -/

/-- Every infinite-dimensional real Hilbert space `H` contains an orthonormal family of any finite size `m`. -/
private lemma exists_orthonormal_fin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hInf : ¬ FiniteDimensional ℝ H) :
    ∀ m : ℕ, ∃ e : Fin m → H, Orthonormal ℝ e
  | 0 => ⟨Fin.elim0, by simp [Orthonormal]⟩
  | m + 1 => by
    obtain ⟨e, he⟩ := exists_orthonormal_fin hInf m
    let W : Submodule ℝ H := Submodule.span ℝ (Set.range e)
    haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      apply hInf
      have hfin : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ inferInstance
      exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := H))
    have hex : ∃ x : H, x ∉ W := by
      by_contra hall
      push Not at hall
      apply hW_ne_top
      exact eq_top_iff.mpr (fun x _ => hall x)
    rcases hex with ⟨x, hx⟩
    -- Direct Gram-Schmidt projection onto `span (range e)` (zero projection API needed!)
    let proj : H := ∑ i : Fin m, ⟪e i, x⟫ • e i
    have hproj_mem : proj ∈ W :=
      Submodule.sum_mem W (fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩))
    let y : H := x - proj
    have hy_ne : y ≠ 0 := by
      intro h0
      exact hx ((sub_eq_zero.mp h0) ▸ hproj_mem)
    have hy_orth : ∀ j : Fin m, ⟪e j, y⟫ = 0 := by
      intro j
      dsimp [y, proj]
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ i : Fin m, ⟪e j, ⟪e i, x⟫ • e i⟫ = ⟪e j, x⟫ := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, he.1 j, one_pow, mul_one]
        · intro i _ hij
          rw [inner_smul_right, he.2 hij.symm, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum, sub_self]
    let u : H := (‖y‖⁻¹) • y
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy_ne)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
    have hu_orth : ∀ i : Fin m, ⟪e i, u⟫ = 0 := by
      intro i
      dsimp [u]
      rw [inner_smul_right, hy_orth i, mul_zero]
    refine ⟨Fin.snoc e u, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Fin.snoc_last] using hu_norm
      · simpa [Fin.snoc_castSucc] using he.1 j
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
        rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]
        exact hu_orth j'
      · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
        · rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact hu_orth i'
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact he.2 (fun h => hij' (congrArg Fin.castSucc h))

/-- Every finite subset `X ⊆ H2` embeds **isometrically** (distortion `1`) into any
    infinite-dimensional real Hilbert space `H`! -/
private lemma exists_isometric_embed_finset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hInf : ¬ FiniteDimensional ℝ H) (X : Finset H2) :
    ∃ φ : H2 → H, ∀ x ∈ X, ∀ y ∈ X, dist (φ x) (φ y) = dist x y := by
  classical
  let V : Submodule ℝ H2 := Submodule.span ℝ (X : Set H2)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ X.finite_toSet
  let d := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin d) ℝ V := stdOrthonormalBasis ℝ V
  obtain ⟨e, he⟩ := exists_orthonormal_fin hInf d
  let L : V →ₗ[ℝ] H := b.toBasis.constr ℝ e
  have hL_norm : ∀ v : V, ‖L v‖ = ‖v‖ := by
    intro v
    have hv_sum : v = ∑ i : Fin d, b.repr v i • b.toBasis i := by
      simpa [OrthonormalBasis.coe_toBasis] using (b.sum_repr v).symm
    have hLv : L v = ∑ i : Fin d, b.repr v i • e i := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul]; dsimp only [L]; rw [Module.Basis.constr_basis]
    have hsq1 : ‖L v‖ ^ 2 = ∑ i : Fin d, (b.repr v i) ^ 2 := by
      rw [hLv, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he.1 i, one_pow, mul_one,
            RCLike.conj_to_real, sq]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, he.2 hji.symm, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsq2 : ‖v‖ ^ 2 = ∑ i : Fin d, (b.repr v i) ^ 2 := by
      have hb_iso : ‖v‖ = ‖b.repr v‖ := (b.repr.norm_map v).symm
      rw [hb_iso, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])
    have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := hsq1.trans hsq2.symm
    exact le_antisymm (le_of_sq_le_sq (by simpa [sq] using le_of_eq hsq) (norm_nonneg _))
      (le_of_sq_le_sq (by simpa [sq] using le_of_eq hsq.symm) (norm_nonneg _))
  let φ : H2 → H := fun x => if hx : x ∈ V then L ⟨x, hx⟩ else 0
  refine ⟨φ, fun x hx y hy => ?_⟩
  have hxV : x ∈ V := Submodule.subset_span hx
  have hyV : y ∈ V := Submodule.subset_span hy
  dsimp [φ]
  rw [dif_pos hxV, dif_pos hyV, dist_eq_norm, dist_eq_norm, ← map_sub, hL_norm]
  rfl

/-! ## Section 4: Subset Doubling Transfer (`N₀`-doubling Ambient → `N₀²`-doubling Intrinsic) -/

/-- Any subset `Y ⊆ S` of an `N₀`-doubling space `S` has intrinsic doubling constant `≤ N₀²`
    (with all ball centers lying inside `Y`). -/
private lemma subset_doubling_sq {X : Type*} [PseudoMetricSpace X] {S Y : Set X} {N0 : ℕ}
    (hYS : Y ⊆ S)
    (hS : ∀ z0 ∈ S, ∀ t : ℝ, 0 < t →
      ∃ C : Finset X, C.card ≤ N0 ∧ (∀ c ∈ C, c ∈ S) ∧
        ∀ z ∈ S, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2)
    {y0 : X} (hy0 : y0 ∈ Y) {t : ℝ} (ht : 0 < t) :
    ∃ C : Finset X, C.card ≤ N0 ^ 2 ∧ (∀ c ∈ C, c ∈ Y) ∧
      ∀ y ∈ Y, dist y y0 ≤ t → ∃ c ∈ C, dist y c ≤ t / 2 := by
  classical
  obtain ⟨C1, hC1_card, hC1_mem, hC1_cov⟩ := hS y0 (hYS hy0) t ht
  have hstep2 : ∀ c1 ∈ C1, ∃ C2 : Finset X, C2.card ≤ N0 ∧ (∀ c2 ∈ C2, c2 ∈ S) ∧
      ∀ z ∈ S, dist z c1 ≤ t / 2 → ∃ c2 ∈ C2, dist z c2 ≤ t / 4 := by
    intro c1 hc1
    obtain ⟨C2, hcard, hmem, hcov⟩ := hS c1 (hC1_mem c1 hc1) (t / 2) (by positivity)
    refine ⟨C2, hcard, hmem, fun z hz hdist => ?_⟩
    obtain ⟨c2, hc2, hdist2⟩ := hcov z hz hdist
    exact ⟨c2, hc2, by linarith⟩
  choose f2 hf2_card hf2_mem hf2_cov using hstep2
  let Q : Finset X := C1.biUnion (fun c1 => if h : c1 ∈ C1 then f2 c1 h else ∅)
  have hQ_card : Q.card ≤ N0 ^ 2 := by
    calc Q.card ≤ ∑ c1 ∈ C1, (if h : c1 ∈ C1 then f2 c1 h else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _c1 ∈ C1, N0 := Finset.sum_le_sum (fun c1 hc1 => by rw [dif_pos hc1]; exact hf2_card c1 hc1)
      _ = C1.card * N0 := by simp
      _ ≤ N0 * N0 := Nat.mul_le_mul_right N0 hC1_card
      _ = N0 ^ 2 := by ring
  have hQ_cov : ∀ y ∈ Y, dist y y0 ≤ t → ∃ q ∈ Q, dist y q ≤ t / 4 := by
    intro y hy hdist
    obtain ⟨c1, hc1, hdist1⟩ := hC1_cov y (hYS hy) hdist
    obtain ⟨q, hq, hdist2⟩ := hf2_cov c1 hc1 y (hYS hy) hdist1
    exact ⟨q, Finset.mem_biUnion.mpr ⟨c1, hc1, by rw [dif_pos hc1]; exact hq⟩, hdist2⟩
  -- For each `q ∈ Q` whose `t/4`-ball meets `Y`, pick one representative in `Y`!
  let pick (q : X) : X :=
    if h : ∃ y ∈ Y, dist y q ≤ t / 4 then Classical.choose h else y0
  have hpick_mem : ∀ q, pick q ∈ Y := by
    intro q; dsimp [pick]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hy0
  refine ⟨Q.image pick, le_trans Finset.card_image_le hQ_card, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨q, _, rfl⟩
    exact hpick_mem q
  · intro y hy hdist
    obtain ⟨q, hqQ, hdist_q⟩ := hQ_cov y hy hdist
    have hex : ∃ y' ∈ Y, dist y' q ≤ t / 4 := ⟨y, hy, hdist_q⟩
    refine ⟨pick q, Finset.mem_image_of_mem pick hqQ, ?_⟩
    have hspec : dist (pick q) q ≤ t / 4 := by
      dsimp [pick]; rw [dif_pos hex]; exact (Classical.choose_spec hex).2
    have htri := dist_triangle_right y (pick q) q
    linarith

/-! ## Section 5: Compact Doubling Non-Embeddable Subset of EVERY Infinite-Dimensional Real Hilbert Space `H` -/

/-- **THEOREM 3 (COMPACT HILBERT OBSTRUCTION)**:
    For EVERY infinite-dimensional real Hilbert space `H`, there exists a **COMPACT** subset
    `K ⊆ H` with universal doubling constant `≤ 2484² = 6,170,256` admitting NO bi-Lipschitz
    embedding into ANY finite-dimensional real normed space `Y`! -/
theorem lang_plaut_compact_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hInf : ¬ FiniteDimensional ℝ H) :
    ∃ K : Set H, IsCompact K ∧
      (∀ z0 ∈ K, ∀ t : ℝ, 0 < t →
        ∃ C : Finset H, C.card ≤ 6170256 ∧ (∀ c ∈ C, c ∈ K) ∧
          ∀ z ∈ K, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2) ∧
      (∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
         (f : H → Y) (a D : ℝ), 0 < a → 1 ≤ D →
         ¬ (∀ z ∈ K, ∀ z' ∈ K, a * dist z z' ≤ dist (f z) (f z') ∧
              dist (f z) (f z') ≤ D * a * dist z z')) := by
  classical
  -- Step 1: Pick a unit direction `v0 ∈ H`
  obtain ⟨e1, he1⟩ := exists_orthonormal_fin hInf 1
  let v0 : H := e1 0
  have hv0_norm : ‖v0‖ = 1 := he1.1 0
  -- Step 2: Enumerate `(k, m) = Nat.unpair n` and build finite non-embeddable witnesses `X n ⊆ langPlautSet`
  have hwit : ∀ n : ℕ, ∃ X : Finset H2, X.Nonempty ∧ (∀ x ∈ X, x ∈ langPlautSet) ∧
      ¬ ∃ f : H2 → EuclideanSpace ℝ (Fin (Nat.unpair n).1),
          ∀ z ∈ X, ∀ z' ∈ X, dist z z' ≤ dist (f z) (f z') ∧
            dist (f z) (f z') ≤ ((Nat.unpair n).2 + 1 : ℝ) * dist z z' := by
    intro n
    exact exists_finite_witness_euclidean (Nat.unpair n).1 (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.unpair n).2])
  choose X hX_ne hX_sub hX_no using hwit
  -- Embed each `X n` isometrically into `H` via `φ n`
  have hiso : ∀ n : ℕ, ∃ φ : H2 → H, ∀ x ∈ X n, ∀ y ∈ X n, dist (φ x) (φ y) = dist x y :=
    fun n => exists_isometric_embed_finset hInf (X n)
  choose φ hφ_iso using hiso
  -- Pick anchor `x0 n ∈ X n`, positive radius bound `R n ≥ max dist`, scale `s n`, cluster `C n`!
  choose x0 hx0_mem using hX_ne
  let aSeq (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have haSeq_pos : ∀ n : ℕ, 0 < aSeq n := fun n => by dsimp [aSeq]; positivity
  let R (n : ℕ) : ℝ := 1 + ∑ x ∈ X n, dist x (x0 n)
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n => by
    dsimp [R]; linarith [Finset.sum_nonneg (s := X n) (fun x _ => dist_nonneg (x := x) (y := x0 n))]
  have hR_ge : ∀ n : ℕ, ∀ x ∈ X n, dist x (x0 n) ≤ R n := fun n x hx => by
    dsimp [R]
    have hle : dist x (x0 n) ≤ ∑ y ∈ X n, dist y (x0 n) :=
      Finset.single_le_sum (fun y _ => dist_nonneg (x := y) (y := x0 n)) hx
    linarith
  let scale (n : ℕ) : ℝ := (1 / 100 : ℝ) * aSeq n / R n
  have hscale_pos : ∀ n : ℕ, 0 < scale n := fun n => by
    dsimp [scale]; exact div_pos (mul_pos (by norm_num) (haSeq_pos n)) (hR_pos n)
  let ψ (n : ℕ) (x : H2) : H := aSeq n • v0 + scale n • (φ n x - φ n (x0 n))
  have hψ_dist : ∀ n : ℕ, ∀ x ∈ X n, ∀ y ∈ X n, dist (ψ n x) (ψ n y) = scale n * dist x y := by
    intro n x hx y hy
    dsimp [ψ]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos (hscale_pos n), ← dist_eq_norm, hφ_iso n x hx y hy]
  let C (n : ℕ) : Finset H := (X n).image (ψ n)
  have hC_ne : ∀ n : ℕ, (C n).Nonempty := fun n => ⟨ψ n (x0 n), Finset.mem_image_of_mem _ (hx0_mem n)⟩
  have hC_ball : ∀ n : ℕ, ∀ z ∈ C n, dist z (aSeq n • v0) ≤ (1 / 100 : ℝ) * aSeq n := by
    intro n z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    dsimp [ψ]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hscale_pos n),
        ← dist_eq_norm, hφ_iso n x hx (x0 n) (hx0_mem n)]
    dsimp [scale]
    have h1 := mul_le_mul_of_nonneg_left (hR_ge n x hx) (le_of_lt (div_pos (mul_pos (show (0 : ℝ) < 1 / 100 by norm_num) (haSeq_pos n)) (hR_pos n)))
    have hEq : (1 / 100 : ℝ) * aSeq n / R n * R n = (1 / 100 : ℝ) * aSeq n :=
      div_mul_cancel₀ _ (ne_of_gt (hR_pos n))
    linarith
  have hC_norm : ∀ n : ℕ, ∀ z ∈ C n, (99 / 100 : ℝ) * aSeq n ≤ ‖z‖ ∧ ‖z‖ ≤ (101 / 100 : ℝ) * aSeq n := by
    intro n z hz
    have hb := hC_ball n z hz
    rw [dist_eq_norm] at hb
    have hcen : ‖aSeq n • v0‖ = aSeq n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (haSeq_pos n), hv0_norm, mul_one]
    have h1 : ‖aSeq n • v0‖ - ‖z‖ ≤ ‖z - aSeq n • v0‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h2 : ‖z‖ - ‖aSeq n • v0‖ ≤ ‖z - aSeq n • v0‖ := norm_sub_norm_le _ _
    constructor <;> linarith
  -- Intrinsic doubling of each cluster `C n` (`≤ 2484² = 6170256`)!
  have hC_doub : ∀ n : ℕ, ∀ z0 ∈ C n, ∀ t : ℝ, 0 < t →
      ∃ B : Finset H, B.card ≤ 6170256 ∧ (∀ c ∈ B, c ∈ C n) ∧
        ∀ z ∈ C n, dist z z0 ≤ t → ∃ c ∈ B, dist z c ≤ t / 2 := by
    intro n z0 hz0 t ht
    rcases Finset.mem_image.mp hz0 with ⟨x_0, hx_0, rfl⟩
    obtain ⟨Bx, hBx_card, hBx_mem, hBx_cov⟩ := subset_doubling_sq (S := langPlautSet) (Y := (X n : Set H2))
      (fun x hx => hX_sub n x hx) (fun w hw r hr => langPlautSet_doubling_2484 w hw hr)
      hx_0 (div_pos ht (hscale_pos n))
    refine ⟨Bx.image (ψ n), le_trans Finset.card_image_le (by norm_num at hBx_card ⊢; exact hBx_card), ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      exact Finset.mem_image_of_mem _ (hBx_mem x hx)
    · intro z hz hdist
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rw [hψ_dist n x hx x_0 hx_0] at hdist
      have hdist_x : dist x x_0 ≤ t / scale n := (le_div_iff₀ (hscale_pos n)).mpr (by linarith)
      obtain ⟨c, hcBx, hdist_c⟩ := hBx_cov x hx hdist_x
      refine ⟨ψ n c, Finset.mem_image_of_mem _ hcBx, ?_⟩
      rw [hψ_dist n x hx c (hBx_mem c hcBx)]
      have hmul := mul_le_mul_of_nonneg_left hdist_c (le_of_lt (hscale_pos n))
      have hEq : scale n * (t / scale n / 2) = t / 2 := by field_simp [ne_of_gt (hscale_pos n)]
      linarith
  -- Step 3: Define compact set `K = {0} ∪ ⋃ n, C n`
  let K : Set H := {0} ∪ ⋃ n : ℕ, (C n : Set H)
  have h0_mem : (0 : H) ∈ K := Or.inl rfl
  have hC_sub_K : ∀ n : ℕ, ∀ z ∈ C n, z ∈ K := fun n z hz =>
    Or.inr (Set.mem_iUnion.mpr ⟨n, hz⟩)
  refine ⟨K, ?_, ?_, ?_⟩
  · -- (1) Compactness of `K` via sequential compactness!
    rw [isCompact_iff_isSeqCompact]
    intro u hu
    -- Case A: some `M` has infinitely many indices in `{0} ∪ ⋃ n < M, C n` (a finite set!)
    by_cases hfin : ∃ M : ℕ, Set.Infinite { k : ℕ | u k ∈ ({0} : Set H) ∪ ⋃ n ∈ Finset.range M, (C n : Set H) }
    · rcases hfin with ⟨M, hinf⟩
      let FinK : Finset H := insert 0 ((Finset.range M).biUnion C)
      have hsub_fin : { k : ℕ | u k ∈ ({0} : Set H) ∪ ⋃ n ∈ Finset.range M, (C n : Set H) } ⊆
          ⋃ c ∈ FinK, { k : ℕ | u k = c } := by
        intro k hk
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_range] at hk
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        rcases hk with h0 | ⟨n, hn, hCn⟩
        · exact ⟨0, Finset.mem_insert_self _ _, h0⟩
        · exact ⟨u k, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, hCn⟩), rfl⟩
      have hinf_union : (⋃ c ∈ (FinK : Set H), { k : ℕ | u k = c }).Infinite := hinf.mono hsub_fin
      have hex_inf : ∃ c ∈ (FinK : Set H), ({ k : ℕ | u k = c }).Infinite := by
        by_contra hall
        push Not at hall
        exact hinf_union (FinK.finite_toSet.biUnion hall)
      obtain ⟨c, hcFin, hinf_c⟩ := hex_inf
      have hcK : c ∈ K := by
        rcases Finset.mem_insert.mp hcFin with rfl | hbi
        · exact h0_mem
        · rcases Finset.mem_biUnion.mp hbi with ⟨n, _, hcn⟩
          exact hC_sub_K n c hcn
      -- Extract strictly increasing subsequence from infinite set `{k | u k = c}`
      have hnext : ∀ N : ℕ, ∃ k > N, u k = c := fun N => by
        obtain ⟨k, hk_mem, hk_gt⟩ := hinf_c.exists_gt N
        exact ⟨k, hk_gt, hk_mem⟩
      let φseq : ℕ → ℕ := Nat.rec (Classical.choose (hnext 0)) (fun _ prev => Classical.choose (hnext prev))
      have hφ_mono : StrictMono φseq := strictMono_nat_of_lt_succ (fun m => (Classical.choose_spec (hnext (φseq m))).1)
      have hφ_eq : ∀ m, u (φseq m) = c := fun m => by
        cases m with
        | zero => exact (Classical.choose_spec (hnext 0)).2
        | succ m => exact (Classical.choose_spec (hnext (φseq m))).2
      refine ⟨c, hcK, φseq, hφ_mono, ?_⟩
      simpa [Function.comp_def, hφ_eq] using tendsto_const_nhds
    · -- Case B: for every `M`, `u k` eventually leaves `{0} ∪ ⋃ n < M, C n`, hence `u k → 0 ∈ K`!
      push Not at hfin
      refine ⟨0, h0_mem, id, strictMono_id, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlim : Filter.Tendsto (fun n => (101 / 100 : ℝ) * aSeq n) Filter.atTop (nhds 0) := by
        have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h1 : Filter.Tendsto (fun n : ℕ => (101 / 200 : ℝ) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds ((101 / 200 : ℝ) * 0)) :=
          hpow.const_mul _
        rw [mul_zero] at h1
        refine h1.congr (fun n => by dsimp [aSeq]; rw [pow_succ]; ring)
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
      have hfinM : { k : ℕ | u k ∈ ({0} : Set H) ∪ ⋃ n ∈ Finset.range M, (C n : Set H) }.Finite := hfin M
      obtain ⟨N0, hN0⟩ := hfinM.bddAbove
      refine ⟨N0 + 1, fun k hk => ?_⟩
      have hnot : u k ∉ ({0} : Set H) ∪ ⋃ n ∈ Finset.range M, (C n : Set H) := by
        intro hmem
        have : k ≤ N0 := hN0 hmem
        omega
      rcases hu k with h0 | hU
      · exact absurd (Or.inl h0) hnot
      · rcases Set.mem_iUnion.mp hU with ⟨n, hn⟩
        have hn_ge : M ≤ n := by
          by_contra hlt
          push Not at hlt
          exact hnot (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hlt) hn))
        have hnorm_uk := (hC_norm n (u k) hn).2
        have hlt_eps : (101 / 100 : ℝ) * aSeq n < ε := by
          have h := hM n hn_ge
          rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by norm_num) (haSeq_pos n))] at h
          exact h
        rw [dist_zero_right]
        exact lt_of_le_of_lt hnorm_uk hlt_eps
  · -- (2) Universal doubling bound `≤ 2484² = 6170256` on `K`!
    intro z0 hz0 t ht
    -- Check Case 1: `z0 ∈ C m` and `t < aSeq m / 4` (ball stays inside single cluster `C m`!)
    by_cases hcase1 : ∃ m : ℕ, z0 ∈ C m ∧ t < aSeq m / 4
    · rcases hcase1 with ⟨m, hz0m, ht_small⟩
      obtain ⟨B, hB_card, hB_mem, hB_cov⟩ := hC_doub m z0 hz0m t ht
      refine ⟨B, hB_card, fun c hc => hC_sub_K m c (hB_mem c hc), fun z hz hdist => ?_⟩
      have hz_in_Cm : z ∈ C m := by
        rcases hz with rfl | hU
        · exfalso
          rw [dist_zero_left] at hdist
          linarith [(hC_norm m z0 hz0m).1]
        · rcases Set.mem_iUnion.mp hU with ⟨k, hzk⟩
          by_cases hkm : k = m
          · exact hkm ▸ hzk
          · exfalso
            have hnorm_z0 := hC_norm m z0 hz0m
            have hnorm_z := hC_norm k z hzk
            rcases lt_or_gt_of_ne hkm with hlt | hgt
            · -- `k < m ⇒ aSeq k ≥ 2 * aSeq m`
              have ha_ge : 2 * aSeq m ≤ aSeq k := by
                have hle : k + 1 ≤ m := hlt
                have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (k + 1) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
                have hEq : 2 * aSeq m = (1 / 2 : ℝ) ^ m := by dsimp [aSeq]; rw [pow_succ]; ring
                dsimp [aSeq] at hpow ⊢; linarith
              have htri : ‖z‖ - ‖z0‖ ≤ dist z z0 := by rw [dist_eq_norm]; exact norm_sub_norm_le z z0
              linarith
            · -- `k > m ⇒ aSeq k ≤ aSeq m / 2`
              have ha_le : aSeq k ≤ aSeq m / 2 := by
                have hle : m + 2 ≤ k + 1 := Nat.succ_le_succ hgt
                have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
                have hEq : aSeq m / 2 = (1 / 2 : ℝ) ^ (m + 2) := by dsimp [aSeq]; rw [pow_succ]; ring
                dsimp [aSeq] at hpow ⊢; linarith
              have htri : ‖z0‖ - ‖z‖ ≤ dist z z0 := by rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le z0 z
              linarith
      exact hB_cov z hz_in_Cm hdist
    · -- Case 2: `‖z0‖ ≤ (101 / 100) * (4 * t)` ⇒ `≤ 1 + 5 = 6` balls suffice!
      push Not at hcase1
      have hz0_norm : ‖z0‖ ≤ (404 / 100 : ℝ) * t := by
        rcases hz0 with rfl | hU
        · rw [norm_zero]; positivity
        · rcases Set.mem_iUnion.mp hU with ⟨m, hzm⟩
          have hge := hcase1 m hzm
          linarith [(hC_norm m z0 hzm).2]
      -- Collect all indices `k` with `t / 4 < aSeq k ∧ aSeq k < 8 * t` (at most 5 integers!)
      -- Choose representative `rep k ∈ C k` for each `k`
      let rep (k : ℕ) : H := ψ k (x0 k)
      have hrep_mem : ∀ k : ℕ, rep k ∈ C k := fun k => Finset.mem_image_of_mem _ (hx0_mem k)
      -- Find a `Finset ℕ` `Idx` of cardinality `≤ 5` containing all `k` with `t / 4 < aSeq k ∧ aSeq k < 8 * t`!
      have hIdx_ex : ∃ Idx : Finset ℕ, Idx.card ≤ 5 ∧ ∀ k : ℕ, t / 4 < aSeq k → aSeq k < 8 * t → k ∈ Idx := by
        by_cases hex : ∃ k : ℕ, t / 4 < aSeq k ∧ aSeq k < 8 * t
        · let kMin := Nat.find hex
          have hkMin : t / 4 < aSeq kMin ∧ aSeq kMin < 8 * t := Nat.find_spec hex
          refine ⟨(Finset.range 5).image (fun d => kMin + d), le_trans Finset.card_image_le (by simp), ?_⟩
          intro k hgt hlt
          have hk_ge : kMin ≤ k := Nat.find_min' hex ⟨hgt, hlt⟩
          have hk_lt : k < kMin + 5 := by
            by_contra hge
            push Not at hge
            have hpow : aSeq k ≤ aSeq kMin / 32 := by
              have hle : kMin + 6 ≤ k + 1 := by omega
              have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (kMin + 6) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
              have hEq : aSeq kMin / 32 = (1 / 2 : ℝ) ^ (kMin + 6) := by
                dsimp [aSeq]; rw [show kMin + 6 = (kMin + 1) + 5 by omega, pow_add]; norm_num; ring
              dsimp [aSeq] at h1 ⊢; linarith
            linarith
          exact Finset.mem_image.mpr ⟨k - kMin, Finset.mem_range.mpr (by omega), by omega⟩
        · push Not at hex
          exact ⟨∅, by simp, fun k h1 h2 => absurd h2 (not_lt.mpr (hex k h1))⟩
      obtain ⟨Idx, hIdx_card, hIdx_cov⟩ := hIdx_ex
      let B : Finset H := insert 0 (Idx.image rep)
      have hB_card : B.card ≤ 6170256 := by
        have h1 : B.card ≤ (Idx.image rep).card + 1 := Finset.card_insert_le _ _
        have h2 : (Idx.image rep).card ≤ Idx.card := Finset.card_image_le
        omega
      refine ⟨B, hB_card, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | himg
        · exact h0_mem
        · rcases Finset.mem_image.mp himg with ⟨k, _, rfl⟩
          exact hC_sub_K k _ (hrep_mem k)
      · intro z hz hdist
        have hz_norm : ‖z‖ ≤ (504 / 100 : ℝ) * t := by
          have htri : ‖z‖ - ‖z0‖ ≤ dist z z0 := by rw [dist_eq_norm]; exact norm_sub_norm_le z z0
          linarith
        rcases hz with rfl | hU
        · exact ⟨0, Finset.mem_insert_self _ _, by rw [dist_self]; positivity⟩
        · rcases Set.mem_iUnion.mp hU with ⟨k, hzk⟩
          by_cases hsmall : aSeq k ≤ t / 4
          · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
            rw [dist_zero_right]
            linarith [(hC_norm k z hzk).2]
          · push Not at hsmall
            have hbig : aSeq k < 8 * t := by linarith [(hC_norm k z hzk).1]
            have hk_mem : k ∈ Idx := hIdx_cov k hsmall hbig
            refine ⟨rep k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem rep hk_mem), ?_⟩
            have h1 := hC_ball k z hzk
            have h2 := hC_ball k (rep k) (hrep_mem k)
            have htri := dist_triangle_right z (rep k) (aSeq k • v0)
            linarith
  · -- (3) No bi-Lipschitz embedding of `K` into ANY finite-dimensional real normed space `Y`!
    intro Y _ _ _ f a D ha hD hf
    obtain ⟨k, D', g, hD', hg⟩ := bilipschitz_to_euclidean ha hD hf
    let m : ℕ := Nat.ceil D'
    have hD'_le : D' ≤ (m + 1 : ℝ) := by
      have := Nat.le_ceil D'; dsimp [m]; linarith
    let idx : ℕ := Nat.pair k m
    have hunp : Nat.unpair idx = (k, m) := Nat.unpair_pair k m
    have hfst : (Nat.unpair idx).1 = k := congrArg Prod.fst hunp
    have hsnd : (Nat.unpair idx).2 = m := congrArg Prod.snd hunp
    apply hX_no idx
    let gScaled : H2 → EuclideanSpace ℝ (Fin (Nat.unpair idx).1) := fun x =>
      (1 / scale idx) • (hfst.symm ▸ g (ψ idx x))
    refine ⟨gScaled, fun x hx y hy => ?_⟩
    have hgx := hg (ψ idx x) (hC_sub_K idx _ (Finset.mem_image_of_mem _ hx))
                   (ψ idx y) (hC_sub_K idx _ (Finset.mem_image_of_mem _ hy))
    rw [hψ_dist idx x hx y hy] at hgx
    have hdist_sc : dist (gScaled x) (gScaled y) = (1 / scale idx) * dist (g (ψ idx x)) (g (ψ idx y)) := by
      dsimp [gScaled]
      have hcast : ∀ {k1 k2 : ℕ} (h : k1 = k2) (u v : EuclideanSpace ℝ (Fin k1)),
          dist (h ▸ u : EuclideanSpace ℝ (Fin k2)) (h ▸ v) = dist u v := by
        intro k1 k2 h u v; subst h; rfl
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm,
          hcast hfst.symm (g (ψ idx x)) (g (ψ idx y))]
    rw [hdist_sc, hsnd]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hgx.1 (by positivity : 0 ≤ 1 / scale idx)
      have hL : (1 / scale idx) * (scale idx * dist x y) = dist x y := by field_simp [ne_of_gt (hscale_pos idx)]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hgx.2 (by positivity : 0 ≤ 1 / scale idx)
      have hR : (1 / scale idx) * (D' * (scale idx * dist x y)) = D' * dist x y := by field_simp [ne_of_gt (hscale_pos idx)]
      have h2 := mul_le_mul_of_nonneg_right hD'_le (dist_nonneg (x := x) (y := y))
      linarith

end LangPlaut.Main
