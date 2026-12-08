import Mathlib
import L1Extension.FlatPotential
import L1Extension.Cuts

/-!
# L1Extension.CutCone — Axiomatic Cut-Decomposable Normed Spaces & Canonical Instances

Provides a clean, Mathlib-reusable axiomatic interface `HasCutDecomp E` for real normed spaces
whose finite subsets admit exact contractive binary cut reconstructions, together with canonical
instances:
1. `hasCutDecomp_lp1_real`: `lp (fun _ : ι => ℝ) 1` for ANY index type `ι`.
2. `hasCutDecomp_Lp1_real`: `MeasureTheory.Lp ℝ 1 μ` for ANY measure space `(Ω, MeasurableSpace Ω, μ)`
   (no σ-finiteness or probability-measure hypothesis needed!).
3. `hasCutDecomp_withLp1_prod`: `WithLp 1 (E₁ × E₂)` whenever `HasCutDecomp E₁` and `HasCutDecomp E₂`
   (giving complex `Lp ℂ 1 μ` and `lp (fun _ : ι => ℂ) 1` via real/imaginary splitting with factor `√2`).
-/

namespace L1Extension.CutCone

open scoped BigOperators ENNReal
open Finset MeasureTheory L1Extension.Cuts L1Extension.FlatPotential

/-- A finite binary cut representation of a tuple `x : Fin n → E` in a real normed space `E`. -/
structure CutRepr {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ} (x : Fin n → E) where
  ι : Type
  instFintype : Fintype ι
  instDecEq : DecidableEq ι
  w : ι → ℝ
  hw : ∀ k, 0 ≤ w k
  z : Fin n → ι → ℝ
  hz : ∀ i k, z i k = 0 ∨ z i k = 1
  T : (ι → ℝ) → E
  hreconstruct : ∀ i, T (z i) = x i
  hdist : ∀ i j, ‖x i - x j‖ = ∑ k, w k * |z i k - z j k|
  hcontract : ∀ u u', ‖T u - T u'‖ ≤ ∑ k, w k * |u k - u' k|

attribute [instance] CutRepr.instFintype CutRepr.instDecEq

lemma CutRepr.hdist_sq {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    {x : Fin n → E} (R : CutRepr x) (i j : Fin n) :
    ‖x i - x j‖ = ∑ k : R.ι, R.w k * (R.z i k - R.z j k) ^ 2 := by
  rw [R.hdist i j]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rcases R.hz i k with hi | hi <;> rcases R.hz j k with hj | hj <;> simp [hi, hj]

lemma CutRepr.hz_mem_Icc {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    {x : Fin n → E} (R : CutRepr x) (i : Fin n) (k : R.ι) :
    0 ≤ R.z i k ∧ R.z i k ≤ 1 := by
  rcases R.hz i k with h | h <;> simp [h]

/-- Axiomatic class of real normed spaces admitting exact contractive finite cut reconstructions. -/
class HasCutDecomp (E : Type*) [SeminormedAddCommGroup E] [Module ℝ E] : Prop where
  exists_cutRepr : ∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E), Nonempty (CutRepr x)

/-! ## Instance 1: Discrete `ℓ₁(ι, ℝ)` over ANY index type `ι` -/

instance hasCutDecomp_lp1_real (ι : Type*) : HasCutDecomp (lp (fun _ : ι => ℝ) 1) where
  exists_cutRepr {n} hn x := ⟨{
    ι := CutSet n
    instFintype := inferInstance
    instDecEq := inferInstance
    w := cutWeight x
    hw := fun B => norm_nonneg _
    z := cutInd
    hz := fun i B => by
      dsimp [cutInd]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    T := cutRecon hn x
    hreconstruct := fun i => cut_reconstruct hn x i
    hdist := fun i j => (cut_distance hn x i j).1
    hcontract := fun u u' => cut_contraction hn x u u'
  }⟩

/-! ## Instance 2: Continuous `L₁(Ω, μ; ℝ)` over ANY measure space `(Ω, μ)` -/

section ContinuousLp1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pointwise `Finset.inf'` of `AEStronglyMeasurable` real functions is `AEStronglyMeasurable`. -/
private lemma aestronglyMeasurable_finset_inf' {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, AEStronglyMeasurable (f a) μ) :
    AEStronglyMeasurable (fun ω => s.inf' hs (fun a => f a ω)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha := hf a (Finset.mem_cons_self a t)
    have ht_m := ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    have heq : (fun ω => (Finset.cons a t hat).inf' ⟨a, Finset.mem_cons_self a t⟩ (fun b => f b ω)) =
        (fun ω => f a ω ⊓ t.inf' ht (fun b => f b ω)) := by
      ext ω
      apply le_antisymm
      · exact le_inf (Finset.inf'_le _ (Finset.mem_cons_self a t))
          (Finset.le_inf' ht _ (fun b hb => Finset.inf'_le _ (Finset.mem_cons_of_mem hb)))
      · refine Finset.le_inf' _ _ (fun b hb => ?_)
        rcases Finset.mem_cons.mp hb with rfl | hb'
        · exact inf_le_left
        · exact le_trans inf_le_right (Finset.inf'_le _ hb')
    rw [heq]
    exact ha.inf ht_m

/-- Pointwise `Finset.sup'` of `AEStronglyMeasurable` real functions is `AEStronglyMeasurable`. -/
private lemma aestronglyMeasurable_finset_sup' {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, AEStronglyMeasurable (f a) μ) :
    AEStronglyMeasurable (fun ω => s.sup' hs (fun a => f a ω)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha := hf a (Finset.mem_cons_self a t)
    have ht_m := ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    have heq : (fun ω => (Finset.cons a t hat).sup' ⟨a, Finset.mem_cons_self a t⟩ (fun b => f b ω)) =
        (fun ω => f a ω ⊔ t.sup' ht (fun b => f b ω)) := by
      ext ω
      apply le_antisymm
      · refine Finset.sup'_le _ _ (fun b hb => ?_)
        rcases Finset.mem_cons.mp hb with rfl | hb'
        · exact le_sup_left
        · exact le_trans (Finset.le_sup' (fun b => f b ω) hb') le_sup_right
      · exact sup_le (Finset.le_sup' (fun b => f b ω) (Finset.mem_cons_self a t))
          (Finset.sup'_le ht _ (fun b hb => Finset.le_sup' (fun b => f b ω) (Finset.mem_cons_of_mem hb)))
    rw [heq]
    exact ha.sup ht_m

/-- Scalar cut identities extracted from `L1Extension.Cuts` via `cutGap` on `Fin n → ℝ`. -/
private lemma scalar_cut_reconstruct_and_dist {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    let v : ℝ := (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) f
    (∀ i : Fin n, v + ∑ B : CutSet n, cutInd i B * cutGap f B = f i) ∧
    (∀ i j : Fin n, |f i - f j| = ∑ B : CutSet n, |cutInd i B - cutInd j B| * cutGap f B) := by
  let x : Fin n → L1Space Unit := fun i =>
    ⟨fun _ => f i, memℓp_gen (by simpa using (hasSum_fintype (fun _ : Unit => ‖f i‖ ^ (1 : ENNReal).toReal)).summable)⟩
  have hrec := cut_reconstruct hn x
  have hdist := cut_distance hn x
  constructor
  · intro i
    have hi := congrArg (fun g : L1Space Unit => g ()) (hrec i)
    rw [cutRecon, lp.coeFn_add, Pi.add_apply, l1_sum_apply] at hi
    have hterm : ∀ B : CutSet n, (cutInd i B • cutVec x B) () = cutInd i B * cutGap f B := by
      intro B
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; rfl
    simp_rw [hterm] at hi
    simpa [cutBase, x] using hi
  · intro i j
    have hij := (hdist i j).1
    have hnorm_x : ‖x i - x j‖ = |f i - f j| := by
      rw [l1_norm_eq_tsum_abs, tsum_eq_single () (fun u hu => absurd (Subsingleton.elim u ()) hu)]
      rfl
    have hnorm_b : ∀ B : CutSet n, cutWeight x B = cutGap f B := by
      intro B
      dsimp [cutWeight]
      rw [l1_norm_eq_tsum_abs, tsum_eq_single () (fun u hu => absurd (Subsingleton.elim u ()) hu)]
      exact abs_of_nonneg (cutGap_nonneg f B)
    rw [hnorm_x] at hij
    rw [hij]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hnorm_b B, mul_comm]

/-- **UPSTREAM INSTANCE**: For **ANY** measure space `(Ω, MeasurableSpace Ω, μ)`, the continuous
    Banach space `MeasureTheory.Lp ℝ 1 μ` admits exact contractive finite cut reconstructions! -/
instance hasCutDecomp_Lp1_real : HasCutDecomp (MeasureTheory.Lp ℝ 1 μ) where
  exists_cutRepr {n} hn x := by
    classical
    have hU : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    have hx_int : ∀ i : Fin n, Integrable (x i) μ := fun i => L1.integrable_coeFn (x i)
    have hx_meas : ∀ i : Fin n, AEStronglyMeasurable (x i) μ := fun i => (hx_int i).aestronglyMeasurable
    have hdom_int : Integrable (fun ω => ∑ i : Fin n, ‖x i ω‖) μ :=
      integrable_finsetSum Finset.univ (fun i _ => (hx_int i).norm)
    -- Base function `vFun ω = inf'_i (x i ω)`
    let vFun : Ω → ℝ := fun ω => Finset.univ.inf' hU (fun i => x i ω)
    have hv_meas : AEStronglyMeasurable vFun μ :=
      aestronglyMeasurable_finset_inf' Finset.univ hU (fun i ω => x i ω) (fun i _ => hx_meas i)
    have hv_int : Integrable vFun μ := by
      refine hdom_int.mono' hv_meas (Filter.Eventually.of_forall (fun ω => ?_))
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' hU (fun i => x i ω)
      have hv_eq : vFun ω = x i0 ω := hi0
      rw [hv_eq]
      exact Finset.single_le_sum (fun i _ => norm_nonneg (x i ω)) (Finset.mem_univ i0)
    have hv_mem : MemLp vFun 1 μ := memLp_one_iff_integrable.mpr hv_int
    let vLp : MeasureTheory.Lp ℝ 1 μ := hv_mem.toLp vFun
    -- Cut functions `bFun B ω = cutGap (fun i => x i ω) B`
    let bFun (B : CutSet n) : Ω → ℝ := fun ω => cutGap (fun i => x i ω) B
    have hb_meas : ∀ B : CutSet n, AEStronglyMeasurable (bFun B) μ := by
      intro B
      have hCompNe : (Finset.univ \ B.1).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact B.2.2 (Finset.Subset.antisymm (Finset.subset_univ B.1) h)
      have hinf := aestronglyMeasurable_finset_inf' B.1 B.2.1 (fun i ω => x i ω) (fun i _ => hx_meas i)
      have hsup := aestronglyMeasurable_finset_sup' (Finset.univ \ B.1) hCompNe (fun i ω => x i ω) (fun i _ => hx_meas i)
      have heq : bFun B = fun ω => (0 : ℝ) ⊔ (B.1.inf' B.2.1 (fun i => x i ω) - (Finset.univ \ B.1).sup' hCompNe (fun i => x i ω)) := by
        ext ω; rfl
      rw [heq]
      exact aestronglyMeasurable_const.sup (hinf.sub hsup)
    have hb_int : ∀ B : CutSet n, Integrable (bFun B) μ := by
      intro B
      refine hdom_int.mono' (hb_meas B) (Filter.Eventually.of_forall (fun ω => ?_))
      rw [Real.norm_of_nonneg (cutGap_nonneg _ B)]
      simpa [Real.norm_eq_abs] using cutGap_le_sum_abs (fun i => x i ω) B
    have hb_mem : ∀ B : CutSet n, MemLp (bFun B) 1 μ := fun B => memLp_one_iff_integrable.mpr (hb_int B)
    let bLp (B : CutSet n) : MeasureTheory.Lp ℝ 1 μ := (hb_mem B).toLp (bFun B)
    have hb_norm : ∀ B : CutSet n, ‖bLp B‖ = ∫ ω, bFun B ω ∂μ := by
      intro B
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [(hb_mem B).coeFn_toLp] with ω hω
      rw [hω, Real.norm_of_nonneg (cutGap_nonneg _ B)]
    let T : (CutSet n → ℝ) → MeasureTheory.Lp ℝ 1 μ := fun u => vLp + ∑ B : CutSet n, u B • bLp B
    refine ⟨{
      ι := CutSet n
      instFintype := inferInstance
      instDecEq := inferInstance
      w := fun B => ‖bLp B‖
      hw := fun B => norm_nonneg _
      z := cutInd
      hz := fun i B => by
        dsimp [cutInd]; split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      T := T
      hreconstruct := fun i => by
        -- Prove `T (cutInd i) = x i` in `Lp ℝ 1 μ` via `a.e.` equality!
        apply MeasureTheory.Lp.ext
        have hsum_ae : ∀ᵐ ω ∂μ, (∑ B : CutSet n, cutInd i B • bLp B) ω =
            ∑ B : CutSet n, cutInd i B * bFun B ω := by
          have hfin : ∀ (s : Finset (CutSet n)), ∀ᵐ ω ∂μ,
              (∑ B ∈ s, cutInd i B • bLp B) ω = ∑ B ∈ s, cutInd i B * bFun B ω := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              simp_rw [Finset.sum_empty]
              filter_upwards [Lp.coeFn_zero ℝ 1 μ] with ω h0
              exact h0
            | @insert B s hBs ih =>
              simp_rw [Finset.sum_insert hBs]
              filter_upwards [Lp.coeFn_add (cutInd i B • bLp B) (∑ C ∈ s, cutInd i C • bLp C),
                Lp.coeFn_smul (cutInd i B) (bLp B), (hb_mem B).coeFn_toLp, ih] with ω hadd hsmul hb hrest
              rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hb, smul_eq_mul, hrest]
          exact hfin Finset.univ
        filter_upwards [Lp.coeFn_add vLp (∑ B : CutSet n, cutInd i B • bLp B), hv_mem.coeFn_toLp, hsum_ae] with ω hadd hv hS
        rw [hadd, Pi.add_apply, hv, hS]
        exact (scalar_cut_reconstruct_and_dist hn (fun j => x j ω)).1 i
      hdist := fun i j => by
        rw [L1.norm_eq_integral_norm]
        have hae : (fun ω => ‖(x i - x j) ω‖) =ᵐ[μ] (fun ω => ∑ B : CutSet n, |cutInd i B - cutInd j B| * bFun B ω) := by
          filter_upwards [Lp.coeFn_sub (x i) (x j)] with ω hsub
          rw [hsub, Pi.sub_apply, Real.norm_eq_abs]
          exact (scalar_cut_reconstruct_and_dist hn (fun l => x l ω)).2 i j
        rw [integral_congr_ae hae, integral_finsetSum Finset.univ (fun B _ => (hb_int B).const_mul _)]
        refine Finset.sum_congr rfl (fun B _ => ?_)
        rw [integral_const_mul, hb_norm B, mul_comm]
      hcontract := fun u u' => by
        have hsub : T u - T u' = ∑ B : CutSet n, (u B - u' B) • bLp B := by
          dsimp [T]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun B _ => by rw [sub_smul])
        rw [hsub]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun B _ => ?_))
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
    }⟩

end ContinuousLp1

/-! ## Instance 3: `WithLp 1 (E₁ × E₂)` (Disjoint Sum of Cut Representations — Powers Complex `L₁` / `ℓ₁`!) -/

instance hasCutDecomp_withLp1_prod {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [Module ℝ E₁] [HasCutDecomp E₁]
    [SeminormedAddCommGroup E₂] [Module ℝ E₂] [HasCutDecomp E₂] :
    HasCutDecomp (WithLp 1 (E₁ × E₂)) where
  exists_cutRepr {n} hn x := by
    obtain ⟨R1⟩ := HasCutDecomp.exists_cutRepr (E := E₁) hn (fun i => (WithLp.ofLp (x i)).1)
    obtain ⟨R2⟩ := HasCutDecomp.exists_cutRepr (E := E₂) hn (fun i => (WithLp.ofLp (x i)).2)
    refine ⟨{
      ι := R1.ι ⊕ R2.ι
      instFintype := inferInstance
      instDecEq := inferInstance
      w := Sum.elim R1.w R2.w
      hw := fun k => by cases k with | inl k => exact R1.hw k | inr k => exact R2.hw k
      z := fun i => Sum.elim (R1.z i) (R2.z i)
      hz := fun i k => by cases k with | inl k => exact R1.hz i k | inr k => exact R2.hz i k
      T := fun u => WithLp.toLp 1 (R1.T (u ∘ Sum.inl), R2.T (u ∘ Sum.inr))
      hreconstruct := fun i => by
        apply WithLp.ofLp_injective 1
        ext <;> dsimp
        · exact R1.hreconstruct i
        · exact R2.hreconstruct i
      hdist := fun i j => by
        have hnorm : ‖x i - x j‖ = ‖(WithLp.ofLp (x i)).1 - (WithLp.ofLp (x j)).1‖ +
            ‖(WithLp.ofLp (x i)).2 - (WithLp.ofLp (x j)).2‖ := by
          rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
          simp
        rw [hnorm, R1.hdist i j, R2.hdist i j, Fintype.sum_sum_type]
        rfl
      hcontract := fun u u' => by
        have hnorm : ‖WithLp.toLp 1 (R1.T (u ∘ Sum.inl), R2.T (u ∘ Sum.inr)) -
            WithLp.toLp 1 (R1.T (u' ∘ Sum.inl), R2.T (u' ∘ Sum.inr))‖ =
            ‖R1.T (u ∘ Sum.inl) - R1.T (u' ∘ Sum.inl)‖ +
            ‖R2.T (u ∘ Sum.inr) - R2.T (u' ∘ Sum.inr)‖ := by
          rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
          simp
        rw [hnorm, Fintype.sum_sum_type]
        exact add_le_add (R1.hcontract (u ∘ Sum.inl) (u' ∘ Sum.inl))
          (R2.hcontract (u ∘ Sum.inr) (u' ∘ Sum.inr))
    }⟩

end L1Extension.CutCone
