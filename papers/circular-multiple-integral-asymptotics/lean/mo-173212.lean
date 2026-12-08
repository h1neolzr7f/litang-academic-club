import OMAStatements.S_mo_173212

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Mo173212Proof

/-! ### 1. Elementary algebraic product-deviation inequality -/

private lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv0 : ∀ i ∈ s, 0 ≤ v i) (hv1 : ∀ i ∈ s, v i ≤ 1) :
    1 - ∏ i ∈ s, v i ≤ ∑ i ∈ s, (1 - v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ v a := hv0 a (Finset.mem_insert_self a s)
    have ha1 : v a ≤ 1 := hv1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ v i := fun i hi => hv0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, v i ≤ 1 := fun i hi => hv1 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ s, v i ≤ 1 := Finset.prod_le_one hs0 hs1
    have hih := ih hs0 hs1
    have hstep : v a * (1 - ∏ i ∈ s, v i) ≤ 1 - ∏ i ∈ s, v i :=
      mul_le_of_le_one_left (by linarith) ha1
    linarith

private lemma abs_prod_sub_one_le {r : ℕ} (hr : 1 ≤ r) (u : Fin r → ℝ) (hu : ∀ k, 0 ≤ u k) :
    |∏ k : Fin r, u k - 1| ≤ ∑ k : Fin r, |(u k) ^ r - 1| := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  rw [abs_le]
  constructor
  · let v : Fin r → ℝ := fun k => min (u k) 1
    have hv0 : ∀ k ∈ Finset.univ, 0 ≤ v k := fun k _ => le_min (hu k) zero_le_one
    have hv1 : ∀ k ∈ Finset.univ, v k ≤ 1 := fun k _ => min_le_right _ _
    have hprod_le : ∏ k : Fin r, v k ≤ ∏ k : Fin r, u k :=
      Finset.prod_le_prod (fun k _ => hv0 k (Finset.mem_univ k)) (fun k _ => min_le_left _ _)
    have h1 := one_sub_prod_le_sum_one_sub Finset.univ v hv0 hv1
    have hterm : ∀ k : Fin r, 1 - v k ≤ |(u k) ^ r - 1| := by
      intro k
      by_cases hle : u k ≤ 1
      · have hvk : v k = u k := min_eq_left hle
        rw [hvk]
        have hpow : (u k) ^ r ≤ u k := by
          simpa using pow_le_pow_of_le_one (hu k) hle hr
        have habs : 1 - (u k) ^ r ≤ |(u k) ^ r - 1| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
      · have hvk : v k = 1 := min_eq_right (le_of_not_ge hle)
        rw [hvk, sub_self]
        exact abs_nonneg _
    have hsum : ∑ k : Fin r, (1 - v k) ≤ ∑ k : Fin r, |(u k) ^ r - 1| :=
      Finset.sum_le_sum (fun k _ => hterm k)
    linarith
  · obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    by_cases hmax : u k₀ ≤ 1
    · have hprod : ∏ k : Fin r, u k ≤ 1 :=
        Finset.prod_le_one (fun k _ => hu k) (fun k _ => (hk₀ k (Finset.mem_univ k)).trans hmax)
      have hnonneg : 0 ≤ ∑ k : Fin r, |(u k) ^ r - 1| :=
        Finset.sum_nonneg (fun k _ => abs_nonneg _)
      linarith
    · have hprod : ∏ k : Fin r, u k ≤ (u k₀) ^ r := by
        calc ∏ k : Fin r, u k
            ≤ ∏ _k : Fin r, u k₀ :=
              Finset.prod_le_prod (fun k _ => hu k) (fun k _ => hk₀ k (Finset.mem_univ k))
          _ = (u k₀) ^ r := by simp
      have hterm : (u k₀) ^ r - 1 ≤ |(u k₀) ^ r - 1| := le_abs_self _
      have hle_sum : |(u k₀) ^ r - 1| ≤ ∑ k : Fin r, |(u k) ^ r - 1| :=
        Finset.single_le_sum (f := fun k => |(u k) ^ r - 1|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ k₀)
      linarith

private lemma rpow_pow_nat {x a : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    (x ^ a) ^ r = x ^ ((r : ℝ) * a) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hx0 : x = 0
    · subst hx0
      have hra : (r : ℝ) * a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ha
      rw [Real.zero_rpow ha, zero_pow (by omega), Real.zero_rpow hra]
    · rw [← Real.rpow_natCast (x ^ a) r, ← Real.rpow_mul hx, mul_comm]

/-! ### 2. Product measure helpers for `Fin r` -/

private lemma lintegral_pi_prod {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : Fin n → α → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∫⁻ z : Fin n → α, ∏ k : Fin n, f k (z k) ∂Measure.pi (fun _ => μ) =
      ∏ k : Fin n, ∫⁻ x, f k x ∂μ := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hcomp := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun z : Fin (n + 1) → α => ∏ k : Fin (n + 1), f k (z k))
    rw [← hcomp]
    have hmeas : Measurable (fun p : α × (Fin n → α) =>
        ∏ k : Fin (n + 1), f k ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm p k)) := by
      refine Finset.measurable_prod _ (fun k _ => ?_)
      exact (hf k).comp ((measurable_pi_apply k).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm.measurable)
    rw [lintegral_prod _ hmeas.aemeasurable]
    have heq : ∀ (x : α) (y : Fin n → α),
        (∏ k : Fin (n + 1), f k ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm (x, y) k)) =
          f 0 x * ∏ k : Fin n, f k.succ (y k) := by
      intro x y
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.cons_succ]
    simp_rw [heq]
    have hpull : ∀ x : α,
        ∫⁻ y : Fin n → α, f 0 x * ∏ k : Fin n, f k.succ (y k) ∂Measure.pi (fun _ => μ) =
          f 0 x * ∫⁻ y : Fin n → α, ∏ k : Fin n, f k.succ (y k) ∂Measure.pi (fun _ => μ) :=
      fun x => lintegral_const_mul _ (Finset.measurable_prod _ (fun (k : Fin n) _ =>
        (hf k.succ).comp (measurable_pi_apply k)))
    simp_rw [hpull]
    rw [ih (fun k => f k.succ) (fun k => hf k.succ)]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

private lemma measure_pi_withDensity {r : ℕ} (ρ : Fin r → (ℝ × ℝ) → ℝ≥0∞)
    (hρ : ∀ k, Measurable (ρ k))
    [∀ k, IsFiniteMeasure (volume.withDensity (ρ k))] :
    Measure.pi (fun k => volume.withDensity (ρ k)) =
      volume.withDensity (fun z : Fin r → ℝ × ℝ => ∏ k : Fin r, ρ k (z k)) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hvol : (volume : Measure (Fin r → ℝ × ℝ)) = Measure.pi (fun _ => (volume : Measure (ℝ × ℝ))) :=
    rfl
  have hind : ∫⁻ (z : Fin r → ℝ × ℝ) in Set.univ.pi s, (∏ k : Fin r, ρ k (z k)) ∂volume =
      ∫⁻ (z : Fin r → ℝ × ℝ), (∏ k : Fin r, (s k).indicator (ρ k) (z k)) ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1
    ext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [Set.indicator_of_mem (hz k (Set.mem_univ k))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi, not_forall] at hz
      obtain ⟨k, hk⟩ := hz
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [Set.indicator_of_notMem hk]
  rw [hind, hvol, lintegral_pi_prod volume (fun k => (s k).indicator (ρ k))
    (fun k => (hρ k).indicator (hs k))]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [withDensity_apply _ (hs k), lintegral_indicator (hs k)]

private lemma lintegral_pi_two_coords {r : ℕ} (μ : Fin r → Measure (ℝ × ℝ))
    [∀ j, IsFiniteMeasure (μ j)] {k k' : Fin r} (hkk' : k ≠ k')
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ z, F (z k) (z k') ∂Measure.pi μ =
      (∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ j ≠ k'), μ j Set.univ) *
        ∫⁻ p, ∫⁻ q, F p q ∂μ k' ∂μ k := by
  let p : Fin r → Prop := fun j => j = k ∨ j = k'
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin r => ℝ × ℝ) p
  have hmp1 := (measurePreserving_piEquivPiSubtypeProd μ p).symm
  rw [← hmp1.lintegral_comp_emb e1.symm.measurableEmbedding]
  have he1_val : ∀ (w : ({j // p j} → ℝ × ℝ) × ({j // ¬p j} → ℝ × ℝ)),
      F (e1.symm w k) (e1.symm w k') = F (w.1 ⟨k, Or.inl rfl⟩) (w.1 ⟨k', Or.inr rfl⟩) := by
    intro w
    have hk1 : e1.symm w k = w.1 ⟨k, Or.inl rfl⟩ := by
      simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, p]
    have hk2 : e1.symm w k' = w.1 ⟨k', Or.inr rfl⟩ := by
      simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, p]
    rw [hk1, hk2]
  dsimp only [e1] at he1_val
  simp_rw [he1_val]
  have hmeas1 : Measurable (fun w : ({j // p j} → ℝ × ℝ) × ({j // ¬p j} → ℝ × ℝ) =>
      F (w.1 ⟨k, Or.inl rfl⟩) (w.1 ⟨k', Or.inr rfl⟩)) := by
    have hm1 : Measurable (fun w : ({j // p j} → ℝ × ℝ) × ({j // ¬p j} → ℝ × ℝ) =>
        w.1 ⟨k, Or.inl rfl⟩) := (measurable_pi_apply _).comp measurable_fst
    have hm2 : Measurable (fun w : ({j // p j} → ℝ × ℝ) × ({j // ¬p j} → ℝ × ℝ) =>
        w.1 ⟨k', Or.inr rfl⟩) := (measurable_pi_apply _).comp measurable_fst
    exact hF.comp (hm1.prodMk hm2)
  rw [lintegral_prod _ hmeas1.aemeasurable]
  simp_rw [lintegral_const]
  have hmeas_x : Measurable (fun x : {j // p j} → ℝ × ℝ =>
      F (x ⟨k, Or.inl rfl⟩) (x ⟨k', Or.inr rfl⟩)) := by
    have hm1 : Measurable (fun x : {j // p j} → ℝ × ℝ => x ⟨k, Or.inl rfl⟩) := measurable_pi_apply _
    have hm2 : Measurable (fun x : {j // p j} → ℝ × ℝ => x ⟨k', Or.inr rfl⟩) := measurable_pi_apply _
    exact hF.comp (hm1.prodMk hm2)
  rw [lintegral_mul_const _ hmeas_x]
  rw [mul_comm]
  congr 1
  · rw [Measure.pi_univ]
    refine (Finset.prod_subtype (Finset.univ.filter (fun j : Fin r => j ≠ k ∧ j ≠ k'))
      (fun j => ?_) (fun j => μ j Set.univ)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, not_or]
  · let q : {j // p j} → Prop := fun j => j.1 = k
    let μp : {j // p j} → Measure (ℝ × ℝ) := fun j => μ j.1
    let e2 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {j // p j} => ℝ × ℝ) q
    have hmp2 := (measurePreserving_piEquivPiSubtypeProd μp q).symm
    rw [← hmp2.lintegral_comp_emb e2.symm.measurableEmbedding]
    let : Unique {j : {j // p j} // q j} :=
      { default := ⟨⟨k, Or.inl rfl⟩, rfl⟩
        uniq := fun ⟨⟨j, hj⟩, hjq⟩ => by
          ext; exact congrArg Fin.val hjq }
    let : Unique {j : {j // p j} // ¬q j} :=
      { default := ⟨⟨k', Or.inr rfl⟩, hkk'.symm⟩
        uniq := fun ⟨⟨j, hj⟩, hjq⟩ => by
          ext
          rcases hj with rfl | rfl
          · exact absurd rfl hjq
          · rfl }
    let eA := MeasurableEquiv.piUnique (fun _ : {j : {j // p j} // q j} => ℝ × ℝ)
    let eB := MeasurableEquiv.piUnique (fun _ : {j : {j // p j} // ¬q j} => ℝ × ℝ)
    have hmpA : MeasurePreserving eA.symm (μ k) (Measure.pi (fun j : {j : {j // p j} // q j} => μp j.1)) :=
      (measurePreserving_piUnique (fun j : {j : {j // p j} // q j} => μp j.1)).symm
    have hmpB : MeasurePreserving eB.symm (μ k') (Measure.pi (fun j : {j : {j // p j} // ¬q j} => μp j.1)) :=
      (measurePreserving_piUnique (fun j : {j : {j // p j} // ¬q j} => μp j.1)).symm
    have hmpAB := hmpA.prod hmpB
    rw [← hmpAB.lintegral_comp_emb (eA.symm.prodCongr eB.symm).measurableEmbedding]
    have he2_val : ∀ (ab : (ℝ × ℝ) × (ℝ × ℝ)),
        F (e2.symm (eA.symm ab.1, eB.symm ab.2) ⟨k, Or.inl rfl⟩)
          (e2.symm (eA.symm ab.1, eB.symm ab.2) ⟨k', Or.inr rfl⟩) = F ab.1 ab.2 := by
      intro ab
      have h1 : e2.symm (eA.symm ab.1, eB.symm ab.2) ⟨k, Or.inl rfl⟩ = ab.1 := by
        simp [e2, eA, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply,
          MeasurableEquiv.piUnique, q]
      have h2 : e2.symm (eA.symm ab.1, eB.symm ab.2) ⟨k', Or.inr rfl⟩ = ab.2 := by
        have hnk : ¬q ⟨k', Or.inr rfl⟩ := hkk'.symm
        simp [e2, eB, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply,
          MeasurableEquiv.piUnique, hnk]
      rw [h1, h2]
    change ∫⁻ ab : (ℝ × ℝ) × (ℝ × ℝ),
      F (e2.symm (eA.symm ab.1, eB.symm ab.2) ⟨k, Or.inl rfl⟩)
        (e2.symm (eA.symm ab.1, eB.symm ab.2) ⟨k', Or.inr rfl⟩) ∂((μ k).prod (μ k')) = _
    simp_rw [he2_val]
    exact lintegral_prod (fun ab : (ℝ × ℝ) × (ℝ × ℝ) => F ab.1 ab.2) hF.aemeasurable

/-! ### 3. 1D singular and deviation integrals -/

private lemma integral_rpow_zero_to (c x : ℝ) (hc : -1 < c) :
    ∫ u in (0 : ℝ)..x, u ^ c = x ^ (c + 1) / (c + 1) := by
  rw [integral_rpow (Or.inl hc), Real.zero_rpow (by linarith), sub_zero]

private lemma intervalIntegrable_rpow_sub_left {r : ℝ} (hr : -1 < r) (c a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => (c - y) ^ r) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' hr (a := c - b) (b := c - a)).comp_sub_left c
  simpa only [sub_sub_cancel] using h.symm

private lemma intervalIntegrable_rpow_sub_right {r : ℝ} (hr : -1 < r) (c a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => (y - c) ^ r) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' hr (a := a - c) (b := b - c)).comp_sub_right c
  simpa only [sub_add_cancel] using h

private lemma integrableOn_pair_slice (ε x B : ℝ) (hε : 0 < ε) (hx : 0 ≤ x) (hB : 0 ≤ B) :
    IntegrableOn (fun y => ε * |y - x| ^ (ε - 1)) (Set.Icc 0 B) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
  have hr : -1 < ε - 1 := by linarith
  by_cases hle : x ≤ B
  · have hleft : IntervalIntegrable (fun y => ε * |y - x| ^ (ε - 1)) volume 0 x := by
      have h0 : IntervalIntegrable (fun y => ε * (x - y) ^ (ε - 1)) volume 0 x :=
        (intervalIntegrable_rpow_sub_left hr x 0 x).const_mul ε
      refine h0.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hx] at hy
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
    have hright : IntervalIntegrable (fun y => ε * |y - x| ^ (ε - 1)) volume x B := by
      have h0 : IntervalIntegrable (fun y => ε * (y - x) ^ (ε - 1)) volume x B :=
        (intervalIntegrable_rpow_sub_right hr x x B).const_mul ε
      refine h0.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hle] at hy
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.1))]
    exact hleft.trans hright
  · have h0 : IntervalIntegrable (fun y => ε * (x - y) ^ (ε - 1)) volume 0 B :=
      (intervalIntegrable_rpow_sub_left hr x 0 B).const_mul ε
    refine h0.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Set.uIoc_of_le hB] at hy
    have hyx : y ≤ x := hy.2.trans (le_of_lt (lt_of_not_ge hle))
    rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]

private lemma integral_pair_slice_le (ε x B : ℝ) (hε : 0 < ε) (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hxB : x ≤ B) :
    ∫ y in Set.Icc 0 B, ε * |y - x| ^ (ε - 1) = x ^ ε + (B - x) ^ ε := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB]
  have hr : -1 < ε - 1 := by linarith
  have hleft_int : IntervalIntegrable (fun y => ε * |y - x| ^ (ε - 1)) volume 0 x := by
    have := integrableOn_pair_slice ε x x hε hx hx
    rwa [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at this
  have hright_int : IntervalIntegrable (fun y => ε * |y - x| ^ (ε - 1)) volume x B := by
    have h0 : IntervalIntegrable (fun y => ε * (y - x) ^ (ε - 1)) volume x B :=
      (intervalIntegrable_rpow_sub_right hr x x B).const_mul ε
    refine h0.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Set.uIoc_of_le hxB] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.1))]
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int]
  have hL : ∫ y in (0 : ℝ)..x, ε * |y - x| ^ (ε - 1) = x ^ ε := by
    have hcongr : ∫ y in (0 : ℝ)..x, ε * |y - x| ^ (ε - 1) =
        ∫ y in (0 : ℝ)..x, ε * (x - y) ^ (ε - 1) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [Set.uIcc_of_le hx] at hy
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (ε - 1)) x]
    simp only [sub_self, sub_zero]
    rw [integral_rpow_zero_to (ε - 1) x hr, sub_add_cancel, mul_div_cancel₀ _ (ne_of_gt hε)]
  have hR : ∫ y in x..B, ε * |y - x| ^ (ε - 1) = (B - x) ^ ε := by
    have hcongr : ∫ y in x..B, ε * |y - x| ^ (ε - 1) =
        ∫ y in x..B, ε * (y - x) ^ (ε - 1) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [Set.uIcc_of_le hxB] at hy
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (ε - 1)) x]
    simp only [sub_self]
    rw [integral_rpow_zero_to (ε - 1) (B - x) hr, sub_add_cancel, mul_div_cancel₀ _ (ne_of_gt hε)]
  rw [hL, hR]

private lemma integral_pair_slice_gt (ε x B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B) (hBx : B ≤ x) :
    ∫ y in Set.Icc 0 B, ε * |y - x| ^ (ε - 1) = x ^ ε - (x - B) ^ ε := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB]
  have hr : -1 < ε - 1 := by linarith
  have hcongr : ∫ y in (0 : ℝ)..B, ε * |y - x| ^ (ε - 1) =
      ∫ y in (0 : ℝ)..B, ε * (x - y) ^ (ε - 1) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le hB] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr (hy.2.trans hBx)), neg_sub]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (ε - 1)) x]
  simp only [sub_zero]
  rw [integral_rpow (Or.inl hr), sub_add_cancel, mul_div_cancel₀ _ (ne_of_gt hε)]

private lemma lintegral_pair_slice_le (ε x B L : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL1 : 1 ≤ L) (hx0 : 0 ≤ x) (hxL : x ≤ L) (hB0 : 0 ≤ B) (hBL : B ≤ L) :
    ∫⁻ y in Set.Icc 0 B, ENNReal.ofReal (ε * |y - x| ^ (ε - 1)) ∂volume ≤
      ENNReal.ofReal (2 * L) := by
  have hint := integrableOn_pair_slice ε x B hε0 hx0 hB0
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 B)] fun y => ε * |y - x| ^ (ε - 1) :=
    Filter.Eventually.of_forall (fun y => mul_nonneg (le_of_lt hε0) (Real.rpow_nonneg (abs_nonneg _) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrpow_le : ∀ z : ℝ, 0 ≤ z → z ≤ L → z ^ ε ≤ L := fun z hz0 hzL =>
    calc z ^ ε ≤ L ^ ε := Real.rpow_le_rpow hz0 hzL (le_of_lt hε0)
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hε1
      _ = L := Real.rpow_one L
  by_cases hle : x ≤ B
  · rw [integral_pair_slice_le ε x B hε0 hx0 hB0 hle]
    have h1 := hrpow_le x hx0 hxL
    have h2 := hrpow_le (B - x) (sub_nonneg.mpr hle) (by linarith)
    linarith
  · have hBx : B ≤ x := le_of_lt (lt_of_not_ge hle)
    rw [integral_pair_slice_gt ε x B hε0 hB0 hBx]
    have h1 := hrpow_le x hx0 hxL
    have h2 : 0 ≤ (x - B) ^ ε := Real.rpow_nonneg (sub_nonneg.mpr hBx) ε
    linarith

/-! ### 4. Pair measure, exact mass, and marginal bounds -/

private noncomputable def pairDensity (A B ε : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (Set.Icc 0 A ×ˢ Set.Icc 0 B).indicator (fun p => ENNReal.ofReal (ε * |p.2 - p.1| ^ (ε - 1))) p

private lemma measurable_pairDensity (A B ε : ℝ) : Measurable (pairDensity A B ε) := by
  refine Measurable.indicator ?_ (measurableSet_Icc.prod measurableSet_Icc)
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((measurable_snd.sub measurable_fst).abs.pow_const _))

private noncomputable def pairMeasure (A B ε : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (pairDensity A B ε)

private noncomputable def pairMass (A B ε : ℝ) : ℝ :=
  (A ^ (ε + 1) + B ^ (ε + 1) - |B - A| ^ (ε + 1)) / (ε + 1)

private lemma pairMeasure_univ_of_le (A B ε : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A ≤ B) :
    pairMeasure A B ε Set.univ = ENNReal.ofReal (pairMass A B ε) := by
  rw [pairMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol, lintegral_prod _ (measurable_pairDensity A B ε).aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ y, pairDensity A B ε (x, y) ∂volume =
        (Set.Icc 0 A).indicator (fun x => ENNReal.ofReal (x ^ ε + (B - x) ^ ε)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc 0 A
    · rw [Set.indicator_of_mem hx]
      have heq : (fun y => pairDensity A B ε (x, y)) =
          (Set.Icc 0 B).indicator (fun y => ENNReal.ofReal (ε * |y - x| ^ (ε - 1))) := by
        ext y
        simp only [pairDensity, Set.indicator, Set.mem_prod, hx, true_and]
      rw [heq, lintegral_indicator measurableSet_Icc]
      have hint := integrableOn_pair_slice ε x B hε hx.1 hB
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 B)] fun y => ε * |y - x| ^ (ε - 1) :=
        Filter.Eventually.of_forall (fun y => mul_nonneg (le_of_lt hε) (Real.rpow_nonneg (abs_nonneg _) _))
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        integral_pair_slice_le ε x B hε hx.1 hB (hx.2.trans hAB)]
    · rw [Set.indicator_of_notMem hx]
      have heq : ∀ y : ℝ, pairDensity A B ε (x, y) = 0 := fun y => by
        rw [pairDensity, Set.indicator_of_notMem (fun h => hx h.1)]
      simp_rw [heq, lintegral_zero]
  simp_rw [hinner, lintegral_indicator measurableSet_Icc]
  have h1 : IntervalIntegrable (fun x => x ^ ε) volume 0 A :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε)
  have h2 : IntervalIntegrable (fun x => (B - x) ^ ε) volume 0 A :=
    intervalIntegrable_rpow_sub_left (by linarith : -1 < ε) B 0 A
  have hint_x : IntegrableOn (fun x => x ^ ε + (B - x) ^ ε) (Set.Icc 0 A) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hA]
    exact h1.add h2
  have hnn_x : 0 ≤ᵐ[volume.restrict (Set.Icc 0 A)] fun x => x ^ ε + (B - x) ^ ε := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact add_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (by linarith [hx.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA]
  rw [intervalIntegral.integral_add h1 h2]
  rw [integral_rpow_zero_to ε A (by linarith)]
  rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ ε) B]
  simp only [sub_zero]
  rw [integral_rpow (Or.inl (by linarith : -1 < ε))]
  rw [pairMass, abs_of_nonneg (sub_nonneg.mpr hAB)]
  ring

private lemma pairMeasure_univ (A B ε : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    pairMeasure A B ε Set.univ = ENNReal.ofReal (pairMass A B ε) := by
  by_cases hAB : A ≤ B
  · exact pairMeasure_univ_of_le A B ε hε hA hB hAB
  · have hBA : B ≤ A := le_of_lt (lt_of_not_ge hAB)
    have hswap : pairMeasure A B ε Set.univ = pairMeasure B A ε Set.univ := by
      simp_rw [pairMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [hvol, lintegral_prod _ (measurable_pairDensity A B ε).aemeasurable,
        lintegral_prod_symm _ (measurable_pairDensity B A ε).aemeasurable]
      congr 1; ext x; congr 1; ext y
      simp only [pairDensity, Set.indicator, Set.mem_prod, and_comm, abs_sub_comm]
    rw [hswap, pairMeasure_univ_of_le B A ε hε hB hA hBA]
    congr 1
    simp only [pairMass, add_comm, abs_sub_comm]

private lemma pairMeasure_isFinite (A B ε : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IsFiniteMeasure (pairMeasure A B ε) := by
  constructor
  rw [pairMeasure_univ A B ε hε hA hB]
  exact ENNReal.ofReal_lt_top

private lemma pairMeasure_fst_le (A B ε L : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL1 : 1 ≤ L) (_hA0 : 0 ≤ A) (hAL : A ≤ L) (hB0 : 0 ≤ B) (hBL : B ≤ L)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p, h p.1 ∂pairMeasure A B ε ≤
      ENNReal.ofReal (2 * L) * ∫⁻ x in Set.Icc 0 A, h x ∂volume := by
  change ∫⁻ p, (h ∘ Prod.fst) p ∂pairMeasure A B ε ≤ _
  rw [pairMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_pairDensity A B ε)
    (hh.comp measurable_fst)]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol, lintegral_prod _ ((measurable_pairDensity A B ε).mul (hh.comp measurable_fst)).aemeasurable]
  rw [← lintegral_const_mul _ hh, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono (fun x => ?_)
  by_cases hx : x ∈ Set.Icc 0 A
  · rw [Set.indicator_of_mem hx]
    have heq : (fun y => pairDensity A B ε (x, y) * h x) =
        (Set.Icc 0 B).indicator (fun y => ENNReal.ofReal (ε * |y - x| ^ (ε - 1)) * h x) := by
      ext y
      by_cases hy : y ∈ Set.Icc 0 B
      · rw [pairDensity, Set.indicator_of_mem (Set.mk_mem_prod hx hy), Set.indicator_of_mem hy]
      · rw [pairDensity, Set.indicator_of_notMem (fun h => hy h.2), zero_mul, Set.indicator_of_notMem hy]
    change ∫⁻ y, pairDensity A B ε (x, y) * h x ∂volume ≤ _
    rw [heq, lintegral_indicator measurableSet_Icc,
      lintegral_mul_const _ (by fun_prop)]
    have hle := lintegral_pair_slice_le ε x B L hε0 hε1 hL1 hx.1 (hx.2.trans hAL) hB0 hBL
    gcongr
  · rw [Set.indicator_of_notMem hx]
    have heq : ∀ y : ℝ, pairDensity A B ε (x, y) * h x = 0 := fun y => by
      rw [pairDensity, Set.indicator_of_notMem (fun h => hx h.1), zero_mul]
    change ∫⁻ y, pairDensity A B ε (x, y) * h x ∂volume ≤ 0
    simp_rw [heq, lintegral_zero]
    exact le_rfl

private lemma pairMeasure_snd_le (A B ε L : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL1 : 1 ≤ L) (hA0 : 0 ≤ A) (hAL : A ≤ L) (hB0 : 0 ≤ B) (hBL : B ≤ L)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p, h p.2 ∂pairMeasure A B ε ≤
      ENNReal.ofReal (2 * L) * ∫⁻ y in Set.Icc 0 B, h y ∂volume := by
  have hswap : ∫⁻ p, h p.2 ∂pairMeasure A B ε = ∫⁻ p, h p.1 ∂pairMeasure B A ε := by
    change ∫⁻ p, (h ∘ Prod.snd) p ∂pairMeasure A B ε = ∫⁻ p, (h ∘ Prod.fst) p ∂pairMeasure B A ε
    rw [pairMeasure, pairMeasure,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_pairDensity A B ε) (hh.comp measurable_snd),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_pairDensity B A ε) (hh.comp measurable_fst)]
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol,
      lintegral_prod_symm _ ((measurable_pairDensity A B ε).mul (hh.comp measurable_snd)).aemeasurable,
      lintegral_prod _ ((measurable_pairDensity B A ε).mul (hh.comp measurable_fst)).aemeasurable]
    congr 1; ext y; congr 1; ext x
    simp only [Pi.mul_apply, Function.comp_apply, pairDensity, Set.indicator, Set.mem_prod,
      and_comm, abs_sub_comm]
  rw [hswap]
  exact pairMeasure_fst_le B A ε L hε0 hε1 hL1 hB0 hBL hA0 hAL h hh

private lemma pairMeasure_univ_le (A B ε L : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL1 : 1 ≤ L) (hA0 : 0 ≤ A) (hAL : A ≤ L) (hB0 : 0 ≤ B) (hBL : B ≤ L) :
    pairMeasure A B ε Set.univ ≤ ENNReal.ofReal (2 * L * L) := by
  have h1 := pairMeasure_fst_le A B ε L hε0 hε1 hL1 hA0 hAL hB0 hBL (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero] at h1
  calc pairMeasure A B ε Set.univ
      ≤ ENNReal.ofReal (2 * L) * ENNReal.ofReal A := h1
    _ ≤ ENNReal.ofReal (2 * L) * ENNReal.ofReal L := by gcongr
    _ = ENNReal.ofReal (2 * L * L) := (ENNReal.ofReal_mul (by linarith)).symm

/-! ### 5. Explicit 1D & 2D deviation integral bound (independent of `ε`!) -/

private noncomputable def err1 (L c : ℝ) : ℝ :=
  |c| / (c + 1) + |(L ^ (c + 1) - 1) / (c + 1) - (L - 1)|

private lemma err1_nonneg (L c : ℝ) (hc : -1 < c) : 0 ≤ err1 L c :=
  add_nonneg (div_nonneg (abs_nonneg _) (by linarith)) (abs_nonneg _)

private lemma lintegral_abs_rpow_sub_one_Icc (L c : ℝ) (hL1 : 1 ≤ L) (hc : -1 < c) :
    ∫⁻ u in Set.Icc 0 L, ENNReal.ofReal |u ^ c - 1| ∂volume ≤ ENNReal.ofReal (err1 L c) := by
  have h01 : IntervalIntegrable (fun u : ℝ => |u ^ c - 1|) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' hc (a := (0 : ℝ)) (b := 1)).sub
      (intervalIntegrable_const (c := (1 : ℝ)))
    exact this.abs
  have h1L : IntervalIntegrable (fun u : ℝ => |u ^ c - 1|) volume 1 L := by
    have := (intervalIntegral.intervalIntegrable_rpow' hc (a := (1 : ℝ)) (b := L)).sub
      (intervalIntegrable_const (c := (1 : ℝ)))
    exact this.abs
  have hint : IntegrableOn (fun u : ℝ => |u ^ c - 1|) (Set.Icc 0 L) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ L)]
    exact h01.trans h1L
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ L),
    ← intervalIntegral.integral_add_adjacent_intervals h01 h1L]
  have hc1 : 0 < c + 1 := by linarith
  have hI1 : ∫ u in (0 : ℝ)..1, |u ^ c - 1| = |c| / (c + 1) := by
    by_cases hc0 : 0 ≤ c
    · have hcongr : ∫ u in (0 : ℝ)..1, |u ^ c - 1| = ∫ u in (0 : ℝ)..1, (1 - u ^ c) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun u hu => ?_))
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hle : u ^ c ≤ 1 := Real.rpow_le_one (le_of_lt hu.1) hu.2 hc0
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ)))
        (intervalIntegral.intervalIntegrable_rpow' hc)]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
        integral_rpow_zero_to c 1 hc, Real.one_rpow, abs_of_nonneg hc0]
      field_simp [ne_of_gt hc1]
      ring
    · have hcn : c < 0 := lt_of_not_ge hc0
      have hcongr : ∫ u in (0 : ℝ)..1, |u ^ c - 1| = ∫ u in (0 : ℝ)..1, (u ^ c - 1) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun u hu => ?_))
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hge : 1 ≤ u ^ c := by
          simpa using Real.rpow_le_rpow_of_nonpos hu.1 hu.2 (le_of_lt hcn)
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      rw [hcongr, intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' hc)
        (intervalIntegrable_const (c := (1 : ℝ)))]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
        integral_rpow_zero_to c 1 hc, Real.one_rpow, abs_of_neg hcn]
      field_simp [ne_of_gt hc1]
      ring
  have hI2 : ∫ u in (1 : ℝ)..L, |u ^ c - 1| ≤ |(L ^ (c + 1) - 1) / (c + 1) - (L - 1)| := by
    by_cases hc0 : 0 ≤ c
    · have hcongr : ∫ u in (1 : ℝ)..L, |u ^ c - 1| = ∫ u in (1 : ℝ)..L, (u ^ c - 1) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun u hu => ?_))
        rw [Set.uIoc_of_le hL1] at hu
        have hge : 1 ≤ u ^ c := Real.one_le_rpow (le_of_lt hu.1) hc0
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      rw [hcongr, intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' hc)
        (intervalIntegrable_const (c := (1 : ℝ)))]
      rw [integral_rpow (Or.inl hc), Real.one_rpow,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      exact le_abs_self _
    · have hcn : c < 0 := lt_of_not_ge hc0
      have hcongr : ∫ u in (1 : ℝ)..L, |u ^ c - 1| = ∫ u in (1 : ℝ)..L, (1 - u ^ c) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun u hu => ?_))
        rw [Set.uIoc_of_le hL1] at hu
        have hle : u ^ c ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (le_of_lt hu.1) (le_of_lt hcn)
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ)))
        (intervalIntegral.intervalIntegrable_rpow' hc)]
      rw [integral_rpow (Or.inl hc), Real.one_rpow,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [abs_sub_comm]
      exact le_abs_self _
  rw [err1, hI1]
  linarith

private lemma lintegral_abs_sub_rpow_sub_one_box (L c : ℝ) (hL1 : 1 ≤ L) (hc : -1 < c) :
    ∫⁻ x in Set.Icc 0 L, ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume ∂volume ≤
      ENNReal.ofReal (2 * L * err1 L c) := by
  have hslice : ∀ x ∈ Set.Icc (0 : ℝ) L,
      ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume ≤
        ENNReal.ofReal (2 * err1 L c) := by
    intro x hx
    have hsplit : Set.Icc (0 : ℝ) L ⊆ Set.Icc 0 x ∪ Set.Icc x L := by
      intro y hy
      by_cases hyx : y ≤ x
      · exact Or.inl ⟨hy.1, hyx⟩
      · exact Or.inr ⟨le_of_lt (lt_of_not_ge hyx), hy.2⟩
    have hle_union : ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume ≤
        ∫⁻ y in Set.Icc 0 x, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume +
          ∫⁻ y in Set.Icc x L, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume :=
      (lintegral_mono_set hsplit).trans
        (lintegral_union_le (fun y => ENNReal.ofReal |(|x - y| ^ c - 1)|) (Set.Icc 0 x) (Set.Icc x L))
    have hleft : ∫⁻ y in Set.Icc 0 x, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume ≤
        ENNReal.ofReal (err1 L c) := by
      have hmp : MeasurePreserving (fun y : ℝ => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hpre : (fun y : ℝ => x - y) ⁻¹' Set.Icc 0 x = Set.Icc 0 x := by
        ext y; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      have heq : ∫⁻ y in Set.Icc 0 x, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume =
          ∫⁻ u in Set.Icc 0 x, ENNReal.ofReal |u ^ c - 1| ∂volume := by
        have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
          (fun u : ℝ => ENNReal.ofReal |u ^ c - 1|) (Set.Icc 0 x)
        rw [hpre] at h1
        rw [← h1]
        refine setLIntegral_congr_fun measurableSet_Icc (fun y hy => ?_)
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      rw [heq]
      exact (lintegral_mono_set (Set.Icc_subset_Icc_right hx.2)).trans
        (lintegral_abs_rpow_sub_one_Icc L c hL1 hc)
    have hright : ∫⁻ y in Set.Icc x L, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume ≤
        ENNReal.ofReal (err1 L c) := by
      have hmp : MeasurePreserving (fun y : ℝ => y + (-x)) volume volume :=
        measurePreserving_add_right volume (-x)
      have hpre : (fun y : ℝ => y + (-x)) ⁻¹' Set.Icc 0 (L - x) = Set.Icc x L := by
        ext y; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      have heq : ∫⁻ y in Set.Icc x L, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume =
          ∫⁻ u in Set.Icc 0 (L - x), ENNReal.ofReal |u ^ c - 1| ∂volume := by
        have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight (-x)).measurableEmbedding
          (fun u : ℝ => ENNReal.ofReal |u ^ c - 1|) (Set.Icc 0 (L - x))
        rw [hpre] at h1
        rw [← h1]
        refine setLIntegral_congr_fun measurableSet_Icc (fun y hy => ?_)
        rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hy.1), show y - x = y + -x by ring]
      rw [heq]
      exact (lintegral_mono_set (Set.Icc_subset_Icc_right (by linarith [hx.1]))).trans
        (lintegral_abs_rpow_sub_one_Icc L c hL1 hc)
    calc ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume
        ≤ ENNReal.ofReal (err1 L c) + ENNReal.ofReal (err1 L c) := hle_union.trans (add_le_add hleft hright)
      _ = ENNReal.ofReal (2 * err1 L c) := by
          rw [← ENNReal.ofReal_add (err1_nonneg L c hc) (err1_nonneg L c hc), two_mul]
  calc ∫⁻ x in Set.Icc 0 L, ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ c - 1)| ∂volume ∂volume
      ≤ ∫⁻ _x in Set.Icc 0 L, ENNReal.ofReal (2 * err1 L c) ∂volume :=
        setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall hslice)
    _ = ENNReal.ofReal (2 * err1 L c) * ENNReal.ofReal L := by
        simp [Real.volume_Icc]
    _ = ENNReal.ofReal (2 * L * err1 L c) := by
        rw [← ENNReal.ofReal_mul (by linarith [err1_nonneg L c hc])]
        congr 1; ring

/-! ### 6. Measure-preserving pairing `(Fin r → ℝ × ℝ) ≃ᵐ (Fin (2 * r) → ℝ)` -/

private def finPairEquiv (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) where
  toFun := fun s => match s with
    | Sum.inl k => ⟨2 * k.1, by omega⟩
    | Sum.inr k => ⟨2 * k.1 + 1, by omega⟩
  invFun := fun i =>
    if h : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
    else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv := fun s => by
    cases s with
    | inl k => simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]
    | inr k => simp [show (2 * k.1 + 1) / 2 = k.1 by omega]
  right_inv := fun i => by
    by_cases h : i.1 % 2 = 0
    · simp only [dif_pos h]; ext; dsimp; omega
    · simp only [dif_neg h]; ext; dsimp; omega

private def pairMeasEquiv (r : ℕ) : (Fin r → ℝ × ℝ) ≃ᵐ (Fin (2 * r) → ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin r)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * r) => ℝ) (finPairEquiv r)))

private lemma volume_preserving_pairMeasEquiv (r : ℕ) :
    MeasurePreserving (pairMeasEquiv r) volume volume := by
  unfold pairMeasEquiv
  refine (measurePreserving_piCongrLeft (fun _ : Fin (2 * r) => (volume : Measure ℝ))
    (finPairEquiv r)).comp ?_
  refine (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Fin r => (volume : Measure ℝ))).comp ?_
  exact volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin r)

private lemma pairMeasEquiv_even {r : ℕ} (z : Fin r → ℝ × ℝ) (k : Fin r) :
    pairMeasEquiv r z ⟨2 * k.1, by omega⟩ = (z k).1 := by
  have h1 : (⟨2 * k.1, by omega⟩ : Fin (2 * r)) = finPairEquiv r (Sum.inl k) := rfl
  rw [h1]
  simp [pairMeasEquiv, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
    MeasurableEquiv.arrowProdEquivProdArrow]

private lemma pairMeasEquiv_odd {r : ℕ} (z : Fin r → ℝ × ℝ) (k : Fin r) :
    pairMeasEquiv r z ⟨2 * k.1 + 1, by omega⟩ = (z k).2 := by
  have h1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * r)) = finPairEquiv r (Sum.inr k) := rfl
  rw [h1]
  simp [pairMeasEquiv, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
    MeasurableEquiv.arrowProdEquivProdArrow]

private def prevFin {r : ℕ} (hr : 2 ≤ r) (k : Fin r) : Fin r :=
  ⟨(k.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩

private lemma prevFin_ne {r : ℕ} (hr : 2 ≤ r) (k : Fin r) : k ≠ prevFin hr k := by
  intro h
  have hv : k.1 = (k.1 + r - 1) % r := congrArg Fin.val h
  by_cases hk : k.1 = 0
  · rw [hk] at hv
    simp only [zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have hlt : k.1 + r - 1 = (k.1 - 1) + r := by omega
    rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma prod_range_two_mul {α : Type*} [CommMonoid α] (r : ℕ) (g : ℕ → α) :
    ∏ j ∈ Finset.range (2 * r), g j =
      (∏ k ∈ Finset.range r, g (2 * k)) * (∏ k ∈ Finset.range r, g (2 * k + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    rw [ih]
    ac_rfl

/-! ### 7. Main asymptotic theorem for `m = 2 * r`, `r ≥ 2` -/

private lemma main_two_mul (r : ℕ) (hr : 2 ≤ r) (t : Fin (2 * r) → ℝ) (ht : ∀ i, 0 < t i) :
    Tendsto (fun p : ℝ × ℝ => (p.2 + 1) ^ r * OMA.S_mo_173212.f (2 * r) p.1 p.2 t)
      (𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))) (𝓝 (OMA.S_mo_173212.C t)) := by
  let s : Fin r → ℝ := fun k => t ⟨2 * k.1, by omega⟩
  let u : Fin r → ℝ := fun k => t ⟨2 * k.1 + 1, by omega⟩
  have hs_pos : ∀ k, 0 < s k := fun k => ht _
  have hu_pos : ∀ k, 0 < u k := fun k => ht _
  have : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  let L : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty t)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hsL : ∀ k, s k ≤ L := fun k => (Finset.le_sup' t (Finset.mem_univ _)).trans (le_max_right _ _)
  have huL : ∀ k, u k ≤ L := fun k => (Finset.le_sup' t (Finset.mem_univ _)).trans (le_max_right _ _)
  let cross : ℝ → (Fin r → ℝ × ℝ) → ℝ :=
    fun a z => ∏ k : Fin r, |(z k).1 - (z (prevFin hr k)).2| ^ a
  have hC_eq : OMA.S_mo_173212.C t = ∏ k : Fin r, (u k + s k - |u k - s k|) := by
    rw [OMA.S_mo_173212.C, show 2 * r / 2 = r by omega, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    have h1 : OMA.S_mo_173212.coord t (2 * k.1 + 1) = u k := by
      simp [OMA.S_mo_173212.coord, show 2 * k.1 + 1 < 2 * r by omega, u]
    have h2 : OMA.S_mo_173212.coord t (2 * k.1) = s k := by
      simp [OMA.S_mo_173212.coord, show 2 * k.1 < 2 * r by omega, s]
    rw [h1, h2]
  let K : ℝ := (r : ℝ) * (2 * L * L) ^ (r - 2) * (2 * L) * (2 * L) * (2 * L)
  have hK0 : 0 ≤ K := by positivity
  let errBound : ℝ → ℝ := fun a => K * err1 L ((r : ℝ) * a)
  have hbound : ∀ a b : ℝ, -1 < b → b ≤ 0 → |(r : ℝ) * a| ≤ 1 / 2 →
      |(b + 1) ^ r * OMA.S_mo_173212.f (2 * r) a b t -
        ∏ k : Fin r, pairMass (s k) (u k) (b + 1)| ≤ errBound a := by
    intro a b hb1 hb0 hra
    set ε : ℝ := b + 1 with hε_def
    have hε0 : 0 < ε := by linarith
    have hε1 : ε ≤ 1 := by linarith
    have hb_eq : b = ε - 1 := by linarith
    have hrc : -1 < (r : ℝ) * a := by
      have := (abs_le.mp hra).1; linarith
    have hfin : ∀ k, IsFiniteMeasure (volume.withDensity (pairDensity (s k) (u k) ε)) :=
      fun k => pairMeasure_isFinite (s k) (u k) ε hε0 (le_of_lt (hs_pos k)) (le_of_lt (hu_pos k))
    let μk : Fin r → Measure (ℝ × ℝ) := fun k => pairMeasure (s k) (u k) ε
    have : ∀ k, IsFiniteMeasure (μk k) := hfin
    let μ : Measure (Fin r → ℝ × ℝ) := Measure.pi μk
    have hμ_eq : μ = volume.withDensity (fun z : Fin r → ℝ × ℝ =>
        ∏ k : Fin r, pairDensity (s k) (u k) ε (z k)) :=
      measure_pi_withDensity (fun k => pairDensity (s k) (u k) ε)
        (fun k => measurable_pairDensity (s k) (u k) ε)
    have hmass_nn : ∀ k : Fin r, 0 ≤ pairMass (s k) (u k) ε := by
      intro k
      by_cases hle : s k ≤ u k
      · rw [pairMass, abs_of_nonneg (sub_nonneg.mpr hle)]
        have : (u k - s k) ^ (ε + 1) ≤ (u k) ^ (ε + 1) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hle) (by linarith [hs_pos k]) (by linarith)
        exact div_nonneg (by linarith [Real.rpow_nonneg (le_of_lt (hs_pos k)) (ε + 1)]) (by linarith)
      · rw [pairMass, abs_of_neg (sub_neg.mpr (lt_of_not_ge hle)), neg_sub]
        have : (s k - u k) ^ (ε + 1) ≤ (s k) ^ (ε + 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith [hu_pos k]) (by linarith)
        exact div_nonneg (by linarith [Real.rpow_nonneg (le_of_lt (hu_pos k)) (ε + 1)]) (by linarith)
    have hμ_univ : μ Set.univ = ENNReal.ofReal (∏ k : Fin r, pairMass (s k) (u k) ε) := by
      rw [Measure.pi_univ, ENNReal.ofReal_prod_of_nonneg (fun k _ => hmass_nn k)]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      exact pairMeasure_univ (s k) (u k) ε hε0 (le_of_lt (hs_pos k)) (le_of_lt (hu_pos k))
    have hμ_univ_toReal : (μ Set.univ).toReal = ∏ k : Fin r, pairMass (s k) (u k) ε := by
      rw [hμ_univ, ENNReal.toReal_ofReal (Finset.prod_nonneg (fun k _ => hmass_nn k))]
    -- Step A: Relate `ε ^ r * f (2 * r) a b t` to `∫ z, cross a z ∂μ`
    have hf_eq : ε ^ r * OMA.S_mo_173212.f (2 * r) a b t = ∫ z, cross a z ∂μ := by
      rw [OMA.S_mo_173212.f, ← integral_const_mul]
      let box : Set (Fin (2 * r) → ℝ) := Set.univ.pi (fun i => Set.Icc 0 (t i))
      have hbox_pre : pairMeasEquiv r ⁻¹' box =
          Set.univ.pi (fun k : Fin r => Set.Icc 0 (s k) ×ˢ Set.Icc 0 (u k)) := by
        ext z
        simp only [Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro hz k
          have h1 := hz ⟨2 * k.1, by omega⟩
          have h2 := hz ⟨2 * k.1 + 1, by omega⟩
          rw [pairMeasEquiv_even] at h1
          rw [pairMeasEquiv_odd] at h2
          exact ⟨h1, h2⟩
        · intro hz i
          by_cases hev : i.1 % 2 = 0
          · let k : Fin r := ⟨i.1 / 2, by omega⟩
            have hi : i = ⟨2 * k.1, by omega⟩ := by ext; simp [k]; omega
            rw [hi, pairMeasEquiv_even]
            exact (hz k).1
          · let k : Fin r := ⟨i.1 / 2, by omega⟩
            have hi : i = ⟨2 * k.1 + 1, by omega⟩ := by ext; simp [k]; omega
            rw [hi, pairMeasEquiv_odd]
            exact (hz k).2
      have hpull := (volume_preserving_pairMeasEquiv r).setIntegral_preimage_emb
        (pairMeasEquiv r).measurableEmbedding
        (fun x => ε ^ r * OMA.S_mo_173212.integrand (2 * r) a b x) box
      rw [← hpull, hbox_pre, hμ_eq]
      have hdens_meas : Measurable (fun z : Fin r → ℝ × ℝ =>
          ∏ k : Fin r, pairDensity (s k) (u k) ε (z k)) :=
        Finset.measurable_prod _ (fun k _ =>
          (measurable_pairDensity (s k) (u k) ε).comp (measurable_pi_apply k))
      have hdens_lt_top : ∀ᵐ (z : Fin r → ℝ × ℝ) ∂volume,
          (∏ k : Fin r, pairDensity (s k) (u k) ε (z k)) < ⊤ := by
        refine Filter.Eventually.of_forall (fun (z : Fin r → ℝ × ℝ) => ENNReal.prod_lt_top (fun k _ => ?_))
        by_cases hzk : z k ∈ Set.Icc 0 (s k) ×ˢ Set.Icc 0 (u k)
        · rw [pairDensity, Set.indicator_of_mem hzk]
          exact ENNReal.ofReal_lt_top
        · rw [pairDensity, Set.indicator_of_notMem hzk]
          simp
      rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
      rw [← integral_indicator (MeasurableSet.univ_pi (fun k => measurableSet_Icc.prod measurableSet_Icc))]
      congr 1; ext z
      simp only [smul_eq_mul, ENNReal.toReal_prod]
      by_cases hz : z ∈ Set.univ.pi (fun k : Fin r => Set.Icc 0 (s k) ×ˢ Set.Icc 0 (u k))
      · rw [Set.indicator_of_mem hz]
        have hdens_z : (∏ k : Fin r, (pairDensity (s k) (u k) ε (z k)).toReal) =
            ε ^ r * ∏ k : Fin r, |(z k).2 - (z k).1| ^ b := by
          have h1 : ∀ k : Fin r, (pairDensity (s k) (u k) ε (z k)).toReal =
              ε * |(z k).2 - (z k).1| ^ b := by
            intro k
            rw [pairDensity, Set.indicator_of_mem (hz k (Set.mem_univ k)),
              ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hε0) (Real.rpow_nonneg (abs_nonneg _) _)),
              hb_eq]
          simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hdens_z]
        have hint_z : OMA.S_mo_173212.integrand (2 * r) a b (pairMeasEquiv r z) =
            cross a z * ∏ k : Fin r, |(z k).2 - (z k).1| ^ b := by
          rw [OMA.S_mo_173212.integrand, prod_range_two_mul]
          congr 1
          · rw [← Fin.prod_univ_eq_prod_range]
            refine Finset.prod_congr rfl (fun k _ => ?_)
            have hmod0 : (2 * k.1) % 2 = 0 := by omega
            have hprev_idx : (2 * k.1 + 2 * r - 1) % (2 * r) = 2 * (prevFin hr k).1 + 1 := by
              simp only [prevFin]
              by_cases hk0 : k.1 = 0
              · rw [hk0]
                have h1 : (2 * 0 + 2 * r - 1) % (2 * r) = 2 * r - 1 := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have h2 : (0 + r - 1) % r = r - 1 := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                omega
              · have h1 : (2 * k.1 + 2 * r - 1) % (2 * r) = 2 * k.1 - 1 := by
                  rw [show 2 * k.1 + 2 * r - 1 = (2 * k.1 - 1) + 2 * r by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have h2 : (k.1 + r - 1) % r = k.1 - 1 := by
                  rw [show k.1 + r - 1 = (k.1 - 1) + r by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
            simp only [hmod0, ↓reduceIte, hprev_idx, OMA.S_mo_173212.coord,
              show 2 * k.1 < 2 * r by omega, show 2 * (prevFin hr k).1 + 1 < 2 * r by omega,
              ↓reduceDIte, pairMeasEquiv_even, pairMeasEquiv_odd]
          · rw [← Fin.prod_univ_eq_prod_range]
            refine Finset.prod_congr rfl (fun k _ => ?_)
            have hmod1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
            have hidx : (2 * k.1 + 1 + 2 * r - 1) % (2 * r) = 2 * k.1 := by
              rw [show 2 * k.1 + 1 + 2 * r - 1 = 2 * k.1 + 2 * r by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod1, ↓reduceIte, hidx, OMA.S_mo_173212.coord,
              show 2 * k.1 + 1 < 2 * r by omega, show 2 * k.1 < 2 * r by omega,
              ↓reduceDIte, pairMeasEquiv_even, pairMeasEquiv_odd]
        rw [hint_z]
        ring
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_univ_pi, not_forall] at hz
        obtain ⟨k, hk⟩ := hz
        have hzero : (pairDensity (s k) (u k) ε (z k)).toReal = 0 := by
          rw [pairDensity, Set.indicator_of_notMem hk]
          simp
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hzero, zero_mul]
    -- Step B: Bound `∫⁻ z, ENNReal.ofReal |cross a z - 1| ∂μ`
    have herr1_nn : 0 ≤ err1 L ((r : ℝ) * a) := err1_nonneg L _ hrc
    have hlint_err : ∫⁻ z, ENNReal.ofReal |cross a z - 1| ∂μ ≤ ENNReal.ofReal (errBound a) := by
      have hpt : ∀ z : Fin r → ℝ × ℝ,
          ENNReal.ofReal |cross a z - 1| ≤
            ∑ k : Fin r, ENNReal.ofReal |(|(z k).1 - (z (prevFin hr k)).2| ^ ((r : ℝ) * a) - 1)| := by
        intro z
        have halg := abs_prod_sub_one_le (by omega : 1 ≤ r)
          (fun k : Fin r => |(z k).1 - (z (prevFin hr k)).2| ^ a)
          (fun k => Real.rpow_nonneg (abs_nonneg _) _)
        have hrew : ∀ k : Fin r, (|(z k).1 - (z (prevFin hr k)).2| ^ a) ^ r =
            |(z k).1 - (z (prevFin hr k)).2| ^ ((r : ℝ) * a) :=
          fun k => rpow_pow_nat (abs_nonneg _) (by omega)
        simp_rw [hrew] at halg
        calc ENNReal.ofReal |cross a z - 1|
            ≤ ENNReal.ofReal (∑ k : Fin r, |(|(z k).1 - (z (prevFin hr k)).2| ^ ((r : ℝ) * a) - 1)|) :=
              ENNReal.ofReal_le_ofReal halg
          _ = ∑ k : Fin r, ENNReal.ofReal |(|(z k).1 - (z (prevFin hr k)).2| ^ ((r : ℝ) * a) - 1)| :=
              ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _)
      have hsum_meas : ∀ k : Fin r, Measurable (fun z : Fin r → ℝ × ℝ =>
          ENNReal.ofReal |(|(z k).1 - (z (prevFin hr k)).2| ^ ((r : ℝ) * a) - 1)|) := fun k =>
        ENNReal.measurable_ofReal.comp
          ((((measurable_fst.comp (measurable_pi_apply k)).sub
            (measurable_snd.comp (measurable_pi_apply (prevFin hr k)))).abs.pow_const _).sub
              measurable_const).abs
      calc ∫⁻ z, ENNReal.ofReal |cross a z - 1| ∂μ
          ≤ ∫⁻ z, ∑ k : Fin r, ENNReal.ofReal |(|(z k).1 - (z (prevFin hr k)).2| ^ ((r : ℝ) * a) - 1)| ∂μ :=
            lintegral_mono hpt
        _ = ∑ k : Fin r, ∫⁻ z, ENNReal.ofReal |(|(z k).1 - (z (prevFin hr k)).2| ^ ((r : ℝ) * a) - 1)| ∂μ :=
            lintegral_finsetSum Finset.univ (fun k _ => hsum_meas k)
        _ ≤ ∑ _k : Fin r, ENNReal.ofReal ((2 * L * L) ^ (r - 2) * (2 * L) * (2 * L) * (2 * L * err1 L ((r : ℝ) * a))) := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ≥0∞ :=
              fun p q => ENNReal.ofReal |(|p.1 - q.2| ^ ((r : ℝ) * a) - 1)|
            have hF : Measurable (Function.uncurry F) :=
              ENNReal.measurable_ofReal.comp
                ((((measurable_fst.comp measurable_fst).sub
                  (measurable_snd.comp measurable_snd)).abs.pow_const _).sub measurable_const).abs
            rw [lintegral_pi_two_coords μk (prevFin_ne hr k) F hF]
            have hrem_card : (Finset.univ.filter (fun j : Fin r => j ≠ k ∧ j ≠ prevFin hr k)).card = r - 2 := by
              have hsub : Finset.univ.filter (fun j : Fin r => j ≠ k ∧ j ≠ prevFin hr k) =
                  (Finset.univ.erase k).erase (prevFin hr k) := by
                ext j; simp [and_comm]
              rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(prevFin_ne hr k).symm, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
              omega
            have hrem_le : (∏ j ∈ Finset.univ.filter (fun j : Fin r => j ≠ k ∧ j ≠ prevFin hr k), μk j Set.univ) ≤
                ENNReal.ofReal ((2 * L * L) ^ (r - 2)) := by
              calc ∏ j ∈ Finset.univ.filter (fun j : Fin r => j ≠ k ∧ j ≠ prevFin hr k), μk j Set.univ
                  ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin r => j ≠ k ∧ j ≠ prevFin hr k),
                      ENNReal.ofReal (2 * L * L) :=
                    Finset.prod_le_prod' (fun j _ =>
                      pairMeasure_univ_le (s j) (u j) ε L hε0 hε1 hL1
                        (le_of_lt (hs_pos j)) (hsL j) (le_of_lt (hu_pos j)) (huL j))
                _ = (ENNReal.ofReal (2 * L * L)) ^ (r - 2) := by
                    rw [Finset.prod_const, hrem_card]
                _ = ENNReal.ofReal ((2 * L * L) ^ (r - 2)) :=
                    (ENNReal.ofReal_pow (by positivity) _).symm
            have hinner_q : ∀ p : ℝ × ℝ,
                ∫⁻ q, F p q ∂μk (prevFin hr k) ≤
                  ENNReal.ofReal (2 * L) *
                    ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|p.1 - y| ^ ((r : ℝ) * a) - 1)| ∂volume := by
              intro p
              have hm := pairMeasure_snd_le (s (prevFin hr k)) (u (prevFin hr k)) ε L hε0 hε1 hL1
                (le_of_lt (hs_pos _)) (hsL _) (le_of_lt (hu_pos _)) (huL _)
                (fun y => ENNReal.ofReal |(|p.1 - y| ^ ((r : ℝ) * a) - 1)|)
                (ENNReal.measurable_ofReal.comp
                  (((measurable_const.sub measurable_id).abs.pow_const _).sub measurable_const).abs)
              have hmono : ∫⁻ y in Set.Icc 0 (u (prevFin hr k)),
                    ENNReal.ofReal |(|p.1 - y| ^ ((r : ℝ) * a) - 1)| ∂volume ≤
                  ∫⁻ y in Set.Icc 0 L,
                    ENNReal.ofReal |(|p.1 - y| ^ ((r : ℝ) * a) - 1)| ∂volume :=
                lintegral_mono_set (Set.Icc_subset_Icc_right (huL _))
              exact hm.trans (by gcongr)
            have houter_meas : Measurable (fun x : ℝ =>
                ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ ((r : ℝ) * a) - 1)| ∂volume) :=
              Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
                ENNReal.ofReal |(|p.1 - p.2| ^ ((r : ℝ) * a) - 1)|)
                (ENNReal.measurable_ofReal.comp
                  (((measurable_fst.sub measurable_snd).abs.pow_const _).sub measurable_const).abs)
            have hdbl_le : ∫⁻ p, ∫⁻ q, F p q ∂μk (prevFin hr k) ∂μk k ≤
                ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * L) *
                  ENNReal.ofReal (2 * L * err1 L ((r : ℝ) * a)) := by
              have hstep1 := pairMeasure_fst_le (s k) (u k) ε L hε0 hε1 hL1
                (le_of_lt (hs_pos k)) (hsL k) (le_of_lt (hu_pos k)) (huL k) _ houter_meas
              have hstep2 : ∫⁻ x in Set.Icc 0 (s k),
                    ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ ((r : ℝ) * a) - 1)| ∂volume ∂volume ≤
                  ∫⁻ x in Set.Icc 0 L,
                    ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ ((r : ℝ) * a) - 1)| ∂volume ∂volume :=
                lintegral_mono_set (Set.Icc_subset_Icc_right (hsL k))
              have hstep3 := lintegral_abs_sub_rpow_sub_one_box L ((r : ℝ) * a) hL1 hrc
              calc ∫⁻ p, ∫⁻ q, F p q ∂μk (prevFin hr k) ∂μk k
                  ≤ ∫⁻ p, ENNReal.ofReal (2 * L) *
                      (∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|p.1 - y| ^ ((r : ℝ) * a) - 1)| ∂volume) ∂μk k :=
                    lintegral_mono hinner_q
                _ = ENNReal.ofReal (2 * L) *
                      ∫⁻ p, (∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|p.1 - y| ^ ((r : ℝ) * a) - 1)| ∂volume) ∂μk k :=
                    lintegral_const_mul _ (houter_meas.comp measurable_fst)
                _ ≤ ENNReal.ofReal (2 * L) * (ENNReal.ofReal (2 * L) *
                      ∫⁻ x in Set.Icc 0 (s k), ∫⁻ y in Set.Icc 0 L, ENNReal.ofReal |(|x - y| ^ ((r : ℝ) * a) - 1)| ∂volume ∂volume) := by
                    gcongr
                _ ≤ ENNReal.ofReal (2 * L) * (ENNReal.ofReal (2 * L) *
                      ENNReal.ofReal (2 * L * err1 L ((r : ℝ) * a))) := by
                    gcongr; exact hstep2.trans hstep3
                _ = ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * L * err1 L ((r : ℝ) * a)) := by
                    rw [← mul_assoc]
            calc (∏ j ∈ Finset.univ.filter (fun j : Fin r => j ≠ k ∧ j ≠ prevFin hr k), μk j Set.univ) *
                  ∫⁻ p, ∫⁻ q, F p q ∂μk (prevFin hr k) ∂μk k
                ≤ ENNReal.ofReal ((2 * L * L) ^ (r - 2)) *
                    (ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * L * err1 L ((r : ℝ) * a))) := by
                  gcongr
              _ = ENNReal.ofReal ((2 * L * L) ^ (r - 2) * (2 * L) * (2 * L) * (2 * L * err1 L ((r : ℝ) * a))) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; ring
        _ = ENNReal.ofReal (errBound a) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
            congr 1; simp only [errBound, K]; ring
    -- Step C: Deduce integrability of `cross a - 1` and `cross a`, and finish bound
    have hcross_meas : Measurable (cross a) :=
      Finset.measurable_prod _ (fun k _ =>
        (((measurable_fst.comp (measurable_pi_apply k)).sub
          (measurable_snd.comp (measurable_pi_apply (prevFin hr k)))).abs.pow_const _))
    have hdiff_int : Integrable (fun z => cross a z - 1) μ := by
      refine ⟨(hcross_meas.sub measurable_const).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simp only [Real.norm_eq_abs]
      exact lt_of_le_of_lt hlint_err ENNReal.ofReal_lt_top
    have h1_int : Integrable (fun _ : Fin r → ℝ × ℝ => (1 : ℝ)) μ := integrable_const 1
    have hcross_int : Integrable (cross a) μ := by
      have hadd : Integrable (fun z => (cross a z - 1) + 1) μ := hdiff_int.add h1_int
      simpa only [sub_add_cancel] using hadd
    have hsub_int : ∫ z, cross a z ∂μ - (μ Set.univ).toReal = ∫ z, (cross a z - 1) ∂μ := by
      rw [integral_sub hcross_int h1_int, integral_const, smul_eq_mul, mul_one]
      rfl
    rw [hf_eq, ← hμ_univ_toReal, hsub_int]
    calc |∫ z, (cross a z - 1) ∂μ|
        ≤ ∫ z, |cross a z - 1| ∂μ := abs_integral_le_integral_abs
      _ = (∫⁻ z, ENNReal.ofReal |cross a z - 1| ∂μ).toReal := by
          rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int.abs
            (Filter.Eventually.of_forall (fun _ => abs_nonneg _)),
            ENNReal.toReal_ofReal (integral_nonneg (fun _ => abs_nonneg _))]
      _ ≤ (ENNReal.ofReal (errBound a)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_err
      _ = errBound a := ENNReal.toReal_ofReal (mul_nonneg hK0 herr1_nn)
  -- Now finish the 2D limit via `squeeze_zero_norm'`!
  let F : Filter (ℝ × ℝ) := 𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))
  have hfst : Tendsto (fun p : ℝ × ℝ => p.1) F (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun p : ℝ × ℝ => p.2) F (𝓝 (-1)) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hε_tendsto : Tendsto (fun p : ℝ × ℝ => p.2 + 1) F (𝓝 0) := by
    simpa using hsnd.add (tendsto_const_nhds (x := (1 : ℝ)))
  have herr_tendsto : Tendsto (fun p : ℝ × ℝ => errBound p.1) F (𝓝 0) := by
    have hca : Tendsto (fun p : ℝ × ℝ => (r : ℝ) * p.1) F (𝓝 0) := by
      simpa using hfst.const_mul (r : ℝ)
    have herr1_cont : ContinuousAt (err1 L) 0 := by
      unfold err1
      have h1 : ContinuousAt (fun c : ℝ => |c| / (c + 1)) 0 :=
        continuous_abs.continuousAt.div (continuousAt_id.add continuousAt_const) (by norm_num)
      have h2 : ContinuousAt (fun c : ℝ => (L ^ (c + 1) - 1) / (c + 1) - (L - 1)) 0 := by
        have hrpow : ContinuousAt (fun c : ℝ => L ^ (c + 1)) 0 :=
          ContinuousAt.rpow continuousAt_const (continuousAt_id.add continuousAt_const)
            (Or.inl (by linarith))
        exact ((hrpow.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) (by norm_num)).sub
          continuousAt_const
      exact h1.add h2.abs
    have herr1_zero : err1 L 0 = 0 := by
      simp [err1]
    have hcomp : Tendsto (fun p : ℝ × ℝ => err1 L ((r : ℝ) * p.1)) F (𝓝 0) := by
      rw [← herr1_zero]
      exact herr1_cont.tendsto.comp hca
    simpa [errBound] using hcomp.const_mul K
  have hmass_tendsto : Tendsto (fun p : ℝ × ℝ => ∏ k : Fin r, pairMass (s k) (u k) (p.2 + 1))
      F (𝓝 (OMA.S_mo_173212.C t)) := by
    rw [hC_eq]
    refine tendsto_finsetProd Finset.univ (fun k _ => ?_)
    have hpm_cont : ContinuousAt (pairMass (s k) (u k)) 0 := by
      unfold pairMass
      have h1 : ContinuousAt (fun ε : ℝ => (s k) ^ (ε + 1)) 0 :=
        ContinuousAt.rpow continuousAt_const (continuousAt_id.add continuousAt_const)
          (Or.inr (by norm_num))
      have h2 : ContinuousAt (fun ε : ℝ => (u k) ^ (ε + 1)) 0 :=
        ContinuousAt.rpow continuousAt_const (continuousAt_id.add continuousAt_const)
          (Or.inr (by norm_num))
      have h3 : ContinuousAt (fun ε : ℝ => |u k - s k| ^ (ε + 1)) 0 :=
        ContinuousAt.rpow continuousAt_const (continuousAt_id.add continuousAt_const)
          (Or.inr (by norm_num))
      exact ((h1.add h2).sub h3).div (continuousAt_id.add continuousAt_const) (by norm_num)
    have hpm_zero : pairMass (s k) (u k) 0 = u k + s k - |u k - s k| := by
      simp only [pairMass, zero_add, Real.rpow_one, div_one]
      ring
    rw [← hpm_zero]
    exact hpm_cont.tendsto.comp hε_tendsto
  have hdiff_tendsto : Tendsto (fun p : ℝ × ℝ =>
      (p.2 + 1) ^ r * OMA.S_mo_173212.f (2 * r) p.1 p.2 t - OMA.S_mo_173212.C t) F (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun p : ℝ × ℝ =>
        errBound p.1 + |∏ k : Fin r, pairMass (s k) (u k) (p.2 + 1) - OMA.S_mo_173212.C t|) ?_ ?_
    · have hgt : ∀ᶠ p : ℝ × ℝ in F, -1 < p.2 := self_mem_nhdsWithin
      have hle0 : ∀ᶠ p : ℝ × ℝ in F, p.2 ≤ 0 :=
        hsnd.eventually (Iic_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      have hra : ∀ᶠ p : ℝ × ℝ in F, |(r : ℝ) * p.1| ≤ 1 / 2 := by
        have hca : Tendsto (fun p : ℝ × ℝ => |(r : ℝ) * p.1|) F (𝓝 0) := by
          simpa using (hfst.const_mul (r : ℝ)).abs
        exact hca.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hgt, hle0, hra] with p hp1 hp0 hpra
      rw [Real.norm_eq_abs]
      have hb := hbound p.1 p.2 hp1 hp0 hpra
      have htri := abs_sub_le
        ((p.2 + 1) ^ r * OMA.S_mo_173212.f (2 * r) p.1 p.2 t)
        (∏ k : Fin r, pairMass (s k) (u k) (p.2 + 1))
        (OMA.S_mo_173212.C t)
      linarith
    · have h2 : Tendsto (fun p : ℝ × ℝ =>
          |∏ k : Fin r, pairMass (s k) (u k) (p.2 + 1) - OMA.S_mo_173212.C t|) F (𝓝 0) := by
        simpa using (hmass_tendsto.sub (tendsto_const_nhds (x := OMA.S_mo_173212.C t))).abs
      simpa using herr_tendsto.add h2
  simpa using hdiff_tendsto.add (tendsto_const_nhds (x := OMA.S_mo_173212.C t))

end Mo173212Proof

theorem OMA.solution : type_of% @OMA.S_mo_173212.main := by
  intro m hm heven t ht
  rcases heven with ⟨r, hr⟩
  have hm_eq : m = 2 * r := by omega
  subst hm_eq
  have hr2 : 2 ≤ r := by omega
  simpa [show 2 * r / 2 = r by omega] using Mo173212Proof.main_two_mul r hr2 t ht
