import OMAStatements.S_mo_261580

namespace OMA.Disproof_mo_261580

open MeasureTheory ProbabilityTheory Set

private noncomputable def pos (x : ℝ) : ℝ := if 0 < x then x else 1

private lemma pos_pos (x : ℝ) : 0 < pos x := by
  unfold pos
  split_ifs with h
  · exact h
  · norm_num

private lemma measurable_pos : Measurable pos :=
  Measurable.ite measurableSet_Ioi measurable_id measurable_const

private noncomputable def f (x : ℝ) : ℝ := x - Real.log (1 + x)

private lemma measurable_f : Measurable f :=
  measurable_id.sub (Real.measurable_log.comp (measurable_const.add measurable_id))

private lemma expMeasure_Iic (x : ℝ) :
    expMeasure 1 (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-x) else 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
  simp

private lemma expMeasure_Iic_zero : expMeasure 1 (Iic 0) = 0 := by
  rw [expMeasure_Iic]
  simp

private lemma pos_ae_eq_id : pos =ᵐ[expMeasure 1] id := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : ℝ | ¬ pos x = id x} ⊆ Iic 0 := by
    intro x hx
    simp only [Set.mem_ofPred_eq, pos, id_eq] at hx
    simp only [mem_Iic]
    by_contra h
    push Not at h
    rw [if_pos h] at hx
    exact hx rfl
  exact measure_mono_null hsub expMeasure_Iic_zero

private lemma hypoexp_two_Iic (x : ℝ) :
    OMA.S_mo_261580.hypoexp [1, 1] (Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - (1 + x) * Real.exp (-x) else 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hadd : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
  change ((expMeasure 1).prod (expMeasure 1)).map (fun z : ℝ × ℝ => z.1 + z.2) (Iic x) = _
  rw [Measure.map_apply hadd measurableSet_Iic]
  rw [Measure.prod_apply (hadd measurableSet_Iic)]
  have hpre : ∀ u : ℝ, Prod.mk u ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Iic x) = Iic (x - u) := by
    intro u; ext v; simp [le_sub_iff_add_le']
  simp_rw [hpre, expMeasure_Iic]
  have hexp_eq : expMeasure 1 = volume.withDensity (exponentialPDF 1) := by
    rfl
  rw [hexp_eq]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume
    (by unfold exponentialPDF; exact (measurable_exponentialPDFReal 1).ennreal_ofReal)
    (Filter.Eventually.of_forall fun u => by
      unfold exponentialPDF; exact ENNReal.ofReal_lt_top)]
  split_ifs with hx
  · have hsupp : ∀ u : ℝ,
        (exponentialPDF 1 * fun u => ENNReal.ofReal (if 0 ≤ x - u then 1 - Real.exp (-(x - u)) else 0)) u =
        (Icc 0 x).indicator (fun u => ENNReal.ofReal (Real.exp (-u) - Real.exp (-x))) u := by
      intro u
      simp only [Pi.mul_apply]
      by_cases hu : u ∈ Icc 0 x
      · rw [indicator_of_mem hu]
        have hu0 : 0 ≤ u := hu.1
        have hxu : 0 ≤ x - u := sub_nonneg.mpr hu.2
        rw [exponentialPDF_of_nonneg hu0, if_pos hxu, one_mul, one_mul,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        rw [mul_sub, mul_one, ← Real.exp_add]
        have heq : -u + -(x - u) = -x := by ring
        rw [heq]
      · rw [indicator_of_notMem hu]
        simp only [mem_Icc, not_and_or, not_le] at hu
        rcases hu with hu | hu
        · rw [exponentialPDF_of_neg hu, zero_mul]
        · rw [if_neg (by linarith), ENNReal.ofReal_zero, mul_zero]
    simp_rw [hsupp]
    rw [lintegral_indicator measurableSet_Icc]
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hint : Integrable (fun u : ℝ => Real.exp (-u) - Real.exp (-x)) (volume.restrict (Ioc 0 x)) := by
      exact Continuous.integrableOn_Ioc (by fun_prop)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] (fun u : ℝ => Real.exp (-u) - Real.exp (-x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hu.2]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [← intervalIntegral.integral_of_le hx]
    have hderiv : ∀ u ∈ uIcc 0 x,
        HasDerivAt (fun t : ℝ => -Real.exp (-t) - t * Real.exp (-x))
          (Real.exp (-u) - Real.exp (-x)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-u)) u := by
        simpa using (hasDerivAt_neg_exp_mul_exp (r := 1) (x := u))
      have h2 : HasDerivAt (fun t : ℝ => t * Real.exp (-x)) (Real.exp (-x)) u := by
        simpa using (hasDerivAt_id u).mul_const (Real.exp (-x))
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 x)]
    simp only [neg_zero, Real.exp_zero, zero_mul, sub_zero]
    ring
  · have hzero : ∀ u : ℝ,
        (exponentialPDF 1 * fun u => ENNReal.ofReal (if 0 ≤ x - u then 1 - Real.exp (-(x - u)) else 0)) u = 0 := by
      intro u
      simp only [Pi.mul_apply]
      by_cases hu : u < 0
      · rw [exponentialPDF_of_neg hu, zero_mul]
      · rw [if_neg (by linarith), ENNReal.ofReal_zero, mul_zero]
    simp_rw [hzero]
    simp

private lemma hypoexp_two_Iic_zero : OMA.S_mo_261580.hypoexp [1, 1] (Iic 0) = 0 := by
  rw [hypoexp_two_Iic]
  simp

private lemma hypoexp_two_eq_inter_Ioi (S : Set ℝ) :
    OMA.S_mo_261580.hypoexp [1, 1] S = OMA.S_mo_261580.hypoexp [1, 1] (S ∩ Ioi 0) := by
  apply le_antisymm
  · calc OMA.S_mo_261580.hypoexp [1, 1] S
        ≤ OMA.S_mo_261580.hypoexp [1, 1] ((S ∩ Ioi 0) ∪ Iic 0) := by
          apply measure_mono
          intro x hx
          by_cases h0 : 0 < x
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr (le_of_not_gt h0)
      _ ≤ OMA.S_mo_261580.hypoexp [1, 1] (S ∩ Ioi 0) + OMA.S_mo_261580.hypoexp [1, 1] (Iic 0) :=
          measure_union_le _ _
      _ = OMA.S_mo_261580.hypoexp [1, 1] (S ∩ Ioi 0) := by rw [hypoexp_two_Iic_zero, add_zero]
  · exact measure_mono inter_subset_left

private lemma f_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  unfold f
  have hlog : Real.log (1 + x) ≤ (1 + x) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

private lemma strictMonoOn_f : StrictMonoOn f (Ici 0) := by
  intro a ha b hb hab
  unfold f
  simp only [mem_Ici] at ha hb
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hlog : Real.log (1 + b) < (1 + b) - 1 :=
      Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
    simp only [add_zero, Real.log_one, sub_zero]
    linarith
  · have hpos1 : 0 < 1 + a := by linarith
    have hpos2 : 0 < 1 + b := by linarith
    have hdiv : Real.log (1 + b) - Real.log (1 + a) = Real.log ((1 + b) / (1 + a)) := by
      rw [Real.log_div hpos2.ne' hpos1.ne']
    have hle : Real.log ((1 + b) / (1 + a)) ≤ (1 + b) / (1 + a) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
    have hlt : (1 + b) / (1 + a) - 1 < b - a := by
      rw [div_sub_one hpos1.ne']
      have hnum : 1 + b - (1 + a) = b - a := by ring
      rw [hnum, div_lt_iff₀ hpos1]
      nlinarith
    linarith

private lemma f_surj_nonneg {y : ℝ} (hy : 0 ≤ y) : ∃ x ≥ 0, f x = y := by
  have hcont : ContinuousOn f (Icc 0 (2 * y + 1)) := by
    refine continuousOn_id.sub ?_
    refine ContinuousOn.comp Real.continuousOn_log (continuousOn_const.add continuousOn_id) ?_
    intro x hx
    simp only [mem_Icc] at hx
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hfM : y ≤ f (2 * y + 1) := by
    unfold f
    have h1 : 1 + (2 * y + 1) = (y + 1) * 2 := by ring
    rw [h1, Real.log_mul (by linarith) (by norm_num)]
    have h2 : Real.log (y + 1) ≤ (y + 1) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h3 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hmem : y ∈ Icc (f 0) (f (2 * y + 1)) := ⟨by linarith, hfM⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * y + 1) hcont hmem
  exact ⟨x, hx.1, hfx⟩

private lemma map_f_hypoexp_two :
    (OMA.S_mo_261580.hypoexp [1, 1]).map f = expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (OMA.S_mo_261580.hypoexp [1, 1]) := by
    change IsProbabilityMeasure (((expMeasure 1).prod (expMeasure 1)).map (fun z : ℝ × ℝ => z.1 + z.2))
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure ((OMA.S_mo_261580.hypoexp [1, 1]).map f) :=
    Measure.isProbabilityMeasure_map measurable_f.aemeasurable
  apply Measure.eq_of_cdf
  ext y
  rw [← ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (cdf_nonneg _ _)]
  rw [ofReal_cdf, ofReal_cdf]
  rw [Measure.map_apply measurable_f measurableSet_Iic]
  rw [expMeasure_Iic]
  split_ifs with hy
  · obtain ⟨x, hx0, hfx⟩ := f_surj_nonneg hy
    have hinter : (f ⁻¹' Iic y) ∩ Ioi 0 = Iic x ∩ Ioi 0 := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi]
      refine and_congr_left fun ht => ?_
      rw [← hfx]
      exact strictMonoOn_f.le_iff_le (le_of_lt ht) hx0
    rw [hypoexp_two_eq_inter_Ioi, hinter, ← hypoexp_two_eq_inter_Ioi, hypoexp_two_Iic, if_pos hx0]
    congr 2
    have hny : -y = Real.log (1 + x) + (-x) := by
      rw [← hfx]; unfold f; ring
    rw [hny, Real.exp_add, Real.exp_log (by linarith)]
  · rw [hypoexp_two_eq_inter_Ioi]
    have hempty : (f ⁻¹' Iic y) ∩ Ioi 0 = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false,
        not_and]
      intro hft ht
      have := f_nonneg (le_of_lt ht)
      linarith
    rw [hempty, measure_empty, ENNReal.ofReal_zero]

end OMA.Disproof_mo_261580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro h
  open MeasureTheory ProbabilityTheory Set OMA.Disproof_mo_261580 in
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  let X : ℝ × ℝ → ℝ := fun p => pos p.1 + pos p.2
  let Y : ℝ × ℝ → ℝ := fun p => pos p.1
  let X' : ℝ × ℝ → ℝ := fun p => pos p.1 + pos p.2
  let Y' : ℝ × ℝ → ℝ := fun p => f (pos p.1 + pos p.2)
  have hX_meas : Measurable X := (measurable_pos.comp measurable_fst).add (measurable_pos.comp measurable_snd)
  have hY_meas : Measurable Y := measurable_pos.comp measurable_fst
  have hX'_meas : Measurable X' := hX_meas
  have hY'_meas : Measurable Y' := measurable_f.comp hX_meas
  have hae1 : (fun p : ℝ × ℝ => pos p.1) =ᵐ[μ] Prod.fst :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp pos_ae_eq_id
  have hae2 : (fun p : ℝ × ℝ => pos p.2) =ᵐ[μ] Prod.snd :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp pos_ae_eq_id
  have hX_ae : X =ᵐ[μ] (fun p : ℝ × ℝ => p.1 + p.2) := by
    filter_upwards [hae1, hae2] with p h1 h2
    simp only [X, h1, h2]
  have hX_law : μ.map X = OMA.S_mo_261580.hypoexp [1, 1] := by
    rw [Measure.map_congr hX_ae]
    rfl
  have hY_law : μ.map Y = OMA.S_mo_261580.hypoexp [1] := by
    rw [Measure.map_congr hae1]
    change Measure.fst μ = expMeasure 1
    exact Measure.fst_prod
  have hY'_law : μ.map Y' = OMA.S_mo_261580.hypoexp [1] := by
    change μ.map (f ∘ X) = expMeasure 1
    rw [← Measure.map_map measurable_f hX_meas, hX_law, map_f_hypoexp_two]
  have hYX : ∀ p : ℝ × ℝ, Y p < X p := fun p => by
    simp only [X, Y]
    linarith [pos_pos p.2]
  have hY'X' : ∀ p : ℝ × ℝ, Y' p < X' p := fun p => by
    simp only [X', Y', f]
    have hpos : 0 < pos p.1 + pos p.2 := add_pos (pos_pos p.1) (pos_pos p.2)
    have hlog : 0 < Real.log (1 + (pos p.1 + pos p.2)) := Real.log_pos (by linarith)
    linarith
  have h_diff := h [1, 1] [1] (by norm_num) (by norm_num)
    (by simp) (by simp) (ℝ × ℝ) μ X Y X' Y'
    hX_meas hY_meas hX'_meas hY'_meas
    hX_law hY_law hX_law hY'_law hYX hY'X'
  have h_lhs : μ.map (fun p => X p - Y p) = expMeasure 1 := by
    have hsub_eq : (fun p : ℝ × ℝ => X p - Y p) = (fun p => pos p.2) := by
      ext p; simp only [X, Y]; ring
    rw [hsub_eq, Measure.map_congr hae2]
    change Measure.snd μ = expMeasure 1
    exact Measure.snd_prod
  have hlog_meas : Measurable (fun x : ℝ => Real.log (1 + x)) := by fun_prop
  have h_rhs : μ.map (fun p => X' p - Y' p) =
      (OMA.S_mo_261580.hypoexp [1, 1]).map (fun x => Real.log (1 + x)) := by
    have hsub_eq : (fun p : ℝ × ℝ => X' p - Y' p) = (fun x => Real.log (1 + x)) ∘ X := by
      ext p; simp only [X', Y', X, f, Function.comp_apply]; ring
    rw [hsub_eq, ← Measure.map_map hlog_meas hX_meas, hX_law]
  have h_eval := congrArg (fun m : Measure ℝ => m (Iic (1 : ℝ))) h_diff
  rw [h_lhs, h_rhs, expMeasure_Iic, if_pos (by norm_num : (0 : ℝ) ≤ 1)] at h_eval
  rw [Measure.map_apply hlog_meas measurableSet_Iic] at h_eval
  have hinter : ((fun x : ℝ => Real.log (1 + x)) ⁻¹' Iic 1) ∩ Ioi 0 = Iic (Real.exp 1 - 1) ∩ Ioi 0 := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi]
    refine and_congr_left fun hx => ?_
    rw [Real.log_le_iff_le_exp (by linarith)]
    constructor <;> intro hle <;> linarith
  rw [hypoexp_two_eq_inter_Ioi, hinter, ← hypoexp_two_eq_inter_Ioi, hypoexp_two_Iic] at h_eval
  have he1 : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [if_pos he1] at h_eval
  have hsimp : (1 + (Real.exp 1 - 1)) * Real.exp (-(Real.exp 1 - 1)) = Real.exp (2 - Real.exp 1) := by
    have : 1 + (Real.exp 1 - 1) = Real.exp 1 := by ring
    rw [this, ← Real.exp_add]
    congr 1
    ring
  rw [hsimp] at h_eval
  have hnn1 : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hnn2 : 0 ≤ 1 - Real.exp (2 - Real.exp 1) := by
    have : Real.exp (2 - Real.exp 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.exp_one_gt_d9])
    linarith
  rw [ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2] at h_eval
  have hexp_eq : Real.exp (-1) = Real.exp (2 - Real.exp 1) := by linarith
  have harg := Real.exp_injective hexp_eq
  linarith [Real.exp_one_lt_d9]
