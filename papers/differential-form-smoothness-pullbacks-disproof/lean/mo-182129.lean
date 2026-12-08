import OMAStatements.S_mo_182129

namespace MO182129Disproof

open scoped ContDiff Topology

noncomputable section

abbrev Coord := OMA.S_mo_182129.Coord
abbrev Form := OMA.S_mo_182129.Form

/-- The arc-analytic but non-differentiable scalar function `g(x, y) = x^3 / (x^2 + y^2)`. -/
def g (p : Coord 2) : ℝ :=
  (p 0) ^ 3 / ((p 0) ^ 2 + (p 1) ^ 2)

/-- The constant 1-form `dx` on `ℝ²`. -/
def dxForm : Form 2 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2))

/-- The counterexample 1-form `ω(p) = g(p) • dx` on `ℝ²`. -/
def omegaForm (p : Coord 2) : Form 2 1 :=
  g p • dxForm

/-- Pullback of `dxForm` along a linear map `Coord 1 →L[ℝ] Coord 2`, as a continuous linear map. -/
def pullbackDx : (Coord 1 →L[ℝ] Coord 2) →L[ℝ] Form 1 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => dxForm.compContinuousLinearMap L
      map_add' := fun L₁ L₂ => by
        ext v
        change (L₁ + L₂) (v 0) 0 = L₁ (v 0) 0 + L₂ (v 0) 0
        rfl
      map_smul' := fun c L => by
        ext v
        change (c • L) (v 0) 0 = c * L (v 0) 0
        rfl }

/-- Coordinate evaluation `Coord 1 →L[ℝ] ℝ`. -/
def toR : Coord 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)

/-- Embedding `ℝ →L[ℝ] Coord 1` sending `t` to `fun _ => t`. -/
def ofR : ℝ →L[ℝ] Coord 1 :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun _ : Fin 1 => (1 : ℝ))

lemma ofR_toR (p : Coord 1) : ofR (toR p) = p := by
  ext i
  fin_cases i
  simp [ofR, toR]

/-- Key 1D arc-analyticity lemma: for analytic `x, y : ℝ → ℝ`, `x^3 / (x^2 + y^2)` is analytic. -/
lemma analyticAt_g_comp (x y : ℝ → ℝ) (t₀ : ℝ)
    (hx : AnalyticAt ℝ x t₀) (hy : AnalyticAt ℝ y t₀) :
    AnalyticAt ℝ (fun t => (x t) ^ 3 / ((x t) ^ 2 + (y t) ^ 2)) t₀ := by
  by_cases hnz : x t₀ ≠ 0 ∨ y t₀ ≠ 0
  · have hden : (x t₀) ^ 2 + (y t₀) ^ 2 ≠ 0 := by
      rcases hnz with hx0 | hy0 <;> positivity
    exact (hx.pow 3).div ((hx.pow 2).add (hy.pow 2)) hden
  · push Not at hnz
    rcases hnz with ⟨hx0, hy0⟩
    by_cases hxz : ∀ᶠ t in 𝓝 t₀, x t = 0
    · refine (analyticAt_const (v := (0 : ℝ))).congr ?_
      filter_upwards [hxz] with t ht
      simp [ht]
    · by_cases hyz : ∀ᶠ t in 𝓝 t₀, y t = 0
      · refine hx.congr ?_
        filter_upwards [hyz] with t ht
        rw [ht]
        by_cases hxt : x t = 0
        · simp [hxt]
        · field_simp [hxt]
          ring
      · obtain ⟨a, u, hu, hu0, hxu⟩ := hx.exists_eventuallyEq_pow_smul_nonzero_iff.2 hxz
        obtain ⟨b, v, hv, hv0, hyv⟩ := hy.exists_eventuallyEq_pow_smul_nonzero_iff.2 hyz
        have ha : 1 ≤ a := by
          by_contra h
          have ha0 : a = 0 := by omega
          have hself := hxu.self_of_nhds
          simp [ha0, hx0] at hself
          exact hu0 hself.symm
        have hb : 1 ≤ b := by
          by_contra h
          have hb0 : b = 0 := by omega
          have hself := hyv.self_of_nhds
          simp [hb0, hy0] at hself
          exact hv0 hself.symm
        set c := min a b
        have hc_le_a : c ≤ a := min_le_left a b
        have hc_le_b : c ≤ b := min_le_right a b
        have hsub : AnalyticAt ℝ (fun t => t - t₀) t₀ := analyticAt_id.sub analyticAt_const
        let w : ℝ → ℝ := fun t =>
          (t - t₀) ^ (2 * (a - c)) * (u t) ^ 2 + (t - t₀) ^ (2 * (b - c)) * (v t) ^ 2
        have hw : AnalyticAt ℝ w t₀ :=
          ((hsub.pow _).mul (hu.pow 2)).add ((hsub.pow _).mul (hv.pow 2))
        have hw0 : w t₀ ≠ 0 := by
          have hwpos : 0 < w t₀ := by
            dsimp only [w]
            rcases le_total a b with hab | hba
            · have hca : c = a := min_eq_left hab
              have h1 : 2 * (a - c) = 0 := by omega
              rw [h1, pow_zero, one_mul, sub_self]
              have h2 : 0 ≤ (0 : ℝ) ^ (2 * (b - c)) * (v t₀) ^ 2 := by positivity
              have h3 : 0 < (u t₀) ^ 2 := by positivity
              linarith
            · have hcb : c = b := min_eq_right hba
              have h1 : 2 * (b - c) = 0 := by omega
              rw [h1, pow_zero, one_mul, sub_self]
              have h2 : 0 ≤ (0 : ℝ) ^ (2 * (a - c)) * (u t₀) ^ 2 := by positivity
              have h3 : 0 < (v t₀) ^ 2 := by positivity
              linarith
          exact ne_of_gt hwpos
        let q : ℝ → ℝ := fun t => (t - t₀) ^ (3 * a - 2 * c) * (u t) ^ 3 / w t
        have hq : AnalyticAt ℝ q t₀ :=
          ((hsub.pow _).mul (hu.pow 3)).div hw hw0
        refine hq.congr ?_
        filter_upwards [hxu, hyv] with t hxt hyt
        simp only [smul_eq_mul] at hxt hyt
        by_cases htt : t = t₀
        · subst htt
          have hpos : 3 * a - 2 * c ≠ 0 := by omega
          simp [q, hx0, hy0, zero_pow hpos]
        · have hs : t - t₀ ≠ 0 := sub_ne_zero.2 htt
          have hsc : (t - t₀) ^ (2 * c) ≠ 0 := pow_ne_zero _ hs
          rw [hxt, hyt]
          have hnum : ((t - t₀) ^ a * u t) ^ 3 =
              (t - t₀) ^ (2 * c) * ((t - t₀) ^ (3 * a - 2 * c) * (u t) ^ 3) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
            congr 2
            omega
          have hden1 : ((t - t₀) ^ a * u t) ^ 2 =
              (t - t₀) ^ (2 * c) * ((t - t₀) ^ (2 * (a - c)) * (u t) ^ 2) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
            congr 2
            omega
          have hden2 : ((t - t₀) ^ b * v t) ^ 2 =
              (t - t₀) ^ (2 * c) * ((t - t₀) ^ (2 * (b - c)) * (v t) ^ 2) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
            congr 2
            omega
          rw [hnum, hden1, hden2, ← mul_add, mul_div_mul_left _ _ hsc]

/-- Pullback of `omegaForm` along any real-analytic map from dimension `m ≤ 1` is real-analytic. -/
lemma pullback_analytic (m : ℕ) (hm : m ≤ 1) (U : Set (Coord m)) (hU : IsOpen U)
    (f : Coord m → Coord 2) (hf : ContDiffOn ℝ ⊤ f U) :
    ContDiffOn ℝ ⊤
      (fun p => (omegaForm (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) U := by
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · have hzero : (fun p : Coord 0 =>
        (omegaForm (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) = fun _ => 0 := by
      funext p
      ext v
      have hv : v = 0 := by
        ext i j
        exact Fin.elim0 j
      rw [hv]
      simp
    rw [hzero]
    exact contDiffOn_const
  · have hrew : (fun p : Coord 1 =>
        (omegaForm (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) =
        fun p => g (f p) • pullbackDx (fderivWithin ℝ f U p) := by
      funext p
      ext v
      simp [omegaForm, pullbackDx, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [hrew]
    have hg_an : AnalyticOnNhd ℝ (fun p => g (f p)) U := by
      have htop : (⊤ : WithTop ℕ∞) = ω := rfl
      rw [htop, contDiffOn_omega_iff_analyticOn hU.uniqueDiffOn, hU.analyticOn_iff_analyticOnNhd] at hf
      intro p₀ hp₀
      have hfp₀ : AnalyticAt ℝ f p₀ := hf p₀ hp₀
      let γ : ℝ → Coord 2 := fun t => f (ofR t)
      have hcomp : AnalyticAt ℝ γ (toR p₀) := by
        have hfp₀' : AnalyticAt ℝ f (ofR (toR p₀)) := by simpa [ofR_toR] using hfp₀
        exact hfp₀'.comp (ofR.analyticAt (toR p₀))
      have h0 : AnalyticAt ℝ (fun t => γ t 0) (toR p₀) :=
        show AnalyticAt ℝ
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) ∘ γ) (toR p₀) from
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).analyticAt
            (γ (toR p₀))).comp hcomp
      have h1 : AnalyticAt ℝ (fun t => γ t 1) (toR p₀) :=
        show AnalyticAt ℝ
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) ∘ γ) (toR p₀) from
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).analyticAt
            (γ (toR p₀))).comp hcomp
      have h1d : AnalyticAt ℝ (fun t => g (γ t)) (toR p₀) :=
        analyticAt_g_comp _ _ (toR p₀) h0 h1
      have hcomp2 : AnalyticAt ℝ (fun p => g (f (ofR (toR p)))) p₀ :=
        h1d.comp (toR.analyticAt p₀)
      have heq : (fun p => g (f (ofR (toR p)))) = (fun p => g (f p)) := by
        funext p
        rw [ofR_toR]
      rwa [heq] at hcomp2
    have hg_cd : ContDiffOn ℝ ⊤ (fun p => g (f p)) U :=
      hg_an.contDiffOn hU.uniqueDiffOn
    have hfderiv_cd : ContDiffOn ℝ ⊤ (fderivWithin ℝ f U) U :=
      hf.fderivWithin hU.uniqueDiffOn (by simp)
    have hpull_cd : ContDiffOn ℝ ⊤ (fun p => pullbackDx (fderivWithin ℝ f U p)) U :=
      pullbackDx.contDiff.comp_contDiffOn hfderiv_cd
    exact hg_cd.smul hpull_cd

/-- `omegaForm` is not `ContDiffOn ℝ ⊤` on `Set.univ` because `g` is not differentiable at `0`. -/
lemma not_contDiffOn_omegaForm : ¬ ContDiffOn ℝ ⊤ omegaForm Set.univ := by
  intro hcd
  have hdiff_omega : DifferentiableAt ℝ omegaForm 0 := by
    have hdiffOn : DifferentiableOn ℝ omegaForm Set.univ := hcd.differentiableOn (by simp)
    exact (hdiffOn 0 trivial).differentiableAt (Filter.univ_mem)
  let e0 : Coord 2 := ![1, 0]
  let e1 : Coord 2 := ![0, 1]
  let evalE0 : Form 2 1 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun α => α (fun _ => e0)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ‖e0‖
      (fun α => by
        have hle := α.le_opNorm (fun _ : Fin 1 => e0)
        simpa [mul_comm] using hle)
  have hgeval : (fun p => evalE0 (omegaForm p)) = g := by
    funext p
    change g p * e0 0 = g p
    simp [e0]
  have hdiff_g : DifferentiableAt ℝ g 0 := by
    rw [← hgeval]
    exact evalE0.differentiableAt.comp 0 hdiff_omega
  have hD : HasFDerivAt g (fderiv ℝ g 0) 0 := hdiff_g.hasFDerivAt
  have hdir : ∀ (v : Coord 2), HasDerivAt (fun t : ℝ => g (t • v)) (fderiv ℝ g 0 v) 0 := by
    intro v
    have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hD' : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • v) := by
      rwa [zero_smul]
    exact hD'.comp_hasDerivAt 0 hline
  have hDe0 : fderiv ℝ g 0 e0 = 1 := by
    have h1 := hdir e0
    have h2 : (fun t : ℝ => g (t • e0)) = fun t => t := by
      funext t
      simp only [g, Pi.smul_apply, smul_eq_mul, e0, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht]
    rw [h2] at h1
    exact h1.unique (hasDerivAt_id 0)
  have hDe1 : fderiv ℝ g 0 e1 = 0 := by
    have h1 := hdir e1
    have h2 : (fun t : ℝ => g (t • e1)) = fun _ => 0 := by
      funext t
      simp [g, e1]
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const 0 0)
  have hDe01 : fderiv ℝ g 0 (e0 + e1) = 1 / 2 := by
    have h1 := hdir (e0 + e1)
    have h2 : (fun t : ℝ => g (t • (e0 + e1))) = fun t => t / 2 := by
      funext t
      have h0 : (t • (e0 + e1)) 0 = t := by simp [e0, e1]
      have h1' : (t • (e0 + e1)) 1 = t := by simp [e0, e1]
      simp only [g, h0, h1']
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht]
        ring
    rw [h2] at h1
    have h3 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    exact h1.unique h3
  have hsum : fderiv ℝ g 0 (e0 + e1) = fderiv ℝ g 0 e0 + fderiv ℝ g 0 e1 :=
    map_add (fderiv ℝ g 0) e0 e1
  linarith

end

end MO182129Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182129.main) := by
  intro h
  have hcd := h 2 1 (le_refl 1) Set.univ isOpen_univ MO182129Disproof.omegaForm
    (fun m hm U hU f hf _ => MO182129Disproof.pullback_analytic m hm U hU f hf)
  exact MO182129Disproof.not_contDiffOn_omegaForm hcd
