import OMAStatements.S_mo_467022

open MeasureTheory ProbabilityTheory Metric Set Polynomial MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace OMA_mo_467022_proof

/-- 1D polynomial anti-concentration on `[0, R]` via Lagrange interpolation at `D + 1`
well-separated points chosen by the intermediate value theorem on the cumulative measure. -/
lemma poly_sublevel_measure_le {D : ℕ} (hD : 1 ≤ D) (Q : Polynomial ℝ)
    (hdeg : Q.natDegree ≤ D) (hQ0 : 1 ≤ |Q.eval 0|)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ((volume {t ∈ Icc (0 : ℝ) R | |Q.eval t| ≤ η}).toReal) ^ D ≤
      (D + 1 : ℝ) * ((2 * (D : ℝ) + 1) * R) ^ D * η := by
  set S : Set ℝ := {t ∈ Icc (0 : ℝ) R | |Q.eval t| ≤ η}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_abs.comp Q.continuous) continuous_const)
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hS_sub : S ⊆ Icc 0 R := fun _ ht => ht.1
  have hS_lt_top : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS_sub)
  set L : ℝ := (volume S).toReal
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  by_cases hL0 : L = 0
  · rw [hL0, zero_pow (by omega : D ≠ 0)]
    positivity
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
  -- Cumulative measure function f(x) = volume (S ∩ Icc 0 x)
  let f : ℝ → ℝ := fun x => (volume (S ∩ Icc 0 x)).toReal
  have hf_lt : ∀ x, volume (S ∩ Icc 0 x) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hS_lt_top (measure_mono inter_subset_left)
  have hf_diff : ∀ x y, 0 ≤ x → x ≤ y →
      f y - f x = (volume (S ∩ Ioc x y)).toReal := by
    intro x y hx hxy
    have hEq : S ∩ Icc 0 y = (S ∩ Icc 0 x) ∪ (S ∩ Ioc x y) := by
      ext z
      simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨hzS, hz0, hzy⟩
        by_cases hzx : z ≤ x
        · exact Or.inl ⟨hzS, hz0, hzx⟩
        · exact Or.inr ⟨hzS, lt_of_not_ge hzx, hzy⟩
      · rintro (⟨hzS, hz0, hzx⟩ | ⟨hzS, hxz, hzy⟩)
        · exact ⟨hzS, hz0, hzx.trans hxy⟩
        · exact ⟨hzS, hx.trans hxz.le, hzy⟩
    have hDisj : Disjoint (S ∩ Icc 0 x) (S ∩ Ioc x y) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      linarith [h1.2.2, h2.2.1]
    have hMeas2 : MeasurableSet (S ∩ Ioc x y) := hS_meas.inter measurableSet_Ioc
    have hAdd : volume (S ∩ Icc 0 y) = volume (S ∩ Icc 0 x) + volume (S ∩ Ioc x y) := by
      rw [hEq, measure_union hDisj hMeas2]
    have hlt2 : volume (S ∩ Ioc x y) ≠ ⊤ :=
      ne_top_of_le_ne_top hS_lt_top (measure_mono inter_subset_left)
    have hAddR : f y = f x + (volume (S ∩ Ioc x y)).toReal := by
      dsimp only [f]
      rw [hAdd, ENNReal.toReal_add (hf_lt x) hlt2]
    linarith
  have hf_lip : ∀ x y, 0 ≤ x → x ≤ y → f y - f x ≤ y - x := by
    intro x y hx hxy
    rw [hf_diff x y hx hxy]
    have hle : volume (S ∩ Ioc x y) ≤ volume (Ioc x y) := measure_mono inter_subset_right
    have hto : (volume (S ∩ Ioc x y)).toReal ≤ (volume (Ioc x y)).toReal :=
      ENNReal.toReal_mono measure_Ioc_lt_top.ne hle
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at hto
    exact hto
  have hf_mono : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y := by
    intro x y hx hxy
    have := hf_diff x y hx hxy
    have : 0 ≤ (volume (S ∩ Ioc x y)).toReal := ENNReal.toReal_nonneg
    linarith
  have hf_cont : ContinuousOn f (Icc 0 R) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with h | h
    · have h1 := hf_mono x y hx.1 h
      have h2 := hf_lip x y hx.1 h
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      rw [abs_lt] at hxy
      linarith
    · have h1 := hf_mono y x hy.1 h
      have h2 := hf_lip y x hy.1 h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
      rw [abs_lt] at hxy
      linarith
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have hsub : S ∩ Icc 0 0 ⊆ ({0} : Set ℝ) := by
      intro z hz
      simp only [mem_inter_iff, mem_Icc, mem_singleton_iff] at hz ⊢
      linarith [hz.2.1, hz.2.2]
    have h0 : volume (S ∩ Icc 0 0) = 0 :=
      measure_mono_null hsub (by simp)
    rw [h0]
    simp
  have hfR : f R = L := by
    dsimp only [f, L]
    rw [inter_eq_left.mpr hS_sub]
  -- Pick x_k, y_k and t_k ∈ S ∩ Ioc x_k y_k for each k : Fin (D + 1)
  have h2D1_pos : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  have hex : ∀ k : Fin (D + 1), ∃ x y t : ℝ,
      x ∈ Icc 0 R ∧ y ∈ Icc 0 R ∧
      f x = (2 * (k : ℝ)) / (2 * (D : ℝ) + 1) * L ∧
      f y = (2 * (k : ℝ) + 1) / (2 * (D : ℝ) + 1) * L ∧
      t ∈ S ∧ x < t ∧ t ≤ y := by
    intro k
    have hk_le : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have ha_mem : (2 * (k : ℝ)) / (2 * (D : ℝ) + 1) * L ∈ Icc (f 0) (f R) := by
      rw [hf0, hfR]
      refine ⟨by positivity, ?_⟩
      have h1 : (2 * (k : ℝ)) / (2 * (D : ℝ) + 1) ≤ 1 := by
        rw [div_le_one h2D1_pos]; linarith
      nlinarith
    have hb_mem : (2 * (k : ℝ) + 1) / (2 * (D : ℝ) + 1) * L ∈ Icc (f 0) (f R) := by
      rw [hf0, hfR]
      refine ⟨by positivity, ?_⟩
      have h1 : (2 * (k : ℝ) + 1) / (2 * (D : ℝ) + 1) ≤ 1 := by
        rw [div_le_one h2D1_pos]; linarith
      nlinarith
    obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hR.le hf_cont ha_mem
    obtain ⟨y, hy_mem, hfy⟩ := intermediate_value_Icc hR.le hf_cont hb_mem
    have hlt_f : f x < f y := by
      rw [hfx, hfy]
      have h1 : (2 * (k : ℝ)) / (2 * (D : ℝ) + 1) < (2 * (k : ℝ) + 1) / (2 * (D : ℝ) + 1) := by
        apply div_lt_div_of_pos_right _ h2D1_pos; linarith
      exact mul_lt_mul_of_pos_right h1 hL_pos
    have hxy : x < y := by
      by_contra h
      push Not at h
      linarith [hf_mono y x hy_mem.1 h]
    have hpos_meas : 0 < (volume (S ∩ Ioc x y)).toReal := by
      rw [← hf_diff x y hx_mem.1 hxy.le]
      linarith
    have hne : (S ∩ Ioc x y).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hpos_meas
      simp at hpos_meas
    obtain ⟨t, htS, hxt, hty⟩ := hne
    exact ⟨x, y, t, hx_mem, hy_mem, hfx, hfy, htS, hxt, hty⟩
  choose x y t hx_mem hy_mem hfx hfy htS hxt hty using hex
  -- Separation bound: |t i - t j| ≥ L / (2D + 1) for i ≠ j
  have hsep_lt : ∀ i j : Fin (D + 1), i < j → L / (2 * (D : ℝ) + 1) ≤ t j - t i := by
    intro i j hij
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hgap : L / (2 * (D : ℝ) + 1) ≤ f (x j) - f (y i) := by
      rw [hfx j, hfy i]
      have hnum : 1 ≤ 2 * (j : ℝ) - (2 * (i : ℝ) + 1) := by linarith
      have h1 : 1 / (2 * (D : ℝ) + 1) ≤ (2 * (j : ℝ) - (2 * (i : ℝ) + 1)) / (2 * (D : ℝ) + 1) :=
        div_le_div_of_nonneg_right hnum h2D1_pos.le
      calc L / (2 * (D : ℝ) + 1) = 1 / (2 * (D : ℝ) + 1) * L := by ring
        _ ≤ (2 * (j : ℝ) - (2 * (i : ℝ) + 1)) / (2 * (D : ℝ) + 1) * L :=
            mul_le_mul_of_nonneg_right h1 hL_pos.le
        _ = (2 * (j : ℝ)) / (2 * (D : ℝ) + 1) * L -
            (2 * (i : ℝ) + 1) / (2 * (D : ℝ) + 1) * L := by ring
    have hyx : y i ≤ x j := by
      by_contra h
      push Not at h
      have := hf_mono (x j) (y i) (hx_mem j).1 h.le
      have : 0 < L / (2 * (D : ℝ) + 1) := div_pos hL_pos h2D1_pos
      linarith
    have hlip := hf_lip (y i) (x j) (hy_mem i).1 hyx
    linarith [hty i, hxt j]
  have hsep : ∀ i j : Fin (D + 1), i ≠ j → L / (2 * (D : ℝ) + 1) ≤ |t i - t j| := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hsep_lt i j h, div_pos hL_pos h2D1_pos])]
      exact hsep_lt i j h
    · rw [abs_of_nonneg (by linarith [hsep_lt j i h, div_pos hL_pos h2D1_pos])]
      exact hsep_lt j i h
  have ht_inj : Function.Injective t := by
    intro i j hij
    by_contra hne
    have h1 := hsep i j hne
    rw [hij, sub_self, abs_zero] at h1
    linarith [div_pos hL_pos h2D1_pos]
  -- Construct Lagrange interpolant H of Q at t_0, ..., t_D
  let lag : Fin (D + 1) → Polynomial ℝ := fun k =>
    ∏ j ∈ Finset.univ.erase k,
      (Polynomial.C ((t k - t j)⁻¹) * (Polynomial.X - Polynomial.C (t j)))
  let H : Polynomial ℝ := ∑ k : Fin (D + 1), Polynomial.C (Q.eval (t k)) * lag k
  have hlag_deg : ∀ k : Fin (D + 1), (lag k).natDegree ≤ D := by
    intro k
    have h1 : (lag k).natDegree ≤
        ∑ j ∈ Finset.univ.erase k,
          (Polynomial.C ((t k - t j)⁻¹) * (Polynomial.X - Polynomial.C (t j))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∀ j ∈ Finset.univ.erase k,
        (Polynomial.C ((t k - t j)⁻¹) * (Polynomial.X - Polynomial.C (t j))).natDegree ≤ 1 := by
      intro j _
      calc (Polynomial.C ((t k - t j)⁻¹) * (Polynomial.X - Polynomial.C (t j))).natDegree
          ≤ (Polynomial.C ((t k - t j)⁻¹)).natDegree +
              (Polynomial.X - Polynomial.C (t j)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by
            gcongr
            · simp
            · exact Polynomial.natDegree_X_sub_C_le _
        _ = 1 := by ring
    calc (lag k).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase k, 1 := h1.trans (Finset.sum_le_sum h2)
      _ = (Finset.univ.erase k).card := by simp
      _ = D := by simp
  have hH_deg : H.natDegree ≤ D := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
    calc (Polynomial.C (Q.eval (t k)) * lag k).natDegree
        ≤ (Polynomial.C (Q.eval (t k))).natDegree + (lag k).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + D := by simp [hlag_deg k]
      _ = D := by ring
  have hH_eval : ∀ m : Fin (D + 1), H.eval (t m) = Q.eval (t m) := by
    intro m
    simp only [H, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single m]
    · suffices (lag m).eval (t m) = 1 by rw [this, mul_one]
      simp only [lag, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      apply Finset.prod_eq_one
      intro j hj
      have hne : m ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hsub : t m - t j ≠ 0 := by
        intro h0
        exact hne (ht_inj (sub_eq_zero.mp h0))
      exact inv_mul_cancel₀ hsub
    · intro k _ hkm
      suffices (lag k).eval (t m) = 0 by rw [this, mul_zero]
      simp only [lag, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ m⟩)
      simp
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hQH : Q = H := by
    by_contra hne
    have hsub_ne : Q - H ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (Q - H).natDegree ≤ D :=
      (Polynomial.natDegree_sub_le Q H).trans (max_le hdeg hH_deg)
    have hroots : Finset.univ.image t ⊆ (Q - H).roots.toFinset := by
      intro z hz
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, hH_eval m, sub_self]
    have hcard1 : (Finset.univ.image t).card = D + 1 := by
      rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.image t).card ≤ D := by
      calc (Finset.univ.image t).card
          ≤ (Q - H).roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ (Q - H).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Q - H).natDegree := Polynomial.card_roots' _
        _ ≤ D := hsub_deg
    omega
  -- Evaluate Q = H at 0 and bound
  have hLdiv_pos : 0 < L / (2 * (D : ℝ) + 1) := div_pos hL_pos h2D1_pos
  have hbound : 1 ≤ (D + 1 : ℝ) * η * (((2 * (D : ℝ) + 1) * R) / L) ^ D := by
    calc (1 : ℝ)
        ≤ |Q.eval 0| := hQ0
      _ = |H.eval 0| := by rw [hQH]
      _ = |∑ k : Fin (D + 1), Q.eval (t k) * (lag k).eval 0| := by
          simp [H, Polynomial.eval_finsetSum]
      _ ≤ ∑ k : Fin (D + 1), |Q.eval (t k) * (lag k).eval 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (D + 1), η * (((2 * (D : ℝ) + 1) * R) / L) ^ D := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          have hQk : |Q.eval (t k)| ≤ η := (htS k).2
          have hlag0 : |(lag k).eval 0| ≤ (((2 * (D : ℝ) + 1) * R) / L) ^ D := by
            simp only [lag, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_C, Polynomial.eval_X, zero_sub]
            rw [Finset.abs_prod]
            have hterm : ∀ j ∈ Finset.univ.erase k,
                |(t k - t j)⁻¹ * -(t j)| ≤ ((2 * (D : ℝ) + 1) * R) / L := by
              intro j hj
              have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
              rw [abs_mul, abs_inv, abs_neg]
              have h1 : |t j| ≤ R := by
                rw [abs_of_nonneg (htS j).1.1]; exact (htS j).1.2
              have h2 : |t k - t j|⁻¹ ≤ (L / (2 * (D : ℝ) + 1))⁻¹ :=
                inv_anti₀ hLdiv_pos (hsep k j hkj)
              calc |t k - t j|⁻¹ * |t j|
                  ≤ (L / (2 * (D : ℝ) + 1))⁻¹ * R :=
                    mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
                _ = ((2 * (D : ℝ) + 1) * R) / L := by field_simp
            calc ∏ j ∈ Finset.univ.erase k, |(t k - t j)⁻¹ * -(t j)|
                ≤ ∏ _j ∈ Finset.univ.erase k, (((2 * (D : ℝ) + 1) * R) / L) :=
                  Finset.prod_le_prod (fun _ _ => abs_nonneg _) hterm
              _ = (((2 * (D : ℝ) + 1) * R) / L) ^ (Finset.univ.erase k).card := by
                  rw [Finset.prod_const]
              _ = (((2 * (D : ℝ) + 1) * R) / L) ^ D := by simp
          exact mul_le_mul hQk hlag0 (abs_nonneg _) hη.le
      _ = (D + 1 : ℝ) * η * (((2 * (D : ℝ) + 1) * R) / L) ^ D := by
          simp [mul_assoc]
  rw [div_pow] at hbound
  have hLD_pos : 0 < L ^ D := pow_pos hL_pos D
  have hmul := mul_le_mul_of_nonneg_right hbound hLD_pos.le
  rw [one_mul] at hmul
  have hcancel : (D + 1 : ℝ) * η * (((2 * (D : ℝ) + 1) * R) ^ D / L ^ D) * L ^ D =
      (D + 1 : ℝ) * ((2 * (D : ℝ) + 1) * R) ^ D * η := by
    field_simp
  linarith

/-- Univariate rational-parameterization numerator polynomial for `P` along the circle
`t ↦ ((1 - t²)/(1 + t²)) u + (2t/(1 + t²)) v`. -/
noncomputable def circlePoly {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : Polynomial ℝ :=
  ∑ m ∈ P.support,
    Polynomial.C (P.coeff m) *
      (1 + Polynomial.X ^ 2) ^ (d - ∑ i : Fin n, m i) *
      ∏ i : Fin n,
        (Polynomial.C (u i) * (1 - Polynomial.X ^ 2) +
          Polynomial.C (v i) * (2 * Polynomial.X)) ^ (m i)

lemma circlePoly_natDegree_le {n : ℕ} {d : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) (u v : EuclideanSpace ℝ (Fin n)) :
    (circlePoly d P u v).natDegree ≤ 2 * d := by
  unfold circlePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  have hm_le : ∑ i : Fin n, m i ≤ d := by
    have h1 : m.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    exact h1.trans hdeg
  have hdeg1 : ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (d - ∑ i, m i)).natDegree ≤
      2 * (d - ∑ i, m i) := by
    calc ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (d - ∑ i, m i)).natDegree
        ≤ (d - ∑ i, m i) * (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ (d - ∑ i, m i) * 2 := by
          gcongr
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simp
      _ = 2 * (d - ∑ i, m i) := mul_comm _ _
  let fac : Fin n → Polynomial ℝ := fun i =>
    (Polynomial.C (u i) * (1 - Polynomial.X ^ 2) +
      Polynomial.C (v i) * (2 * Polynomial.X)) ^ (m i)
  have hdeg_fac : ∀ i : Fin n, (fac i).natDegree ≤ 2 * m i := by
    intro i
    have hlin : (Polynomial.C (u i) * (1 - Polynomial.X ^ 2) +
        Polynomial.C (v i) * (2 * Polynomial.X)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · calc (Polynomial.C (u i) * (1 - Polynomial.X ^ 2)).natDegree
            ≤ (Polynomial.C (u i)).natDegree + (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 2 := by
              gcongr
              · simp
              · refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp
          _ = 2 := by ring
      · calc (Polynomial.C (v i) * (2 * Polynomial.X)).natDegree
            ≤ (Polynomial.C (v i)).natDegree + (2 * Polynomial.X).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (0 + 1) := by
              gcongr
              · simp
              · calc (2 * Polynomial.X : Polynomial ℝ).natDegree
                    ≤ (2 : Polynomial ℝ).natDegree + Polynomial.X.natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 0 + 1 := by simp
          _ ≤ 2 := by omega
    calc (fac i).natDegree
        ≤ m i * (Polynomial.C (u i) * (1 - Polynomial.X ^ 2) +
          Polynomial.C (v i) * (2 * Polynomial.X)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m i * 2 := by gcongr
      _ = 2 * m i := mul_comm _ _
  have hdeg2 : (∏ i : Fin n, fac i).natDegree ≤ 2 * ∑ i : Fin n, m i := by
    calc (∏ i : Fin n, fac i).natDegree
        ≤ ∑ i : Fin n, (fac i).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i : Fin n, 2 * m i := Finset.sum_le_sum (fun i _ => hdeg_fac i)
      _ = 2 * ∑ i : Fin n, m i := (Finset.mul_sum _ _ _).symm
  calc (Polynomial.C (P.coeff m) * (1 + Polynomial.X ^ 2) ^ (d - ∑ i, m i) *
        ∏ i : Fin n, fac i).natDegree
      ≤ (Polynomial.C (P.coeff m) * (1 + Polynomial.X ^ 2) ^ (d - ∑ i, m i)).natDegree +
          (∏ i : Fin n, fac i).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
          ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (d - ∑ i, m i)).natDegree) +
          (2 * ∑ i, m i) := by
        gcongr
        exact Polynomial.natDegree_mul_le
    _ ≤ (0 + 2 * (d - ∑ i, m i)) + 2 * ∑ i, m i := by
        simp only [Polynomial.natDegree_C]
        gcongr
    _ = 2 * d := by omega

lemma circlePoly_eval {n : ℕ} {d : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) (u v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (circlePoly d P u v).eval t =
      (1 + t ^ 2) ^ d *
        MvPolynomial.eval (fun i => ((1 - t ^ 2) / (1 + t ^ 2)) * u i +
          ((2 * t) / (1 + t ^ 2)) * v i) P := by
  have h1t : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  rw [MvPolynomial.eval_eq', Finset.mul_sum]
  simp only [circlePoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_ofNat]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm_le : ∑ i : Fin n, m i ≤ d := by
    have h1 : m.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    exact h1.trans hdeg
  have hpow : (1 + t ^ 2 : ℝ) ^ d =
      (1 + t ^ 2 : ℝ) ^ (d - ∑ i : Fin n, m i) * ∏ i : Fin n, (1 + t ^ 2 : ℝ) ^ (m i) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hm_le]
  rw [hpow]
  have hprod : (∏ i : Fin n, (1 + t ^ 2 : ℝ) ^ (m i)) *
      (∏ i : Fin n, (((1 - t ^ 2) / (1 + t ^ 2)) * u i + ((2 * t) / (1 + t ^ 2)) * v i) ^ (m i)) =
      ∏ i : Fin n, (u i * (1 - t ^ 2) + v i * (2 * t)) ^ (m i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← mul_pow]
    congr 1
    field_simp
  calc P.coeff m * (1 + t ^ 2) ^ (d - ∑ i, m i) *
        ∏ i, (u i * (1 - t ^ 2) + v i * (2 * t)) ^ (m i)
      = P.coeff m * (1 + t ^ 2) ^ (d - ∑ i, m i) *
        ((∏ i, (1 + t ^ 2) ^ (m i)) *
          ∏ i, (((1 - t ^ 2) / (1 + t ^ 2)) * u i + ((2 * t) / (1 + t ^ 2)) * v i) ^ (m i)) := by
          rw [hprod]
    _ = (1 + t ^ 2) ^ (d - ∑ i, m i) * (∏ i, (1 + t ^ 2) ^ (m i)) *
        (P.coeff m * ∏ i, (((1 - t ^ 2) / (1 + t ^ 2)) * u i +
          ((2 * t) / (1 + t ^ 2)) * v i) ^ (m i)) := by ring

lemma circlePoly_eval_zero {n : ℕ} {d : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) (u v : EuclideanSpace ℝ (Fin n)) :
    (circlePoly d P u v).eval 0 = MvPolynomial.eval (fun i => u i) P := by
  rw [circlePoly_eval P hdeg u v 0]
  simp

/-- Existence of an involutive linear isometry equivalence sending `e₀` to `u₀` for unit vectors. -/
lemma exists_involutive_isometry {n : ℕ} (e₀ u₀ : EuclideanSpace ℝ (Fin n))
    (he₀ : ‖e₀‖ = 1) (hu₀ : ‖u₀‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U e₀ = u₀ ∧ (∀ x, U (U x) = x) := by
  by_cases h : u₀ = e₀
  · refine ⟨LinearIsometryEquiv.refl ℝ _, by simp [h], fun x => rfl⟩
  set w : EuclideanSpace ℝ (Fin n) := u₀ - e₀
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
  have hwnorm_pos : 0 < ‖w‖ ^ 2 := by positivity
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.id - ((2 / ‖w‖ ^ 2 : ℝ) • ((innerSL ℝ w).toLinearMap)).smulRight w
  have hf_apply : ∀ x, f x = x - ((2 * inner ℝ w x) / ‖w‖ ^ 2) • w := by
    intro x
    simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
    congr 1
    ring
  have hf_inv : Function.Involutive f := by
    intro x
    rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hwnz : ‖w‖ ^ 2 ≠ 0 := hwnorm_pos.ne'
    have hcoeff : 2 * (inner ℝ w x - 2 * inner ℝ w x / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * inner ℝ w x / ‖w‖ ^ 2) := by
      field_simp
      ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm]
      have hwnz : ‖w‖ ^ 2 ≠ 0 := hwnorm_pos.ne'
      field_simp
      ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let e := LinearEquiv.ofInvolutive f hf_inv
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv := e
      norm_map' := hf_norm }
  refine ⟨U, ?_, fun x => hf_inv x⟩
  change f e₀ = u₀
  rw [hf_apply]
  have hwnorm_eq : ‖w‖ ^ 2 = 2 - 2 * inner ℝ u₀ e₀ := by
    simp only [w, norm_sub_sq_real, hu₀, he₀]
    ring
  have hinner : inner ℝ w e₀ = inner ℝ u₀ e₀ - 1 := by
    simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, he₀]
    ring
  have hwnz : ‖w‖ ^ 2 ≠ 0 := hwnorm_pos.ne'
  have hc : 2 * inner ℝ w e₀ / ‖w‖ ^ 2 = -1 := by
    rw [hinner, hwnorm_eq]
    rw [div_eq_iff (by rw [← hwnorm_eq]; exact hwnz)]
    ring
  rw [hc, neg_one_smul, sub_neg_eq_add]
  simp [w]

/-- Involutive linear isometry equivalences preserve Lebesgue volume. -/
lemma involutive_isometry_measurePreserving {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hinv : ∀ x, U (U x) = x) (s : Set (EuclideanSpace ℝ (Fin n))) :
    volume (U '' s) = volume s := by
  have hcomp : U.toLinearMap.comp U.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact hinv x
  have hdet_sq : (LinearMap.det U.toLinearMap) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |LinearMap.det U.toLinearMap| = 1 := by
    have h1 : |LinearMap.det U.toLinearMap| ^ 2 = 1 := by rw [sq_abs]; exact hdet_sq
    nlinarith [abs_nonneg (LinearMap.det U.toLinearMap)]
  have h := Measure.addHaar_image_linearMap (volume : Measure (EuclideanSpace ℝ (Fin n)))
    U.toLinearMap s
  change volume (U.toLinearMap '' s) = volume s
  rw [h, habs, ENNReal.ofReal_one, one_mul]

/-- `unifSphere n` is a probability measure for `n ≥ 1`. -/
lemma isProbabilityMeasure_unifSphere {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (OMA.S_mo_467022.unifSphere n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, by omega⟩) h
    simp at this
  have hne0 : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≠ 0 := by
    intro h
    exact (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere_ne_zero
      (Measure.measure_univ_eq_zero.mp h)
  have hnetop : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≠ ⊤ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  refine ⟨?_⟩
  simp only [OMA.S_mo_467022.unifSphere, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Continuity of `evalS P`. -/
lemma continuous_evalS {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (OMA.S_mo_467022.evalS P) := by
  unfold OMA.S_mo_467022.evalS
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      MvPolynomial.eval (fun i => x i) P) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) P) =
        (fun f : Fin n → ℝ => MvPolynomial.eval f P) ∘ (fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) from rfl]
    exact (MvPolynomial.continuous_eval P).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))
  exact h1.comp continuous_subtype_val

/-- From `variance (evalS P) (unifSphere n) = 1`, deduce existence of `u₀ ∈ sphere 0 1`
with `|evalS P u₀| ≥ 1`. -/
lemma exists_sphere_abs_ge_one {n : ℕ} (hn : 1 ≤ n) (P : MvPolynomial (Fin n) ℝ)
    (hvar : variance (OMA.S_mo_467022.evalS P) (OMA.S_mo_467022.unifSphere n) = 1) :
    ∃ u₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 1 ≤ |OMA.S_mo_467022.evalS P u₀| := by
  have : IsProbabilityMeasure (OMA.S_mo_467022.unifSphere n) :=
    isProbabilityMeasure_unifSphere hn
  have hcont := continuous_evalS P
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hmem : MemLp (OMA.S_mo_467022.evalS P) 2 (OMA.S_mo_467022.unifSphere n) :=
    MemLp.of_bound hcont.aestronglyMeasurable B (Filter.Eventually.of_forall (fun x => hB x (Set.mem_univ x)))
  have hvar_eq : variance (OMA.S_mo_467022.evalS P) (OMA.S_mo_467022.unifSphere n) =
      (∫ x, (OMA.S_mo_467022.evalS P x) ^ 2 ∂(OMA.S_mo_467022.unifSphere n)) -
        (∫ x, OMA.S_mo_467022.evalS P x ∂(OMA.S_mo_467022.unifSphere n)) ^ 2 :=
    variance_eq_sub hmem
  have hint_ge : 1 ≤ ∫ x, (OMA.S_mo_467022.evalS P x) ^ 2 ∂(OMA.S_mo_467022.unifSphere n) := by
    have hsq_nonneg : 0 ≤ (∫ x, OMA.S_mo_467022.evalS P x ∂(OMA.S_mo_467022.unifSphere n)) ^ 2 :=
      sq_nonneg _
    linarith
  by_contra hall
  push Not at hall
  have hne : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).Nonempty := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩, Set.mem_univ _⟩
    simp
  obtain ⟨u₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne (continuous_abs.comp hcont).continuousOn
  set M := |OMA.S_mo_467022.evalS P u₀|
  have hM_lt : M < 1 := hall u₀
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hle_M2 : ∀ x, (OMA.S_mo_467022.evalS P x) ^ 2 ≤ M ^ 2 := by
    intro x
    have hx : |OMA.S_mo_467022.evalS P x| ≤ M := hmax (Set.mem_univ x)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hint_le : ∫ x, (OMA.S_mo_467022.evalS P x) ^ 2 ∂(OMA.S_mo_467022.unifSphere n) ≤ M ^ 2 := by
    calc ∫ x, (OMA.S_mo_467022.evalS P x) ^ 2 ∂(OMA.S_mo_467022.unifSphere n)
        ≤ ∫ _x, M ^ 2 ∂(OMA.S_mo_467022.unifSphere n) := by
          refine integral_mono ?_ (integrable_const _) hle_M2
          exact (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      _ = M ^ 2 := by simp
  nlinarith

/-- Algebraic identities for the 1D stereographic substitution `t = (s - y₀) / r`. -/
lemma stereographic_identities {s y₀ r : ℝ} (hr : 0 < r) (hs_sq : s ^ 2 = y₀ ^ 2 + r ^ 2)
    (hs_sub : 0 < s - y₀) :
    let t := (s - y₀) / r
    r * (1 - t ^ 2) / (2 * t) = y₀ ∧ s = r * (1 + t ^ 2) / (2 * t) := by
  intro t
  have hr_ne : r ≠ 0 := hr.ne'
  have hsub_ne : s - y₀ ≠ 0 := hs_sub.ne'
  have hr2 : r ^ 2 = s ^ 2 - y₀ ^ 2 := by linarith
  constructor
  · dsimp only [t]
    have h1 : 2 * ((s - y₀) / r) ≠ 0 := by positivity
    rw [div_eq_iff h1]
    have h2 : r * (1 - ((s - y₀) / r) ^ 2) = (r ^ 2 - (s - y₀) ^ 2) / r := by field_simp
    rw [h2, hr2]
    field_simp
    ring
  · dsimp only [t]
    have h1 : 2 * ((s - y₀) / r) ≠ 0 := by positivity
    rw [eq_div_iff h1]
    have h2 : r * (1 + ((s - y₀) / r) ^ 2) = (r ^ 2 + (s - y₀) ^ 2) / r := by field_simp
    rw [h2, hr2]
    field_simp
    ring

/-- Measure bound on the image of the sublevel set `T ⊆ [δ/3, 3/δ]` under `φ_r(t) = r(1-t²)/(2t)`. -/
lemma slice_image_measure_le {d : ℕ} (hd : 1 ≤ d) {r δ ε : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hε0 : 0 < ε) (hδ_eq : δ = ε ^ ((10 * (d : ℝ))⁻¹))
    (Q : Polynomial ℝ) (hQ_deg : Q.natDegree ≤ 2 * d) (hQ0 : 1 ≤ |Q.eval 0|) :
    volume ((fun t => r * (1 - t ^ 2) / (2 * t)) ''
        {t ∈ Icc (δ / 3) (3 / δ) | |Q.eval t| ≤ ε * (10 / δ ^ 2) ^ d}) ≤
      ENNReal.ofReal (60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * ε ^ ((10 * (d : ℝ))⁻¹)) := by
  let φ : ℝ → ℝ := fun t => r * (1 - t ^ 2) / (2 * t)
  let φ' : ℝ → ℝ := fun t => -r * (1 + t ^ 2) / (2 * t ^ 2)
  set η : ℝ := ε * (10 / δ ^ 2) ^ d
  have hη_pos : 0 < η := by positivity
  set T : Set ℝ := {t ∈ Icc (δ / 3) (3 / δ) | |Q.eval t| ≤ η}
  have hT_meas : MeasurableSet T :=
    (isClosed_Icc.inter (isClosed_le (continuous_abs.comp Q.continuous) continuous_const)).measurableSet
  have hφ_deriv : ∀ t ∈ T, HasDerivWithinAt φ (φ' t) T t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1.1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have h1 : HasDerivAt (fun x : ℝ => r * (1 - x ^ 2)) (r * (-(2 * t))) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hp.const_sub 1).const_mul r
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h3 := h1.div h2 (by positivity : 2 * t ≠ 0)
    have hEq : (r * -(2 * t) * (2 * t) - r * (1 - t ^ 2) * 2) / (2 * t) ^ 2 = φ' t := by
      dsimp only [φ']; field_simp; ring
    rw [hEq] at h3
    exact h3.hasDerivWithinAt
  have hφ_inj : InjOn φ T := by
    intro a ha b hb hab
    have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha.1.1
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb.1.1
    dsimp only [φ] at hab
    have hne_a : 2 * a ≠ 0 := by positivity
    have hne_b : 2 * b ≠ 0 := by positivity
    rw [div_eq_div_iff hne_a hne_b] at hab
    have hfac : r * (b - a) * (1 + a * b) = 0 := by nlinarith
    have h1ab : 0 < 1 + a * b := by positivity
    have : b - a = 0 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with hr0 | hba
        · exact absurd hr0 hr_pos.ne'
        · exact hba
      · linarith
    linarith
  have hφ'_bound : ∀ t ∈ T, |φ' t| ≤ 5 / δ ^ 2 := by
    intro t ht
    have ht_ge : δ / 3 ≤ t := ht.1.1
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
    dsimp only [φ']
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hr_pos, abs_of_pos (by positivity : 0 < 1 + t ^ 2),
      abs_of_pos (by positivity : 0 < 2 * t ^ 2)]
    have hsq : (δ / 3) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge 2
    have hinv : 1 / (2 * t ^ 2) ≤ 9 / (2 * δ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 : (1 : ℝ) / 2 ≤ 1 / (2 * δ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hδ_le1, hδ_pos]
    have hsplit : r * (1 + t ^ 2) / (2 * t ^ 2) = r * (1 / (2 * t ^ 2) + 1 / 2) := by
      field_simp
    rw [hsplit]
    calc r * (1 / (2 * t ^ 2) + 1 / 2)
        ≤ 1 * (9 / (2 * δ ^ 2) + 1 / (2 * δ ^ 2)) :=
          mul_le_mul hr_lt.le (by linarith) (by positivity) zero_le_one
      _ = 5 / δ ^ 2 := by ring
  have hvol_img : volume (φ '' T) ≤ ENNReal.ofReal (5 / δ ^ 2) * volume T := by
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul hT_meas hφ_deriv hφ_inj (fun _ => 1)
    simp only [setLIntegral_one, mul_one] at hjac
    rw [hjac]
    calc ∫⁻ t in T, ENNReal.ofReal |φ' t|
        ≤ ∫⁻ _t in T, ENNReal.ofReal (5 / δ ^ 2) :=
          setLIntegral_mono_ae (measurable_const.aemeasurable)
            (Filter.Eventually.of_forall (fun t ht => ENNReal.ofReal_le_ofReal (hφ'_bound t ht)))
      _ = ENNReal.ofReal (5 / δ ^ 2) * volume T := by simp
  have hT_sub : T ⊆ {t ∈ Icc (0 : ℝ) (3 / δ) | |Q.eval t| ≤ η} := by
    rintro t ⟨⟨ht1, ht2⟩, hQt⟩
    exact ⟨⟨le_trans (by positivity) ht1, ht2⟩, hQt⟩
  have hT_lt_top : volume T ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (fun t ht => (hT_sub ht).1))
  have hpoly := poly_sublevel_measure_le (D := 2 * d) (by omega) Q hQ_deg hQ0
    (R := 3 / δ) (by positivity) hη_pos
  have hT_pow : ((volume T).toReal) ^ (2 * d) ≤
      ((2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * (12 / δ ^ 2)) ^ (2 * d) * ε := by
    have hT_le_S : (volume T).toReal ≤
        (volume {t ∈ Icc (0 : ℝ) (3 / δ) | |Q.eval t| ≤ η}).toReal :=
      ENNReal.toReal_mono
        (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (fun _ ht => ht.1)))
        (measure_mono hT_sub)
    calc ((volume T).toReal) ^ (2 * d)
        ≤ ((volume {t ∈ Icc (0 : ℝ) (3 / δ) | |Q.eval t| ≤ η}).toReal) ^ (2 * d) :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hT_le_S _
      _ ≤ ((2 * d : ℕ) + 1 : ℝ) * ((2 * ((2 * d : ℕ) : ℝ) + 1) * (3 / δ)) ^ (2 * d) * η := hpoly
      _ ≤ ((2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * (12 / δ ^ 2)) ^ (2 * d) * ε := by
          have h2d1 : (2 * (d : ℝ) + 1) ≤ (2 * (d : ℝ) + 1) ^ (2 * d) :=
            le_self_pow₀ (by linarith) (by omega)
          have h10 : (10 / δ ^ 2) ^ d ≤ (4 / δ) ^ (2 * d) := by
            rw [pow_mul]
            refine pow_le_pow_left₀ (by positivity) ?_ d
            have : (4 / δ) ^ 2 = 16 / δ ^ 2 := by ring
            rw [this]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have hcast1 : ((2 * d : ℕ) + 1 : ℝ) = 2 * (d : ℝ) + 1 := by push_cast; ring
          have hcast2 : (2 * ((2 * d : ℕ) : ℝ) + 1) = 4 * (d : ℝ) + 1 := by push_cast; ring
          rw [hcast1, hcast2]
          dsimp only [η]
          calc (2 * (d : ℝ) + 1) * ((4 * (d : ℝ) + 1) * (3 / δ)) ^ (2 * d) *
                (ε * (10 / δ ^ 2) ^ d)
              ≤ (2 * (d : ℝ) + 1) ^ (2 * d) * ((4 * (d : ℝ) + 1) * (3 / δ)) ^ (2 * d) *
                (ε * (4 / δ) ^ (2 * d)) := by
                  gcongr
            _ = ((2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * (12 / δ ^ 2)) ^ (2 * d) * ε := by
                  rw [mul_pow, mul_pow, mul_pow]
                  have h34 : (3 / δ) ^ (2 * d) * (4 / δ) ^ (2 * d) = (12 / δ ^ 2) ^ (2 * d) := by
                    rw [← mul_pow]; congr 1; ring
                  calc (2 * (d : ℝ) + 1) ^ (2 * d) *
                        ((4 * (d : ℝ) + 1) ^ (2 * d) * (3 / δ) ^ (2 * d)) *
                        (ε * (4 / δ) ^ (2 * d))
                      = (2 * (d : ℝ) + 1) ^ (2 * d) * (4 * (d : ℝ) + 1) ^ (2 * d) *
                        ((3 / δ) ^ (2 * d) * (4 / δ) ^ (2 * d)) * ε := by ring
                    _ = (2 * (d : ℝ) + 1) ^ (2 * d) * (4 * (d : ℝ) + 1) ^ (2 * d) *
                        (12 / δ ^ 2) ^ (2 * d) * ε := by rw [h34]
  have hT_toReal : (volume T).toReal ≤
      (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * (12 / δ ^ 2) * ε ^ ((2 * (d : ℝ))⁻¹) := by
    set Aconst : ℝ := (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * (12 / δ ^ 2)
    have hAconst_pos : 0 ≤ Aconst := by positivity
    have hexp_pos : (0 : ℝ) < (2 * (d : ℝ))⁻¹ := by positivity
    have hrpow := Real.rpow_le_rpow (pow_nonneg ENNReal.toReal_nonneg _) hT_pow hexp_pos.le
    have h1 : (((volume T).toReal) ^ (2 * d)) ^ ((2 * (d : ℝ))⁻¹) = (volume T).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      have hcast : ((2 * d : ℕ) : ℝ) * (2 * (d : ℝ))⁻¹ = 1 := by
        push_cast; exact mul_inv_cancel₀ (by positivity)
      rw [hcast, Real.rpow_one]
    have h2 : (Aconst ^ (2 * d) * ε) ^ ((2 * (d : ℝ))⁻¹) = Aconst * ε ^ ((2 * (d : ℝ))⁻¹) := by
      rw [Real.mul_rpow (pow_nonneg hAconst_pos _) hε0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hAconst_pos]
      have hcast : ((2 * d : ℕ) : ℝ) * (2 * (d : ℝ))⁻¹ = 1 := by
        push_cast; exact mul_inv_cancel₀ (by positivity)
      rw [hcast, Real.rpow_one]
    rw [h1, h2] at hrpow
    exact hrpow
  have hpow_comb : ε ^ ((2 * (d : ℝ))⁻¹) / δ ^ 4 = ε ^ ((10 * (d : ℝ))⁻¹) := by
    rw [hδ_eq, ← Real.rpow_natCast (ε ^ ((10 * (d : ℝ))⁻¹)) 4, ← Real.rpow_mul hε0.le,
      ← Real.rpow_sub hε0]
    congr 1
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  calc volume (φ '' T)
      ≤ ENNReal.ofReal (5 / δ ^ 2) * volume T := hvol_img
    _ = ENNReal.ofReal (5 / δ ^ 2) * ENNReal.ofReal (volume T).toReal := by
        rw [ENNReal.ofReal_toReal hT_lt_top]
    _ = ENNReal.ofReal ((5 / δ ^ 2) * (volume T).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * ε ^ ((10 * (d : ℝ))⁻¹)) := by
        apply ENNReal.ofReal_le_ofReal
        calc (5 / δ ^ 2) * (volume T).toReal
            ≤ (5 / δ ^ 2) * ((2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * (12 / δ ^ 2) *
                ε ^ ((2 * (d : ℝ))⁻¹)) := by gcongr
          _ = 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * (ε ^ ((2 * (d : ℝ))⁻¹) / δ ^ 4) := by
              ring
          _ = 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * ε ^ ((10 * (d : ℝ))⁻¹) := by
              rw [hpow_comb]

/-- Core bound for `d ≥ 1`, `n = m + 1` with `m ≥ 1`, and `0 < ε ≤ 1`. -/
lemma core_bound {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin (m + 1)) ℝ) (hdeg : P.totalDegree ≤ d)
    (u₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hu₀ : 1 ≤ |OMA.S_mo_467022.evalS P u₀|)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((OMA.S_mo_467022.unifSphere (m + 1))
        {x | |OMA.S_mo_467022.evalS P x| ≤ ε}).toReal ≤
      ((2 ^ (m + 1) + (2 ^ m : ℝ) * 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1)) /
        (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal) *
        ε ^ ((10 * (d : ℝ))⁻¹) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  set A : Set (sphere (0 : E) 1) := {x | |OMA.S_mo_467022.evalS P x| ≤ ε}
  have hA_meas : MeasurableSet A :=
    (isClosed_le (continuous_abs.comp (continuous_evalS P)) continuous_const).measurableSet
  -- Express unifSphere (m + 1) A via volume of the cone K₀
  set K₀ : Set E := Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E) 1 → E) '' A)
  have hB_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hK₀_sub : K₀ ⊆ ball (0 : E) 1 := by
    rintro y ⟨r, hr, x, ⟨x', _, rfl⟩, rfl⟩
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    have hx' : ‖(x' : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x'.2
    rw [hx', mul_one]
    exact hr.2
  have hK₀_lt_top : volume K₀ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hK₀_sub)
  have hunif_eq : (OMA.S_mo_467022.unifSphere (m + 1) A).toReal =
      (volume K₀).toReal / (volume (ball (0 : E) 1)).toReal := by
    have hdim_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
      simp [E]; positivity
    simp only [OMA.S_mo_467022.unifSphere, Measure.smul_apply, smul_eq_mul]
    rw [(volume : Measure E).toSphere_apply' hA_meas, (volume : Measure E).toSphere_apply_univ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hB_ne0 : (volume (ball (0 : E) 1)).toReal ≠ 0 := hB_pos.ne'
    have hd_ne0 : ((Module.finrank ℝ E : ℝ≥0∞)).toReal ≠ 0 := by
      rw [ENNReal.toReal_natCast]; exact hdim_pos.ne'
    field_simp
    rfl
  rw [hunif_eq]
  -- Rotate e₀ to u₀ via involutive linear isometry U
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, E]
  have hu₀_norm : ‖(u₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  obtain ⟨U, hUe₀, hUinv⟩ := exists_involutive_isometry e₀ (u₀ : E) he₀_norm hu₀_norm
  -- Set K = U '' K₀ has same volume as K₀
  set K : Set E := {y : E | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧
      |MvPolynomial.eval (fun i => (U (‖y‖⁻¹ • y)) i) P| ≤ ε}
  have hK_meas : MeasurableSet K := by
    have hm1 : Measurable (fun y : E => ‖y‖) := continuous_norm.measurable
    have hm2 : Measurable (fun y : E =>
        |MvPolynomial.eval (fun i => (U (‖y‖⁻¹ • y)) i) P|) := by
      refine continuous_abs.measurable.comp ?_
      refine (MvPolynomial.continuous_eval P).measurable.comp ?_
      refine (PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) => ℝ)).measurable.comp ?_
      exact U.continuous.measurable.comp ((hm1.inv).smul measurable_id)
    exact (measurableSet_lt measurable_const hm1).inter
      ((measurableSet_lt hm1 measurable_const).inter (measurableSet_le hm2 measurable_const))
  have hUK₀_eq : U '' K₀ = K := by
    ext y
    constructor
    · rintro ⟨z, ⟨r, hr, x, ⟨x', hx'A, rfl⟩, rfl⟩, rfl⟩
      have hx'n : ‖(x' : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x'.2
      have hnorm : ‖U (r • (x' : E))‖ = r := by
        rw [U.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hx'n, mul_one]
      refine ⟨by rw [hnorm]; exact hr.1, by rw [hnorm]; exact hr.2, ?_⟩
      have hsmul : U (‖U (r • (x' : E))‖⁻¹ • U (r • (x' : E))) = (x' : E) := by
        rw [hnorm, map_smul, hUinv, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
      rw [hsmul]
      exact hx'A
    · rintro ⟨h0, h1, heval⟩
      refine ⟨U y, ?_, hUinv y⟩
      have hnorm : ‖U (‖y‖⁻¹ • y)‖ = 1 := by
        rw [U.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0),
          inv_mul_cancel₀ h0.ne']
      refine ⟨‖y‖, ⟨h0, h1⟩, U (‖y‖⁻¹ • y), ⟨⟨U (‖y‖⁻¹ • y), mem_sphere_zero_iff_norm.mpr hnorm⟩,
        heval, rfl⟩, ?_⟩
      dsimp only
      rw [← map_smul, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have hvol_eq : volume K₀ = volume K := by
    rw [← hUK₀_eq, involutive_isometry_measurePreserving U hUinv K₀]
  rw [hvol_eq]
  -- Transfer K to ℝ × (Fin m → ℝ) via volume-preserving measurable equivalence Φ
  let Φ : E ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  set S : Set (ℝ × (Fin m → ℝ)) := Φ.symm ⁻¹' K
  have hS_meas : MeasurableSet S := Φ.symm.measurable hK_meas
  have hvol_K_S : volume K = volume S := by
    have := hΦ_mp.symm.measure_preimage hK_meas.nullMeasurableSet
    exact this.symm
  rw [hvol_K_S]
  -- Choose δ = ε ^ (1 / (10 * d)) ∈ (0, 1]
  set δ : ℝ := ε ^ ((10 * (d : ℝ))⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hε0 _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one hε0.le hε1 (by positivity)
  -- Helper: Euclidean norm of Φ.symm (y₀, y')
  have hcoord : ∀ (y₀ : ℝ) (y' : Fin m → ℝ),
      Φ.symm (y₀, y') 0 = y₀ ∧ ∀ i : Fin m, Φ.symm (y₀, y') i.succ = y' i := by
    intro y₀ y'
    constructor
    · change (Fin.cons y₀ y' : Fin (m + 1) → ℝ) 0 = y₀; simp
    · intro i; change (Fin.cons y₀ y' : Fin (m + 1) → ℝ) i.succ = y' i; simp
  have hnorm_sq : ∀ (y₀ : ℝ) (y' : Fin m → ℝ),
      ‖Φ.symm (y₀, y')‖ ^ 2 = y₀ ^ 2 + ∑ i : Fin m, (y' i) ^ 2 := by
    intro y₀ y'
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs, (hcoord y₀ y').1, (hcoord y₀ y').2]
  -- Split S into S₁ (where √(∑ y'_i^2) ≤ δ) and S₂ (where δ < √(∑ y'_i^2))
  let rad : (Fin m → ℝ) → ℝ := fun y' => Real.sqrt (∑ i : Fin m, (y' i) ^ 2)
  set S₁ : Set (ℝ × (Fin m → ℝ)) := {p ∈ S | rad p.2 ≤ δ}
  set S₂ : Set (ℝ × (Fin m → ℝ)) := {p ∈ S | δ < rad p.2}
  have hS_sub_union : S ⊆ S₁ ∪ S₂ := by
    intro p hp
    by_cases h : rad p.2 ≤ δ
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, lt_of_not_ge h⟩
  -- Bound S₁ by cube [-1, 1] × [-δ, δ]^m
  have hS₁_sub : S₁ ⊆ Icc (-1 : ℝ) 1 ×ˢ (Set.univ.pi fun _ : Fin m => Icc (-δ) δ) := by
    rintro ⟨y₀, y'⟩ ⟨hyS, hrad⟩
    have hlt1 : ‖Φ.symm (y₀, y')‖ < 1 := hyS.2.1
    have hsq_lt : y₀ ^ 2 + ∑ i : Fin m, (y' i) ^ 2 < 1 := by
      rw [← hnorm_sq]; nlinarith [norm_nonneg (Φ.symm (y₀, y'))]
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, (y' i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    refine ⟨⟨?_, ?_⟩, fun i _ => ⟨?_, ?_⟩⟩
    · nlinarith
    · nlinarith
    · have hi : (y' i) ^ 2 ≤ ∑ j : Fin m, (y' j) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq_le : ∑ j : Fin m, (y' j) ^ 2 ≤ δ ^ 2 := by
        rw [← Real.sq_sqrt hsum_nonneg]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrad 2
      nlinarith
    · have hi : (y' i) ^ 2 ≤ ∑ j : Fin m, (y' j) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq_le : ∑ j : Fin m, (y' j) ^ 2 ≤ δ ^ 2 := by
        rw [← Real.sq_sqrt hsum_nonneg]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrad 2
      nlinarith
  have hvol_S₁ : volume S₁ ≤ ENNReal.ofReal ((2 ^ (m + 1) : ℝ) * δ) := by
    calc volume S₁
        ≤ volume (Icc (-1 : ℝ) 1 ×ˢ (Set.univ.pi fun _ : Fin m => Icc (-δ) δ)) :=
          measure_mono hS₁_sub
      _ = volume (Icc (-1 : ℝ) 1) * volume (Set.univ.pi fun _ : Fin m => Icc (-δ) δ) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
      _ = ENNReal.ofReal 2 * ENNReal.ofReal ((2 * δ) ^ m) := by
          rw [Real.volume_Icc,
            show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ => volume) from rfl,
            Measure.pi_pi]
          simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity)]
          congr 2; ring
      _ = ENNReal.ofReal (2 * (2 * δ) ^ m) := by rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 ^ (m + 1) : ℝ) * δ) := by
          apply ENNReal.ofReal_le_ofReal
          have hpow_le : δ ^ m ≤ δ := by
            calc δ ^ m ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le1 hm
              _ = δ := pow_one δ
          calc 2 * (2 * δ) ^ m = (2 ^ (m + 1) : ℝ) * δ ^ m := by rw [mul_pow, pow_succ]; ring
            _ ≤ (2 ^ (m + 1) : ℝ) * δ := by gcongr
  -- Bound S₂ via Fubini + 1D change of variables + poly_sublevel_measure_le
  have hrad_meas : Measurable rad :=
    (Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).pow 2))).measurable
  have hS₂_meas : MeasurableSet S₂ :=
    hS_meas.inter (measurableSet_lt measurable_const (hrad_meas.comp measurable_snd))
  set C₂ : ℝ := 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1) * ε ^ ((10 * (d : ℝ))⁻¹)
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  -- Slice bound for each fixed y'
  have hslice : ∀ y' : Fin m → ℝ,
      volume ((fun y₀ : ℝ => (y₀, y')) ⁻¹' S₂) ≤
        (Set.univ.pi (fun _ : Fin m => Icc (-1 : ℝ) 1)).indicator
          (fun _ => ENNReal.ofReal C₂) y' := by
    intro y'
    by_cases hy'_cube : y' ∈ Set.univ.pi (fun _ : Fin m => Icc (-1 : ℝ) 1)
    · rw [Set.indicator_of_mem hy'_cube]
      by_cases hr_range : δ < rad y' ∧ rad y' < 1
      · rcases hr_range with ⟨hr_gt, hr_lt⟩
        set r := rad y'
        have hr_pos : 0 < r := hδ_pos.trans hr_gt
        have hr_sq : r ^ 2 = ∑ i : Fin m, (y' i) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        -- Define unit vector v = U (r⁻¹ • Φ.symm (0, y'))
        set v : E := U (r⁻¹ • Φ.symm (0, y'))
        -- Polynomial Q(t) = circlePoly d P u₀ v
        set Q : Polynomial ℝ := circlePoly d P (u₀ : E) v
        have hQ_deg : Q.natDegree ≤ 2 * d := circlePoly_natDegree_le P hdeg (u₀ : E) v
        have hQ0 : 1 ≤ |Q.eval 0| := by
          rw [circlePoly_eval_zero P hdeg (u₀ : E) v]; exact hu₀
        let φ : ℝ → ℝ := fun t => r * (1 - t ^ 2) / (2 * t)
        set η : ℝ := ε * (10 / δ ^ 2) ^ d
        set T : Set ℝ := {t ∈ Icc (δ / 3) (3 / δ) | |Q.eval t| ≤ η}
        -- Show slice ⊆ φ '' T
        have hsub_img : (fun y₀ : ℝ => (y₀, y')) ⁻¹' S₂ ⊆ φ '' T := by
          intro y₀ hy₀
          have hyS : Φ.symm (y₀, y') ∈ K := hy₀.1
          have hny_pos : 0 < ‖Φ.symm (y₀, y')‖ := hyS.1
          have hny_lt1 : ‖Φ.symm (y₀, y')‖ < 1 := hyS.2.1
          have heval_le : |MvPolynomial.eval (fun i =>
              (U (‖Φ.symm (y₀, y')‖⁻¹ • Φ.symm (y₀, y'))) i) P| ≤ ε := hyS.2.2
          set s := ‖Φ.symm (y₀, y')‖
          have hs_sq : s ^ 2 = y₀ ^ 2 + r ^ 2 := by rw [hnorm_sq, hr_sq]
          have hy0_abs : |y₀| ≤ 1 := by
            have : y₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
            exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          have hs_le1 : s ≤ 1 := hny_lt1.le
          have hs_gt_abs : |y₀| < s := by
            have : y₀ ^ 2 < s ^ 2 := by nlinarith [pow_pos hr_pos 2]
            nlinarith [sq_abs y₀, abs_nonneg y₀, hny_pos]
          have hs_sub_pos : 0 < s - y₀ := by linarith [(abs_lt.mp hs_gt_abs).2]
          have hs_add_pos : 0 < s + y₀ := by linarith [(abs_lt.mp hs_gt_abs).1]
          set t := (s - y₀) / r
          have ht_pos : 0 < t := div_pos hs_sub_pos hr_pos
          have ht_alt : t = r / (s + y₀) := by
            dsimp only [t]
            rw [div_eq_div_iff hr_pos.ne' hs_add_pos.ne']
            linarith [show (s - y₀) * (s + y₀) = s ^ 2 - y₀ ^ 2 by ring, hs_sq]
          have ht_ge : δ / 3 ≤ t := by
            rw [ht_alt]
            have hden : s + y₀ ≤ 3 := by linarith [(abs_le.mp hy0_abs).2]
            calc δ / 3 ≤ r / 3 := by linarith
              _ ≤ r / (s + y₀) := div_le_div_of_nonneg_left hr_pos.le hs_add_pos hden
          have ht_le : t ≤ 3 / δ := by
            have hnum : s - y₀ ≤ 3 := by linarith [(abs_le.mp hy0_abs).1]
            calc (s - y₀) / r ≤ 3 / r := div_le_div_of_nonneg_right hnum hr_pos.le
              _ ≤ 3 / δ := div_le_div_of_nonneg_left (by norm_num) hδ_pos hr_gt.le
          obtain ⟨hφt, hs_eq_t⟩ := stereographic_identities hr_pos hs_sq hs_sub_pos
          change r * (1 - t ^ 2) / (2 * t) = y₀ at hφt
          change s = r * (1 + t ^ 2) / (2 * t) at hs_eq_t
          have hvec : U (s⁻¹ • Φ.symm (y₀, y')) =
              ((1 - t ^ 2) / (1 + t ^ 2)) • (u₀ : E) + ((2 * t) / (1 + t ^ 2)) • v := by
            have hdecomp : Φ.symm (y₀, y') = y₀ • e₀ + Φ.symm (0, y') := by
              ext i
              refine Fin.cases ?_ ?_ i
              · change (Φ.symm (y₀, y')).ofLp 0 = (y₀ • e₀ + Φ.symm (0, y')).ofLp 0
                simp [e₀, E, (hcoord y₀ y').1, (hcoord 0 y').1]
              · intro j
                change (Φ.symm (y₀, y')).ofLp j.succ = (y₀ • e₀ + Φ.symm (0, y')).ofLp j.succ
                simp [e₀, E, (hcoord y₀ y').2, (hcoord 0 y').2, Fin.succ_ne_zero]
            have h1t_ne : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
            have hcoef1 : s⁻¹ * y₀ = (1 - t ^ 2) / (1 + t ^ 2) := by
              rw [← hφt, hs_eq_t]
              have hr_ne : r ≠ 0 := hr_pos.ne'
              have ht_ne : t ≠ 0 := ht_pos.ne'
              field_simp
            have hcoef2 : s⁻¹ * r = (2 * t) / (1 + t ^ 2) := by
              rw [hs_eq_t]
              have hr_ne : r ≠ 0 := hr_pos.ne'
              have ht_ne : t ≠ 0 := ht_pos.ne'
              field_simp
            rw [hdecomp, smul_add, map_add, smul_smul, map_smul, hUe₀, hcoef1]
            congr 1
            dsimp only [v]
            rw [map_smul, map_smul, smul_smul, ← hcoef2, mul_assoc, mul_inv_cancel₀ hr_pos.ne',
              mul_one]
          have hQt_le : |Q.eval t| ≤ η := by
            rw [circlePoly_eval P hdeg (u₀ : E) v t, abs_mul, abs_of_pos (by positivity)]
            have heval_eq : MvPolynomial.eval
                (fun i => (1 - t ^ 2) / (1 + t ^ 2) * (u₀ : E) i +
                  2 * t / (1 + t ^ 2) * v i) P =
                MvPolynomial.eval (fun i => (U (s⁻¹ • Φ.symm (y₀, y'))) i) P := by
              refine congrArg (fun f => MvPolynomial.eval f P) ?_
              funext i
              rw [hvec]
              rfl
            rw [heval_eq]
            have h1t_le : 1 + t ^ 2 ≤ 10 / δ ^ 2 := by
              have h1 : t ^ 2 ≤ (3 / δ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
              have h2 : (1 : ℝ) ≤ 1 / δ ^ 2 := by
                rw [le_div_iff₀ (pow_pos hδ_pos 2), one_mul]
                exact pow_le_one₀ hδ_pos.le hδ_le1
              have h3 : (3 / δ) ^ 2 = 9 / δ ^ 2 := by ring
              have h4 : 1 / δ ^ 2 + 9 / δ ^ 2 = 10 / δ ^ 2 := by ring
              linarith
            calc (1 + t ^ 2) ^ d * |MvPolynomial.eval (fun i => (U (s⁻¹ • Φ.symm (y₀, y'))) i) P|
                ≤ (10 / δ ^ 2) ^ d * ε :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) h1t_le d) heval_le
                    (abs_nonneg _) (by positivity)
              _ = η := mul_comm _ _
          exact ⟨t, ⟨⟨ht_ge, ht_le⟩, hQt_le⟩, hφt⟩
        exact (measure_mono hsub_img).trans
          (slice_image_measure_le hd hr_pos hr_lt hδ_pos hδ_le1 hε0 rfl Q hQ_deg hQ0)
      · have hempty : (fun y₀ : ℝ => (y₀, y')) ⁻¹' S₂ = ∅ := by
          ext y₀
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          intro hy₀
          have hlt1 : ‖Φ.symm (y₀, y')‖ < 1 := hy₀.1.2.1
          have hsum_lt : ∑ i : Fin m, (y' i) ^ 2 < 1 := by
            have := hnorm_sq y₀ y'
            nlinarith [sq_nonneg y₀, norm_nonneg (Φ.symm (y₀, y'))]
          have hrad_lt : rad y' < 1 := by
            dsimp only [rad]
            rw [Real.sqrt_lt' zero_lt_one]
            simpa using hsum_lt
          exact hr_range ⟨hy₀.2, hrad_lt⟩
        rw [hempty, measure_empty]
        exact zero_le
    · rw [Set.indicator_of_notMem hy'_cube]
      have hempty : (fun y₀ : ℝ => (y₀, y')) ⁻¹' S₂ = ∅ := by
        ext y₀
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hy₀
        apply hy'_cube
        intro i _
        have hlt1 : ‖Φ.symm (y₀, y')‖ < 1 := hy₀.1.2.1
        have hi : (y' i) ^ 2 ≤ ∑ j : Fin m, (y' j) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hsum_lt : ∑ j : Fin m, (y' j) ^ 2 < 1 := by
          have := hnorm_sq y₀ y'
          nlinarith [sq_nonneg y₀, norm_nonneg (Φ.symm (y₀, y'))]
        exact ⟨by nlinarith, by nlinarith⟩
      rw [hempty, measure_empty]
  have hvol_S₂ : volume S₂ ≤ ENNReal.ofReal ((2 ^ m : ℝ) * C₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS₂_meas]
    calc ∫⁻ y' : Fin m → ℝ, volume ((fun y₀ : ℝ => (y₀, y')) ⁻¹' S₂)
        ≤ ∫⁻ y' : Fin m → ℝ,
            (Set.univ.pi (fun _ : Fin m => Icc (-1 : ℝ) 1)).indicator
              (fun _ => ENNReal.ofReal C₂) y' :=
          lintegral_mono hslice
      _ = ∫⁻ _y' in Set.univ.pi (fun _ : Fin m => Icc (-1 : ℝ) 1), ENNReal.ofReal C₂ :=
          lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc) _
      _ = ENNReal.ofReal C₂ * volume (Set.univ.pi (fun _ : Fin m => Icc (-1 : ℝ) 1)) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal C₂ * ENNReal.ofReal (2 ^ m : ℝ) := by
          rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ => volume) from rfl,
            Measure.pi_pi]
          simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal ((2 ^ m : ℝ) * C₂) := by
          rw [← ENNReal.ofReal_mul hC₂_nonneg, mul_comm]
  -- Combine S₁ and S₂
  have hvol_S : volume S ≤
      ENNReal.ofReal (((2 ^ (m + 1) : ℝ) + (2 ^ m : ℝ) * 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1)) *
        ε ^ ((10 * (d : ℝ))⁻¹)) := by
    calc volume S
        ≤ volume (S₁ ∪ S₂) := measure_mono hS_sub_union
      _ ≤ volume S₁ + volume S₂ := measure_union_le S₁ S₂
      _ ≤ ENNReal.ofReal ((2 ^ (m + 1) : ℝ) * δ) + ENNReal.ofReal ((2 ^ m : ℝ) * C₂) :=
          add_le_add hvol_S₁ hvol_S₂
      _ = ENNReal.ofReal ((2 ^ (m + 1) : ℝ) * δ + (2 ^ m : ℝ) * C₂) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (((2 ^ (m + 1) : ℝ) +
            (2 ^ m : ℝ) * 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1)) *
            ε ^ ((10 * (d : ℝ))⁻¹)) := by
          congr 1; dsimp only [δ, C₂]; ring
  have hS_toReal : (volume S).toReal ≤
      ((2 ^ (m + 1) : ℝ) + (2 ^ m : ℝ) * 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1)) *
        ε ^ ((10 * (d : ℝ))⁻¹) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_S
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc (volume S).toReal / (volume (ball (0 : E) 1)).toReal
      ≤ (((2 ^ (m + 1) : ℝ) + (2 ^ m : ℝ) * 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1)) *
          ε ^ ((10 * (d : ℝ))⁻¹)) / (volume (ball (0 : E) 1)).toReal :=
        div_le_div_of_nonneg_right hS_toReal hB_pos.le
    _ = ((2 ^ (m + 1) + (2 ^ m : ℝ) * 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1)) /
          (volume (ball (0 : E) 1)).toReal) * ε ^ ((10 * (d : ℝ))⁻¹) := by ring

end OMA_mo_467022_proof

theorem OMA.solution : type_of% @OMA.S_mo_467022.main := by
  intro n d hn
  refine ⟨(10 * (max d 1 : ℝ))⁻¹, by positivity, ?_⟩
  set C : ℝ := max 1
    (((2 ^ n : ℝ) + (2 ^ (n - 1) : ℝ) * 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1)) /
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
  refine ⟨C, ?_⟩
  intro P hdeg hvar ε hε
  have : IsProbabilityMeasure (OMA.S_mo_467022.unifSphere n) :=
    OMA_mo_467022_proof.isProbabilityMeasure_unifSphere (by omega)
  -- Case d = 0 is vacuous because P is constant so variance = 0 ≠ 1
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exfalso
    have hP_const : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    have heval_const : OMA.S_mo_467022.evalS P = fun _ => P.coeff 0 := by
      ext x
      change MvPolynomial.eval (fun i => (x : EuclideanSpace ℝ (Fin n)) i) P = P.coeff 0
      conv_lhs => rw [hP_const]
      exact MvPolynomial.eval_C _
    rw [heval_const, variance_eq_sub (memLp_const _)] at hvar
    simp at hvar
  -- Now d ≥ 1 and n ≥ 2; write n = m + 1 with m ≥ 1
  have hmax : (max d 1 : ℝ) = (d : ℝ) := by
    exact_mod_cast max_eq_left hd_pos
  rw [hmax]
  -- Helper bound for any η > 0
  have hpos_bound : ∀ η : ℝ, 0 < η →
      ((OMA.S_mo_467022.unifSphere n) {x | |OMA.S_mo_467022.evalS P x| ≤ η}).toReal ≤
        C * η ^ ((10 * (d : ℝ))⁻¹) := by
    intro η hη
    by_cases hη1 : η ≤ 1
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      obtain ⟨u₀, hu₀⟩ := OMA_mo_467022_proof.exists_sphere_abs_ge_one (by omega) P hvar
      have hcore := OMA_mo_467022_proof.core_bound hm hd_pos P hdeg.le u₀ hu₀ hη hη1
      have hC_ge : ((2 ^ (m + 1) + (2 ^ m : ℝ) * 60 * (2 * (d : ℝ) + 1) * (4 * (d : ℝ) + 1)) /
          (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal) ≤ C := by
        dsimp only [C]
        simp
      exact hcore.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
    · push Not at hη1
      have hprob : ((OMA.S_mo_467022.unifSphere n) {x | |OMA.S_mo_467022.evalS P x| ≤ η}).toReal ≤ 1 := by
        have h1 : (OMA.S_mo_467022.unifSphere n) {x | |OMA.S_mo_467022.evalS P x| ≤ η} ≤ 1 := by
          calc (OMA.S_mo_467022.unifSphere n) _ ≤ (OMA.S_mo_467022.unifSphere n) Set.univ :=
                measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
      have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
      have hrpow1 : (1 : ℝ) ≤ η ^ ((10 * (d : ℝ))⁻¹) :=
        Real.one_le_rpow hη1.le (by positivity)
      nlinarith
  -- Handle ε > 0 and ε = 0
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [Real.zero_rpow (by positivity), mul_zero]
    set a := ((OMA.S_mo_467022.unifSphere n) {x | |OMA.S_mo_467022.evalS P x| ≤ 0}).toReal
    by_contra ha
    push Not at ha
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set η : ℝ := (a / (2 * C)) ^ (10 * (d : ℝ))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos (by positivity) _
    have hmono : a ≤ ((OMA.S_mo_467022.unifSphere n) {x | |OMA.S_mo_467022.evalS P x| ≤ η}).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      intro x hx
      exact le_trans hx hη_pos.le
    have hle := hmono.trans (hpos_bound η hη_pos)
    have hpow : η ^ ((10 * (d : ℝ))⁻¹) = a / (2 * C) := by
      dsimp only [η]
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (by positivity), Real.rpow_one]
    rw [hpow] at hle
    have hsimp : C * (a / (2 * C)) = a / 2 := by field_simp
    linarith
  · exact hpos_bound ε hε_pos
