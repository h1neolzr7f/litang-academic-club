import OMAStatements.S_mo_331407

open OMA.S_mo_331407
open scoped Topology

namespace MO331407Proof

private lemma hasDerivAt_pTerm (n k : ℕ) (_hk : k < n) (u : ℝ) :
    HasDerivAt (pTerm n k) (pTerm n (k + 1) u) u := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun v : ℝ => (1 - v) ^ (n - k))
      (((n - k : ℕ) : ℝ) * (1 - u) ^ (n - k - 1) * (-1)) u :=
    h1.pow (n - k)
  have h3 := h2.const_mul ((-1 : ℝ) ^ k * ((n.descFactorial k : ℕ) : ℝ))
  have hval : (-1 : ℝ) ^ k * ((n.descFactorial k : ℕ) : ℝ) *
      (((n - k : ℕ) : ℝ) * (1 - u) ^ (n - k - 1) * (-1)) = pTerm n (k + 1) u := by
    unfold pTerm
    have hsub : n - (k + 1) = n - k - 1 := rfl
    rw [hsub, Nat.descFactorial_succ]
    push_cast
    ring
  rw [← hval]
  exact h3

private lemma iteratedDeriv_pTerm (n : ℕ) :
    ∀ k ≤ n, ∀ u : ℝ, iteratedDeriv k (fun v : ℝ => (1 - v) ^ n) u = pTerm n k u
  | 0, _, u => by simp [pTerm]
  | k + 1, hk, u => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun v : ℝ => (1 - v) ^ n) = pTerm n k := by
      funext v
      exact iteratedDeriv_pTerm n k (Nat.le_of_succ_le hk) v
    rw [heq]
    exact (hasDerivAt_pTerm n k (Nat.lt_of_succ_le hk) u).deriv

private lemma hasDerivAt_logTerm (k : ℕ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (logTerm k) (logTerm (k + 1) u) u := by
  have hne : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu)
  have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  cases k with
  | zero =>
    have h2 : HasDerivAt (fun v : ℝ => Real.log (1 - v)) (-1 / (1 - u)) u :=
      h1.log hne
    have hval : (-1 : ℝ) / (1 - u) = logTerm 1 u := by
      unfold logTerm
      simp [div_eq_mul_inv]
    rw [← hval]
    exact h2
  | succ m =>
    have hz : HasDerivAt (fun v : ℝ => (1 - v) ^ (-1 - (m : ℤ)))
        (((-1 - (m : ℤ) : ℤ) : ℝ) * (1 - u) ^ ((-1 - (m : ℤ)) - 1) * (-1)) u :=
      (hasDerivAt_zpow (-1 - (m : ℤ)) (1 - u) (Or.inl hne)).comp u h1
    have hmul := hz.const_mul ((-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ m * (m.factorial : ℝ)))
    have hfn : logTerm (m + 1) =
        (fun v : ℝ => ((-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ m * (m.factorial : ℝ))) *
          (1 - v) ^ (-1 - (m : ℤ))) := by
      funext v
      unfold logTerm
      ring
    have hval : ((-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ m * (m.factorial : ℝ))) *
        (((-1 - (m : ℤ) : ℤ) : ℝ) * (1 - u) ^ ((-1 - (m : ℤ)) - 1) * (-1)) =
        logTerm (m + 2) u := by
      dsimp only [logTerm]
      have hexp : (-1 - ((m + 1 : ℕ) : ℤ)) = (-1 - (m : ℤ)) - 1 := by omega
      rw [hexp, Nat.factorial_succ]
      push_cast
      ring
    rw [hfn, ← hval]
    exact hmul

private lemma iteratedDeriv_logTerm :
    ∀ k : ℕ, ∀ u < 1, iteratedDeriv k (fun v : ℝ => Real.log (1 - v)) u = logTerm k u
  | 0, u, _ => by simp [logTerm]
  | k + 1, u, hu => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun v : ℝ => Real.log (1 - v)) =ᶠ[𝓝 u] logTerm k := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
      exact iteratedDeriv_logTerm k v hv
    rw [hev.deriv_eq]
    exact (hasDerivAt_logTerm k hu).deriv

private lemma hasDerivAt_denTerm (n k : ℕ) {t u : ℝ} (hut : u * t < 1) :
    HasDerivAt (denTerm n k t) (denTerm n (k + 1) t u) u := by
  have hne : 1 - u * t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hut)
  have h1 : HasDerivAt (fun v : ℝ => 1 - v * t) (-t) u := by
    simpa using ((hasDerivAt_id u).mul_const t).const_sub (1 : ℝ)
  let m : ℤ := -(n + 1 : ℤ) - (k : ℤ)
  have hz : HasDerivAt (fun v : ℝ => (1 - v * t) ^ m)
      ((m : ℝ) * (1 - u * t) ^ (m - 1) * (-t)) u := by
    have h0 := (hasDerivAt_zpow m (1 - u * t) (Or.inl hne)).comp u h1
    exact h0
  have hmul := hz.const_mul
    (t ^ k * ((-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, ((-(n + 1 : ℤ) : ℝ) - j))))
  have hfn : denTerm n k t =
      (fun v : ℝ => (t ^ k * ((-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, ((-(n + 1 : ℤ) : ℝ) - j)))) *
        (1 - v * t) ^ m) := by
    funext v
    unfold denTerm
    dsimp only [m]
    ring
  have hval : (t ^ k * ((-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, ((-(n + 1 : ℤ) : ℝ) - j)))) *
      ((m : ℝ) * (1 - u * t) ^ (m - 1) * (-t)) =
      denTerm n (k + 1) t u := by
    unfold denTerm
    have hexp : -(n + 1 : ℤ) - ((k + 1 : ℕ) : ℤ) = m - 1 := by dsimp only [m]; omega
    rw [hexp, Finset.prod_range_succ]
    dsimp only [m]
    push_cast
    ring
  rw [hfn, ← hval]
  exact hmul

private lemma iteratedDeriv_denTerm (n : ℕ) (t : ℝ) :
    ∀ k : ℕ, ∀ u : ℝ, u * t < 1 →
      iteratedDeriv k (fun v : ℝ => (1 - v * t) ^ (-(n + 1 : ℤ))) u = denTerm n k t u
  | 0, u, _ => by simp [denTerm]
  | k + 1, u, hut => by
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {v : ℝ | v * t < 1} :=
      isOpen_lt (continuous_id.mul continuous_const) continuous_const
    have hev : iteratedDeriv k (fun v : ℝ => (1 - v * t) ^ (-(n + 1 : ℤ))) =ᶠ[𝓝 u]
        denTerm n k t := by
      filter_upwards [hopen.mem_nhds hut] with v hv
      exact iteratedDeriv_denTerm n t k v hv
    rw [hev.deriv_eq]
    exact (hasDerivAt_denTerm n k hut).deriv

end MO331407Proof

theorem OMA.solution : type_of% @OMA.S_mo_331407.main := by
  intro n t u _hn ht0 ht1 _hu0 hu1
  have hut : u * t < 1 := by nlinarith
  have hopen : IsOpen {v : ℝ | v * t < 1} :=
    isOpen_lt (continuous_id.mul continuous_const) continuous_const
  let p : ℝ → ℝ := fun v => (1 - v) ^ n
  let g : ℝ → ℝ := fun v => Real.log (1 - v)
  let h : ℝ → ℝ := fun v => (1 - v * t) ^ (-(n + 1 : ℤ))
  have hexp_nat : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hf_eq : f n t =ᶠ[𝓝 u] (p * g) * h := by
    filter_upwards [hopen.mem_nhds hut] with v _
    change (1 - v) ^ n * Real.log (1 - v) / (1 - v * t) ^ (n + 1) =
      ((1 - v) ^ n * Real.log (1 - v)) * (1 - v * t) ^ (-(n + 1 : ℤ))
    rw [zpow_neg, hexp_nat, zpow_natCast, div_eq_mul_inv]
  have hp_cd : ContDiffAt ℝ n p u :=
    ((contDiffAt_const.sub contDiffAt_id).pow n)
  have hg_cd : ContDiffAt ℝ n g u :=
    (contDiffAt_const.sub contDiffAt_id).log (sub_ne_zero.mpr (ne_of_gt hu1))
  have hh_cd : ContDiffAt ℝ n h u := by
    have hne : 1 - u * t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hut)
    have hsub : ContDiffAt ℝ n (fun v : ℝ => 1 - v * t) u :=
      contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
    have hpow : ContDiffAt ℝ n (fun v : ℝ => ((1 - v * t) ^ (n + 1))⁻¹) u :=
      (hsub.pow (n + 1)).inv (pow_ne_zero (n + 1) hne)
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hut] with v _
    dsimp only [h]
    rw [zpow_neg, hexp_nat, zpow_natCast]
  rw [hf_eq.iteratedDeriv_eq n]
  have hpg_cd : ContDiffAt ℝ n (p * g) u := hp_cd.mul hg_cd
  rw [iteratedDeriv_mul hpg_cd hh_cd]
  have hstep1 :
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i (p * g) u * iteratedDeriv (n - i) h u =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
          denTerm n (n - i) t u := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp_i : ContDiffAt ℝ i p u := hp_cd.of_le (by exact_mod_cast hin)
    have hg_i : ContDiffAt ℝ i g u := hg_cd.of_le (by exact_mod_cast hin)
    rw [iteratedDeriv_mul hp_i hg_i, MO331407Proof.iteratedDeriv_denTerm n t (n - i) u hut]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [MO331407Proof.iteratedDeriv_pTerm n j (le_trans hji hin) u,
      MO331407Proof.iteratedDeriv_logTerm (i - j) u hu1]
  rw [hstep1]
  unfold bound
  calc
    |∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
          denTerm n (n - i) t u|
        ≤ ∑ i ∈ Finset.range (n + 1),
            |∑ j ∈ Finset.range (i + 1),
              (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
                denTerm n (n - i) t u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
          |(n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
            denTerm n (n - i) t u| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
