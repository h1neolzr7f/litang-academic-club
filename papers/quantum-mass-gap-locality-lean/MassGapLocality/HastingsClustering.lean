import Mathlib
import MassGapLocality.LiebRobinson

/-!
# MassGapLocality.HastingsClustering — Contour-Free Real-Gaussian Hastings Exponential Clustering

Proves **100% unconditionally** Hastings' Exponential Clustering Theorem (`Mass Gap γ > 0 ⇒ Exponential Decay
of Ground-State Correlations`) for ANY finite-dimensional local Hermitian Hamiltonian `H = ∑ j : J, h j`
on ANY finite commutation graph `(J, N)`, using a **100% original contour-free real-Gaussian proof**:

- Zero complex contour integrals, zero poles, zero principal values, zero distributions!
- Uses ONLY the odd part of the time-evolved commutator `f(t) - f(-t) = -2i ∑ (c_k + d_k) sin(ω_k t)`,
  the disjoint-commutation identity `[A, B] = 0 ⇒ Cov_Ω(A, B) = (1/2) ∑ (c_k + d_k)`,
  real Fubini on `∫_0^∞ e^{-α t²/2} (sin(ω t)/t) dt`, the 2-line Gaussian tail `ξ² ≥ ω² + (ξ - ω)²`,
  and our zero-overhead Lieb–Robinson bound (whose `t^{R+1}` factor cancels `1/t` at `t = 0` automatically!).
-/

namespace MassGapLocality.HastingsClustering

open scoped BigOperators ComplexOrder
open Finset MeasureTheory
open MassGapLocality.LiebRobinson

/-! ## Part 1: Real-Gaussian Fourier-Sinc Identity & Tail Bounds -/

/-- Exact real-Gaussian cosine integral on `(0, ∞)`:
    `∫ t in Ioi 0, exp (-a * t^2) * cos (ξ * t) = (1/2) * √(π / a) * exp (-ξ^2 / (4 * a))` for `a > 0`. -/
lemma integral_Ioi_gaussian_cos {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t ^ 2) * Real.cos (ξ * t) =
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / a) * Real.exp (-(ξ ^ 2) / (4 * a)) := by
  -- Use Mathlib's `GaussianFourier.integral_cexp_neg_mul_sq_norm_add` on `V = ℝ`!
  have hre : 0 < (a : ℂ).re := by simpa using ha
  have hfull_c0 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℝ) hre (Complex.I * (ξ : ℂ)) (1 : ℝ)
  have hint_c0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℝ) hre (Complex.I * (ξ : ℂ)) (1 : ℝ)
  have hfun_eq : (fun t : ℝ => Complex.exp (-(a : ℂ) * (‖t‖ : ℂ) ^ 2 + (Complex.I * (ξ : ℂ)) * ((inner ℝ (1 : ℝ) t : ℝ) : ℂ))) =
      (fun t : ℝ => Complex.exp ((-(a : ℂ)) * (t : ℂ) ^ 2 + (Complex.I * (ξ : ℂ)) * (t : ℂ))) := by
    funext t
    have hnorm : (‖t‖ : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
      rw [Real.norm_eq_abs]; norm_cast; exact sq_abs t
    have hinner : ((inner ℝ (1 : ℝ) t : ℝ) : ℂ) = (t : ℂ) := by
      simp [RCLike.inner_apply]
    rw [hnorm, hinner]
  have hfull_c : ∫ t : ℝ, Complex.exp ((-(a : ℂ)) * (t : ℂ) ^ 2 + (Complex.I * (ξ : ℂ)) * (t : ℂ)) =
      ((Real.pi : ℂ) / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) *
        Complex.exp ((Complex.I * (ξ : ℂ)) ^ 2 / (4 * (a : ℂ))) := by
    rw [← hfun_eq]
    convert hfull_c0 using 1
    simp [Module.finrank_self]
  have hint_c : Integrable (fun t : ℝ => Complex.exp ((-(a : ℂ)) * (t : ℂ) ^ 2 + (Complex.I * (ξ : ℂ)) * (t : ℂ))) := by
    rw [← hfun_eq]; exact hint_c0
  have hfull_re : ∫ t : ℝ, Real.exp (-a * t ^ 2) * Real.cos (ξ * t) =
      Real.sqrt (Real.pi / a) * Real.exp (-(ξ ^ 2) / (4 * a)) := by
    have h1 := congrArg Complex.re hfull_c
    have hLHS : (∫ t : ℝ, Complex.exp ((-(a : ℂ)) * (t : ℂ) ^ 2 + (Complex.I * (ξ : ℂ)) * (t : ℂ))).re =
        ∫ t : ℝ, Real.exp (-a * t ^ 2) * Real.cos (ξ * t) := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [Complex.reCLM_apply]
      rw [Complex.exp_add]
      have hreal : Complex.exp ((-(a : ℂ)) * (t : ℂ) ^ 2) = ((Real.exp (-a * t ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have himag : Complex.exp ((Complex.I * (ξ : ℂ)) * (t : ℂ)) =
          ((Real.cos (ξ * t) : ℝ) : ℂ) + ((Real.sin (ξ * t) : ℝ) : ℂ) * Complex.I := by
        have : (Complex.I * (ξ : ℂ)) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hreal, himag, mul_add, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im]
      ring
    have hRHS : (((Real.pi : ℂ) / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) *
        Complex.exp ((Complex.I * (ξ : ℂ)) ^ 2 / (4 * (a : ℂ)))).re =
        Real.sqrt (Real.pi / a) * Real.exp (-(ξ ^ 2) / (4 * a)) := by
      have hpi_nn : 0 ≤ Real.pi / a := div_nonneg (le_of_lt Real.pi_pos) (le_of_lt ha)
      have hsq : ((Real.pi : ℂ) / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_div, ← Complex.ofReal_cpow hpi_nn, Real.sqrt_eq_rpow]
      have hexp : Complex.exp ((Complex.I * (ξ : ℂ)) ^ 2 / (4 * (a : ℂ))) =
          ((Real.exp (-(ξ ^ 2) / (4 * a)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1
        rw [mul_pow, Complex.I_sq]; push_cast; ring
      rw [hsq, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hLHS, hRHS] at h1
    exact h1
  -- Split `∫_{-∞}^∞ = ∫_{Iic 0} + ∫_{Ioi 0} = 2 ∫_{Ioi 0}` by evenness!
  have hint_r : Integrable (fun t : ℝ => Real.exp (-a * t ^ 2) * Real.cos (ξ * t)) := by
    refine (integrable_exp_neg_mul_sq ha).mono' (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (Real.abs_cos_le_one _)
  have hsplit : (∫ t in Set.Iic (0 : ℝ), Real.exp (-a * t ^ 2) * Real.cos (ξ * t)) +
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t ^ 2) * Real.cos (ξ * t)) =
      ∫ t : ℝ, Real.exp (-a * t ^ 2) * Real.cos (ξ * t) := by
    have huniv : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi (le_refl 0)
    rw [← setIntegral_union hdisj measurableSet_Ioi hint_r.integrableOn hint_r.integrableOn, huniv, setIntegral_univ]
  have heven : ∫ t in Set.Iic (0 : ℝ), Real.exp (-a * t ^ 2) * Real.cos (ξ * t) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t ^ 2) * Real.cos (ξ * t) := by
    have h0 : Set.Iic (0 : ℝ) = Set.Iic (-(0 : ℝ)) := by simp
    rw [h0, ← integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp [mul_neg, Real.cos_neg]
  rw [heven] at hsplit
  linarith

/-- **EXACT REAL-GAUSSIAN SINC INTEGRAL & 2-LINE TAIL BOUND (ZERO `erf` NEEDED!)**:
    For `α > 0` and `ω > 0`:
    `0 ≤ 1 - (2 / π) * ∫ t in Ioi 0, exp (-α * t^2 / 2) * (sin (ω * t) / t) ≤ exp (-ω^2 / (2 * α))`. -/
lemma gaussian_sinc_tail_bounds {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    let val := (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α / 2) * t ^ 2) * (Real.sin (ω * t) / t)
    0 ≤ 1 - val ∧ 1 - val ≤ Real.exp (-(ω ^ 2) / (2 * α)) := by
  intro val
  have ha : 0 < α / 2 := by positivity
  -- Step 1: Fubini on `Ioc 0 ω ×ˢ Ioi 0` gives:
  -- `∫_{t ∈ Ioi 0} e^{-(α/2) t²} (sin(ω t) / t) dt = ∫_{ξ ∈ Ioc 0 ω} (1/2) √(2π / α) e^{-ξ² / (2α)} dξ`!
  have hfubini :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α / 2) * t ^ 2) * (Real.sin (ω * t) / t) =
        ∫ ξ in Set.Ioc (0 : ℝ) ω,
          (1 / 2 : ℝ) * Real.sqrt (Real.pi / (α / 2)) * Real.exp (-(ξ ^ 2) / (2 * α)) := by
    have h_inner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
        Real.exp (-(α / 2) * t ^ 2) * (Real.sin (ω * t) / t) =
          ∫ ξ in Set.Ioc (0 : ℝ) ω, Real.exp (-(α / 2) * t ^ 2) * Real.cos (ξ * t) := by
      intro t ht
      have htpos : 0 < t := ht
      have htne : t ≠ 0 := ne_of_gt htpos
      rw [← intervalIntegral.integral_of_le (le_of_lt hω), intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) ω,
          HasDerivAt (fun x => Real.sin (x * t) / t) (Real.cos (ξ * t)) ξ := by
        intro ξ _
        have h1 : HasDerivAt (fun x => x * t) t ξ := by simpa using (hasDerivAt_id ξ).mul_const t
        have h2 : HasDerivAt (fun x => Real.sin (x * t)) (Real.cos (ξ * t) * t) ξ := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (ξ * t)).comp ξ h1
        have h3 := h2.div_const t
        simpa [mul_div_cancel_right₀ _ htne] using h3
      have hcont : Continuous (fun ξ => Real.cos (ξ * t)) := by fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 ω)
      simpa using hftc.symm
    rw [setIntegral_congr_fun measurableSet_Ioi h_inner_t]
    -- Apply Tonelli/Fubini `MeasureTheory.integral_integral_swap` on `(volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 ω))`!
    have hint_prod : Integrable (fun p : ℝ × ℝ => Real.exp (-(α / 2) * p.1 ^ 2) * Real.cos (p.2 * p.1))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) ω))) := by
      have h1 : Integrable (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (integrable_exp_neg_mul_sq ha).integrableOn
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) ω)) :=
        integrableOn_const (by simp)
      have hdom := h1.mul_prod h2
      refine hdom.mono' (by fun_prop) ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
      exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (Real.abs_cos_le_one _)
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc (fun ξ _ => ?_)
    have hcos := integral_Ioi_gaussian_cos ha ξ
    have h4a : 4 * (α / 2) = 2 * α := by ring
    rwa [h4a] at hcos
  -- Step 2: Total Gaussian integral on `Ioi 0` gives `1` after multiplying by `(2 / π) * (1/2) * √(2π / α)`!
  have hnorm_fac : (2 / Real.pi) * ((1 / 2 : ℝ) * Real.sqrt (Real.pi / (α / 2))) =
      Real.sqrt (2 / (Real.pi * α)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Real.pi / (α / 2) = 2 * Real.pi / α := by ring
    rw [h1]
    have hLHS_nn : 0 ≤ (2 / Real.pi) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / α)) := by positivity
    have hRHS_nn : 0 ≤ Real.sqrt (2 / (Real.pi * α)) := Real.sqrt_nonneg _
    have hsq : ((2 / Real.pi) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / α))) ^ 2 =
        (Real.sqrt (2 / (Real.pi * α))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hpi, ne_of_gt hα]
    nlinarith
  have hval_eq : val = Real.sqrt (2 / (Real.pi * α)) *
      ∫ ξ in Set.Ioc (0 : ℝ) ω, Real.exp (-(1 / (2 * α)) * ξ ^ 2) := by
    dsimp [val]
    rw [hfubini, integral_const_mul, ← mul_assoc, hnorm_fac]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc (fun ξ _ => ?_)
    congr 1; ring
  have htot : Real.sqrt (2 / (Real.pi * α)) *
      ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * α)) * ξ ^ 2) = 1 := by
    have hb : 0 < 1 / (2 * α) := by positivity
    rw [integral_gaussian_Ioi (1 / (2 * α))]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hLHS_nn : 0 ≤ Real.sqrt (2 / (Real.pi * α)) * (Real.sqrt (Real.pi / (1 / (2 * α))) / 2) := by positivity
    have hsq : (Real.sqrt (2 / (Real.pi * α)) * (Real.sqrt (Real.pi / (1 / (2 * α))) / 2)) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hpi, ne_of_gt hα]
    nlinarith
  -- Step 3: Split `Ioi 0 = Ioc 0 ω ∪ Ioi ω`!
  have hsplit_dom : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) ω ∪ Set.Ioi ω := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases hxw : x ≤ ω
      · exact Or.inl ⟨hx, hxw⟩
      · exact Or.inr (lt_of_not_ge hxw)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_trans hω hx
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) ω) (Set.Ioi ω) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, Set.mem_Ioi.mp hx2]
  have hint_g : Integrable (fun ξ : ℝ => Real.exp (-(1 / (2 * α)) * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hdiff : 1 - val = Real.sqrt (2 / (Real.pi * α)) *
      ∫ ξ in Set.Ioi ω, Real.exp (-(1 / (2 * α)) * ξ ^ 2) := by
    have hsplit_int : ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * α)) * ξ ^ 2) =
        (∫ ξ in Set.Ioc (0 : ℝ) ω, Real.exp (-(1 / (2 * α)) * ξ ^ 2)) +
        (∫ ξ in Set.Ioi ω, Real.exp (-(1 / (2 * α)) * ξ ^ 2)) := by
      rw [hsplit_dom, setIntegral_union hdisj measurableSet_Ioi hint_g.integrableOn hint_g.integrableOn]
    conv_lhs => rw [← htot, hval_eq, hsplit_int]
    ring
  rw [hdiff]
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg _)
      (setIntegral_nonneg measurableSet_Ioi (fun ξ _ => le_of_lt (Real.exp_pos _)))
  · -- **2-LINE ELEMENTARY TAIL BOUND**: for `ξ > ω > 0`, `ξ^2 ≥ ω^2 + (ξ - ω)^2`!
    have hpt : ∀ ξ ∈ Set.Ioi ω,
        Real.exp (-(1 / (2 * α)) * ξ ^ 2) ≤
          Real.exp (-(ω ^ 2) / (2 * α)) * Real.exp (-(1 / (2 * α)) * (ξ - ω) ^ 2) := by
      intro ξ hξ
      have hξw : ω < ξ := hξ
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : ω ^ 2 + (ξ - ω) ^ 2 ≤ ξ ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hsq (show 0 ≤ 2 * α by positivity)
      linarith [show -(1 / (2 * α)) * ξ ^ 2 = -(ξ ^ 2 / (2 * α)) by ring,
                show -(ω ^ 2) / (2 * α) + -(1 / (2 * α)) * (ξ - ω) ^ 2 = -((ω ^ 2 + (ξ - ω) ^ 2) / (2 * α)) by ring]
    have hshift : ∫ ξ in Set.Ioi ω, Real.exp (-(1 / (2 * α)) * (ξ - ω) ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * α)) * u ^ 2) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_indicator measurableSet_Ioi]
      have hind : (fun ξ : ℝ => Set.indicator (Set.Ioi ω) (fun x => Real.exp (-(1 / (2 * α)) * (x - ω) ^ 2)) ξ) =
          (fun ξ : ℝ => Set.indicator (Set.Ioi (0 : ℝ)) (fun u => Real.exp (-(1 / (2 * α)) * u ^ 2)) (ξ - ω)) := by
        funext ξ
        by_cases hξ : ω < ξ
        · have h0 : 0 < ξ - ω := sub_pos.mpr hξ
          simp [Set.indicator, hξ, h0]
        · have h0 : ¬ (0 < ξ - ω) := fun hc => hξ (sub_pos.mp hc)
          simp [Set.indicator, hξ, h0]
      rw [hind, MeasureTheory.integral_sub_right_eq_self]
    have hint_shift : IntegrableOn (fun ξ : ℝ => Real.exp (-(ω ^ 2) / (2 * α)) * Real.exp (-(1 / (2 * α)) * (ξ - ω) ^ 2))
        (Set.Ioi ω) := by
      refine Integrable.const_mul ?_ _
      exact (hint_g.comp_sub_right ω).integrableOn
    calc Real.sqrt (2 / (Real.pi * α)) * ∫ ξ in Set.Ioi ω, Real.exp (-(1 / (2 * α)) * ξ ^ 2)
        ≤ Real.sqrt (2 / (Real.pi * α)) *
            ∫ ξ in Set.Ioi ω, (Real.exp (-(ω ^ 2) / (2 * α)) * Real.exp (-(1 / (2 * α)) * (ξ - ω) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_g.integrableOn hint_shift measurableSet_Ioi hpt)
            (Real.sqrt_nonneg _)
      _ = Real.exp (-(ω ^ 2) / (2 * α)) *
            (Real.sqrt (2 / (Real.pi * α)) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * α)) * u ^ 2)) := by
          rw [integral_const_mul, hshift]; ring
      _ = Real.exp (-(ω ^ 2) / (2 * α)) := by rw [htot, mul_one]

/-- **4-LINE LARGE-`t` TAIL BOUND**: for `α > 0, T > 0`,
    `∫ t in Ioi T, exp (-(α/2) * t^2) / t ≤ (1 / (α * T^2)) * exp (-(α/2) * T^2)`. -/
lemma gaussian_div_t_tail_le {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    ∫ t in Set.Ioi T, Real.exp (-(α / 2) * t ^ 2) / t ≤
      (1 / (α * T ^ 2)) * Real.exp (-(α / 2) * T ^ 2) := by
  have hint_lhs : IntegrableOn (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2) / t) (Set.Ioi T) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2) / T) (Set.Ioi T) :=
      ((integrable_exp_neg_mul_sq (show 0 < α / 2 by positivity)).div_const T).integrableOn
    refine hdom.mono' ?_ ?_
    · exact ((Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2))).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
      have htpos : 0 < t := lt_trans hT ht
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) htpos)]
      exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hT (le_of_lt ht)
  -- Exact FTC on `Ioi T` for `f(t) = -exp(-(α/2) * t^2) / (α * T^2)`, derivative `= (t / T^2) * exp(-(α/2) * t^2)`!
  have hderiv : ∀ t ∈ Set.Ici T,
      HasDerivAt (fun x : ℝ => -(Real.exp (-(α / 2) * x ^ 2) / (α * T ^ 2)))
        ((t / T ^ 2) * Real.exp (-(α / 2) * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(α / 2) * x ^ 2) (-(α / 2) * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-(α / 2)))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(α / 2) * x ^ 2))
        (Real.exp (-(α / 2) * t ^ 2) * (-(α / 2) * (2 * t))) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp t h1
    have h3 := (h2.div_const (α * T ^ 2)).neg
    convert h3 using 1
    field_simp [ne_of_gt hα, ne_of_gt hT]
  have htend : Filter.Tendsto (fun x : ℝ => -(Real.exp (-(α / 2) * x ^ 2) / (α * T ^ 2)))
      Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun x : ℝ => -(α / 2) * x ^ 2) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      exact Filter.Tendsto.const_mul_atTop_of_neg (show -(α / 2) < 0 by linarith) h1
    have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-(α / 2) * x ^ 2)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa using (hexp.div_const (α * T ^ 2)).neg
  have hint_rhs : IntegrableOn (fun t : ℝ => (t / T ^ 2) * Real.exp (-(α / 2) * t ^ 2)) (Set.Ioi T) := by
    have hcont : Continuous (fun t : ℝ => -(Real.exp (-(α / 2) * t ^ 2) / (α * T ^ 2))) := by fun_prop
    exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
      (fun t ht => hderiv t (Set.Ioi_subset_Ici_self ht))
      (fun t ht => by have : 0 < t := lt_trans hT ht; positivity) htend
  have hftc : ∫ t in Set.Ioi T, (t / T ^ 2) * Real.exp (-(α / 2) * t ^ 2) =
      (1 / (α * T ^ 2)) * Real.exp (-(α / 2) * T ^ 2) := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_rhs htend
    linarith [show 0 - -(Real.exp (-(α / 2) * T ^ 2) / (α * T ^ 2)) =
      (1 / (α * T ^ 2)) * Real.exp (-(α / 2) * T ^ 2) by ring]
  rw [← hftc]
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi (fun t ht => ?_)
  have htpos : 0 < t := lt_trans hT ht
  have h1 : 1 / t ≤ t / T ^ 2 := by
    rw [div_le_div_iff₀ htpos (by positivity)]
    nlinarith [Set.mem_Ioi.mp ht]
  calc Real.exp (-(α / 2) * t ^ 2) / t = (1 / t) * Real.exp (-(α / 2) * t ^ 2) := by ring
    _ ≤ (t / T ^ 2) * Real.exp (-(α / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))

/-! ## Part 2: Spectral Decomposition & Contour-Free Hastings Exponential Clustering -/

section Clustering

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable local instance instCompleteSpaceHilb : CompleteSpace (Hilb ι) :=
  FiniteDimensional.complete ℂ (Hilb ι)

noncomputable local instance instCompleteSpaceOp : CompleteSpace (Op ι) :=
  FiniteDimensional.complete ℂ (Op ι)

noncomputable local instance instNormedAlgebraRatOp : NormedAlgebra ℚ (Op ι) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op ι)

/-- Action of `timeU H t` on any eigenvector `H v = (λ : ℂ) • v`:
    `timeU H t v = exp(I * t * λ) • v`! -/
lemma timeU_eigenvector {H : Op ι} {v : Hilb ι} {E : ℝ}
    (hv : H v = (E : ℂ) • v) (t : ℝ) :
    timeU H t v = Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) • v := by
  dsimp [timeU]
  have hpow : ∀ n : ℕ, (((Complex.I * (t : ℂ)) • H) ^ n) v = ((Complex.I * (t : ℂ) * (E : ℂ)) ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, ContinuousLinearMap.smul_apply,
          map_smul, hv, smul_smul, smul_smul, pow_succ']
      congr 1; ring
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  have hsum_op : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((Complex.I * (t : ℂ)) • H) ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm ?_
    have hreal : Summable (fun n : ℕ => ‖(Complex.I * (t : ℂ)) • H‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖(Complex.I * (t : ℂ)) • H‖)
    refine hreal.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos n)) (by positivity)
  have hsum_c : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (Complex.I * (t : ℂ) * (E : ℂ)) ^ n) := by
    refine Summable.of_norm ?_
    refine (Real.summable_pow_div_factorial ‖Complex.I * (t : ℂ) * (E : ℂ)‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_smul, norm_inv, Complex.norm_natCast, norm_pow, div_eq_inv_mul]
  have hmap1 : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • ((Complex.I * (t : ℂ)) • H) ^ n) v =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • ((Complex.I * (t : ℂ)) • H) ^ n) v :=
    (ContinuousLinearMap.apply ℂ (Hilb ι) v).map_tsum hsum_op
  have hmap2 : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (Complex.I * (t : ℂ) * (E : ℂ)) ^ n) • v =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • (Complex.I * (t : ℂ) * (E : ℂ)) ^ n) • v :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).map_tsum hsum_c
  rw [hmap1, hmap2]
  refine tsum_congr (fun n => ?_)
  rw [ContinuousLinearMap.smul_apply, hpow n, smul_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- **CONTOUR-FREE REAL-GAUSSIAN HASTINGS EXPONENTIAL CLUSTERING THEOREM (100% UNCONDITIONAL)**:
    For ANY finite-dimensional Hermitian Hamiltonian `H = ∑ j : J, h j` on ANY commutation graph `(J, N)`
    with weighted degree `W > 0`, unique ground state `Ω` (`‖Ω‖ = 1`, `H Ω = E₀ • Ω`) with spectral gap `γ > 0`,
    and ANY commuting observables `A, B` (`[A, B] = 0`) at commutation-graph distance `R`:
    For EVERY `μ > 0`, letting `W_A := ∑ j ∈ S_A, 2 ‖h j‖`:
    `‖⟨Ω, A B Ω⟩ - ⟨Ω, A Ω⟩ ⟨Ω, B Ω⟩‖ ≤
       ‖A‖ ‖B‖ * (1 + 2 * W_A / (π * W * (R + 1)) + (2 * e^μ * W + γ) / (π * μ * γ * (R + 1))) *
       exp (-(μ * γ / (2 * e^μ * W + γ)) * (R + 1))`! -/
theorem hastings_exponential_clustering {J : Type*} [Fintype J]
    (h : J → Op ι) (hSym : ∀ j, IsSelfAdjoint (h j))
    (N : J → Finset J)
    (hGraph : ∀ j k, k ∉ N j → commOp (h k) (h j) = 0)
    (Ω : Hilb ι) (hΩ_norm : ‖Ω‖ = 1) (E₀ γ : ℝ) (hγ : 0 < γ)
    (hΩ_eig : (∑ j : J, h j) Ω = (E₀ : ℂ) • Ω)
    (hGap : ∀ v : Hilb ι, inner ℂ Ω v = 0 → (E₀ + γ) * ‖v‖ ^ 2 ≤ (inner ℂ v ((∑ j : J, h j) v)).re)
    (A B : Op ι) (S_A S_B : Finset J)
    (hAB : commOp A B = 0)
    (hCommA : ∀ j, j ∉ S_A → commOp (h j) A = 0)
    (hCommB : ∀ j, j ∉ S_B → commOp (h j) B = 0)
    {W : ℝ} (hW_pos : 0 < W) (hW : ∀ j, ∑ k ∈ N j, 2 * ‖h k‖ ≤ W)
    {R : ℕ} (hDist : ∀ j ∈ S_A, DistAtLeast N S_B R j)
    {μ : ℝ} (hμ : 0 < μ) :
    let W_A : ℝ := ∑ j ∈ S_A, 2 * ‖h j‖
    ‖inner ℂ Ω ((A * B) Ω) - inner ℂ Ω (A Ω) * inner ℂ Ω (B Ω)‖ ≤
      ‖A‖ * ‖B‖ *
        (1 + (2 * W_A) / (Real.pi * W * ((R + 1 : ℕ) : ℝ)) +
          (2 * Real.exp μ * W + γ) / (Real.pi * μ * γ * ((R + 1 : ℕ) : ℝ))) *
        Real.exp (-(μ * γ / (2 * Real.exp μ * W + γ)) * ((R + 1 : ℕ) : ℝ)) := by
  intro W_A
  let H : Op ι := ∑ j : J, h j
  have hH : IsSelfAdjoint H := by
    dsimp [H]; rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [← ContinuousLinearMap.star_eq_adjoint]; exact (hSym j).star_eq)
  have hH_sym : H.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH
  -- Diagonalize `H` in an orthonormal eigenbasis `b : OrthonormalBasis (Fin n) ℂ (Hilb ι)`.
  let n := Module.finrank ℂ (Hilb ι)
  let b : OrthonormalBasis (Fin n) ℂ (Hilb ι) := hH_sym.eigenvectorBasis rfl
  let E : Fin n → ℝ := hH_sym.eigenvalues rfl
  have hb_eig : ∀ k : Fin n, H (b k) = (E k : ℂ) • b k := fun k => by
    have h1 : H (b k) = (E k : ℝ) • b k := hH_sym.apply_eigenvectorBasis rfl k
    rw [h1, ← algebraMap_smul ℂ (E k) (b k)]
    rfl
  -- Subtract ground-state expectation from `A`: `A₀ := A - ⟨Ω, A Ω⟩ • 1`.
  let μA : ℂ := inner ℂ Ω (A Ω)
  let A₀ : Op ι := A - μA • (1 : Op ι)
  have hA₀_exp : inner ℂ Ω (A₀ Ω) = 0 := by
    dsimp [A₀, μA]
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
        inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ_norm]
    simp
  have hA₀_norm_Ω : ‖A₀ Ω‖ ≤ ‖A‖ := by
    have hsq : ‖A₀ Ω‖ ^ 2 + ‖μA‖ ^ 2 = ‖A Ω‖ ^ 2 := by
      have hdecomp : A Ω = A₀ Ω + μA • Ω := by
        dsimp [A₀]; simp [sub_add_cancel]
      have horth : inner ℂ (A₀ Ω) (μA • Ω) = 0 := by
        rw [inner_smul_right, ← inner_conj_symm, hA₀_exp]; simp
      have hpyth : ‖A₀ Ω + μA • Ω‖ ^ 2 = ‖A₀ Ω‖ ^ 2 + ‖μA • Ω‖ ^ 2 := by
        have hc : (algebraMap ℝ ℂ (‖A₀ Ω + μA • Ω‖ ^ 2)) = (algebraMap ℝ ℂ (‖A₀ Ω‖ ^ 2 + ‖μA • Ω‖ ^ 2)) := by
          rw [map_add, map_pow, map_pow, map_pow,
              ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
              ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          rw [inner_add_left, inner_add_right, inner_add_right, horth]
          have horth2 : inner ℂ (μA • Ω) (A₀ Ω) = 0 := by
            rw [← inner_conj_symm, horth, map_zero]
          rw [horth2]; ring
        exact Complex.ofReal_injective hc
      rw [← hdecomp, norm_smul, hΩ_norm, mul_one] at hpyth
      exact hpyth.symm
    have hle : ‖A Ω‖ ≤ ‖A‖ := by simpa [hΩ_norm] using A.le_opNorm Ω
    nlinarith [sq_nonneg ‖μA‖, norm_nonneg (A₀ Ω), norm_nonneg (A Ω), norm_nonneg A]
  have hA₀star_norm_Ω : ‖(star A₀) Ω‖ ≤ ‖A‖ := by
    have hA₀star_exp : inner ℂ Ω ((star A₀) Ω) = 0 := by
      change inner ℂ Ω (A₀.adjoint Ω) = 0
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hA₀_exp, map_zero]
    have hsq : ‖(star A₀) Ω‖ ^ 2 + ‖star μA‖ ^ 2 = ‖(star A) Ω‖ ^ 2 := by
      have hdecomp : (star A) Ω = (star A₀) Ω + (star μA) • Ω := by
        have hst : star A₀ = star A - (star μA) • (1 : Op ι) := by
          apply ContinuousLinearMap.ext; intro v
          refine ext_inner_left ℂ (fun u => ?_)
          change inner ℂ u (A₀.adjoint v) = inner ℂ u (A.adjoint v - (starRingEnd ℂ μA) • v)
          rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
              ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
          dsimp [A₀]
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.one_apply, inner_sub_left, inner_smul_left]
        rw [hst]; simp [sub_add_cancel]
      have horth : inner ℂ ((star A₀) Ω) ((star μA) • Ω) = 0 := by
        rw [inner_smul_right, ← inner_conj_symm, hA₀star_exp]; simp
      have hpyth : ‖(star A₀) Ω + (star μA) • Ω‖ ^ 2 = ‖(star A₀) Ω‖ ^ 2 + ‖(star μA) • Ω‖ ^ 2 := by
        have hc : (algebraMap ℝ ℂ (‖(star A₀) Ω + (star μA) • Ω‖ ^ 2)) =
            (algebraMap ℝ ℂ (‖(star A₀) Ω‖ ^ 2 + ‖(star μA) • Ω‖ ^ 2)) := by
          rw [map_add, map_pow, map_pow, map_pow,
              ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
              ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          rw [inner_add_left, inner_add_right, inner_add_right, horth]
          have horth2 : inner ℂ ((star μA) • Ω) ((star A₀) Ω) = 0 := by
            rw [← inner_conj_symm, horth, map_zero]
          rw [horth2]; ring
        exact Complex.ofReal_injective hc
      rw [← hdecomp, norm_smul, hΩ_norm, mul_one] at hpyth
      exact hpyth.symm
    have hle : ‖(star A) Ω‖ ≤ ‖A‖ := by
      have h1 := (star A).le_opNorm Ω
      have hns : ‖star A‖ = ‖A‖ := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact ContinuousLinearMap.adjoint.norm_map A
      rw [hΩ_norm, mul_one, hns] at h1
      exact h1
    nlinarith [sq_nonneg ‖star μA‖, norm_nonneg ((star A₀) Ω), norm_nonneg ((star A) Ω), norm_nonneg A]
  -- Covariance equals `⟨Ω, A₀ B Ω⟩ = ⟨Ω, B A₀ Ω⟩` (since `[A, B] = 0`!).
  let cov : ℂ := inner ℂ Ω ((A * B) Ω) - inner ℂ Ω (A Ω) * inner ℂ Ω (B Ω)
  have hcov_AB : cov = inner ℂ Ω ((A₀ * B) Ω) := by
    dsimp [cov, A₀, μA]
    rw [sub_mul, ContinuousLinearMap.sub_apply, inner_sub_right]
    congr 1
    simp [ContinuousLinearMap.smul_apply, inner_smul_right]
  have hA₀B_comm : A₀ * B = B * A₀ := by
    dsimp [A₀]
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have h1 : A * B = B * A := sub_eq_zero.mp hAB
    rw [h1]
  have hcov_BA : cov = inner ℂ Ω ((B * A₀) Ω) := by rw [hcov_AB, hA₀B_comm]
  -- Spectral coefficients `c k := ⟨Ω, A₀ (b k)⟩ ⟨b k, B Ω⟩` and `d k := ⟨Ω, B (b k)⟩ ⟨b k, A₀ Ω⟩`!
  let c : Fin n → ℂ := fun k => inner ℂ Ω (A₀ (b k)) * inner ℂ (b k) (B Ω)
  let d : Fin n → ℂ := fun k => inner ℂ Ω (B (b k)) * inner ℂ (b k) (A₀ Ω)
  have hsum_c : ∑ k : Fin n, c k = cov := by
    rw [hcov_AB]
    have hrep := b.sum_repr' (B Ω)
    have happ : A₀ (B Ω) = ∑ k : Fin n, inner ℂ (b k) (B Ω) • A₀ (b k) := by
      conv_lhs => rw [← hrep]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun k _ => map_smul A₀ _ _)
    change ∑ k : Fin n, inner ℂ Ω (A₀ (b k)) * inner ℂ (b k) (B Ω) = inner ℂ Ω (A₀ (B Ω))
    rw [happ, inner_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_smul_right, mul_comm]
  have hsum_d : ∑ k : Fin n, d k = cov := by
    rw [hcov_BA]
    have hrep := b.sum_repr' (A₀ Ω)
    have happ : B (A₀ Ω) = ∑ k : Fin n, inner ℂ (b k) (A₀ Ω) • B (b k) := by
      conv_lhs => rw [← hrep]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun k _ => map_smul B _ _)
    change ∑ k : Fin n, inner ℂ Ω (B (b k)) * inner ℂ (b k) (A₀ Ω) = inner ℂ Ω (B (A₀ Ω))
    rw [happ, inner_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_smul_right, mul_comm]
  -- Key spectral dichotomy: for every `k : Fin n`, EITHER `c k = 0 ∧ d k = 0` OR `γ ≤ E k - E₀`!
  have hspec_dichot : ∀ k : Fin n, (c k = 0 ∧ d k = 0) ∨ γ ≤ E k - E₀ := by
    intro k
    by_cases heq : E k = E₀
    · left
      -- `v := b k - ⟨Ω, b k⟩ • Ω` is orthogonal to `Ω` AND satisfies `H v = E₀ • v`, so `v = 0`!
      let v : Hilb ι := b k - inner ℂ Ω (b k) • Ω
      have hv_orth : inner ℂ Ω v = 0 := by
        dsimp [v]
        have h1c : (RCLike.ofReal (1 : ℝ) : ℂ) = 1 := by simp
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ_norm,
            h1c, one_pow, mul_one, sub_self]
      have hHΩ : H Ω = (E₀ : ℂ) • Ω := hΩ_eig
      have hv_eig : H v = (E₀ : ℂ) • v := by
        rw [show v = b k - inner ℂ Ω (b k) • Ω from rfl, map_sub, map_smul,
            hb_eig k, heq, hHΩ, smul_sub, smul_smul, smul_smul, mul_comm]
      have hgv := hGap v hv_orth
      change (E₀ + γ) * ‖v‖ ^ 2 ≤ (inner ℂ v (H v)).re at hgv
      rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hgv
      change (E₀ + γ) * ‖v‖ ^ 2 ≤ ((E₀ : ℂ) * ((‖v‖ : ℂ) ^ 2)).re at hgv
      have hre_v : ((E₀ : ℂ) * ((‖v‖ : ℂ) ^ 2)).re = E₀ * ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre_v] at hgv
      have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v‖]))
      have hbk : b k = inner ℂ Ω (b k) • Ω := sub_eq_zero.mp hv0
      constructor
      · dsimp [c]; rw [hbk, map_smul, inner_smul_right, hA₀_exp, mul_zero, zero_mul]
      · dsimp [d]; rw [hbk, inner_smul_left, hA₀_exp, mul_zero, mul_zero]
    · right
      -- Distinct eigenvalues of self-adjoint `H` force `⟨Ω, b k⟩ = 0`!
      have horth : inner ℂ Ω (b k) = 0 := by
        have h1 : inner ℂ (H Ω) (b k) = inner ℂ Ω (H (b k)) := hH_sym Ω (b k)
        rw [hΩ_eig, hb_eig k, inner_smul_left, inner_smul_right] at h1
        have hsub : (((E₀ - E k : ℝ) : ℂ)) * inner ℂ Ω (b k) = 0 := by
          simp only [Complex.conj_ofReal] at h1
          push_cast; linear_combination h1
        have hne : (((E₀ - E k : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm heq)
        exact (mul_eq_zero.mp hsub).resolve_left hne
      have hgv := hGap (b k) horth
      change (E₀ + γ) * ‖b k‖ ^ 2 ≤ (inner ℂ (b k) (H (b k))).re at hgv
      have h1c : (RCLike.ofReal (1 : ℝ) : ℂ) = 1 := by simp
      rw [hb_eig k, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 k,
          h1c, one_pow, one_pow, mul_one, mul_one, Complex.ofReal_re] at hgv
      linarith
  -- Cauchy–Schwarz bounds on `∑ ‖c k‖ ≤ ‖A‖ * ‖B‖` and `∑ ‖d k‖ ≤ ‖A‖ * ‖B‖`!
  have hsum_norm_c : ∑ k : Fin n, ‖c k‖ ≤ ‖A‖ * ‖B‖ := by
    have hcs : (∑ k : Fin n, ‖inner ℂ Ω (A₀ (b k))‖ * ‖inner ℂ (b k) (B Ω)‖) ^ 2 ≤
        (∑ k : Fin n, ‖inner ℂ Ω (A₀ (b k))‖ ^ 2) * (∑ k : Fin n, ‖inner ℂ (b k) (B Ω)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hparse1 : ∑ k : Fin n, ‖inner ℂ Ω (A₀ (b k))‖ ^ 2 = ‖(star A₀) Ω‖ ^ 2 := by
      have hrew : ∀ k : Fin n, ‖inner ℂ Ω (A₀ (b k))‖ = ‖inner ℂ (b k) ((star A₀) Ω)‖ := fun k => by
        change ‖inner ℂ Ω (A₀ (b k))‖ = ‖inner ℂ (b k) (A₀.adjoint Ω)‖
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
      simp_rw [hrew]
      exact b.sum_sq_norm_inner_right ((star A₀) Ω)
    have hparse2 : ∑ k : Fin n, ‖inner ℂ (b k) (B Ω)‖ ^ 2 = ‖B Ω‖ ^ 2 :=
      b.sum_sq_norm_inner_right (B Ω)
    rw [hparse1, hparse2] at hcs
    have hBΩ : ‖B Ω‖ ≤ ‖B‖ := by simpa [hΩ_norm] using B.le_opNorm Ω
    have hsum_eq : ∑ k : Fin n, ‖c k‖ = ∑ k : Fin n, ‖inner ℂ Ω (A₀ (b k))‖ * ‖inner ℂ (b k) (B Ω)‖ :=
      Finset.sum_congr rfl (fun k _ => norm_mul _ _)
    rw [hsum_eq]
    have hnonneg : 0 ≤ ∑ k : Fin n, ‖inner ℂ Ω (A₀ (b k))‖ * ‖inner ℂ (b k) (B Ω)‖ :=
      Finset.sum_nonneg (fun k _ => by positivity)
    have hprod_le : ‖(star A₀) Ω‖ * ‖B Ω‖ ≤ ‖A‖ * ‖B‖ :=
      mul_le_mul hA₀star_norm_Ω hBΩ (norm_nonneg _) (norm_nonneg _)
    have hsq_le : (∑ k : Fin n, ‖inner ℂ Ω (A₀ (b k))‖ * ‖inner ℂ (b k) (B Ω)‖) ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
      have h1 : ‖(star A₀) Ω‖ ^ 2 * ‖B Ω‖ ^ 2 = (‖(star A₀) Ω‖ * ‖B Ω‖) ^ 2 := by ring
      rw [h1] at hcs
      have h2 : (‖(star A₀) Ω‖ * ‖B Ω‖) ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod_le 2
      exact le_trans hcs h2
    exact (sq_le_sq₀ hnonneg (by positivity)).mp hsq_le
  have hsum_norm_d : ∑ k : Fin n, ‖d k‖ ≤ ‖A‖ * ‖B‖ := by
    have hcs : (∑ k : Fin n, ‖inner ℂ Ω (B (b k))‖ * ‖inner ℂ (b k) (A₀ Ω)‖) ^ 2 ≤
        (∑ k : Fin n, ‖inner ℂ Ω (B (b k))‖ ^ 2) * (∑ k : Fin n, ‖inner ℂ (b k) (A₀ Ω)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hparse1 : ∑ k : Fin n, ‖inner ℂ Ω (B (b k))‖ ^ 2 = ‖(star B) Ω‖ ^ 2 := by
      have hrew : ∀ k : Fin n, ‖inner ℂ Ω (B (b k))‖ = ‖inner ℂ (b k) ((star B) Ω)‖ := fun k => by
        change ‖inner ℂ Ω (B (b k))‖ = ‖inner ℂ (b k) (B.adjoint Ω)‖
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
      simp_rw [hrew]
      exact b.sum_sq_norm_inner_right ((star B) Ω)
    have hparse2 : ∑ k : Fin n, ‖inner ℂ (b k) (A₀ Ω)‖ ^ 2 = ‖A₀ Ω‖ ^ 2 :=
      b.sum_sq_norm_inner_right (A₀ Ω)
    rw [hparse1, hparse2] at hcs
    have hBstar : ‖(star B) Ω‖ ≤ ‖B‖ := by
      have h1 := (star B).le_opNorm Ω
      have hns : ‖star B‖ = ‖B‖ := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact ContinuousLinearMap.adjoint.norm_map B
      rw [hΩ_norm, mul_one, hns] at h1
      exact h1
    have hsum_eq : ∑ k : Fin n, ‖d k‖ = ∑ k : Fin n, ‖inner ℂ Ω (B (b k))‖ * ‖inner ℂ (b k) (A₀ Ω)‖ :=
      Finset.sum_congr rfl (fun k _ => norm_mul _ _)
    rw [hsum_eq]
    have hnonneg : 0 ≤ ∑ k : Fin n, ‖inner ℂ Ω (B (b k))‖ * ‖inner ℂ (b k) (A₀ Ω)‖ :=
      Finset.sum_nonneg (fun k _ => by positivity)
    have hprod_le : ‖(star B) Ω‖ * ‖A₀ Ω‖ ≤ ‖B‖ * ‖A‖ :=
      mul_le_mul hBstar hA₀_norm_Ω (norm_nonneg _) (norm_nonneg _)
    have hsq_le : (∑ k : Fin n, ‖inner ℂ Ω (B (b k))‖ * ‖inner ℂ (b k) (A₀ Ω)‖) ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
      have h1 : ‖(star B) Ω‖ ^ 2 * ‖A₀ Ω‖ ^ 2 = (‖(star B) Ω‖ * ‖A₀ Ω‖) ^ 2 := by ring
      rw [h1] at hcs
      have h2 : (‖(star B) Ω‖ * ‖A₀ Ω‖) ^ 2 ≤ (‖B‖ * ‖A‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod_le 2
      have h3 : (‖B‖ * ‖A‖) ^ 2 = (‖A‖ * ‖B‖) ^ 2 := by ring
      exact le_trans hcs (h3 ▸ h2)
    exact (sq_le_sq₀ hnonneg (by positivity)).mp hsq_le
  -- Define `f(t) := ⟨Ω, [τ_t(A), B] Ω⟩` and prove `f(t) - f(-t) = -2i ∑_k (c k + d k) sin((E k - E₀) t)`!
  let f : ℝ → ℂ := fun t => inner ℂ Ω ((commOp (tauOp H t A) B) Ω)
  have hf_odd : ∀ t : ℝ,
      f t - f (-t) = (-2 * Complex.I) * ∑ k : Fin n, (c k + d k) * ((Real.sin ((E k - E₀) * t) : ℝ) : ℂ) := by
    intro t
    have hcomm_eq : ∀ s : ℝ, commOp (tauOp H s A) B = commOp (tauOp H s A₀) B := fun s => by
      have htau1 : tauOp H s (1 : Op ι) = 1 := by
        dsimp [tauOp]; rw [mul_one, timeU_mul_neg]
      have htau_sub : tauOp H s A₀ = tauOp H s A - μA • (1 : Op ι) := by
        dsimp [A₀]
        rw [tauOp_sub]
        congr 1
        dsimp [tauOp]
        rw [mul_smul_comm, smul_mul_assoc, mul_one, timeU_mul_neg]
      rw [htau_sub]
      apply ContinuousLinearMap.ext; intro v
      simp [commOp, ContinuousLinearMap.mul_apply, map_sub, map_smul]
    have hf_spec : ∀ s : ℝ,
        f s = ∑ k : Fin n,
          (c k * Complex.exp (-Complex.I * ((E k - E₀) * s : ℝ)) -
           d k * Complex.exp (Complex.I * ((E k - E₀) * s : ℝ))) := by
      intro s
      dsimp [f]
      rw [hcomm_eq s]
      dsimp [commOp]
      rw [ContinuousLinearMap.sub_apply, inner_sub_right]
      -- First term: `⟨Ω, τ_s(A₀) (B Ω)⟩ = ∑ k, c k * exp(-I (E k - E₀) s)`!
      have hterm1 : inner ℂ Ω ((tauOp H s A₀ * B) Ω) =
          ∑ k : Fin n, c k * Complex.exp (-Complex.I * ((E k - E₀) * s : ℝ)) := by
        dsimp [tauOp]
        have h1 : inner ℂ Ω ((timeU H s * A₀ * timeU H (-s) * B) Ω) =
            inner ℂ (timeU H (-s) Ω) (A₀ (timeU H (-s) (B Ω))) := by
          have hstar : star (timeU H s) = timeU H (-s) := star_timeU hH s
          change inner ℂ Ω (timeU H s (A₀ (timeU H (-s) (B Ω)))) = _
          rw [← ContinuousLinearMap.adjoint_inner_left]
          change inner ℂ ((star (timeU H s)) Ω) _ = _
          rw [hstar]
        rw [h1, timeU_eigenvector hΩ_eig (-s), inner_smul_left]
        have hrep := b.sum_repr' (B Ω)
        have happ : A₀ (timeU H (-s) (B Ω)) =
            ∑ k : Fin n, (inner ℂ (b k) (B Ω) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (E k : ℂ))) • A₀ (b k) := by
          conv_lhs => rw [← hrep]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [map_smul, timeU_eigenvector (hb_eig k) (-s), smul_smul, map_smul]
        rw [happ, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [inner_smul_right]
        dsimp [c]
        have hconj : (starRingEnd ℂ) (Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (E₀ : ℂ))) =
            Complex.exp (Complex.I * (s : ℂ) * (E₀ : ℂ)) := by
          rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
          push_cast; ring
        rw [hconj]
        have hexp_mul : Complex.exp (Complex.I * (s : ℂ) * (E₀ : ℂ)) *
            Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (E k : ℂ)) =
            Complex.exp (-Complex.I * ((E k - E₀) * s : ℝ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hexp_mul]; ring
      -- Second term: `⟨Ω, B (τ_s(A₀) Ω)⟩ = ∑ k, d k * exp(I (E k - E₀) s)`!
      have hterm2 : inner ℂ Ω ((B * tauOp H s A₀) Ω) =
          ∑ k : Fin n, d k * Complex.exp (Complex.I * ((E k - E₀) * s : ℝ)) := by
        dsimp [tauOp]
        change inner ℂ Ω (B (timeU H s (A₀ (timeU H (-s) Ω)))) = _
        rw [timeU_eigenvector hΩ_eig (-s), map_smul, map_smul, map_smul, inner_smul_right]
        have hrep := b.sum_repr' (A₀ Ω)
        have happ : B (timeU H s (A₀ Ω)) =
            ∑ k : Fin n, (inner ℂ (b k) (A₀ Ω) * Complex.exp (Complex.I * (s : ℂ) * (E k : ℂ))) • B (b k) := by
          conv_lhs => rw [← hrep]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [map_smul, timeU_eigenvector (hb_eig k) s, smul_smul, map_smul]
        rw [happ, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [inner_smul_right]
        dsimp [d]
        have hexp_mul : Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (E₀ : ℂ)) *
            Complex.exp (Complex.I * (s : ℂ) * (E k : ℂ)) =
            Complex.exp (Complex.I * ((E k - E₀) * s : ℝ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hexp_mul]; ring
      rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
    rw [hf_spec t, hf_spec (-t), ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    let θ : ℝ := (E k - E₀) * t
    have hsin : Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
        (-2 * Complex.I) * ((Real.sin θ : ℝ) : ℂ) := by
      have h1 : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hneg_arg : ((E k - E₀) * (-t) : ℝ) = -θ := by dsimp [θ]; ring
    rw [show ((E k - E₀) * t : ℝ) = θ from rfl, hneg_arg, Complex.ofReal_neg]
    have h1 : Complex.exp (-Complex.I * -(θ : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by congr 1; ring
    have h2 : Complex.exp (Complex.I * -(θ : ℂ)) = Complex.exp (-Complex.I * (θ : ℂ)) := by congr 1; ring
    rw [h1, h2]
    linear_combination (c k + d k) * hsin
  -- Now choose optimal parameters:
  -- `T := μ * (R + 1) / (e^μ * W + γ / 2)`, `α := γ / T`!
  let T : ℝ := μ * ((R + 1 : ℕ) : ℝ) / (Real.exp μ * W + γ / 2)
  have hT_pos : 0 < T := by positivity
  let α : ℝ := γ / T
  have hα_pos : 0 < α := by positivity
  -- Key exponent identity: `γ² / (2α) = α T² / 2 = μ γ (R + 1) / (2 e^μ W + γ)`!
  let expo : ℝ := (μ * γ / (2 * Real.exp μ * W + γ)) * ((R + 1 : ℕ) : ℝ)
  have hexp_spec : γ ^ 2 / (2 * α) = expo := by
    dsimp [α, T, expo]
    have hden : 2 * Real.exp μ * W + γ ≠ 0 := by positivity
    have hden2 : Real.exp μ * W + γ / 2 ≠ 0 := by positivity
    field_simp [ne_of_gt hγ, ne_of_gt hμ, hden, hden2]
  have hexp_tail : (α / 2) * T ^ 2 = expo := by
    dsimp [α, T, expo]
    have hden : 2 * Real.exp μ * W + γ ≠ 0 := by positivity
    have hden2 : Real.exp μ * W + γ / 2 ≠ 0 := by positivity
    field_simp [ne_of_gt hγ, ne_of_gt hμ, hden, hden2]
  have hexp_LR : Real.exp μ * W * T - μ * ((R + 1 : ℕ) : ℝ) = -expo := by
    dsimp [T, expo]
    have hden : 2 * Real.exp μ * W + γ ≠ 0 := by positivity
    have hden2 : Real.exp μ * W + γ / 2 ≠ 0 := by positivity
    field_simp [hden, hden2]
    ring
  -- Integrability of each sinc term on `Ioi 0`:
  have hint_sinc : ∀ ω : ℝ,
      IntegrableOn (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2) * (Real.sin (ω * t) / t)) (Set.Ioi (0 : ℝ)) := by
    intro ω
    have hdom : IntegrableOn (fun t : ℝ => |ω| * Real.exp (-(α / 2) * t ^ 2)) (Set.Ioi (0 : ℝ)) :=
      ((integrable_exp_neg_mul_sq (show 0 < α / 2 by positivity)).const_mul |ω|).integrableOn
    refine hdom.mono' ?_ ?_
    · exact ((Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2))).mul
        ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).div measurable_id)).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
      have htpos : 0 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos htpos]
      have hsin : |Real.sin (ω * t)| / t ≤ |ω| := by
        rw [div_le_iff₀ htpos]
        calc |Real.sin (ω * t)| ≤ |ω * t| := Real.abs_sin_le_abs
          _ = |ω| * t := by rw [abs_mul, abs_of_pos htpos]
      calc Real.exp (-(α / 2) * t ^ 2) * (|Real.sin (ω * t)| / t)
          ≤ Real.exp (-(α / 2) * t ^ 2) * |ω| := mul_le_mul_of_nonneg_left hsin (le_of_lt (Real.exp_pos _))
        _ = |ω| * Real.exp (-(α / 2) * t ^ 2) := mul_comm _ _
  -- Exact Gaussian-sinc approximation of `cov`:
  let I_f : ℂ := (Complex.I / (2 * (Real.pi : ℂ))) *
      ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ))
  have hI_f_eq : I_f = (1 / 2 : ℂ) * ∑ k : Fin n, (c k + d k) *
      (((2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ) := by
    dsimp [I_f]
    have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
        ((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ)) =
          ∑ k : Fin n, ((-2 * Complex.I) * (c k + d k)) *
            ((Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ) := by
      intro t _
      rw [hf_odd t, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by push_cast; ring)
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        IntegrableOn (fun t : ℝ => ((-2 * Complex.I) * (c k + d k)) *
          ((Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) := by
      intro k _
      exact ((hint_sinc (E k - E₀)).ofReal).const_mul _
    rw [integral_finset_sum _ hint_k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul]
    have hofR : (∫ t in Set.Ioi (0 : ℝ),
        ((Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ)) =
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ) :=
      ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM (hint_sinc (E k - E₀))
    rw [hofR]
    have hI2 : Complex.I * (-2 * Complex.I) = 2 := by
      rw [← mul_assoc, mul_comm Complex.I (-2), mul_assoc, Complex.I_mul_I]; ring
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Real.pi_pos
    have hsc : Complex.I / (2 * (Real.pi : ℂ)) * (-2 * Complex.I) = (1 / 2 : ℂ) * (2 / (Real.pi : ℂ)) := by
      calc Complex.I / (2 * (Real.pi : ℂ)) * (-2 * Complex.I)
          = (Complex.I * (-2 * Complex.I)) / (2 * (Real.pi : ℂ)) := by ring
        _ = 2 / (2 * (Real.pi : ℂ)) := by rw [hI2]
        _ = (1 / 2 : ℂ) * (2 / (Real.pi : ℂ)) := by field_simp [hpi_ne]
    push_cast
    calc Complex.I / (2 * (Real.pi : ℂ)) *
          (-2 * Complex.I * (c k + d k) *
            ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ))
        = (Complex.I / (2 * (Real.pi : ℂ)) * (-2 * Complex.I)) *
            ((c k + d k) *
              ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ)) := by ring
      _ = ((1 / 2 : ℂ) * (2 / (Real.pi : ℂ))) *
            ((c k + d k) *
              ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ)) := by rw [hsc]
      _ = (1 / 2 : ℂ) *
            ((c k + d k) *
              (2 / (Real.pi : ℂ) *
                ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ))) := by ring
  -- Step A: Spectral approximation error `‖cov - I_f‖ ≤ ‖A‖ * ‖B‖ * exp(-expo)`!
  have herr_spec : ‖cov - I_f‖ ≤ ‖A‖ * ‖B‖ * Real.exp (-expo) := by
    have hcov_half : cov = (1 / 2 : ℂ) * ∑ k : Fin n, (c k + d k) := by
      rw [Finset.sum_add_distrib, hsum_c, hsum_d]; ring
    rw [hcov_half, hI_f_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf_norm]
    calc (1 / 2 : ℝ) * ‖∑ k : Fin n, ((c k + d k) - (c k + d k) *
            (((2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ))‖
        ≤ (1 / 2 : ℝ) * ∑ k : Fin n, ‖(c k + d k) *
            ((1 - (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ)‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))) (by positivity)
          have : (c k + d k) - (c k + d k) * (((2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ) =
            (c k + d k) * ((1 - (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ) := by push_cast; ring
          rw [this]
      _ ≤ (1 / 2 : ℝ) * ∑ k : Fin n, ((‖c k‖ + ‖d k‖) * Real.exp (-expo)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => ?_)) (by positivity)
          rcases hspec_dichot k with ⟨hc0, hd0⟩ | hEk
          · rw [hc0, hd0, add_zero, zero_mul, norm_zero, add_zero, zero_mul]
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hω_pos : 0 < E k - E₀ := lt_of_lt_of_le hγ hEk
            have ⟨hlo, hhi⟩ := gaussian_sinc_tail_bounds hα_pos hω_pos
            rw [abs_of_nonneg hlo]
            have hexp_le : Real.exp (-((E k - E₀) ^ 2) / (2 * α)) ≤ Real.exp (-expo) := by
              rw [← hexp_spec]
              refine Real.exp_le_exp.mpr ?_
              have hsq : γ ^ 2 ≤ (E k - E₀) ^ 2 := by nlinarith
              have := div_le_div_of_nonneg_right hsq (show 0 ≤ 2 * α by positivity)
              linarith [show -((E k - E₀) ^ 2) / (2 * α) = -((E k - E₀) ^ 2 / (2 * α)) by ring,
                        show -(γ ^ 2 / (2 * α)) = -(γ ^ 2) / (2 * α) by ring]
            exact mul_le_mul (norm_add_le _ _) (le_trans hhi hexp_le) hlo (by positivity)
      _ = (1 / 2 : ℝ) * ((∑ k : Fin n, ‖c k‖) + (∑ k : Fin n, ‖d k‖)) * Real.exp (-expo) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]; ring
      _ ≤ (1 / 2 : ℝ) * (‖A‖ * ‖B‖ + ‖A‖ * ‖B‖) * Real.exp (-expo) := by
          have := add_le_add hsum_norm_c hsum_norm_d
          nlinarith [Real.exp_pos (-expo)]
      _ = ‖A‖ * ‖B‖ * Real.exp (-expo) := by ring
  -- Step B: Bound `‖I_f‖` by splitting `Ioi 0 = Ioc 0 T ∪ Ioi T`!
  have hf_bound_triv : ∀ t : ℝ, ‖f t‖ ≤ 2 * ‖A‖ * ‖B‖ := fun t => by
    dsimp [f]
    calc ‖inner ℂ Ω ((commOp (tauOp H t A) B) Ω)‖
        ≤ ‖Ω‖ * ‖(commOp (tauOp H t A) B) Ω‖ := norm_inner_le_norm _ _
      _ ≤ ‖Ω‖ * (‖commOp (tauOp H t A) B‖ * ‖Ω‖) :=
          mul_le_mul_of_nonneg_left ((commOp (tauOp H t A) B).le_opNorm Ω) (norm_nonneg _)
      _ = ‖commOp (tauOp H t A) B‖ := by rw [hΩ_norm, mul_one, one_mul]
      _ ≤ 2 * ‖tauOp H t A‖ * ‖B‖ := comm_norm_le_two_mul _ _
      _ = 2 * ‖A‖ * ‖B‖ := by rw [norm_tauOp hH t]
  have hf_bound_LR : ∀ t : ℝ,
      ‖f t‖ ≤ 2 * ‖A‖ * ‖B‖ * (W_A / W) * ((W * |t|) ^ (R + 1) / ((R + 1).factorial : ℝ)) := fun t => by
    dsimp [f]
    have h1 : ‖inner ℂ Ω ((commOp (tauOp H t A) B) Ω)‖ ≤ ‖commOp (tauOp H t A) B‖ := by
      calc ‖inner ℂ Ω ((commOp (tauOp H t A) B) Ω)‖
          ≤ ‖Ω‖ * ‖(commOp (tauOp H t A) B) Ω‖ := norm_inner_le_norm _ _
        _ ≤ ‖Ω‖ * (‖commOp (tauOp H t A) B‖ * ‖Ω‖) :=
            mul_le_mul_of_nonneg_left ((commOp (tauOp H t A) B).le_opNorm Ω) (norm_nonneg _)
        _ = ‖commOp (tauOp H t A) B‖ := by rw [hΩ_norm, mul_one, one_mul]
    exact le_trans h1 (general_lieb_robinson_factorial h hSym N hGraph A B S_A S_B hAB hCommA hCommB hW_pos hW hDist t)
  have hint_f : IntegrableOn
      (fun t : ℝ => ((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
    have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
        ((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ)) =
          ∑ k : Fin n, ((-2 * Complex.I) * (c k + d k)) *
            ((Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ) := by
      intro t _
      rw [hf_odd t, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by push_cast; ring)
    have hsum_int : IntegrableOn
        (fun t : ℝ => ∑ k : Fin n, ((-2 * Complex.I) * (c k + d k)) *
          ((Real.exp (-(α / 2) * t ^ 2) * (Real.sin ((E k - E₀) * t) / t) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
      MeasureTheory.integrable_finset_sum Finset.univ (fun k _ => ((hint_sinc (E k - E₀)).ofReal).const_mul _)
    exact hsum_int.congr_fun (fun t ht => (hrew t ht).symm) measurableSet_Ioi
  have hsplit_T : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T ∪ Set.Ioi T := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases hxT : x ≤ T
      · exact Or.inl ⟨hx, hxT⟩
      · exact Or.inr (lt_of_not_ge hxT)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_trans hT_pos hx
  have hdisj_T : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, Set.mem_Ioi.mp hx2]
  have hnorm_I_f : ‖I_f‖ ≤
      ‖A‖ * ‖B‖ * ((2 * W_A) / (Real.pi * W * ((R + 1 : ℕ) : ℝ)) +
        (2 * Real.exp μ * W + γ) / (Real.pi * μ * γ * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo) := by
    dsimp [I_f]
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, hnorm2]
    have hsplit_int := setIntegral_union hdisj_T measurableSet_Ioi
      (hint_f.mono_set (by rw [hsplit_T]; exact Set.subset_union_left))
      (hint_f.mono_set (by rw [hsplit_T]; exact Set.subset_union_right))
    rw [hsplit_T, hsplit_int]
    have htri := norm_add_le
      (∫ t in Set.Ioc (0 : ℝ) T, ((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ)))
      (∫ t in Set.Ioi T, ((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ)))
    -- Piece 1: Short-`t` integral on `Ioc 0 T` bounded by Lieb–Robinson!
    have hshort : ‖∫ t in Set.Ioc (0 : ℝ) T, ((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ))‖ ≤
        4 * ‖A‖ * ‖B‖ * (W_A / (W * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo) := by
      refine le_trans (norm_integral_le_integral_norm _) ?_
      have hdom_int : IntegrableOn (fun t : ℝ => 4 * ‖A‖ * ‖B‖ * (W_A / W) * (W ^ (R + 1) / ((R + 1).factorial : ℝ)) * t ^ R)
          (Set.Ioc (0 : ℝ) T) :=
        ((continuous_const.mul (continuous_id.pow R)).integrableOn_Ioc)
      have hpt_short : ∀ t ∈ Set.Ioc (0 : ℝ) T,
          ‖((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ))‖ ≤
            4 * ‖A‖ * ‖B‖ * (W_A / W) * (W ^ (R + 1) / ((R + 1).factorial : ℝ)) * t ^ R := by
        intro t ⟨htpos, _⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
        have hexp1 : Real.exp (-(α / 2) * t ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        have hlr1 := hf_bound_LR t
        have hlr2 := hf_bound_LR (-t)
        rw [abs_of_pos htpos] at hlr1
        rw [abs_neg, abs_of_pos htpos] at hlr2
        have hsub_le : ‖f t - f (-t)‖ ≤
            4 * ‖A‖ * ‖B‖ * (W_A / W) * ((W * t) ^ (R + 1) / ((R + 1).factorial : ℝ)) :=
          le_trans (norm_sub_le _ _) (by linarith)
        have hdiv_le : ‖f t - f (-t)‖ / t ≤
            4 * ‖A‖ * ‖B‖ * (W_A / W) * (W ^ (R + 1) / ((R + 1).factorial : ℝ)) * t ^ R := by
          have h1 := div_le_div_of_nonneg_right hsub_le (le_of_lt htpos)
          refine le_trans h1 (le_of_eq ?_)
          rw [mul_pow, pow_succ t R]
          have hfac : ((R + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [ne_of_gt hW_pos, hfac, ne_of_gt htpos]
        exact le_trans (mul_le_of_le_one_left (by positivity) hexp1) hdiv_le
      have hmono := setIntegral_mono_on
        ((hint_f.mono_set (by rw [hsplit_T]; exact Set.subset_union_left)).norm)
        hdom_int measurableSet_Ioc hpt_short
      refine le_trans hmono ?_
      rw [← intervalIntegral.integral_of_le (le_of_lt hT_pos), intervalIntegral.integral_const_mul,
          integral_pow, zero_pow (Nat.succ_ne_zero R), sub_zero]
      have hcone := pow_div_factorial_le_exp_cone (show 0 ≤ W * T by positivity) μ (R + 1)
      rw [← mul_assoc, hexp_LR] at hcone
      have hWA_nn : 0 ≤ W_A := Finset.sum_nonneg (fun j _ => by positivity)
      have hrew_int : 4 * ‖A‖ * ‖B‖ * (W_A / W) * (W ^ (R + 1) / ((R + 1).factorial : ℝ)) *
          (T ^ (R + 1) / ((R + 1 : ℕ) : ℝ)) =
          4 * ‖A‖ * ‖B‖ * (W_A / (W * ((R + 1 : ℕ) : ℝ))) * ((W * T) ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
        rw [mul_pow]
        have hr1 : ((R + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero R)
        have hfac : ((R + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [ne_of_gt hW_pos, hr1, hfac]
      rw [← Nat.cast_add_one, hrew_int]
      have hfac_nn : 0 ≤ 4 * ‖A‖ * ‖B‖ * (W_A / (W * ((R + 1 : ℕ) : ℝ))) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg A)) (norm_nonneg B))
          (div_nonneg hWA_nn (mul_nonneg (le_of_lt hW_pos) (Nat.cast_nonneg _)))
      exact mul_le_mul_of_nonneg_left hcone hfac_nn
    -- Piece 2: Large-`t` integral on `Ioi T` bounded by `gaussian_div_t_tail_le`!
    have hlong : ‖∫ t in Set.Ioi T, ((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ))‖ ≤
        (4 * ‖A‖ * ‖B‖ / (α * T ^ 2)) * Real.exp (-expo) := by
      refine le_trans (norm_integral_le_integral_norm _) ?_
      have hdom_int : IntegrableOn (fun t : ℝ => (4 * ‖A‖ * ‖B‖) * (Real.exp (-(α / 2) * t ^ 2) / t)) (Set.Ioi T) := by
        have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2) / T) (Set.Ioi T) :=
          ((integrable_exp_neg_mul_sq (show 0 < α / 2 by positivity)).div_const T).integrableOn
        have h2 : IntegrableOn (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2) / t) (Set.Ioi T) := by
          refine h1.mono'
            ((Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2))).div measurable_id).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
          have htpos : 0 < t := lt_trans hT_pos ht
          rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) htpos)]
          exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hT_pos (le_of_lt ht)
        exact h2.const_mul _
      have hpt_long : ∀ t ∈ Set.Ioi T,
          ‖((Real.exp (-(α / 2) * t ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ))‖ ≤
            (4 * ‖A‖ * ‖B‖) * (Real.exp (-(α / 2) * t ^ 2) / t) := by
        intro t ht
        have htpos : 0 < t := lt_trans hT_pos ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
        have hsub : ‖f t - f (-t)‖ ≤ 4 * ‖A‖ * ‖B‖ :=
          le_trans (norm_sub_le _ _) (by linarith [hf_bound_triv t, hf_bound_triv (-t)])
        calc Real.exp (-(α / 2) * t ^ 2) * (‖f t - f (-t)‖ / t)
            ≤ Real.exp (-(α / 2) * t ^ 2) * ((4 * ‖A‖ * ‖B‖) / t) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub (le_of_lt htpos)) (le_of_lt (Real.exp_pos _))
          _ = (4 * ‖A‖ * ‖B‖) * (Real.exp (-(α / 2) * t ^ 2) / t) := by ring
      have hmono := setIntegral_mono_on
        ((hint_f.mono_set (by rw [hsplit_T]; exact Set.subset_union_right)).norm)
        hdom_int measurableSet_Ioi hpt_long
      refine le_trans hmono ?_
      rw [integral_const_mul]
      have htail := gaussian_div_t_tail_le hα_pos hT_pos
      rw [show -(α / 2) * T ^ 2 = -((α / 2) * T ^ 2) by ring, hexp_tail] at htail
      calc (4 * ‖A‖ * ‖B‖) * ∫ t in Set.Ioi T, Real.exp (-(α / 2) * t ^ 2) / t
          ≤ (4 * ‖A‖ * ‖B‖) * ((1 / (α * T ^ 2)) * Real.exp (-expo)) :=
            mul_le_mul_of_nonneg_left htail (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg A)) (norm_nonneg B))
        _ = (4 * ‖A‖ * ‖B‖ / (α * T ^ 2)) * Real.exp (-expo) := by ring
    -- Combine Piece 1 + Piece 2 and simplify `1 / (α * T^2) = (2 e^μ W + γ) / (2 μ γ (R + 1))`!
    have hαT2 : 1 / (α * T ^ 2) = (2 * Real.exp μ * W + γ) / (2 * μ * γ * ((R + 1 : ℕ) : ℝ)) := by
      dsimp [α, T]
      have hr1 : ((R + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero R)
      have hden : 2 * Real.exp μ * W + γ ≠ 0 := by positivity
      have hden2 : Real.exp μ * W + γ / 2 ≠ 0 := by positivity
      field_simp [ne_of_gt hγ, ne_of_gt hμ, hr1, hden, hden2]
    have hcomb : 1 / (2 * Real.pi) *
        (4 * ‖A‖ * ‖B‖ * (W_A / (W * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo) +
         (4 * ‖A‖ * ‖B‖ / (α * T ^ 2)) * Real.exp (-expo)) ≤
        ‖A‖ * ‖B‖ * ((2 * W_A) / (Real.pi * W * ((R + 1 : ℕ) : ℝ)) +
          (2 * Real.exp μ * W + γ) / (Real.pi * μ * γ * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo) := by
      rw [div_eq_mul_inv (4 * ‖A‖ * ‖B‖) (α * T ^ 2), ← one_div, hαT2]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hr1 : 0 < ((R + 1 : ℕ) : ℝ) := by positivity
      have heq1 : 1 / (2 * Real.pi) *
          (4 * ‖A‖ * ‖B‖ * (W_A / (W * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo) +
           4 * ‖A‖ * ‖B‖ * ((2 * Real.exp μ * W + γ) / (2 * μ * γ * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo)) =
          ‖A‖ * ‖B‖ * ((2 * W_A) / (Real.pi * W * ((R + 1 : ℕ) : ℝ)) +
            (2 * Real.exp μ * W + γ) / (Real.pi * μ * γ * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo) := by
        field_simp [ne_of_gt hpi, ne_of_gt hW_pos, ne_of_gt hr1, ne_of_gt hμ, ne_of_gt hγ]
        ring
      exact le_of_eq heq1
    have hpi_nn : 0 ≤ 1 / (2 * Real.pi) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos))
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hshort hlong)) hpi_nn) hcomb
  -- Final triangle inequality: `‖cov‖ ≤ ‖cov - I_f‖ + ‖I_f‖`!
  have hfinal : ‖cov‖ ≤ ‖cov - I_f‖ + ‖I_f‖ := by
    have : cov = (cov - I_f) + I_f := by abel
    conv_lhs => rw [this]
    exact norm_add_le _ _
  calc ‖cov‖ ≤ ‖cov - I_f‖ + ‖I_f‖ := hfinal
    _ ≤ ‖A‖ * ‖B‖ * Real.exp (-expo) +
        ‖A‖ * ‖B‖ * ((2 * W_A) / (Real.pi * W * ((R + 1 : ℕ) : ℝ)) +
          (2 * Real.exp μ * W + γ) / (Real.pi * μ * γ * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo) :=
        add_le_add herr_spec hnorm_I_f
    _ = ‖A‖ * ‖B‖ *
        (1 + (2 * W_A) / (Real.pi * W * ((R + 1 : ℕ) : ℝ)) +
          (2 * Real.exp μ * W + γ) / (Real.pi * μ * γ * ((R + 1 : ℕ) : ℝ))) * Real.exp (-expo) := by
        ring
    _ = ‖A‖ * ‖B‖ *
        (1 + (2 * W_A) / (Real.pi * W * ((R + 1 : ℕ) : ℝ)) +
          (2 * Real.exp μ * W + γ) / (Real.pi * μ * γ * ((R + 1 : ℕ) : ℝ))) *
        Real.exp (-(μ * γ / (2 * Real.exp μ * W + γ)) * ((R + 1 : ℕ) : ℝ)) := by
        congr 1; congr 1; dsimp [expo]; ring

end Clustering

end MassGapLocality.HastingsClustering
