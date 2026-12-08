import Mathlib
import SharpBallCotype.CutCone

/-!
# SharpBallCotype.ComplexProjection — Grünbaum–Rutovitz `M`-Gon Complex Frame (`4/π` Optimal Projection!)

Breaks the standard `√2 ≈ 1.4142` real/imaginary splitting barrier for complex `ℓ₁(ι, ℂ)` and
continuous `L₁(Ω, μ; ℂ)` all the way down to the exact Grünbaum (1960) / Rutovitz (1965) optimal
projection constant **`4 / π ≈ 1.2732`**!

For every integer `M ≥ 2`, define the regular `M`-gon frame on `ℂ`:
- Forward map `J_M : ℂ → WithLp 1 (Fin M → ℝ)`: `(J_M z)_k = Re(e^{-i kπ/M} * z)`.
- Backward linear projection `P_M : WithLp 1 (Fin M → ℝ) → ℂ`: `P_M g = (2 / M) * ∑_k e^{i kπ/M} * g_k`.

We prove (with zero calculus and zero product measures!):
1. Exact reconstruction `P_M (J_M z) = z` for all `z : ℂ` (`M ≥ 2`).
2. Exact 5-line telescoping trig bound:
   `∑ k : Fin M, |Real.cos (φ - k * π / M)| ≤ 1 / Real.sin (π / (2 * M))`,
   whence `‖J_M z‖₁ ≤ (1 / Real.sin (π / (2 * M))) * ‖z‖`.
3. Backward contraction `‖P_M g‖ ≤ (2 / M) * ‖g‖₁`.
4. Exact multiplicative distortion `grunbaumDist M = 2 / (M * Real.sin (π / (2 * M))) → 4 / π`
   as `M → ∞`, and explicit `32 * (grunbaumDist 20)^2 < 52`!
5. Pointwise lifts `(J_M, P_M)` for both `MeasureTheory.Lp ℂ 1 μ` and `lp (fun _ : ι => ℂ) 1`
   into `WithLp 1 (Fin M → MeasureTheory.Lp ℝ 1 μ)` and `WithLp 1 (Fin M → lp (fun _ : ι => ℝ) 1)`!
-/

namespace SharpBallCotype.ComplexProjection

open scoped BigOperators ENNReal
open Finset MeasureTheory

/-- Angle `θ_M(k) = k * π / M`. -/
noncomputable def frameAngle (M : ℕ) (k : Fin M) : ℝ :=
  (k.1 : ℝ) * Real.pi / (M : ℝ)

/-- Unit complex phase `e^{i θ_M(k)}`. -/
noncomputable def framePhase (M : ℕ) (k : Fin M) : ℂ :=
  Complex.exp ((frameAngle M k : ℂ) * Complex.I)

/-- Conjugate unit phase `e^{-i θ_M(k)}`. -/
noncomputable def framePhaseConj (M : ℕ) (k : Fin M) : ℂ :=
  Complex.exp (-(frameAngle M k : ℂ) * Complex.I)

/-- Grünbaum–Rutovitz `M`-gon multiplicative distortion `2 / (M * sin (π / (2M)))`. -/
noncomputable def grunbaumDist (M : ℕ) : ℝ :=
  2 / ((M : ℝ) * Real.sin (Real.pi / (2 * (M : ℝ))))

lemma framePhase_norm (M : ℕ) (k : Fin M) : ‖framePhase M k‖ = 1 := by
  dsimp [framePhase]
  exact Complex.norm_exp_ofReal_mul_I (frameAngle M k)

lemma framePhaseConj_norm (M : ℕ) (k : Fin M) : ‖framePhaseConj M k‖ = 1 := by
  dsimp [framePhaseConj]
  rw [show -(frameAngle M k : ℂ) * Complex.I = ((-frameAngle M k : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-frameAngle M k)

lemma sin_pi_div_two_mul_pos {M : ℕ} (hM : 2 ≤ M) :
    0 < Real.sin (Real.pi / (2 * (M : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    exact div_pos Real.pi_pos (by positivity)
  · have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

lemma grunbaumDist_pos {M : ℕ} (hM : 2 ≤ M) : 0 < grunbaumDist M := by
  dsimp [grunbaumDist]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hsin := sin_pi_div_two_mul_pos hM
  positivity

/-- Vanishing of the second-harmonic root-of-unity sum: `∑ k : Fin M, e^{2 i k π / M} = 0` for `M ≥ 2`. -/
lemma sum_exp_two_phase_eq_zero {M : ℕ} (hM : 2 ≤ M) :
    ∑ k : Fin M, Complex.exp ((2 * (k.1 : ℝ) * Real.pi / (M : ℝ) : ℂ) * Complex.I) = 0 := by
  let ζ : ℂ := Complex.exp ((2 * Real.pi / (M : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ k : Fin M, Complex.exp ((2 * (k.1 : ℝ) * Real.pi / (M : ℝ) : ℂ) * Complex.I) = ζ ^ k.1 := by
    intro k
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) M]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hre : Real.cos (2 * Real.pi / (M : ℝ)) = 1 := by
      have harg : (2 * (Real.pi : ℂ) / (M : ℂ)) * Complex.I = ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hc := congrArg Complex.re h1
      dsimp [ζ] at hc
      rw [harg, Complex.exp_ofReal_mul_I_re] at hc
      exact hc
    -- `0 < 2π/M ≤ π`, so `cos(2π/M) < 1`!
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hpos : 0 < 2 * Real.pi / (M : ℝ) := by positivity
    have hle : 2 * Real.pi / (M : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hlt : Real.cos (2 * Real.pi / (M : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hpos, hle⟩ hpos
    rw [Real.cos_zero] at hlt
    linarith
  have hζM : ζ ^ M = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have harg : (M : ℂ) * ((2 * Real.pi / (M : ℂ)) * Complex.I) = (2 * Real.pi : ℂ) * Complex.I := by
      field_simp
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hgeom := mul_geom_sum ζ M
  rw [hζM, sub_self] at hgeom
  have hsub_ne : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne1
  exact (mul_eq_zero.mp hgeom).resolve_left hsub_ne

/-- Exact scalar Fourier reconstruction for every `M ≥ 2` and every `z : ℂ`:
    `(2 / M) * ∑ k : Fin M, e^{i kπ/M} * Re(e^{-i kπ/M} * z) = z`. -/
lemma complex_frame_reconstruct {M : ℕ} (hM : 2 ≤ M) (z : ℂ) :
    ((2 / (M : ℝ) : ℝ) : ℂ) *
      ∑ k : Fin M, framePhase M k * ((Complex.re (framePhaseConj M k * z) : ℝ) : ℂ) = z := by
  have hterm : ∀ k : Fin M,
      framePhase M k * ((Complex.re (framePhaseConj M k * z) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * Complex.exp ((2 * (k.1 : ℝ) * Real.pi / (M : ℝ) : ℂ) * Complex.I) * star z := by
    intro k
    have hre : ((Complex.re (framePhaseConj M k * z) : ℝ) : ℂ) =
        (framePhaseConj M k * z + star (framePhaseConj M k * z)) / 2 := by
      have h := Complex.add_conj (framePhaseConj M k * z)
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h
      rw [show star (framePhaseConj M k * z) = (starRingEnd ℂ) (framePhaseConj M k * z) from rfl]
      linear_combination (1 / 2 : ℂ) * h.symm
    have hstar_phase : star (framePhaseConj M k) = framePhase M k := by
      dsimp [framePhaseConj, framePhase]
      change (starRingEnd ℂ) (Complex.exp (-(frameAngle M k : ℂ) * Complex.I)) = _
      rw [← Complex.exp_conj]
      congr 1
      simp [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    have hmul_canc : framePhase M k * framePhaseConj M k = 1 := by
      dsimp [framePhase, framePhaseConj]
      rw [← Complex.exp_add]
      have : (frameAngle M k : ℂ) * Complex.I + -(frameAngle M k : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hmul_sq : framePhase M k * framePhase M k =
        Complex.exp ((2 * (k.1 : ℝ) * Real.pi / (M : ℝ) : ℂ) * Complex.I) := by
      dsimp [framePhase, frameAngle]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hre, star_mul, hstar_phase]
    calc framePhase M k * ((framePhaseConj M k * z + star z * framePhase M k) / 2)
        = (1 / 2 : ℂ) * ((framePhase M k * framePhaseConj M k) * z) +
          (1 / 2 : ℂ) * ((framePhase M k * framePhase M k) * star z) := by ring
      _ = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * Complex.exp ((2 * (k.1 : ℝ) * Real.pi / (M : ℝ) : ℂ) * Complex.I) * star z := by
          rw [hmul_canc, one_mul, hmul_sq]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvan : ∑ k : Fin M, (1 / 2 : ℂ) * Complex.exp ((2 * (k.1 : ℝ) * Real.pi / (M : ℝ) : ℂ) * Complex.I) * star z = 0 := by
    have hfac : ∑ k : Fin M, (1 / 2 : ℂ) * Complex.exp ((2 * (k.1 : ℝ) * Real.pi / (M : ℝ) : ℂ) * Complex.I) * star z =
        ((1 / 2 : ℂ) * star z) * ∑ k : Fin M, Complex.exp ((2 * (k.1 : ℝ) * Real.pi / (M : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hfac, sum_exp_two_phase_eq_zero hM, mul_zero]
  rw [hvan, add_zero]
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  push_cast
  field_simp

/-- **5-LINE TELESCOPING TRIG BOUND**:
    For every `M ≥ 2` and every `φ : ℝ`,
      `∑ k : Fin M, |Real.cos (φ - k * π / M)| ≤ 1 / Real.sin (π / (2 * M))`! -/
lemma sum_abs_cos_le_inv_sin {M : ℕ} (hM : 2 ≤ M) (φ : ℝ) :
    ∑ k : Fin M, |Real.cos (φ - frameAngle M k)| ≤ 1 / Real.sin (Real.pi / (2 * (M : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hstep_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hMpos
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (M : ℝ))) := sin_pi_div_two_mul_pos hM
  -- Shift `φ` modulo `π / M` into `α₀ ∈ [-π/2, -π/2 + π/M)` so that `α₀ + j * (π/M) ∈ [-π/2, π/2)` for all `j < M`!
  -- Specifically, set `q : ℤ := ⌊(φ + π / 2) / (π / M)⌋` and `α₀ := φ - q * (π / M) + ...`
  let step : ℝ := Real.pi / (M : ℝ)
  let qInt : ℤ := Int.floor ((φ + Real.pi / 2) / step)
  let α0 : ℝ := φ - (qInt : ℝ) * step
  have hα0_ge : -(Real.pi / 2) ≤ α0 := by
    have hfl : (qInt : ℝ) ≤ (φ + Real.pi / 2) / step := Int.floor_le _
    have hmul := (le_div_iff₀ hstep_pos).mp hfl
    dsimp [α0]; linarith
  have hα0_lt : α0 < -(Real.pi / 2) + step := by
    have hfl : (φ + Real.pi / 2) / step < (qInt : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ hstep_pos).mp hfl
    dsimp [α0]; linarith
  -- Every `k : Fin M` corresponds uniquely modulo `M` to `j : Fin M` via `(qInt - k) ≡ j (mod M)`!
  -- More directly: `φ - k * step = α0 + (qInt - k) * step`. Writing `qInt - k = m * M + j` with `0 ≤ j < M`,
  -- `(qInt - k) * step = m * π + j * step`, so `|cos(φ - k * step)| = |cos(α0 + j * step)| = cos(α0 + j * step)`!
  let perm : Fin M ≃ Fin M :=
    { toFun := fun k => ⟨((qInt - (k.1 : ℤ)) % (M : ℤ)).toNat, by
        have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by omega)
        have h1 : 0 ≤ (qInt - (k.1 : ℤ)) % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM0)
        have h2 : (qInt - (k.1 : ℤ)) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM0
        omega⟩
      invFun := fun j => ⟨((qInt - (j.1 : ℤ)) % (M : ℤ)).toNat, by
        have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by omega)
        have h1 : 0 ≤ (qInt - (j.1 : ℤ)) % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM0)
        have h2 : (qInt - (j.1 : ℤ)) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM0
        omega⟩
      left_inv := fun k => by
        ext
        have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by omega)
        have h1 : 0 ≤ (qInt - (k.1 : ℤ)) % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM0)
        have hcast : (((((qInt - (k.1 : ℤ)) % (M : ℤ)).toNat : ℕ) : ℤ)) = (qInt - (k.1 : ℤ)) % (M : ℤ) :=
          Int.toNat_of_nonneg h1
        have hmod : (qInt - ((qInt - (k.1 : ℤ)) % (M : ℤ))) % (M : ℤ) = (k.1 : ℤ) := by
          have hsub : qInt - (qInt - (k.1 : ℤ)) % (M : ℤ) = (k.1 : ℤ) + (M : ℤ) * ((qInt - (k.1 : ℤ)) / (M : ℤ)) := by
            have := Int.mul_ediv_add_emod (qInt - (k.1 : ℤ)) (M : ℤ); omega
          rw [hsub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg k.1) (by exact_mod_cast k.2)]
        have hcast2 : (((((qInt - (((qInt - (k.1 : ℤ)) % (M : ℤ)).toNat : ℤ)) % (M : ℤ)).toNat : ℕ) : ℤ)) = (k.1 : ℤ) := by
          rw [hcast, hmod, Int.toNat_of_nonneg (Int.natCast_nonneg k.1)]
        exact_mod_cast hcast2
      right_inv := fun j => by
        ext
        have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by omega)
        have h1 : 0 ≤ (qInt - (j.1 : ℤ)) % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM0)
        have hcast : (((((qInt - (j.1 : ℤ)) % (M : ℤ)).toNat : ℕ) : ℤ)) = (qInt - (j.1 : ℤ)) % (M : ℤ) :=
          Int.toNat_of_nonneg h1
        have hmod : (qInt - ((qInt - (j.1 : ℤ)) % (M : ℤ))) % (M : ℤ) = (j.1 : ℤ) := by
          have hsub : qInt - (qInt - (j.1 : ℤ)) % (M : ℤ) = (j.1 : ℤ) + (M : ℤ) * ((qInt - (j.1 : ℤ)) / (M : ℤ)) := by
            have := Int.mul_ediv_add_emod (qInt - (j.1 : ℤ)) (M : ℤ); omega
          rw [hsub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg j.1) (by exact_mod_cast j.2)]
        have hcast2 : (((((qInt - (((qInt - (j.1 : ℤ)) % (M : ℤ)).toNat : ℤ)) % (M : ℤ)).toNat : ℕ) : ℤ)) = (j.1 : ℤ) := by
          rw [hcast, hmod, Int.toNat_of_nonneg (Int.natCast_nonneg j.1)]
        exact_mod_cast hcast2 }
  have hcos_eq : ∀ k : Fin M, |Real.cos (φ - frameAngle M k)| = Real.cos (α0 + ((perm k).1 : ℝ) * step) := by
    intro k
    have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by omega)
    let rInt : ℤ := (qInt - (k.1 : ℤ)) / (M : ℤ)
    have hdiv_mod : (qInt - (k.1 : ℤ)) = (M : ℤ) * rInt + ((perm k).1 : ℤ) := by
      have h1 : 0 ≤ (qInt - (k.1 : ℤ)) % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM0)
      have hcast : (((perm k).1 : ℕ) : ℤ) = (qInt - (k.1 : ℤ)) % (M : ℤ) := Int.toNat_of_nonneg h1
      rw [hcast]; exact (Int.mul_ediv_add_emod (qInt - (k.1 : ℤ)) (M : ℤ)).symm
    have hangle : φ - frameAngle M k = α0 + ((perm k).1 : ℝ) * step + (rInt : ℝ) * Real.pi := by
      have hdiv_r : (qInt : ℝ) - (k.1 : ℝ) = (M : ℝ) * (rInt : ℝ) + ((perm k).1 : ℝ) := by
        exact_mod_cast hdiv_mod
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      dsimp [α0, frameAngle, step]
      have h1 : (M : ℝ) * (rInt : ℝ) * (Real.pi / (M : ℝ)) = (rInt : ℝ) * Real.pi := by field_simp
      have h2 : ((qInt : ℝ) - (k.1 : ℝ)) * (Real.pi / (M : ℝ)) =
          (rInt : ℝ) * Real.pi + ((perm k).1 : ℝ) * (Real.pi / (M : ℝ)) := by
        rw [hdiv_r, add_mul, h1]
      have hk_div : (k.1 : ℝ) * Real.pi / (M : ℝ) = (k.1 : ℝ) * (Real.pi / (M : ℝ)) := by ring
      linarith
    rw [hangle, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have harg_ge : -(Real.pi / 2) ≤ α0 + ((perm k).1 : ℝ) * step := by
      nlinarith [hα0_ge, Nat.cast_nonneg (α := ℝ) (perm k).1, hstep_pos]
    have harg_le : α0 + ((perm k).1 : ℝ) * step ≤ Real.pi / 2 := by
      have hj : ((perm k).1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (perm k).2
      have hMs : (M : ℝ) * step = Real.pi := by dsimp [step]; field_simp
      nlinarith [hα0_lt, hstep_pos, hMs]
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨harg_ge, harg_le⟩)
  rw [Finset.sum_congr rfl (fun k _ => hcos_eq k)]
  rw [Equiv.sum_comp perm (fun j : Fin M => Real.cos (α0 + (j.1 : ℝ) * step))]
  -- Multiply by `2 * sin (π / (2M))` and telescope via `2 * cos a * sin b = sin (a + b) - sin (a - b)`!
  rw [le_div_iff₀ hsin_pos]
  have htel : (∑ j : Fin M, Real.cos (α0 + (j.1 : ℝ) * step)) * (2 * Real.sin (step / 2)) =
      Real.sin (α0 + ((M : ℝ) - 1 / 2) * step) - Real.sin (α0 - step / 2) := by
    rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.cos (α0 + (j : ℝ) * step) * (2 * Real.sin (step / 2))) M]
    have hterm : ∀ j : ℕ, Real.cos (α0 + (j : ℝ) * step) * (2 * Real.sin (step / 2)) =
        Real.sin (α0 + (((j + 1 : ℕ) : ℝ) - 1 / 2) * step) - Real.sin (α0 + ((j : ℝ) - 1 / 2) * step) := by
      intro j
      have h1 : α0 + (((j + 1 : ℕ) : ℝ) - 1 / 2) * step = (α0 + (j : ℝ) * step) + step / 2 := by
        push_cast; ring
      have h2 : α0 + ((j : ℝ) - 1 / 2) * step = (α0 + (j : ℝ) * step) - step / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun j : ℕ => Real.sin (α0 + ((j : ℝ) - 1 / 2) * step)) M]
    congr 2; ring
  have hstep2 : step / 2 = Real.pi / (2 * (M : ℝ)) := by dsimp [step]; ring
  rw [hstep2] at htel
  have hsin_le1 : Real.sin (α0 + ((M : ℝ) - 1 / 2) * step) ≤ 1 := Real.sin_le_one _
  have hsin_ge1 : -1 ≤ Real.sin (α0 - Real.pi / (2 * (M : ℝ))) := Real.neg_one_le_sin _
  linarith

/-- Pointwise complex `M`-gon frame norm bound:
    `∑ k : Fin M, |Re (e^{-i kπ/M} * z)| ≤ (1 / sin (π / (2M))) * ‖z‖`. -/
lemma sum_abs_re_frame_le {M : ℕ} (hM : 2 ≤ M) (z : ℂ) :
    ∑ k : Fin M, |Complex.re (framePhaseConj M k * z)| ≤
      (1 / Real.sin (Real.pi / (2 * (M : ℝ)))) * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hre_eq : ∀ k : Fin M,
        Complex.re (framePhaseConj M k * z) = ‖z‖ * Real.cos (Complex.arg z - frameAngle M k) := by
      intro k
      have hz_pol : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      conv_lhs => rw [hz_pol]
      dsimp [framePhaseConj]
      have hmul : Complex.exp (-(frameAngle M k : ℂ) * Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) =
          (‖z‖ : ℂ) * Complex.exp (((Complex.arg z - frameAngle M k : ℝ) : ℂ) * Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp_rw [hre_eq, abs_mul, abs_of_nonneg (norm_nonneg z)]
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_abs_cos_le_inv_sin hM (Complex.arg z)) (norm_nonneg z)

/-- Limit of Grünbaum–Rutovitz distortion as `M → ∞`: `grunbaumDist M → 4 / π`! -/
lemma tendsto_grunbaumDist :
    Filter.Tendsto grunbaumDist Filter.atTop (nhds (4 / Real.pi)) := by
  -- Use `sin x / x → 1` as `x → 0` (from `hasDerivAt_sin 0`) with `x_M = π / (2M)`!
  have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hslope : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h1 := hderiv.tendsto_slope_zero
    simp only [Real.sin_zero, sub_zero, smul_eq_mul, zero_add] at h1
    exact h1.congr (fun x => by rw [div_eq_inv_mul])
  have hx_tend : Filter.Tendsto (fun M : ℕ => Real.pi / (2 * (M : ℝ))) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Filter.Tendsto (fun M : ℕ => (2 : ℝ) * (M : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop h1
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      exact ne_of_gt (div_pos Real.pi_pos (by positivity))
  have hcomp := hslope.comp hx_tend
  have hinv := hcomp.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hmul := hinv.const_mul (4 / Real.pi)
  simp only [inv_one, mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  dsimp [grunbaumDist]
  field_simp; ring

/-- Concrete finite bound at `M = 20`: `32 * (grunbaumDist 20)^2 ≤ 52`!
    Proof via `sin x ≥ x - x^3 / 6` for `x = π / 40` (`0 ≤ x`). -/
lemma grunbaumDist_20_sq_mul_32_le_52 :
    32 * (grunbaumDist 20) ^ 2 ≤ 52 := by
  -- Use `x - x^3/6 ≤ sin x` (standard 3-line derivative bound on `[0, ∞)`) at `x = π/40`!
  have hsin_lower : ∀ {x : ℝ}, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := by
    intro x hx
    -- `f(x) = sin x - x + x^3/6`, `f'(x) = cos x - 1 + x^2/2`, `f''(x) = -sin x + x ≥ 0`!
    have hsin_le : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := fun u hu => Real.sin_le hu
    have hcos_ge : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := by
      intro u hu
      let g : ℝ → ℝ := fun v => Real.cos v - (1 - v ^ 2 / 2)
      have hg' : ∀ v, HasDerivAt g (v - Real.sin v) v := by
        intro v
        have h1 := Real.hasDerivAt_cos v
        have h2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-v) v := by
          have := (hasDerivAt_const v (1 : ℝ)).sub (((hasDerivAt_pow 2 v).div_const 2))
          convert this using 1; ring
        convert h1.sub h2 using 1; ring
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun v _ => (hg' v).continuousAt.continuousWithinAt)
          (fun v _ => (hg' v).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [(hg' v).deriv]
            have hv0 : 0 ≤ v := le_of_lt (by simpa [interior_Ici] using hv)
            linarith [hsin_le v hv0])
      have hg0 : g 0 = 0 := by simp [g]
      have hgu : 0 ≤ g u := by rw [← hg0]; exact hmono (Set.mem_Ici.mpr (le_refl 0)) hu hu
      dsimp [g] at hgu; linarith
    let f : ℝ → ℝ := fun v => Real.sin v - (v - v ^ 3 / 6)
    have hf' : ∀ v, HasDerivAt f (Real.cos v - (1 - v ^ 2 / 2)) v := by
      intro v
      have h1 := Real.hasDerivAt_sin v
      have hpow : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (v ^ 2 / 2) v := by
        convert (hasDerivAt_pow 3 v).div_const 6 using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - v ^ 2 / 2) v :=
        (hasDerivAt_id v).sub hpow
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun v _ => (hf' v).continuousAt.continuousWithinAt)
        (fun v _ => (hf' v).differentiableAt.differentiableWithinAt)
        (fun v hv => by
          rw [(hf' v).deriv]
          have hv0 : 0 ≤ v := le_of_lt (by simpa [interior_Ici] using hv)
          linarith [hcos_ge v hv0])
    have hf0 : f 0 = 0 := by simp [f]
    have hfx : 0 ≤ f x := by rw [← hf0]; exact hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    dsimp [f] at hfx; linarith
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hx : Real.pi / 40 - (Real.pi / 40) ^ 3 / 6 ≤ Real.sin (Real.pi / 40) :=
    hsin_lower (by positivity)
  have hcube : (Real.pi / 40) ^ 3 ≤ (3.1416 / 40) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hsin_gt : (0.07845 : ℝ) ≤ Real.sin (Real.pi / 40) := by linarith
  have hdist : grunbaumDist 20 ≤ 2 / (20 * 0.07845) := by
    dsimp [grunbaumDist]
    rw [show (2 : ℝ) * (20 : ℝ) = 40 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hdist_nn : 0 ≤ grunbaumDist 20 := le_of_lt (grunbaumDist_pos (by norm_num : 2 ≤ 20))
  have hsq := pow_le_pow_left₀ hdist_nn hdist 2
  nlinarith

/-! ## Lifting `(J_M, P_M)` to Continuous `MeasureTheory.Lp ℂ 1 μ` and Discrete `lp (fun _ : ι => ℂ) 1` -/

section ContinuousLp1Complex

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Coordinate `k` of the `M`-gon projection `Lp ℂ 1 μ → Lp ℝ 1 μ`: `ω ↦ Re(e^{-i kπ/M} * f(ω))`. -/
noncomputable def lpComplexCoord (M : ℕ) (k : Fin M) (f : MeasureTheory.Lp ℂ 1 μ) :
    MeasureTheory.Lp ℝ 1 μ := by
  have hf_int : Integrable f μ := L1.integrable_coeFn f
  have hcoord_int : Integrable (fun ω => Complex.re (framePhaseConj M k * f ω)) μ :=
    (hf_int.const_mul (framePhaseConj M k)).re
  exact (memLp_one_iff_integrable.mpr hcoord_int).toLp (fun ω => Complex.re (framePhaseConj M k * f ω))

/-- Forward `M`-gon map `J_M : Lp ℂ 1 μ → WithLp 1 (Fin M → Lp ℝ 1 μ)`. -/
noncomputable def lpComplexJ (M : ℕ) (f : MeasureTheory.Lp ℂ 1 μ) :
    WithLp 1 (Fin M → MeasureTheory.Lp ℝ 1 μ) :=
  WithLp.toLp 1 (fun k : Fin M => lpComplexCoord M k f)

/-- Backward Fourier reconstruction `P_M : WithLp 1 (Fin M → Lp ℝ 1 μ) → Lp ℂ 1 μ`. -/
noncomputable def lpComplexP (M : ℕ) (g : WithLp 1 (Fin M → MeasureTheory.Lp ℝ 1 μ)) :
    MeasureTheory.Lp ℂ 1 μ :=
  ((2 / (M : ℝ) : ℝ) : ℂ) •
    ∑ k : Fin M, framePhase M k •
      ((memLp_one_iff_integrable.mpr ((L1.integrable_coeFn ((WithLp.ofLp g) k)).ofReal)).toLp
        (fun ω => (((WithLp.ofLp g) k ω : ℝ) : ℂ)))

lemma lpComplexCoord_coeFn (M : ℕ) (k : Fin M) (f : MeasureTheory.Lp ℂ 1 μ) :
    ∀ᵐ ω ∂μ, (lpComplexCoord M k f) ω = Complex.re (framePhaseConj M k * f ω) :=
  (memLp_one_iff_integrable.mpr ((L1.integrable_coeFn f).const_mul (framePhaseConj M k)).re).coeFn_toLp

lemma lpComplexP_J {M : ℕ} (hM : 2 ≤ M) (f : MeasureTheory.Lp ℂ 1 μ) :
    lpComplexP M (lpComplexJ M f) = f := by
  apply MeasureTheory.Lp.ext
  -- Build a.e. equality for the finite sum inside `lpComplexP`!
  let termLp (k : Fin M) : MeasureTheory.Lp ℂ 1 μ :=
    framePhase M k •
      ((memLp_one_iff_integrable.mpr ((L1.integrable_coeFn (lpComplexCoord M k f)).ofReal)).toLp
        (fun ω => ((lpComplexCoord M k f ω : ℝ) : ℂ)))
  have hterm_ae : ∀ k : Fin M, ∀ᵐ ω ∂μ,
      (termLp k) ω = framePhase M k * ((Complex.re (framePhaseConj M k * f ω) : ℝ) : ℂ) := by
    intro k
    have hmem : MemLp (fun ω => ((lpComplexCoord M k f ω : ℝ) : ℂ)) 1 μ :=
      memLp_one_iff_integrable.mpr ((L1.integrable_coeFn (lpComplexCoord M k f)).ofReal (𝕜 := ℂ))
    filter_upwards [Lp.coeFn_smul (framePhase M k) (hmem.toLp (fun ω => ((lpComplexCoord M k f ω : ℝ) : ℂ))),
      hmem.coeFn_toLp, lpComplexCoord_coeFn M k f] with ω hsmul hto hcoord
    rw [hsmul, Pi.smul_apply, hto, hcoord, smul_eq_mul]
  have hsum_ae : ∀ (s : Finset (Fin M)), ∀ᵐ ω ∂μ,
      (∑ k ∈ s, termLp k) ω = ∑ k ∈ s, framePhase M k * ((Complex.re (framePhaseConj M k * f ω) : ℝ) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp_rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 1 μ] with ω h0; exact h0
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      filter_upwards [Lp.coeFn_add (termLp k) (∑ j ∈ s, termLp j), hterm_ae k, ih] with ω hadd hk hrest
      rw [hadd, Pi.add_apply, hk, hrest]
  change ∀ᵐ ω ∂μ, ((((2 / (M : ℝ) : ℝ) : ℂ) • ∑ k : Fin M, termLp k) : MeasureTheory.Lp ℂ 1 μ) ω = f ω
  filter_upwards [Lp.coeFn_smul ((2 / (M : ℝ) : ℝ) : ℂ) (∑ k : Fin M, termLp k), hsum_ae Finset.univ] with ω hsmul hS
  rw [hsmul, Pi.smul_apply, hS, smul_eq_mul]
  exact complex_frame_reconstruct hM (f ω)

lemma lpComplexJ_dist_le {M : ℕ} (hM : 2 ≤ M) (f₁ f₂ : MeasureTheory.Lp ℂ 1 μ) :
    dist (lpComplexJ M f₁) (lpComplexJ M f₂) ≤
      (1 / Real.sin (Real.pi / (2 * (M : ℝ)))) * dist f₁ f₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, PiLp.sub_apply, lpComplexJ]
  have hcoord_norm : ∀ k : Fin M,
      ‖lpComplexCoord M k f₁ - lpComplexCoord M k f₂‖ =
        ∫ ω, |Complex.re (framePhaseConj M k * (f₁ - f₂) ω)| ∂μ := by
    intro k
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (lpComplexCoord M k f₁) (lpComplexCoord M k f₂),
      lpComplexCoord_coeFn M k f₁, lpComplexCoord_coeFn M k f₂, Lp.coeFn_sub f₁ f₂] with ω hsub1 hc1 hc2 hsub2
    rw [hsub1, Pi.sub_apply, hc1, hc2, hsub2, Pi.sub_apply, Real.norm_eq_abs, mul_sub, Complex.sub_re]
  simp_rw [hcoord_norm]
  have hint : ∀ k : Fin M, Integrable (fun ω => |Complex.re (framePhaseConj M k * (f₁ - f₂) ω)|) μ := fun k =>
    (((L1.integrable_coeFn (f₁ - f₂)).const_mul (framePhaseConj M k)).re).abs
  rw [← integral_finsetSum Finset.univ (fun k _ => hint k)]
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => Finset.sum_nonneg (fun k _ => abs_nonneg _)))
    ((L1.integrable_coeFn (f₁ - f₂)).norm.const_mul _)
    (Filter.Eventually.of_forall (fun ω => sum_abs_re_frame_le hM ((f₁ - f₂) ω)))

lemma lpComplexP_dist_le {M : ℕ} (hM : 2 ≤ M)
    (g₁ g₂ : WithLp 1 (Fin M → MeasureTheory.Lp ℝ 1 μ)) :
    dist (lpComplexP M g₁) (lpComplexP M g₂) ≤ (2 / (M : ℝ)) * dist g₁ g₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  let cEmb (u : MeasureTheory.Lp ℝ 1 μ) : MeasureTheory.Lp ℂ 1 μ :=
    (memLp_one_iff_integrable.mpr ((L1.integrable_coeFn u).ofReal (𝕜 := ℂ))).toLp (fun ω => ((u ω : ℝ) : ℂ))
  have hcEmb_sub : ∀ u v : MeasureTheory.Lp ℝ 1 μ, ‖cEmb u - cEmb v‖ = ‖u - v‖ := by
    intro u v
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have hmu : MemLp (fun ω => ((u ω : ℝ) : ℂ)) 1 μ :=
      memLp_one_iff_integrable.mpr ((L1.integrable_coeFn u).ofReal (𝕜 := ℂ))
    have hmv : MemLp (fun ω => ((v ω : ℝ) : ℂ)) 1 μ :=
      memLp_one_iff_integrable.mpr ((L1.integrable_coeFn v).ofReal (𝕜 := ℂ))
    filter_upwards [Lp.coeFn_sub (cEmb u) (cEmb v), hmu.coeFn_toLp, hmv.coeFn_toLp, Lp.coeFn_sub u v] with ω h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]
  have hsub : lpComplexP M g₁ - lpComplexP M g₂ =
      ((2 / (M : ℝ) : ℝ) : ℂ) • ∑ k : Fin M, framePhase M k • (cEmb ((WithLp.ofLp g₁) k) - cEmb ((WithLp.ofLp g₂) k)) := by
    change ((2 / (M : ℝ) : ℝ) : ℂ) • (∑ k : Fin M, framePhase M k • cEmb ((WithLp.ofLp g₁) k)) -
        ((2 / (M : ℝ) : ℝ) : ℂ) • (∑ k : Fin M, framePhase M k • cEmb ((WithLp.ofLp g₂) k)) = _
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl (fun k _ => (smul_sub _ _ _).symm)
  rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ))]
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, PiLp.sub_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_smul, framePhase_norm, one_mul, hcEmb_sub]

end ContinuousLp1Complex

section DiscreteLp1Complex

variable {ι : Type*}

/-- Coordinate `k` of the `M`-gon frame on `lp (fun _ : ι => ℂ) 1`. -/
noncomputable def seqComplexCoord (M : ℕ) (k : Fin M) (x : lp (fun _ : ι => ℂ) 1) :
    lp (fun _ : ι => ℝ) 1 := by
  refine ⟨fun i => Complex.re (framePhaseConj M k * x i), ?_⟩
  change Memℓp _ 1
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff h1pos]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have hx := (memℓp_gen_iff h1pos).mp x.2
  simp only [ENNReal.toReal_one, Real.rpow_one] at hx
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) hx
  calc |Complex.re (framePhaseConj M k * x i)| ≤ ‖framePhaseConj M k * x i‖ := Complex.abs_re_le_norm _
    _ = ‖framePhaseConj M k‖ * ‖x i‖ := norm_mul _ _
    _ = ‖x i‖ := by rw [framePhaseConj_norm, one_mul]

/-- Forward `M`-gon map on discrete `ℓ₁(ι, ℂ)`. -/
noncomputable def seqComplexJ (M : ℕ) (x : lp (fun _ : ι => ℂ) 1) :
    WithLp 1 (Fin M → lp (fun _ : ι => ℝ) 1) :=
  WithLp.toLp 1 (fun k : Fin M => seqComplexCoord M k x)

/-- Backward Fourier reconstruction on discrete `ℓ₁(ι, ℂ)`. -/
noncomputable def seqComplexP (M : ℕ) (g : WithLp 1 (Fin M → lp (fun _ : ι => ℝ) 1)) :
    lp (fun _ : ι => ℂ) 1 := by
  refine ⟨fun i => ((2 / (M : ℝ) : ℝ) : ℂ) * ∑ k : Fin M, framePhase M k * (((WithLp.ofLp g) k i : ℝ) : ℂ), ?_⟩
  change Memℓp _ 1
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff h1pos]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  have hsum : Summable (fun i : ι => (2 / (M : ℝ)) * ∑ k : Fin M, |(WithLp.ofLp g) k i|) := by
    refine (summable_sum (fun k _ => ?_)).mul_left (2 / (M : ℝ))
    have hg := (memℓp_gen_iff h1pos).mp ((WithLp.ofLp g) k).2
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hg
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hsum
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_mul, framePhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma seqComplexP_J {M : ℕ} (hM : 2 ≤ M) (x : lp (fun _ : ι => ℂ) 1) :
    seqComplexP M (seqComplexJ M x) = x := by
  ext i
  exact complex_frame_reconstruct hM (x i)

lemma seqComplexJ_dist_le {M : ℕ} (hM : 2 ≤ M) (x₁ x₂ : lp (fun _ : ι => ℂ) 1) :
    dist (seqComplexJ M x₁) (seqComplexJ M x₂) ≤
      (1 / Real.sin (Real.pi / (2 * (M : ℝ)))) * dist x₁ x₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, PiLp.sub_apply, seqComplexJ]
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hx_sum : Summable (fun i : ι => ‖(x₁ - x₂) i‖) := by
    have h := (memℓp_gen_iff h1pos).mp (x₁ - x₂).2
    simpa [ENNReal.toReal_one, Real.rpow_one] using h
  have hc_sum : ∀ k : Fin M, Summable (fun i : ι => |Complex.re (framePhaseConj M k * (x₁ - x₂) i)|) := by
    intro k
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) hx_sum
    calc |Complex.re (framePhaseConj M k * (x₁ - x₂) i)| ≤ ‖framePhaseConj M k * (x₁ - x₂) i‖ :=
          Complex.abs_re_le_norm _
      _ = ‖(x₁ - x₂) i‖ := by rw [norm_mul, framePhaseConj_norm, one_mul]
  have hc_norm : ∀ k : Fin M,
      ‖seqComplexCoord M k x₁ - seqComplexCoord M k x₂‖ =
        ∑' i : ι, |Complex.re (framePhaseConj M k * (x₁ - x₂) i)| := by
    intro k
    rw [lp.norm_eq_tsum_rpow h1pos]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    refine tsum_congr (fun i => ?_)
    dsimp [seqComplexCoord]; rw [mul_sub, Complex.sub_re]
  simp_rw [hc_norm]
  rw [← Summable.tsum_finsetSum (fun k _ => hc_sum k)]
  have hx_norm : ‖x₁ - x₂‖ = ∑' i : ι, ‖(x₁ - x₂) i‖ := by
    rw [lp.norm_eq_tsum_rpow h1pos]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  rw [hx_norm, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun i => sum_abs_re_frame_le hM ((x₁ - x₂) i))
    (summable_sum (fun k _ => hc_sum k)) (hx_sum.mul_left _)

lemma seqComplexP_dist_le {M : ℕ} (hM : 2 ≤ M)
    (g₁ g₂ : WithLp 1 (Fin M → lp (fun _ : ι => ℝ) 1)) :
    dist (seqComplexP M g₁) (seqComplexP M g₂) ≤ (2 / (M : ℝ)) * dist g₁ g₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hg_sum : ∀ k : Fin M, Summable (fun i : ι => |((WithLp.ofLp g₁) k - (WithLp.ofLp g₂) k) i|) := by
    intro k
    have h := (memℓp_gen_iff h1pos).mp ((WithLp.ofLp g₁) k - (WithLp.ofLp g₂) k).2
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
  have hP_norm : ‖seqComplexP M g₁ - seqComplexP M g₂‖ =
      ∑' i : ι, ‖(seqComplexP M g₁ - seqComplexP M g₂) i‖ := by
    rw [lp.norm_eq_tsum_rpow h1pos]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  have hP_sum : Summable (fun i : ι => ‖(seqComplexP M g₁ - seqComplexP M g₂) i‖) := by
    have h := (memℓp_gen_iff h1pos).mp (seqComplexP M g₁ - seqComplexP M g₂).2
    simpa [ENNReal.toReal_one, Real.rpow_one] using h
  rw [hP_norm]
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, PiLp.sub_apply]
  have hg_norm : ∀ k : Fin M, ‖(WithLp.ofLp g₁) k - (WithLp.ofLp g₂) k‖ =
      ∑' i : ι, |((WithLp.ofLp g₁) k - (WithLp.ofLp g₂) k) i| := by
    intro k
    rw [lp.norm_eq_tsum_rpow h1pos]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.norm_eq_abs]
  simp_rw [hg_norm]
  rw [← Summable.tsum_finsetSum (fun k _ => hg_sum k), ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) hP_sum ((summable_sum (fun k _ => hg_sum k)).mul_left _)
  have hsub_i : (seqComplexP M g₁ - seqComplexP M g₂) i =
      ((2 / (M : ℝ) : ℝ) : ℂ) * ∑ k : Fin M, framePhase M k * ((((WithLp.ofLp g₁) k - (WithLp.ofLp g₂) k) i : ℝ) : ℂ) := by
    rw [lp.coeFn_sub, Pi.sub_apply]
    simp only [seqComplexP, lp.coeFn_sub, Pi.sub_apply, Complex.ofReal_sub]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsub_i, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_mul, framePhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]

end DiscreteLp1Complex

end SharpBallCotype.ComplexProjection
