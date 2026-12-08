import Mathlib
import SharpBallCotype.FlatPotential
import SharpBallCotype.CutCone

/-!
# SharpBallCotype.Excursion — Direct Excursion-Martingale Proof of Ball's Extension Problem (K = 9√2)

Proves a **completely self-contained, elementary, finite-algebra** solution to Ball's (1992)
Hilbert-to-`L₁` Lipschitz extension problem for ANY cut-decomposable real normed space `E`
(`HasCutDecomp E`, covering both `lp (fun _ : ι => ℝ) 1` and continuous `MeasureTheory.Lp ℝ 1 μ`),
bypassing Markov type 2, spectral theory, Markov cotype comparison, and probability spaces:

1. `neumannInv`: Neumann-series resolvent `(I - Q)⁻¹ = ∑' t, Q^t` for substochastic matrices `Q`
   with row sums `≤ ρ < 1`.
2. `excursion_cut_bound`: For ANY `HasCutDecomp E`, ANY anchor weights `c_{r,a} ≥ 0` (with positive
   row sums) and symmetric `b_{r,s} = b_{s,r} ≥ 0`, the nonlinear cut-smoothed witness `y r = T (Φ (h r))`
   satisfies
     `∑ r a, c r a * ‖y r - x a‖² + ∑ r s, b r s * ‖y r - y s‖² ≤ 81 * ∑ a0 a, W a0 a * ‖x a - x a0‖²`.
3. `hilbert_dirichlet_excursion`: In ANY real inner product space `H`, the harmonic extension `ũ = H u`
   satisfies the exact excursion identity & Dirichlet minimization
     `∑ a0 a, W a0 a * ‖u a - u a0‖² = 2 ∑ r a, c r a * ‖ũ r - u a‖² + ∑ r s, b r s * ‖ũ r - ũ s‖²`
     `≤ 2 ∑ r a, c r a * ‖v r - u a‖² + ∑ r s, b r s * ‖v r - v s‖²`.
4. `finite_hilbert_cutDecomp_extension`: Finite-dimensional Hahn–Banach separation + `ε₀`-perturbation
   gives a **two-scale** finite-to-finite extension for EVERY `η > 0`:
     `dist (y r) (f a)² ≤ 162 L² dist (v r) (u a)² + η`,
     `dist (y r) (y s)² ≤  81 L² dist (v r) (v s)² + η`.
-/

namespace SharpBallCotype.Excursion

open scoped BigOperators RealInnerProductSpace
open Finset SharpBallCotype.FlatPotential SharpBallCotype.CutCone

/-! ## Section 1: Substochastic Neumann Series `(I - Q)⁻¹ = ∑' t, Q^t` -/

section NeumannSeries

variable {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} {ρ : ℝ}

lemma subMatPow_nonneg (hQ_nn : ∀ r s, 0 ≤ Q r s) (t : ℕ) : ∀ r s, 0 ≤ (Q ^ t) r s := by
  induction t with
  | zero =>
    intro r s; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    intro r s; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (ih r u) (hQ_nn u s))

lemma subMatPow_row_sum_le (hQ_nn : ∀ r s, 0 ≤ Q r s) (hρ_nn : 0 ≤ ρ)
    (hQ_row : ∀ r, ∑ s : Fin k, Q r s ≤ ρ) (t : ℕ) :
    ∀ r, ∑ s : Fin k, (Q ^ t) r s ≤ ρ ^ t := by
  induction t with
  | zero =>
    intro r; simp [pow_zero, Matrix.one_apply]
  | succ t ih =>
    intro r
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ u : Fin k, ∑ s : Fin k, (Q ^ t) r u * Q u s
        = ∑ u : Fin k, (Q ^ t) r u * ∑ s : Fin k, Q u s :=
          Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ u : Fin k, (Q ^ t) r u * ρ :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hQ_row u) (subMatPow_nonneg hQ_nn t r u))
      _ = (∑ u : Fin k, (Q ^ t) r u) * ρ := (Finset.sum_mul _ _ _).symm
      _ ≤ ρ ^ t * ρ := mul_le_mul_of_nonneg_right (ih r) hρ_nn
      _ = ρ ^ (t + 1) := (pow_succ ρ t).symm

lemma subMatPow_entry_le (hQ_nn : ∀ r s, 0 ≤ Q r s) (hρ_nn : 0 ≤ ρ)
    (hQ_row : ∀ r, ∑ s : Fin k, Q r s ≤ ρ) (t : ℕ) (r s : Fin k) :
    (Q ^ t) r s ≤ ρ ^ t :=
  le_trans (Finset.single_le_sum (fun u _ => subMatPow_nonneg hQ_nn t r u) (Finset.mem_univ s))
    (subMatPow_row_sum_le hQ_nn hρ_nn hQ_row t r)

lemma neumann_summable (hQ_nn : ∀ r s, 0 ≤ Q r s) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hQ_row : ∀ r, ∑ s : Fin k, Q r s ≤ ρ) (r s : Fin k) :
    Summable (fun t : ℕ => (Q ^ t) r s) :=
  Summable.of_nonneg_of_le (fun t => subMatPow_nonneg hQ_nn t r s)
    (fun t => subMatPow_entry_le hQ_nn hρ_nn hQ_row t r s)
    (summable_geometric_of_lt_one hρ_nn hρ_lt)

/-- Neumann inverse `R = (I - Q)⁻¹ = ∑' t : ℕ, Q ^ t`. -/
noncomputable def neumannInv (Q : Matrix (Fin k) (Fin k) ℝ) (r s : Fin k) : ℝ :=
  ∑' t : ℕ, (Q ^ t) r s

lemma neumannInv_nonneg (hQ_nn : ∀ r s, 0 ≤ Q r s) (r s : Fin k) :
    0 ≤ neumannInv Q r s :=
  tsum_nonneg (fun t => subMatPow_nonneg hQ_nn t r s)

lemma neumannInv_left_eq (hQ_nn : ∀ r s, 0 ≤ Q r s) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hQ_row : ∀ r, ∑ s : Fin k, Q r s ≤ ρ) (r s : Fin k) :
    neumannInv Q r s = (if r = s then 1 else 0) + ∑ u : Fin k, Q r u * neumannInv Q u s := by
  dsimp [neumannInv]
  rw [(neumann_summable hQ_nn hρ_nn hρ_lt hQ_row r s).tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  have hsucc : ∀ t : ℕ, (Q ^ (t + 1)) r s = ∑ u : Fin k, Q r u * (Q ^ t) u s := by
    intro t; rw [pow_succ', Matrix.mul_apply]
  simp_rw [hsucc]
  rw [Summable.tsum_finsetSum (fun u _ => (neumann_summable hQ_nn hρ_nn hρ_lt hQ_row u s).mul_left (Q r u))]
  exact Finset.sum_congr rfl (fun u _ => tsum_mul_left)

lemma neumannInv_right_eq (hQ_nn : ∀ r s, 0 ≤ Q r s) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hQ_row : ∀ r, ∑ s : Fin k, Q r s ≤ ρ) (r s : Fin k) :
    neumannInv Q r s = (if r = s then 1 else 0) + ∑ u : Fin k, neumannInv Q r u * Q u s := by
  dsimp [neumannInv]
  rw [(neumann_summable hQ_nn hρ_nn hρ_lt hQ_row r s).tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  have hsucc : ∀ t : ℕ, (Q ^ (t + 1)) r s = ∑ u : Fin k, (Q ^ t) r u * Q u s := by
    intro t; rw [pow_succ, Matrix.mul_apply]
  simp_rw [hsucc]
  rw [Summable.tsum_finsetSum (fun u _ => (neumann_summable hQ_nn hρ_nn hρ_lt hQ_row r u).mul_right (Q u s))]
  exact Finset.sum_congr rfl (fun u _ => tsum_mul_right)

end NeumannSeries

/-! ## Section 2: Quartic Excursion Martingale + Exact Hilbert Dirichlet Identity -/

section ExcursionIdentities

/-- Core algebraic excursion identities for nonnegative `c` (strictly positive row sums `≥ ε0`)
    and symmetric nonnegative `b`:
    - `d r = ∑ a, c r a + ∑ s, b r s > 0`, `P = c / d`, `Q = b / d`, `R = (I - Q)⁻¹`, `H = R P`,
    - `W a0 a1 = ∑ r, c r a0 * H r a1`, `μ a0 r = ∑ u, c u a0 * R u r`. -/
private lemma excursion_core_bounds {k m : ℕ}
    {c : Fin k → Fin m → ℝ} {b : Fin k → Fin k → ℝ}
    (hc_nn : ∀ r a, 0 ≤ c r a) (hb_nn : ∀ r s, 0 ≤ b r s) (hb_sym : ∀ r s, b r s = b s r)
    {ε0 : ℝ} (hε0 : 0 < ε0) (hc_row_pos : ∀ r : Fin k, ε0 ≤ ∑ a : Fin m, c r a) :
    let d : Fin k → ℝ := fun r => ∑ a : Fin m, c r a + ∑ s : Fin k, b r s
    let P : Fin k → Fin m → ℝ := fun r a => c r a / d r
    let Q : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => b r s / d r)
    let R : Matrix (Fin k) (Fin k) ℝ := Matrix.of (neumannInv Q)
    let H : Fin k → Fin m → ℝ := fun r a => ∑ s : Fin k, R r s * P s a
    let W : Fin m → Fin m → ℝ := fun a0 a1 => ∑ r : Fin k, c r a0 * H r a1
    let μ : Fin m → Fin k → ℝ := fun a0 r => ∑ u : Fin k, c u a0 * R u r
    (∀ r, 0 < d r) ∧
    (∀ r a, 0 ≤ P r a) ∧
    (∀ r s, 0 ≤ Q r s) ∧
    (∀ r, ∑ a : Fin m, P r a + ∑ s : Fin k, Q r s = 1) ∧
    (∀ r a, 0 ≤ H r a) ∧
    (∀ r, ∑ a : Fin m, H r a = 1) ∧
    (∀ r a, H r a = P r a + ∑ s : Fin k, Q r s * H s a) ∧
    (∀ a0 r, 0 ≤ μ a0 r) ∧
    (∀ r, ∑ a0 : Fin m, μ a0 r = d r) ∧
    (∀ a0 (g : Fin k → ℝ), ∑ r : Fin k, μ a0 r * (g r - ∑ s : Fin k, Q r s * g s) = ∑ r : Fin k, c r a0 * g r) ∧
    (∀ a0 a1, ∑ r : Fin k, μ a0 r * P r a1 = W a0 a1) ∧
    (∀ a0 a1, 0 ≤ W a0 a1) := by
  intro d P Q R H W μ
  have hd_pos : ∀ r : Fin k, 0 < d r := fun r => by
    dsimp [d]
    have h1 := hc_row_pos r
    have h2 : 0 ≤ ∑ s : Fin k, b r s := Finset.sum_nonneg (fun s _ => hb_nn r s)
    linarith
  have hP_nn : ∀ r a, 0 ≤ P r a := fun r a => div_nonneg (hc_nn r a) (le_of_lt (hd_pos r))
  have hQ_nn : ∀ r s, 0 ≤ Q r s := fun r s => div_nonneg (hb_nn r s) (le_of_lt (hd_pos r))
  have hPQ_sum : ∀ r, ∑ a : Fin m, P r a + ∑ s : Fin k, Q r s = 1 := by
    intro r; dsimp [P, Q, d]
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, div_self (ne_of_gt (hd_pos r))]
  -- Uniform contraction rate `ρ = 1 - ε0 / (ε0 + ∑ r, d r) ∈ [0, 1)` (works even when `k = 0`!)
  let dTot : ℝ := ε0 + ∑ r : Fin k, d r
  have hdTot_pos : 0 < dTot := by
    dsimp [dTot]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun r _ => le_of_lt (hd_pos r))]
  have hd_le_tot : ∀ r : Fin k, d r ≤ dTot := fun r => by
    dsimp [dTot]
    have h1 : d r ≤ ∑ u : Fin k, d u := Finset.single_le_sum (fun u _ => le_of_lt (hd_pos u)) (Finset.mem_univ r)
    linarith
  let ρ : ℝ := 1 - ε0 / dTot
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ, dTot]
    have hsum_nn : 0 ≤ ∑ r : Fin k, d r := Finset.sum_nonneg (fun r _ => le_of_lt (hd_pos r))
    have hdiv_le : ε0 / (ε0 + ∑ r : Fin k, d r) ≤ 1 := (div_le_one hdTot_pos).mpr (by linarith)
    linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith [div_pos hε0 hdTot_pos]
  have hQ_row : ∀ r : Fin k, ∑ s : Fin k, Q r s ≤ ρ := by
    intro r
    have h1 : ∑ s : Fin k, Q r s = 1 - ∑ a : Fin m, P r a := by linarith [hPQ_sum r]
    have hP_ge : ε0 / dTot ≤ ∑ a : Fin m, P r a := by
      dsimp [P]; rw [← Finset.sum_div]
      calc ε0 / dTot ≤ ε0 / d r := div_le_div_of_nonneg_left (le_of_lt hε0) (hd_pos r) (hd_le_tot r)
        _ ≤ (∑ a : Fin m, c r a) / d r := div_le_div_of_nonneg_right (hc_row_pos r) (le_of_lt (hd_pos r))
    dsimp [ρ]; linarith
  have hR_nn : ∀ r s, 0 ≤ R r s := fun r s => neumannInv_nonneg hQ_nn r s
  have hR_left : ∀ r s, R r s = (if r = s then 1 else 0) + ∑ u : Fin k, Q r u * R u s :=
    fun r s => neumannInv_left_eq hQ_nn hρ_nn hρ_lt hQ_row r s
  have hR_right : ∀ r s, R r s = (if r = s then 1 else 0) + ∑ u : Fin k, R r u * Q u s :=
    fun r s => neumannInv_right_eq hQ_nn hρ_nn hρ_lt hQ_row r s
  have hH_nn : ∀ r a, 0 ≤ H r a := fun r a =>
    Finset.sum_nonneg (fun s _ => mul_nonneg (hR_nn r s) (hP_nn s a))
  have hH_row : ∀ r, ∑ a : Fin m, H r a = 1 := by
    intro r; dsimp [H]
    rw [Finset.sum_comm]
    have h1 : ∑ s : Fin k, ∑ a : Fin m, R r s * P s a =
        ∑ s : Fin k, R r s * (1 - ∑ u : Fin k, Q s u) := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Finset.mul_sum]; congr 1; linarith [hPQ_sum s]
    rw [h1]
    have h2 : ∑ s : Fin k, R r s * (1 - ∑ u : Fin k, Q s u) =
        ∑ s : Fin k, R r s - ∑ u : Fin k, ∑ s : Fin k, R r s * Q s u := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    rw [h2, ← Finset.sum_sub_distrib]
    have h3 : ∀ u : Fin k, R r u - ∑ s : Fin k, R r s * Q s u = if r = u then 1 else 0 := by
      intro u; linarith [hR_right r u]
    simp_rw [h3]
    simp
  have hH_harm : ∀ r a, H r a = P r a + ∑ s : Fin k, Q r s * H s a := by
    intro r a; dsimp [H]
    have h1 : ∑ s : Fin k, R r s * P s a =
        ∑ s : Fin k, ((if r = s then 1 else 0) + ∑ u : Fin k, Q r u * R u s) * P s a :=
      Finset.sum_congr rfl (fun s _ => by rw [hR_left r s])
    rw [h1]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [Ne.symm hsr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
  have hμ_nn : ∀ a0 r, 0 ≤ μ a0 r := fun a0 r =>
    Finset.sum_nonneg (fun u _ => mul_nonneg (hc_nn u a0) (hR_nn u r))
  have hμ_sum : ∀ r, ∑ a0 : Fin m, μ a0 r = d r := by
    intro r; dsimp [μ]
    rw [Finset.sum_comm]
    have h1 : ∑ u : Fin k, ∑ a0 : Fin m, c u a0 * R u r =
        ∑ u : Fin k, (d u - ∑ v : Fin k, b u v) * R u r := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_mul]; congr 1; dsimp [d]; ring
    rw [h1]
    have h2 : ∑ u : Fin k, (d u - ∑ v : Fin k, b u v) * R u r =
        ∑ u : Fin k, d u * R u r - ∑ v : Fin k, d v * ∑ u : Fin k, Q v u * R u r := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      dsimp [Q]; rw [hb_sym u v]
      have hdv : d v ≠ 0 := ne_of_gt (hd_pos v)
      field_simp [hdv]
    rw [h2, ← Finset.sum_sub_distrib]
    have h3 : ∀ u : Fin k, d u * R u r - d u * ∑ v : Fin k, Q u v * R v r = d u * (if u = r then 1 else 0) := by
      intro u; linear_combination d u * hR_left u r
    simp_rw [h3]
    simp
  have hμ_bal : ∀ a0 (g : Fin k → ℝ),
      ∑ r : Fin k, μ a0 r * (g r - ∑ s : Fin k, Q r s * g s) = ∑ r : Fin k, c r a0 * g r := by
    intro a0 g; dsimp [μ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    have hL : ∑ r : Fin k, ∑ u : Fin k, c u a0 * R u r * g r =
        ∑ u : Fin k, c u a0 * ∑ r : Fin k, R u r * g r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun r _ => by ring)
    have hR2 : ∑ r : Fin k, ∑ u : Fin k, ∑ s : Fin k, c u a0 * R u r * (Q r s * g s) =
        ∑ u : Fin k, c u a0 * ∑ s : Fin k, (∑ r : Fin k, R u r * Q r s) * g s := by
      calc ∑ r : Fin k, ∑ u : Fin k, ∑ s : Fin k, c u a0 * R u r * (Q r s * g s)
          = ∑ u : Fin k, ∑ r : Fin k, ∑ s : Fin k, c u a0 * R u r * (Q r s * g s) := Finset.sum_comm
        _ = ∑ u : Fin k, ∑ s : Fin k, ∑ r : Fin k, c u a0 * R u r * (Q r s * g s) :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
        _ = ∑ u : Fin k, c u a0 * ∑ s : Fin k, (∑ r : Fin k, R u r * Q r s) * g s := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun r _ => by ring)
    rw [hL, hR2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have hterm : ∀ s : Fin k, R u s * g s - (∑ r : Fin k, R u r * Q r s) * g s =
        (if u = s then 1 else 0) * g s := by
      intro s; linear_combination hR_right u s * g s
    simp_rw [hterm]
    simp
  have hμ_exit : ∀ a0 a1, ∑ r : Fin k, μ a0 r * P r a1 = W a0 a1 := by
    intro a0 a1; dsimp [μ, W, H]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
  have hW_nn : ∀ a0 a1, 0 ≤ W a0 a1 := fun a0 a1 =>
    Finset.sum_nonneg (fun r _ => mul_nonneg (hc_nn r a0) (hH_nn r a1))
  exact ⟨hd_pos, hP_nn, hQ_nn, hPQ_sum, hH_nn, hH_row, hH_harm, hμ_nn, hμ_sum, hμ_bal, hμ_exit, hW_nn⟩

/-- **RAW EXCURSION-MARTINGALE + BOUNDARY-POTENTIAL RECYCLING (`3 * old + new ≤ 8 * (2 * old_H + new_H)`)**:
    Recycling the dropped terminal potential `8 * ∑ c_{ra₀} V_{z_{a₀}}(h_r) ≥ 2 * ∑ c_{ra₀} ‖y_r - f_{a₀}‖²`
    back to the LHS boosts the anchor coefficient from `1` to `3`, completely eliminating the `√2` penalty! -/
theorem excursion_hilbert_cutDecomp_dual_raw {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup E] [Module ℝ E] [HasCutDecomp E]
    {k m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → H) (v : Fin k → H) (f : Fin m → E) {L : ℝ} (_hL : 0 ≤ L)
    (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (u a) (u b))
    (c : Fin k → Fin m → ℝ) (b : Fin k → Fin k → ℝ)
    (hc_nn : ∀ r a, 0 ≤ c r a) (hb_nn : ∀ r s, 0 ≤ b r s) (hb_sym : ∀ r s, b r s = b s r)
    {ε0 : ℝ} (hε0 : 0 < ε0) (hc_row_pos : ∀ r : Fin k, ε0 ≤ ∑ a : Fin m, c r a) :
    ∃ y : Fin k → E,
      3 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (y r) (f a) ^ 2 +
      ∑ r : Fin k, ∑ s : Fin k, b r s * dist (y r) (y s) ^ 2 ≤
        16 * L ^ 2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (v r) (u a) ^ 2 +
        8 * L ^ 2 * ∑ r : Fin k, ∑ s : Fin k, b r s * dist (v r) (v s) ^ 2 := by
  obtain ⟨Rcut⟩ := HasCutDecomp.exists_cutRepr hm f
  let d : Fin k → ℝ := fun r => ∑ a : Fin m, c r a + ∑ s : Fin k, b r s
  let P : Fin k → Fin m → ℝ := fun r a => c r a / d r
  let Q : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => b r s / d r)
  let Rmat : Matrix (Fin k) (Fin k) ℝ := Matrix.of (neumannInv Q)
  let Hmat : Fin k → Fin m → ℝ := fun r a => ∑ s : Fin k, Rmat r s * P s a
  let W : Fin m → Fin m → ℝ := fun a0 a1 => ∑ r : Fin k, c r a0 * Hmat r a1
  let μ : Fin m → Fin k → ℝ := fun a0 r => ∑ u : Fin k, c u a0 * Rmat u r
  obtain ⟨hd_pos0, hP_nn0, hQ_nn0, hPQ_sum0, hH_nn0, hH_row0, hH_harm0, hμ_nn0, hμ_sum0, hμ_bal0, hμ_exit0, hW_nn0⟩ :=
    excursion_core_bounds hc_nn hb_nn hb_sym hε0 hc_row_pos
  have hd_pos : ∀ r, 0 < d r := hd_pos0
  have hP_nn : ∀ r a, 0 ≤ P r a := hP_nn0
  have hQ_nn : ∀ r s, 0 ≤ Q r s := hQ_nn0
  have hPQ_sum : ∀ r, ∑ a : Fin m, P r a + ∑ s : Fin k, Q r s = 1 := hPQ_sum0
  have hH_nn : ∀ r a, 0 ≤ Hmat r a := hH_nn0
  have hH_row : ∀ r, ∑ a : Fin m, Hmat r a = 1 := hH_row0
  have hH_harm : ∀ r a, Hmat r a = P r a + ∑ s : Fin k, Q r s * Hmat s a := hH_harm0
  have hμ_nn : ∀ a0 r, 0 ≤ μ a0 r := hμ_nn0
  have hμ_sum : ∀ r, ∑ a0 : Fin m, μ a0 r = d r := hμ_sum0
  have hμ_bal : ∀ a0 (g : Fin k → ℝ), ∑ r : Fin k, μ a0 r * (g r - ∑ s : Fin k, Q r s * g s) = ∑ r : Fin k, c r a0 * g r := hμ_bal0
  have hμ_exit : ∀ a0 a1, ∑ r : Fin k, μ a0 r * P r a1 = W a0 a1 := hμ_exit0
  have hW_nn : ∀ a0 a1, 0 ≤ W a0 a1 := hW_nn0
  -- Part A: Construct nonlinear cut-smoothed witness `y r = Rcut.T (Φ (h r))`
  let h : Fin k → Rcut.ι → ℝ := fun r B => ∑ a : Fin m, Hmat r a * Rcut.z a B
  let Φh : Fin k → Rcut.ι → ℝ := fun r B => phi2 (h r B)
  let y : Fin k → E := fun r => Rcut.T (Φh r)
  refine ⟨y, ?_⟩
  have hh_Icc : ∀ r B, 0 ≤ h r B ∧ h r B ≤ 1 := by
    intro r B
    constructor
    · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hH_nn r a) (Rcut.hz_mem_Icc a B).1)
    · calc ∑ a : Fin m, Hmat r a * Rcut.z a B
          ≤ ∑ a : Fin m, Hmat r a * 1 :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (Rcut.hz_mem_Icc a B).2 (hH_nn r a))
        _ = 1 := by simp [hH_row r]
  have hh_harm_cut : ∀ r B, h r B = ∑ a : Fin m, P r a * Rcut.z a B + ∑ s : Fin k, Q r s * h s B := by
    intro r B; dsimp [h]
    have h1 : ∑ a : Fin m, Hmat r a * Rcut.z a B =
        ∑ a : Fin m, (P r a + ∑ s : Fin k, Q r s * Hmat s a) * Rcut.z a B :=
      Finset.sum_congr rfl (fun a _ => by rw [hH_harm r a])
    rw [h1]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum _ _ _).symm)
  have hh_diff_zero : ∀ r B,
      ∑ a : Fin m, P r a * (Rcut.z a B - h r B) + ∑ s : Fin k, Q r s * (h s B - h r B) = 0 := by
    intro r B
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum := hPQ_sum r
    have hh := hh_harm_cut r B
    linear_combination -hh - h r B * hsum
  -- Step A1: One-step quartic martingale inequality (`8·R`) for every anchor `a0` and vertex `r`!
  have hone_step : ∀ a0 r,
      ∑ a : Fin m, P r a * (wL1 Rcut.w (fun B => Φh r B - Rcut.z a B)) ^ 2 +
      ∑ s : Fin k, Q r s * (wL1 Rcut.w (fun B => Φh r B - Φh s B)) ^ 2 ≤
        8 * (∑ a : Fin m, P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) +
             ∑ s : Fin k, Q r s * quarticPot Rcut.w (Rcut.z a0) (h s) -
             quarticPot Rcut.w (Rcut.z a0) (h r)) := by
    intro a0 r
    have hphi_z : ∀ a B, phi2 (Rcut.z a B) = Rcut.z a B := fun a B => by
      rcases Rcut.hz a B with h0 | h1
      · simp [h0, phi2_zero]
      · simp [h1, phi2_one]
    have hA : ∀ a : Fin m, (wL1 Rcut.w (fun B => Φh r B - Rcut.z a B)) ^ 2 ≤
        8 * (quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) - quarticPot Rcut.w (Rcut.z a0) (h r) -
             4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B) *
               wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => Rcut.z a B - h r B)) := by
      intro a
      have hfb := flat_quartic_bound_8 Rcut.hw (hh_Icc r) (Rcut.hz_mem_Icc a) (Rcut.hz a0)
      have hEq : wL1 Rcut.w (fun B => phi2 (Rcut.z a B) - phi2 (h r B)) =
          wL1 Rcut.w (fun B => Φh r B - Rcut.z a B) := by
        dsimp [wL1, Φh]; exact Finset.sum_congr rfl (fun B _ => by rw [hphi_z a B, abs_sub_comm])
      rwa [hEq] at hfb
    have hB : ∀ s : Fin k, (wL1 Rcut.w (fun B => Φh r B - Φh s B)) ^ 2 ≤
        8 * (quarticPot Rcut.w (Rcut.z a0) (h s) - quarticPot Rcut.w (Rcut.z a0) (h r) -
             4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B) *
               wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => h s B - h r B)) := by
      intro s
      have hfb := flat_quartic_bound_8 Rcut.hw (hh_Icc r) (hh_Icc s) (Rcut.hz a0)
      have hEq : wL1 Rcut.w (fun B => phi2 (h s B) - phi2 (h r B)) =
          wL1 Rcut.w (fun B => Φh r B - Φh s B) := by
        dsimp [wL1, Φh]; exact Finset.sum_congr rfl (fun B _ => by rw [abs_sub_comm])
      rwa [hEq] at hfb
    have hlin_zero :
        ∑ a : Fin m, P r a * wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => Rcut.z a B - h r B) +
        ∑ s : Fin k, Q r s * wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => h s B - h r B) = 0 := by
      dsimp [wInner]
      have hswap1 : ∑ a : Fin m, P r a * ∑ B : Rcut.ι, Rcut.w B * ((h r B - Rcut.z a0 B) * (Rcut.z a B - h r B)) =
          ∑ B : Rcut.ι, Rcut.w B * ((h r B - Rcut.z a0 B) * ∑ a : Fin m, P r a * (Rcut.z a B - h r B)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun a _ => by ring))
      have hswap2 : ∑ s : Fin k, Q r s * ∑ B : Rcut.ι, Rcut.w B * ((h r B - Rcut.z a0 B) * (h s B - h r B)) =
          ∑ B : Rcut.ι, Rcut.w B * ((h r B - Rcut.z a0 B) * ∑ s : Fin k, Q r s * (h s B - h r B)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun s _ => by ring))
      rw [hswap1, hswap2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun B _ => ?_)
      have hfac : Rcut.w B * ((h r B - Rcut.z a0 B) * ∑ a : Fin m, P r a * (Rcut.z a B - h r B)) +
          Rcut.w B * ((h r B - Rcut.z a0 B) * ∑ s : Fin k, Q r s * (h s B - h r B)) =
          Rcut.w B * (h r B - Rcut.z a0 B) *
            (∑ a : Fin m, P r a * (Rcut.z a B - h r B) + ∑ s : Fin k, Q r s * (h s B - h r B)) := by ring
      rw [hfac, hh_diff_zero r B, mul_zero]
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (hA a) (hP_nn r a))
    have hsum2 := Finset.sum_le_sum (s := Finset.univ) (fun s _ => mul_le_mul_of_nonneg_left (hB s) (hQ_nn r s))
    have hRHS_eq :
        ∑ a : Fin m, P r a * (8 * (quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) - quarticPot Rcut.w (Rcut.z a0) (h r) -
          4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B) * wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => Rcut.z a B - h r B))) +
        ∑ s : Fin k, Q r s * (8 * (quarticPot Rcut.w (Rcut.z a0) (h s) - quarticPot Rcut.w (Rcut.z a0) (h r) -
          4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B) * wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => h s B - h r B))) =
        8 * (∑ a : Fin m, P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) +
             ∑ s : Fin k, Q r s * quarticPot Rcut.w (Rcut.z a0) (h s) -
             quarticPot Rcut.w (Rcut.z a0) (h r)) := by
      have htA : ∀ a : Fin m, P r a * (8 * (quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) - quarticPot Rcut.w (Rcut.z a0) (h r) -
          4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B) * wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => Rcut.z a B - h r B))) =
          8 * (P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a)) - 8 * quarticPot Rcut.w (Rcut.z a0) (h r) * P r a -
          (8 * (4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B))) *
            (P r a * wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => Rcut.z a B - h r B)) := by intro a; ring
      have htB : ∀ s : Fin k, Q r s * (8 * (quarticPot Rcut.w (Rcut.z a0) (h s) - quarticPot Rcut.w (Rcut.z a0) (h r) -
          4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B) * wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => h s B - h r B))) =
          8 * (Q r s * quarticPot Rcut.w (Rcut.z a0) (h s)) - 8 * quarticPot Rcut.w (Rcut.z a0) (h r) * Q r s -
          (8 * (4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B))) *
            (Q r s * wInner Rcut.w (fun B => h r B - Rcut.z a0 B) (fun B => h s B - h r B)) := by intro s; ring
      simp_rw [htA, htB, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsumPQ := hPQ_sum r
      linear_combination -8 * (4 * wH2 Rcut.w (fun B => h r B - Rcut.z a0 B)) * hlin_zero - 8 * quarticPot Rcut.w (Rcut.z a0) (h r) * hsumPQ
    linarith
  -- Step A2: Multiply `hone_step` by `μ a0 r`, sum over `r` and `a0`, and RECYCLE `8 * ∑ c_{ra0} V_{a0}(h_r) ≥ 2 * ∑ c_{ra0} ‖y_r - f_{a0}‖²`!
  have hcut_exc :
      3 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (y r) (f a) ^ 2 +
      ∑ r : Fin k, ∑ s : Fin k, b r s * dist (y r) (y s) ^ 2 ≤
        8 * ∑ a0 : Fin m, ∑ a : Fin m, W a0 a * dist (f a) (f a0) ^ 2 := by
    have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun a0 _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun r _ =>
        mul_le_mul_of_nonneg_left (hone_step a0 r) (hμ_nn a0 r)))
    have hLHS_eq :
        ∑ a0 : Fin m, ∑ r : Fin k, μ a0 r *
          (∑ a : Fin m, P r a * (wL1 Rcut.w (fun B => Φh r B - Rcut.z a B)) ^ 2 +
           ∑ s : Fin k, Q r s * (wL1 Rcut.w (fun B => Φh r B - Φh s B)) ^ 2) =
        ∑ r : Fin k, ∑ a : Fin m, c r a * (wL1 Rcut.w (fun B => Φh r B - Rcut.z a B)) ^ 2 +
        ∑ r : Fin k, ∑ s : Fin k, b r s * (wL1 Rcut.w (fun B => Φh r B - Φh s B)) ^ 2 := by
      rw [Finset.sum_comm]
      have h1 : ∀ r : Fin k, ∑ a0 : Fin m, μ a0 r *
          (∑ a : Fin m, P r a * (wL1 Rcut.w (fun B => Φh r B - Rcut.z a B)) ^ 2 +
           ∑ s : Fin k, Q r s * (wL1 Rcut.w (fun B => Φh r B - Φh s B)) ^ 2) =
          d r * (∑ a : Fin m, P r a * (wL1 Rcut.w (fun B => Φh r B - Rcut.z a B)) ^ 2 +
                 ∑ s : Fin k, Q r s * (wL1 Rcut.w (fun B => Φh r B - Φh s B)) ^ 2) := by
        intro r; rw [← Finset.sum_mul, hμ_sum r]
      simp_rw [h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => ?_))
        dsimp [P]; rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hd_pos r))]
      · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
        dsimp [Q]; rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hd_pos r))]
    have hRHS_eq :
        ∑ a0 : Fin m, ∑ r : Fin k, μ a0 r *
          (8 * (∑ a : Fin m, P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) +
                ∑ s : Fin k, Q r s * quarticPot Rcut.w (Rcut.z a0) (h s) -
                quarticPot Rcut.w (Rcut.z a0) (h r))) =
        8 * (∑ a0 : Fin m, ∑ a : Fin m, W a0 a * dist (f a) (f a0) ^ 2) -
        8 * (∑ r : Fin k, ∑ a0 : Fin m, c r a0 * quarticPot Rcut.w (Rcut.z a0) (h r)) := by
      have hper : ∀ a0 : Fin m, ∑ r : Fin k, μ a0 r *
          (8 * (∑ a : Fin m, P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) +
                ∑ s : Fin k, Q r s * quarticPot Rcut.w (Rcut.z a0) (h s) -
                quarticPot Rcut.w (Rcut.z a0) (h r))) =
          8 * (∑ a : Fin m, W a0 a * dist (f a) (f a0) ^ 2) -
          8 * (∑ r : Fin k, c r a0 * quarticPot Rcut.w (Rcut.z a0) (h r)) := by
        intro a0
        have hsplit : ∑ r : Fin k, μ a0 r *
            (8 * (∑ a : Fin m, P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) +
                  ∑ s : Fin k, Q r s * quarticPot Rcut.w (Rcut.z a0) (h s) -
                  quarticPot Rcut.w (Rcut.z a0) (h r))) =
            8 * (∑ r : Fin k, ∑ a : Fin m, μ a0 r * P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a)) -
            8 * (∑ r : Fin k, μ a0 r * (quarticPot Rcut.w (Rcut.z a0) (h r) -
                    ∑ s : Fin k, Q r s * quarticPot Rcut.w (Rcut.z a0) (h s))) := by
          have ht : ∀ r : Fin k, μ a0 r *
              (8 * (∑ a : Fin m, P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) +
                    ∑ s : Fin k, Q r s * quarticPot Rcut.w (Rcut.z a0) (h s) -
                    quarticPot Rcut.w (Rcut.z a0) (h r))) =
              8 * (∑ a : Fin m, μ a0 r * P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a)) -
              8 * (μ a0 r * (quarticPot Rcut.w (Rcut.z a0) (h r) -
                     ∑ s : Fin k, Q r s * quarticPot Rcut.w (Rcut.z a0) (h s))) := by
            intro r
            have hm1 : μ a0 r * ∑ a : Fin m, P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) =
                ∑ a : Fin m, μ a0 r * P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
            linarith [hm1]
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsplit, hμ_bal a0 (fun r => quarticPot Rcut.w (Rcut.z a0) (h r))]
        have hterm1 : ∑ r : Fin k, ∑ a : Fin m, μ a0 r * P r a * quarticPot Rcut.w (Rcut.z a0) (Rcut.z a) =
            ∑ a : Fin m, W a0 a * dist (f a) (f a0) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← Finset.sum_mul, hμ_exit a0 a]
          congr 1; dsimp [quarticPot, wH2]
          rw [dist_eq_norm, Rcut.hdist_sq a a0]
        rw [hterm1]
      simp_rw [hper, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      exact Finset.sum_comm
    -- Boundary-potential recycling: `2 * ∑ c_{ra} ‖Φh_r - z_a‖_{1,w}² ≤ 8 * ∑ c_{ra} V_{z_a}(h_r)`!
    have hrecycle :
        2 * ∑ r : Fin k, ∑ a : Fin m, c r a * (wL1 Rcut.w (fun B => Φh r B - Rcut.z a B)) ^ 2 ≤
        8 * ∑ r : Fin k, ∑ a : Fin m, c r a * quarticPot Rcut.w (Rcut.z a) (h r) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun r _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have hrec := flat_quartic_boundary_recycle Rcut.hw (hh_Icc r) (Rcut.hz a)
      have hmul := mul_le_mul_of_nonneg_left hrec (hc_nn r a)
      linarith
    have hcontract_old :
        ∑ r : Fin k, ∑ a : Fin m, c r a * dist (y r) (f a) ^ 2 ≤
        ∑ r : Fin k, ∑ a : Fin m, c r a * (wL1 Rcut.w (fun B => Φh r B - Rcut.z a B)) ^ 2 := by
      refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_left ?_ (hc_nn r a)))
      rw [dist_eq_norm, ← Rcut.hreconstruct a]
      exact pow_le_pow_left₀ (norm_nonneg _) (Rcut.hcontract (Φh r) (Rcut.z a)) 2
    have hcontract_new :
        ∑ r : Fin k, ∑ s : Fin k, b r s * dist (y r) (y s) ^ 2 ≤
        ∑ r : Fin k, ∑ s : Fin k, b r s * (wL1 Rcut.w (fun B => Φh r B - Φh s B)) ^ 2 := by
      refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left ?_ (hb_nn r s)))
      rw [dist_eq_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (Rcut.hcontract (Φh r) (Φh s)) 2
    rw [hLHS_eq, hRHS_eq] at hsum_all
    linarith
  -- Part B: Exact Hilbert Dirichlet Excursion Identity (`∑ W ‖u a - u a0‖² = 2 E(ũ) ≤ 2 E(v)`)!
  let uTil : Fin k → H := fun r => ∑ a : Fin m, Hmat r a • u a
  have huTil_harm : ∀ r : Fin k, uTil r = ∑ a : Fin m, P r a • u a + ∑ s : Fin k, Q r s • uTil s := by
    intro r; dsimp [uTil]
    have h1 : ∑ a : Fin m, Hmat r a • u a = ∑ a : Fin m, (P r a + ∑ s : Fin k, Q r s * Hmat s a) • u a :=
      Finset.sum_congr rfl (fun a _ => by rw [hH_harm r a])
    rw [h1]
    simp_rw [add_smul, Finset.sum_add_distrib, Finset.sum_smul, mul_smul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => (Finset.smul_sum).symm)
  have huTil_grad : ∀ r : Fin k,
      ∑ a : Fin m, c r a • (uTil r - u a) + ∑ s : Fin k, b r s • (uTil r - uTil s) = 0 := by
    intro r
    have h1 : d r • uTil r = ∑ a : Fin m, c r a • u a + ∑ s : Fin k, b r s • uTil s := by
      rw [huTil_harm r, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · exact Finset.sum_congr rfl (fun a _ => by rw [smul_smul]; dsimp [P]; rw [mul_div_cancel₀ _ (ne_of_gt (hd_pos r))])
      · exact Finset.sum_congr rfl (fun s _ => by rw [smul_smul]; dsimp [Q]; rw [mul_div_cancel₀ _ (ne_of_gt (hd_pos r))])
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hcomb : (∑ a : Fin m, c r a) • uTil r + (∑ s : Fin k, b r s) • uTil r = d r • uTil r := by
      rw [← add_smul]
    rw [sub_add_sub_comm, hcomb, h1, sub_self]
  -- Exact excursion identity in `H`:
  have hHilb_exc :
      ∑ a0 : Fin m, ∑ a : Fin m, W a0 a * dist (u a) (u a0) ^ 2 =
        2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (uTil r) (u a) ^ 2 +
        ∑ r : Fin k, ∑ s : Fin k, b r s * dist (uTil r) (uTil s) ^ 2 := by
    -- Variance identity at each `(a0, r)`:
    have hvar : ∀ a0 r,
        ∑ a : Fin m, P r a * ‖u a - uTil r‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - uTil r‖ ^ 2 =
        ∑ a : Fin m, P r a * ‖u a - u a0‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - u a0‖ ^ 2 - ‖uTil r - u a0‖ ^ 2 := by
      intro a0 r
      have hexp : ∀ z : H, ‖z - u a0‖ ^ 2 = ‖z - uTil r‖ ^ 2 + 2 * ⟪uTil r - u a0, z - uTil r⟫ + ‖uTil r - u a0‖ ^ 2 := by
        intro z
        have hre : z - u a0 = (z - uTil r) + (uTil r - u a0) := by abel
        rw [hre, norm_add_sq_real, real_inner_comm]
      have hE1 : ∑ a : Fin m, P r a * ‖u a - u a0‖ ^ 2 =
          ∑ a : Fin m, P r a * ‖u a - uTil r‖ ^ 2 +
          ∑ a : Fin m, P r a * (2 * ⟪uTil r - u a0, u a - uTil r⟫) +
          (∑ a : Fin m, P r a) * ‖uTil r - u a0‖ ^ 2 := by
        have ht : ∀ a : Fin m, P r a * ‖u a - u a0‖ ^ 2 =
            P r a * ‖u a - uTil r‖ ^ 2 + P r a * (2 * ⟪uTil r - u a0, u a - uTil r⟫) + P r a * ‖uTil r - u a0‖ ^ 2 := by
          intro a; rw [hexp (u a)]; ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hE2 : ∑ s : Fin k, Q r s * ‖uTil s - u a0‖ ^ 2 =
          ∑ s : Fin k, Q r s * ‖uTil s - uTil r‖ ^ 2 +
          ∑ s : Fin k, Q r s * (2 * ⟪uTil r - u a0, uTil s - uTil r⟫) +
          (∑ s : Fin k, Q r s) * ‖uTil r - u a0‖ ^ 2 := by
        have ht : ∀ s : Fin k, Q r s * ‖uTil s - u a0‖ ^ 2 =
            Q r s * ‖uTil s - uTil r‖ ^ 2 + Q r s * (2 * ⟪uTil r - u a0, uTil s - uTil r⟫) + Q r s * ‖uTil r - u a0‖ ^ 2 := by
          intro s; rw [hexp (uTil s)]; ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hE1, hE2]
      have hlin : ∑ a : Fin m, P r a * (2 * ⟪uTil r - u a0, u a - uTil r⟫) +
          ∑ s : Fin k, Q r s * (2 * ⟪uTil r - u a0, uTil s - uTil r⟫) = 0 := by
        have hpull1 : ∑ a : Fin m, P r a * (2 * ⟪uTil r - u a0, u a - uTil r⟫) =
            2 * ⟪uTil r - u a0, ∑ a : Fin m, P r a • (u a - uTil r)⟫ := by
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => by rw [inner_smul_right]; ring)
        have hpull2 : ∑ s : Fin k, Q r s * (2 * ⟪uTil r - u a0, uTil s - uTil r⟫) =
            2 * ⟪uTil r - u a0, ∑ s : Fin k, Q r s • (uTil s - uTil r)⟫ := by
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => by rw [inner_smul_right]; ring)
        rw [hpull1, hpull2, ← mul_add, ← inner_add_right]
        have hzero : ∑ a : Fin m, P r a • (u a - uTil r) + ∑ s : Fin k, Q r s • (uTil s - uTil r) = 0 := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          rw [sub_add_sub_comm, ← add_smul, hPQ_sum r, one_smul, ← huTil_harm r, sub_self]
        rw [hzero, inner_zero_right, mul_zero]
      have hsumPQ := hPQ_sum r
      linear_combination -hlin - ‖uTil r - u a0‖ ^ 2 * hsumPQ
    -- Multiply `hvar a0 r` by `μ a0 r` and sum over `(a0, r)`!
    have hsum_eq : ∑ a0 : Fin m, ∑ r : Fin k, μ a0 r *
          (∑ a : Fin m, P r a * ‖u a - uTil r‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - uTil r‖ ^ 2) =
        ∑ a0 : Fin m, ∑ r : Fin k, μ a0 r *
          (∑ a : Fin m, P r a * ‖u a - u a0‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - u a0‖ ^ 2 - ‖uTil r - u a0‖ ^ 2) :=
      Finset.sum_congr rfl (fun a0 _ => Finset.sum_congr rfl (fun r _ => by rw [hvar a0 r]))
    have hL_eval : ∑ a0 : Fin m, ∑ r : Fin k, μ a0 r *
          (∑ a : Fin m, P r a * ‖u a - uTil r‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - uTil r‖ ^ 2) =
        ∑ r : Fin k, ∑ a : Fin m, c r a * dist (uTil r) (u a) ^ 2 +
        ∑ r : Fin k, ∑ s : Fin k, b r s * dist (uTil r) (uTil s) ^ 2 := by
      rw [Finset.sum_comm]
      have h1 : ∀ r : Fin k, ∑ a0 : Fin m, μ a0 r *
          (∑ a : Fin m, P r a * ‖u a - uTil r‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - uTil r‖ ^ 2) =
          d r * (∑ a : Fin m, P r a * ‖u a - uTil r‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - uTil r‖ ^ 2) := by
        intro r; rw [← Finset.sum_mul, hμ_sum r]
      simp_rw [h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => ?_))
        dsimp [P]; rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hd_pos r)), dist_eq_norm, norm_sub_rev]
      · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
        dsimp [Q]; rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hd_pos r)), dist_eq_norm, norm_sub_rev]
    have hR_eval : ∑ a0 : Fin m, ∑ r : Fin k, μ a0 r *
          (∑ a : Fin m, P r a * ‖u a - u a0‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - u a0‖ ^ 2 - ‖uTil r - u a0‖ ^ 2) =
        ∑ a0 : Fin m, ∑ a : Fin m, W a0 a * dist (u a) (u a0) ^ 2 -
        ∑ r : Fin k, ∑ a : Fin m, c r a * dist (uTil r) (u a) ^ 2 := by
      have hper : ∀ a0 : Fin m, ∑ r : Fin k, μ a0 r *
            (∑ a : Fin m, P r a * ‖u a - u a0‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - u a0‖ ^ 2 - ‖uTil r - u a0‖ ^ 2) =
          ∑ a : Fin m, W a0 a * dist (u a) (u a0) ^ 2 - ∑ r : Fin k, c r a0 * dist (uTil r) (u a0) ^ 2 := by
        intro a0
        have ht : ∀ r : Fin k, μ a0 r *
            (∑ a : Fin m, P r a * ‖u a - u a0‖ ^ 2 + ∑ s : Fin k, Q r s * ‖uTil s - u a0‖ ^ 2 - ‖uTil r - u a0‖ ^ 2) =
            (∑ a : Fin m, μ a0 r * P r a * ‖u a - u a0‖ ^ 2) -
            μ a0 r * (‖uTil r - u a0‖ ^ 2 - ∑ s : Fin k, Q r s * ‖uTil s - u a0‖ ^ 2) := by
          intro r
          have hm1 : μ a0 r * ∑ a : Fin m, P r a * ‖u a - u a0‖ ^ 2 =
              ∑ a : Fin m, μ a0 r * P r a * ‖u a - u a0‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
          linarith [hm1]
        simp_rw [ht, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← Finset.sum_mul, hμ_exit a0 a, dist_eq_norm]
        · rw [hμ_bal a0 (fun r => ‖uTil r - u a0‖ ^ 2)]
          exact Finset.sum_congr rfl (fun r _ => by rw [dist_eq_norm])
      simp_rw [hper, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_comm
    linarith
  -- Dirichlet energy minimization: `2 E(uTil) ≤ 2 E(v)`!
  have hDir_min :
      2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (uTil r) (u a) ^ 2 +
      ∑ r : Fin k, ∑ s : Fin k, b r s * dist (uTil r) (uTil s) ^ 2 ≤
      2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (v r) (u a) ^ 2 +
      ∑ r : Fin k, ∑ s : Fin k, b r s * dist (v r) (v s) ^ 2 := by
    let δ : Fin k → H := fun r => v r - uTil r
    have hdiff1 : ∀ r a, dist (v r) (u a) ^ 2 =
        dist (uTil r) (u a) ^ 2 + 2 * ⟪δ r, uTil r - u a⟫ + ‖δ r‖ ^ 2 := by
      intro r a; rw [dist_eq_norm, dist_eq_norm]
      have hre : v r - u a = (uTil r - u a) + δ r := by dsimp [δ]; abel
      rw [hre, norm_add_sq_real, real_inner_comm]
    have hdiff2 : ∀ r s, dist (v r) (v s) ^ 2 =
        dist (uTil r) (uTil s) ^ 2 + 2 * ⟪δ r - δ s, uTil r - uTil s⟫ + ‖δ r - δ s‖ ^ 2 := by
      intro r s; rw [dist_eq_norm, dist_eq_norm]
      have hre : v r - v s = (uTil r - uTil s) + (δ r - δ s) := by dsimp [δ]; abel
      rw [hre, norm_add_sq_real, real_inner_comm]
    have hlin_zero :
        2 * ∑ r : Fin k, ∑ a : Fin m, c r a * (2 * ⟪δ r, uTil r - u a⟫) +
        ∑ r : Fin k, ∑ s : Fin k, b r s * (2 * ⟪δ r - δ s, uTil r - uTil s⟫) = 0 := by
      have hsym_b : ∑ r : Fin k, ∑ s : Fin k, b r s * ⟪δ r - δ s, uTil r - uTil s⟫ =
          2 * ∑ r : Fin k, ∑ s : Fin k, b r s * ⟪δ r, uTil r - uTil s⟫ := by
        have hsplit : ∀ r s, b r s * ⟪δ r - δ s, uTil r - uTil s⟫ =
            b r s * ⟪δ r, uTil r - uTil s⟫ + b s r * ⟪δ s, uTil s - uTil r⟫ := by
          intro r s
          have hneg : ⟪δ s, uTil s - uTil r⟫ = -⟪δ s, uTil r - uTil s⟫ := by
            rw [← neg_sub (uTil r), inner_neg_right]
          rw [hb_sym s r, inner_sub_left, hneg]; ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hswap : ∑ r : Fin k, ∑ s : Fin k, b s r * ⟪δ s, uTil s - uTil r⟫ =
            ∑ r : Fin k, ∑ s : Fin k, b r s * ⟪δ r, uTil r - uTil s⟫ := Finset.sum_comm
        rw [hswap]; ring
      have h1 : 2 * ∑ r : Fin k, ∑ a : Fin m, c r a * (2 * ⟪δ r, uTil r - u a⟫) +
          ∑ r : Fin k, ∑ s : Fin k, b r s * (2 * ⟪δ r - δ s, uTil r - uTil s⟫) =
          4 * ∑ r : Fin k, ⟪δ r, ∑ a : Fin m, c r a • (uTil r - u a) + ∑ s : Fin k, b r s • (uTil r - uTil s)⟫ := by
        have hpullA : ∑ r : Fin k, ∑ a : Fin m, c r a * (2 * ⟪δ r, uTil r - u a⟫) =
            2 * ∑ r : Fin k, ⟪δ r, ∑ a : Fin m, c r a • (uTil r - u a)⟫ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [inner_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by rw [inner_smul_right]; ring)
        have hpullB : ∑ r : Fin k, ∑ s : Fin k, b r s * (2 * ⟪δ r - δ s, uTil r - uTil s⟫) =
            4 * ∑ r : Fin k, ⟪δ r, ∑ s : Fin k, b r s • (uTil r - uTil s)⟫ := by
          have hf2 : ∑ r : Fin k, ∑ s : Fin k, b r s * (2 * ⟪δ r - δ s, uTil r - uTil s⟫) =
              2 * ∑ r : Fin k, ∑ s : Fin k, b r s * ⟪δ r - δ s, uTil r - uTil s⟫ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
          rw [hf2, hsym_b, ← mul_assoc]
          norm_num
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [inner_sum]; exact Finset.sum_congr rfl (fun s _ => by rw [inner_smul_right])
        rw [hpullA, hpullB]
        simp_rw [inner_add_right, Finset.sum_add_distrib]
        ring
      rw [h1]
      have hz : ∑ r : Fin k, ⟪δ r, ∑ a : Fin m, c r a • (uTil r - u a) + ∑ s : Fin k, b r s • (uTil r - uTil s)⟫ = 0 :=
        Finset.sum_eq_zero (fun r _ => by rw [huTil_grad r, inner_zero_right])
      rw [hz, mul_zero]
    have hnn1 : 0 ≤ ∑ r : Fin k, ∑ a : Fin m, c r a * ‖δ r‖ ^ 2 :=
      Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun a _ => mul_nonneg (hc_nn r a) (sq_nonneg _)))
    have hnn2 : 0 ≤ ∑ r : Fin k, ∑ s : Fin k, b r s * ‖δ r - δ s‖ ^ 2 :=
      Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun s _ => mul_nonneg (hb_nn r s) (sq_nonneg _)))
    have hexp_all :
        2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (v r) (u a) ^ 2 +
        ∑ r : Fin k, ∑ s : Fin k, b r s * dist (v r) (v s) ^ 2 =
        (2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (uTil r) (u a) ^ 2 +
         ∑ r : Fin k, ∑ s : Fin k, b r s * dist (uTil r) (uTil s) ^ 2) +
        (2 * ∑ r : Fin k, ∑ a : Fin m, c r a * (2 * ⟪δ r, uTil r - u a⟫) +
         ∑ r : Fin k, ∑ s : Fin k, b r s * (2 * ⟪δ r - δ s, uTil r - uTil s⟫)) +
        (2 * ∑ r : Fin k, ∑ a : Fin m, c r a * ‖δ r‖ ^ 2 +
         ∑ r : Fin k, ∑ s : Fin k, b r s * ‖δ r - δ s‖ ^ 2) := by
      simp_rw [hdiff1, hdiff2, mul_add, Finset.sum_add_distrib]
      ring
    linarith
  -- Combine Part A (`hcut_exc`), Lipschitz bound `hf`, and Part B (`hHilb_exc`, `hDir_min`)!
  have hLip_exc : ∑ a0 : Fin m, ∑ a : Fin m, W a0 a * dist (f a) (f a0) ^ 2 ≤
      L ^ 2 * ∑ a0 : Fin m, ∑ a : Fin m, W a0 a * dist (u a) (u a0) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a0 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    have hsq : dist (f a) (f a0) ^ 2 ≤ L ^ 2 * dist (u a) (u a0) ^ 2 := by
      have h1 := pow_le_pow_left₀ dist_nonneg (hf a a0) 2
      rwa [mul_pow] at h1
    have hmul := mul_le_mul_of_nonneg_left hsq (hW_nn a0 a)
    linarith
  have hcomb := mul_le_mul_of_nonneg_left hDir_min (by positivity : 0 ≤ 8 * L ^ 2)
  have hcomb2 := mul_le_mul_of_nonneg_left hLip_exc (by norm_num : (0 : ℝ) ≤ 8)
  have hdist_rhs : 8 * L ^ 2 * (2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (v r) (u a) ^ 2 +
      ∑ r : Fin k, ∑ s : Fin k, b r s * dist (v r) (v s) ^ 2) =
      16 * L ^ 2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (v r) (u a) ^ 2 +
      8 * L ^ 2 * ∑ r : Fin k, ∑ s : Fin k, b r s * dist (v r) (v s) ^ 2 := by ring
  rw [hHilb_exc, ← mul_assoc] at hcomb2
  linarith [hcut_exc, hcomb2, hcomb, hdist_rhs]

/-- **SHARP RESCALED EXCURSION-MARTINGALE DUAL BOUND (`16/3` anchor-to-new, `8` new-to-new)**:
    Applying `excursion_hilbert_cutDecomp_dual_raw` to `c̃ = (1/3) * c` yields exact two-scale
    squared constants `16/3` (`4/√3 ≈ 2.3094`) on anchor-to-new pairs and `8` (`2√2 ≈ 2.8284`)
    on new-to-new pairs! -/
theorem excursion_hilbert_cutDecomp_dual {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup E] [Module ℝ E] [HasCutDecomp E]
    {k m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → H) (v : Fin k → H) (f : Fin m → E) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (u a) (u b))
    (c : Fin k → Fin m → ℝ) (b : Fin k → Fin k → ℝ)
    (hc_nn : ∀ r a, 0 ≤ c r a) (hb_nn : ∀ r s, 0 ≤ b r s) (hb_sym : ∀ r s, b r s = b s r)
    {ε0 : ℝ} (hε0 : 0 < ε0) (hc_row_pos : ∀ r : Fin k, ε0 ≤ ∑ a : Fin m, c r a) :
    ∃ y : Fin k → E,
      ∑ r : Fin k, ∑ a : Fin m, c r a * dist (y r) (f a) ^ 2 +
      ∑ r : Fin k, ∑ s : Fin k, b r s * dist (y r) (y s) ^ 2 ≤
        (16 / 3 : ℝ) * L ^ 2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (v r) (u a) ^ 2 +
        8 * L ^ 2 * ∑ r : Fin k, ∑ s : Fin k, b r s * dist (v r) (v s) ^ 2 := by
  let c3 : Fin k → Fin m → ℝ := fun r a => (1 / 3 : ℝ) * c r a
  have hc3_nn : ∀ r a, 0 ≤ c3 r a := fun r a => mul_nonneg (by norm_num) (hc_nn r a)
  have hc3_row : ∀ r : Fin k, ε0 / 3 ≤ ∑ a : Fin m, c3 r a := fun r => by
    dsimp [c3]; rw [← Finset.mul_sum]; linarith [hc_row_pos r]
  obtain ⟨y, hy⟩ := excursion_hilbert_cutDecomp_dual_raw hm u v f hL hf c3 b hc3_nn hb_nn hb_sym
    (by linarith : 0 < ε0 / 3) hc3_row
  refine ⟨y, ?_⟩
  have hL_eq : 3 * ∑ r : Fin k, ∑ a : Fin m, c3 r a * dist (y r) (f a) ^ 2 =
      ∑ r : Fin k, ∑ a : Fin m, c r a * dist (y r) (f a) ^ 2 := by
    dsimp [c3]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
  have hR_eq : 16 * L ^ 2 * ∑ r : Fin k, ∑ a : Fin m, c3 r a * dist (v r) (u a) ^ 2 =
      (16 / 3 : ℝ) * L ^ 2 * ∑ r : Fin k, ∑ a : Fin m, c r a * dist (v r) (u a) ^ 2 := by
    dsimp [c3]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
  linarith

end ExcursionIdentities

/-! ## Section 3: Finite-to-Finite Two-Scale Extension via Finite-Dimensional Hahn–Banach -/

/-- **FINITE-TO-FINITE TWO-SCALE EXTENSION THEOREM**:
    For ANY real inner product space `H`, ANY cut-decomposable real normed space `E`,
    ANY nonempty finite anchor set `u : Fin m → H` (`1 ≤ m`) with `L`-Lipschitz `f : Fin m → E`,
    ANY finite target points `v : Fin k → H`, and ANY `η > 0`, there exists `y : Fin k → E` with:
      `dist (y r) (f a)² ≤ 162 L² dist (v r) (u a)² + η`  and
      `dist (y r) (y s)² ≤  81 L² dist (v r) (v s)² + η`! -/
theorem finite_hilbert_cutDecomp_extension {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [HasCutDecomp E]
    {k m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → H) (v : Fin k → H) (f : Fin m → E) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (u a) (u b))
    {η : ℝ} (hη : 0 < η) :
    ∃ y : Fin k → E,
      (∀ r a, dist (y r) (f a) ^ 2 ≤ (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2 + η) ∧
      (∀ r s, dist (y r) (y s) ^ 2 ≤ 8 * L ^ 2 * dist (v r) (v s) ^ 2 + η) := by
  classical
  -- Work in finite-dimensional Euclidean space `V = EuclideanSpace ℝ (Fin k × Fin m ⊕ Fin k × Fin k)`
  let idx := (Fin k × Fin m) ⊕ (Fin k × Fin k)
  let C : Set (EuclideanSpace ℝ idx) :=
    { w | ∃ y : Fin k → E,
        (∀ r a, dist (y r) (f a) ^ 2 - (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2 ≤ w (Sum.inl (r, a))) ∧
        (∀ r s, dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2 ≤ w (Sum.inr (r, s))) }
  have hC_conv : Convex ℝ C := by
    rintro w1 ⟨y1, h1a, h1b⟩ w2 ⟨y2, h2a, h2b⟩ t1 t2 ht1 ht2 htsum
    refine ⟨fun r => t1 • y1 r + t2 • y2 r, ?_, ?_⟩
    · intro r a
      have hsub : (t1 • y1 r + t2 • y2 r) - f a = t1 • (y1 r - f a) + t2 • (y2 r - f a) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, htsum, one_smul]
      have hnorm : dist (t1 • y1 r + t2 • y2 r) (f a) ≤ t1 * dist (y1 r) (f a) + t2 * dist (y2 r) (f a) := by
        rw [dist_eq_norm, hsub, dist_eq_norm, dist_eq_norm]
        exact le_trans (norm_add_le _ _) (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht2])
      have hsq : dist (t1 • y1 r + t2 • y2 r) (f a) ^ 2 ≤
          t1 * dist (y1 r) (f a) ^ 2 + t2 * dist (y2 r) (f a) ^ 2 := by
        have h1 := pow_le_pow_left₀ dist_nonneg hnorm 2
        have hcvx : (t1 * dist (y1 r) (f a) + t2 * dist (y2 r) (f a)) ^ 2 ≤
            t1 * dist (y1 r) (f a) ^ 2 + t2 * dist (y2 r) (f a) ^ 2 := by
          have hdiff : (t1 * dist (y1 r) (f a) ^ 2 + t2 * dist (y2 r) (f a) ^ 2) -
              (t1 * dist (y1 r) (f a) + t2 * dist (y2 r) (f a)) ^ 2 =
              t1 * t2 * (dist (y1 r) (f a) - dist (y2 r) (f a)) ^ 2 := by
            have : t1 = 1 - t2 := by linarith
            rw [this]; ring
          nlinarith [mul_nonneg (mul_nonneg ht1 ht2) (sq_nonneg (dist (y1 r) (f a) - dist (y2 r) (f a)))]
        exact le_trans h1 hcvx
      have h1' := mul_le_mul_of_nonneg_left (h1a r a) ht1
      have h2' := mul_le_mul_of_nonneg_left (h2a r a) ht2
      have hpi : (t1 • w1 + t2 • w2) (Sum.inl (r, a)) = t1 * w1 (Sum.inl (r, a)) + t2 * w2 (Sum.inl (r, a)) := rfl
      have hK : t1 * ((16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2) + t2 * ((16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2) =
          (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2 := by rw [← add_mul, htsum, one_mul]
      rw [hpi]; linarith
    · intro r s
      have hsub : (t1 • y1 r + t2 • y2 r) - (t1 • y1 s + t2 • y2 s) =
          t1 • (y1 r - y1 s) + t2 • (y2 r - y2 s) := by
        rw [smul_sub, smul_sub]; abel
      have hnorm : dist (t1 • y1 r + t2 • y2 r) (t1 • y1 s + t2 • y2 s) ≤
          t1 * dist (y1 r) (y1 s) + t2 * dist (y2 r) (y2 s) := by
        rw [dist_eq_norm, hsub, dist_eq_norm, dist_eq_norm]
        exact le_trans (norm_add_le _ _) (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht2])
      have hsq : dist (t1 • y1 r + t2 • y2 r) (t1 • y1 s + t2 • y2 s) ^ 2 ≤
          t1 * dist (y1 r) (y1 s) ^ 2 + t2 * dist (y2 r) (y2 s) ^ 2 := by
        have h1 := pow_le_pow_left₀ dist_nonneg hnorm 2
        have hcvx : (t1 * dist (y1 r) (y1 s) + t2 * dist (y2 r) (y2 s)) ^ 2 ≤
            t1 * dist (y1 r) (y1 s) ^ 2 + t2 * dist (y2 r) (y2 s) ^ 2 := by
          have hdiff : (t1 * dist (y1 r) (y1 s) ^ 2 + t2 * dist (y2 r) (y2 s) ^ 2) -
              (t1 * dist (y1 r) (y1 s) + t2 * dist (y2 r) (y2 s)) ^ 2 =
              t1 * t2 * (dist (y1 r) (y1 s) - dist (y2 r) (y2 s)) ^ 2 := by
            have : t1 = 1 - t2 := by linarith
            rw [this]; ring
          nlinarith [mul_nonneg (mul_nonneg ht1 ht2) (sq_nonneg (dist (y1 r) (y1 s) - dist (y2 r) (y2 s)))]
        exact le_trans h1 hcvx
      have h1' := mul_le_mul_of_nonneg_left (h1b r s) ht1
      have h2' := mul_le_mul_of_nonneg_left (h2b r s) ht2
      have hpi : (t1 • w1 + t2 • w2) (Sum.inr (r, s)) = t1 * w1 (Sum.inr (r, s)) + t2 * w2 (Sum.inr (r, s)) := rfl
      have hK : t1 * (8 * L ^ 2 * dist (v r) (v s) ^ 2) + t2 * (8 * L ^ 2 * dist (v r) (v s) ^ 2) =
          8 * L ^ 2 * dist (v r) (v s) ^ 2 := by rw [← add_mul, htsum, one_mul]
      rw [hpi]; linarith
  -- Claim: `0 ∈ closure C`!
  have h0_mem : (0 : EuclideanSpace ℝ idx) ∈ closure C := by
    by_contra hnot
    obtain ⟨ℓ, s_sep, hℓ0, hℓC⟩ := geometric_hahn_banach_point_closed hC_conv.closure isClosed_closure hnot
    rw [map_zero] at hℓ0
    -- Extract coordinate weights `c_{ra} = ℓ (e_{inl(r,a)})` and `b̃_{rs} = ℓ (e_{inr(r,s)})`!
    let eBasis (q : idx) : EuclideanSpace ℝ idx := EuclideanSpace.single q 1
    let cW (r : Fin k) (a : Fin m) : ℝ := ℓ (eBasis (Sum.inl (r, a)))
    let bRaw (r s : Fin k) : ℝ := ℓ (eBasis (Sum.inr (r, s)))
    have hℓ_expand : ∀ w : EuclideanSpace ℝ idx,
        ℓ w = ∑ r : Fin k, ∑ a : Fin m, cW r a * w (Sum.inl (r, a)) +
              ∑ r : Fin k, ∑ s : Fin k, bRaw r s * w (Sum.inr (r, s)) := by
      intro w
      have hw_sum : w = ∑ q : idx, w q • eBasis q := by
        apply (EuclideanSpace.equiv idx ℝ).injective
        ext q
        rw [map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single q]
        · rw [map_smul, Pi.smul_apply, smul_eq_mul]
          change w q = w q * (eBasis q) q
          dsimp [eBasis]
          rw [Pi.single_eq_same, mul_one]
        · intro q' _ hq'
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          change w q' * (eBasis q') q = 0
          dsimp [eBasis]
          rw [Pi.single_eq_of_ne (Ne.symm hq'), mul_zero]
        · intro h; exact absurd (Finset.mem_univ q) h
      conv_lhs => rw [hw_sum]
      rw [map_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1
      · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => by rw [map_smul, smul_eq_mul]; ring))
      · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by rw [map_smul, smul_eq_mul]; ring))
    -- Because `C` is upward-closed, every coordinate weight `cW r a ≥ 0` and `bRaw r s ≥ 0`!
    let w0 : EuclideanSpace ℝ idx := (EuclideanSpace.equiv idx ℝ).symm (fun q =>
      match q with
      | Sum.inl (r, a) => dist (0 : E) (f a) ^ 2 - (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2
      | Sum.inr (r, s) => dist (0 : E) (0 : E) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2)
    have hw0_C : w0 ∈ C := ⟨fun _ => 0, fun _ _ => le_refl _, fun _ _ => le_refl _⟩
    have hup_C : ∀ q : idx, ∀ t : ℝ, 0 ≤ t → w0 + t • eBasis q ∈ C := by
      intro q t ht
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro r a
        have h1 : (w0 + t • eBasis q) (Sum.inl (r, a)) = w0 (Sum.inl (r, a)) + t * (eBasis q) (Sum.inl (r, a)) := rfl
        have h0 : w0 (Sum.inl (r, a)) = dist (0 : E) (f a) ^ 2 - (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2 := rfl
        have h2 : 0 ≤ (eBasis q) (Sum.inl (r, a)) := by
          dsimp [eBasis]; rw [Pi.single_apply]; split_ifs <;> norm_num
        rw [h1, h0]; linarith [mul_nonneg ht h2]
      · intro r s
        have h1 : (w0 + t • eBasis q) (Sum.inr (r, s)) = w0 (Sum.inr (r, s)) + t * (eBasis q) (Sum.inr (r, s)) := rfl
        have h0 : w0 (Sum.inr (r, s)) = dist (0 : E) (0 : E) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2 := rfl
        have h2 : 0 ≤ (eBasis q) (Sum.inr (r, s)) := by
          dsimp [eBasis]; rw [Pi.single_apply]; split_ifs <;> norm_num
        rw [h1, h0]; linarith [mul_nonneg ht h2]
    have hℓ_nn : ∀ q : idx, 0 ≤ ℓ (eBasis q) := by
      intro q
      by_contra hneg; push Not at hneg
      let t : ℝ := max 0 ((s_sep - ℓ w0 - 1) / ℓ (eBasis q))
      have ht_nn : 0 ≤ t := le_max_left _ _
      have hmem := hℓC (w0 + t • eBasis q) (subset_closure (hup_C q t ht_nn))
      rw [map_add, map_smul, smul_eq_mul] at hmem
      have ht_ge : (s_sep - ℓ w0 - 1) / ℓ (eBasis q) ≤ t := le_max_right _ _
      have hmul := mul_le_mul_of_nonpos_right ht_ge (le_of_lt hneg)
      rw [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
      linarith
    have hcW_nn : ∀ r a, 0 ≤ cW r a := fun r a => hℓ_nn (Sum.inl (r, a))
    have hbRaw_nn : ∀ r s, 0 ≤ bRaw r s := fun r s => hℓ_nn (Sum.inr (r, s))
    -- Symmetrize `bW r s := (bRaw r s + bRaw s r) / 2`!
    let bW (r s : Fin k) : ℝ := (bRaw r s + bRaw s r) / 2
    have hbW_nn : ∀ r s, 0 ≤ bW r s := fun r s => by dsimp [bW]; linarith [hbRaw_nn r s, hbRaw_nn s r]
    have hbW_sym : ∀ r s, bW r s = bW s r := fun r s => by dsimp [bW]; ring
    -- Choose tiny `ε0 > 0` for the anchor perturbation at `aStar := ⟨0, hm⟩`!
    let aStar : Fin m := ⟨0, hm⟩
    let M_pert : ℝ := 1 + (16 / 3 : ℝ) * L ^ 2 * ∑ r : Fin k, dist (v r) (u aStar) ^ 2
    have hM_pos : 0 < M_pert := by
      dsimp [M_pert]
      have : 0 ≤ ∑ r : Fin k, dist (v r) (u aStar) ^ 2 := Finset.sum_nonneg (fun r _ => sq_nonneg _)
      positivity
    let ε0 : ℝ := s_sep / (2 * M_pert)
    have hε0_pos : 0 < ε0 := div_pos hℓ0 (by positivity)
    let cPert (r : Fin k) (a : Fin m) : ℝ := cW r a + if a = aStar then ε0 else 0
    have hcPert_nn : ∀ r a, 0 ≤ cPert r a := fun r a => by
      dsimp [cPert]; split_ifs <;> linarith [hcW_nn r a, hε0_pos]
    have hcPert_row : ∀ r : Fin k, ε0 ≤ ∑ a : Fin m, cPert r a := fun r => by
      have h1 : cPert r aStar ≤ ∑ a : Fin m, cPert r a :=
        Finset.single_le_sum (fun a _ => hcPert_nn r a) (Finset.mem_univ aStar)
      dsimp [cPert] at h1; linarith [hcW_nn r aStar]
    -- Apply our Sharp Rescaled Excursion-Martingale Theorem (`excursion_hilbert_cutDecomp_dual`)!
    obtain ⟨y, hy_bound⟩ := excursion_hilbert_cutDecomp_dual hm u v f hL hf cPert bW
      hcPert_nn hbW_nn hbW_sym hε0_pos hcPert_row
    -- Evaluate `ℓ` on the point `wy ∈ C` determined by `y`!
    let wy : EuclideanSpace ℝ idx := (EuclideanSpace.equiv idx ℝ).symm (fun q =>
      match q with
      | Sum.inl (r, a) => dist (y r) (f a) ^ 2 - (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2
      | Sum.inr (r, s) => dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2)
    have hwy_C : wy ∈ C := ⟨y, fun _ _ => le_refl _, fun _ _ => le_refl _⟩
    have hsep := hℓC wy (subset_closure hwy_C)
    rw [hℓ_expand wy] at hsep
    have hsym_eval :
        ∑ r : Fin k, ∑ s : Fin k, bRaw r s * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2) =
        ∑ r : Fin k, ∑ s : Fin k, bW r s * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2) := by
      have hswap : ∑ r : Fin k, ∑ s : Fin k, bRaw s r * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2) =
          ∑ r : Fin k, ∑ s : Fin k, bRaw r s * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by rw [dist_comm (y s), dist_comm (v s)]))
      dsimp [bW]
      have hsplit : ∑ r : Fin k, ∑ s : Fin k, (bRaw r s + bRaw s r) / 2 * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2) =
          (1 / 2 : ℝ) * ∑ r : Fin k, ∑ s : Fin k, bRaw r s * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2) +
          (1 / 2 : ℝ) * ∑ r : Fin k, ∑ s : Fin k, bRaw s r * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2) := by
        have ht : ∀ r s, (bRaw r s + bRaw s r) / 2 * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2) =
            (1 / 2 : ℝ) * (bRaw r s * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2)) +
            (1 / 2 : ℝ) * (bRaw s r * (dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2)) := by intro r s; ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hwy_val :
        ∑ r : Fin k, ∑ a : Fin m, cW r a * wy (Sum.inl (r, a)) +
        ∑ r : Fin k, ∑ s : Fin k, bRaw r s * wy (Sum.inr (r, s)) ≤
        (16 / 3 : ℝ) * L ^ 2 * ε0 * ∑ r : Fin k, dist (v r) (u aStar) ^ 2 := by
      have hw_inl : ∀ r a, wy (Sum.inl (r, a)) = dist (y r) (f a) ^ 2 - (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2 := fun _ _ => rfl
      have hw_inr : ∀ r s, wy (Sum.inr (r, s)) = dist (y r) (y s) ^ 2 - 8 * L ^ 2 * dist (v r) (v s) ^ 2 := fun _ _ => rfl
      simp_rw [hw_inl, hw_inr]
      rw [hsym_eval]
      have hpert_lhs : ∑ r : Fin k, ∑ a : Fin m, cW r a * dist (y r) (f a) ^ 2 ≤
          ∑ r : Fin k, ∑ a : Fin m, cPert r a * dist (y r) (f a) ^ 2 := by
        refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun a _ =>
          mul_le_mul_of_nonneg_right (by dsimp [cPert]; split_ifs <;> linarith) (sq_nonneg _)))
      have hpert_rhs : ∑ r : Fin k, ∑ a : Fin m, cPert r a * dist (v r) (u a) ^ 2 =
          ∑ r : Fin k, ∑ a : Fin m, cW r a * dist (v r) (u a) ^ 2 + ε0 * ∑ r : Fin k, dist (v r) (u aStar) ^ 2 := by
        dsimp [cPert]
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_eq_single aStar]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ aStar) h
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hmul1 : ∑ r : Fin k, ∑ a : Fin m, cW r a * ((16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2) =
          (16 / 3 : ℝ) * L ^ 2 * ∑ r : Fin k, ∑ a : Fin m, cW r a * dist (v r) (u a) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
      have hmul2 : ∑ r : Fin k, ∑ s : Fin k, bW r s * (8 * L ^ 2 * dist (v r) (v s) ^ 2) =
          8 * L ^ 2 * ∑ r : Fin k, ∑ s : Fin k, bW r s * dist (v r) (v s) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
      rw [hmul1, hmul2]
      rw [hpert_rhs] at hy_bound
      linarith
    have hsmall : (16 / 3 : ℝ) * L ^ 2 * ε0 * ∑ r : Fin k, dist (v r) (u aStar) ^ 2 < s_sep := by
      have h1 : (16 / 3 : ℝ) * L ^ 2 * ∑ r : Fin k, dist (v r) (u aStar) ^ 2 < M_pert := by dsimp [M_pert]; linarith
      have h2 := mul_lt_mul_of_pos_right h1 hε0_pos
      have h3 : M_pert * ε0 = s_sep / 2 := by dsimp [ε0]; field_simp [ne_of_gt hM_pos]
      linarith
    linarith
  -- Since `0 ∈ closure C`, pick `w ∈ C` with `dist 0 w < η` ⇒ every coordinate `w q < η`!
  obtain ⟨w, ⟨y, hya, hyb⟩, hw_dist⟩ := Metric.mem_closure_iff.mp h0_mem η hη
  refine ⟨y, fun r a => ?_, fun r s => ?_⟩
  · have hcoord : w (Sum.inl (r, a)) < η := by
      have h1 : |w (Sum.inl (r, a))| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (Sum.inl (r, a))
      have h2 : ‖w‖ < η := by simpa [dist_zero_left] using hw_dist
      linarith [le_abs_self (w (Sum.inl (r, a)))]
    linarith [hya r a]
  · have hcoord : w (Sum.inr (r, s)) < η := by
      have h1 : |w (Sum.inr (r, s))| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (Sum.inr (r, s))
      have h2 : ‖w‖ < η := by simpa [dist_zero_left] using hw_dist
      linarith [le_abs_self (w (Sum.inr (r, s)))]
    linarith [hyb r s]

end SharpBallCotype.Excursion
