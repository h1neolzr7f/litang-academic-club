import Mathlib

/-!
# SharpBallCotype.Comparison — Inverse-Geometric Upper-Window Averaging (`G(2/(t+2)) ≤ 2·W`)

Proves the **14× sharper** geometric-to-Cesàro comparison theorem for ANY pseudometric space `(X, d)`
and ANY stationary (not necessarily reversible) finite Markov chain `(Fin n, π, A)`:
- At `p = 2 / (t + 2)`, `q = t / (t + 2)` (`q / p = t / 2`), for EVERY `t ≥ 1`:
    `∑' s : ℕ, p * q ^ s * D(s) ≤ 2 * W`, where `W = (1 / t) * ∑_{s=1}^t D(s)`.
- Combined with `flat_quartic_bound_8` (`K = 8`) and rescaling `q / p = t / 2` (factor `2`), this
  yields **`C² = 8 * 2 * 2 = 32`** (`C = 4√2 ≈ 5.657`), a **94.5×** reduction in `C²` vs OpenAI's
  `3024` (`108 * 28`) and **60.75×** vs our prior `1944` (`81 * 24`)!
- Also proves the matching exact lower bound for the linear subadditive sequence `D(s) = s²`:
    `∑' s, p * q ^ s * s² = (3t / (2t + 1)) * ((1/t) ∑_{s=1}^t s²) → (3/2) * W`,
  showing that our constant `2` is within `4/3×` of the absolute optimum over all subadditive sequences.
-/

namespace SharpBallCotype.Comparison

open scoped BigOperators
open Finset

section StationaryChain

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}

/-- Stochastic matrix predicate: nonnegative entries and unit row sums. -/
def IsStochastic (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j : Fin n, A i j = 1)

/-- Stationary probability vector predicate: `π ≥ 0`, `∑ π = 1`, `π A = π` (reversibility NOT required). -/
def IsStationary (A : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i : Fin n, π i = 1) ∧ (∀ j, ∑ i : Fin n, π i * A i j = π j)

lemma matPow_nonneg (hStoch : IsStochastic A) (s : ℕ) : ∀ i j, 0 ≤ (A ^ s) i j := by
  induction s with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ s ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hStoch.1 k j))

lemma matPow_row_sum (hStoch : IsStochastic A) (s : ℕ) : ∀ i, ∑ j : Fin n, (A ^ s) i j = 1 := by
  induction s with
  | zero =>
    intro i
    simp [pow_zero, Matrix.one_apply]
  | succ s ih =>
    intro i
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ j : Fin n, (A ^ s) i k * A k j
        = ∑ k : Fin n, (A ^ s) i k * ∑ j : Fin n, A k j :=
          Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ k : Fin n, (A ^ s) i k * 1 := Finset.sum_congr rfl (fun k _ => by rw [hStoch.2 k])
      _ = 1 := by simpa using ih i

lemma matPow_stationary (hStat : IsStationary A π) (s : ℕ) :
    ∀ j, ∑ i : Fin n, π i * (A ^ s) i j = π j := by
  induction s with
  | zero =>
    intro j
    simp [pow_zero, Matrix.one_apply]
  | succ s ih =>
    intro j
    simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ i : Fin n, π i * ((A ^ s) i k * A k j)
        = ∑ k : Fin n, (∑ i : Fin n, π i * (A ^ s) i k) * A k j := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ k : Fin n, π k * A k j := Finset.sum_congr rfl (fun k _ => by rw [ih k])
      _ = π j := hStat.2.2 j

end StationaryChain

section MetricComparison

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Expected squared distance after `s` steps of stationary chain `(π, A)`. -/
def stepDistSq (A : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (x : Fin n → X) (s : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2

/-- Cesàro average `W = (1 / t) ∑_{s=1}^t D(s)`. -/
noncomputable def cesaroDistSq (A : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (x : Fin n → X) (t : ℕ) : ℝ :=
  (1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, stepDistSq A π x s

lemma stepDistSq_zero (A : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (x : Fin n → X) :
    stepDistSq A π x 0 = 0 := by
  dsimp [stepDistSq]
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  rw [pow_zero, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma stepDistSq_nonneg {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (s : ℕ) :
    0 ≤ stepDistSq A π x s :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (hStat.1 i) (matPow_nonneg hStoch s i j)) (sq_nonneg _)))

lemma cesaroDistSq_nonneg {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (t : ℕ) :
    0 ≤ cesaroDistSq A π x t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun s _ => stepDistSq_nonneg hStoch hStat x s))

/-- Subadditivity of `√D(s)`: `√D(r + s) ≤ √D(r) + √D(s)`. -/
theorem sqrt_stepDistSq_add_le {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (r s : ℕ) :
    Real.sqrt (stepDistSq A π x (r + s)) ≤
      Real.sqrt (stepDistSq A π x r) + Real.sqrt (stepDistSq A π x s) := by
  let μ : Fin n × Fin n × Fin n → ℝ := fun p => π p.1 * (A ^ r) p.1 p.2.1 * (A ^ s) p.2.1 p.2.2
  have hμ_nn : ∀ p, 0 ≤ μ p := fun p =>
    mul_nonneg (mul_nonneg (hStat.1 p.1) (matPow_nonneg hStoch r p.1 p.2.1))
      (matPow_nonneg hStoch s p.2.1 p.2.2)
  let u : Fin n × Fin n × Fin n → ℝ := fun p => Real.sqrt (μ p) * dist (x p.1) (x p.2.1)
  let v : Fin n × Fin n × Fin n → ℝ := fun p => Real.sqrt (μ p) * dist (x p.2.1) (x p.2.2)
  have hDrs_le : stepDistSq A π x (r + s) ≤ ∑ p : Fin n × Fin n × Fin n, (u p + v p) ^ 2 := by
    have hD_eq : stepDistSq A π x (r + s) =
        ∑ p : Fin n × Fin n × Fin n, μ p * dist (x p.1) (x p.2.2) ^ 2 := by
      dsimp [stepDistSq, μ]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp_rw [pow_add, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    rw [hD_eq]
    refine Finset.sum_le_sum (fun p _ => ?_)
    have htri : dist (x p.1) (x p.2.2) ≤ dist (x p.1) (x p.2.1) + dist (x p.2.1) (x p.2.2) :=
      dist_triangle _ _ _
    have htri2 : dist (x p.1) (x p.2.2) ^ 2 ≤ (dist (x p.1) (x p.2.1) + dist (x p.2.1) (x p.2.2)) ^ 2 := by
      have h1 : 0 ≤ dist (x p.1) (x p.2.2) := dist_nonneg
      have h2 : 0 ≤ dist (x p.1) (x p.2.1) + dist (x p.2.1) (x p.2.2) := add_nonneg dist_nonneg dist_nonneg
      nlinarith
    have hfac : (u p + v p) ^ 2 = μ p * (dist (x p.1) (x p.2.1) + dist (x p.2.1) (x p.2.2)) ^ 2 := by
      dsimp [u, v]
      calc (Real.sqrt (μ p) * dist (x p.1) (x p.2.1) + Real.sqrt (μ p) * dist (x p.2.1) (x p.2.2)) ^ 2
          = (Real.sqrt (μ p)) ^ 2 * (dist (x p.1) (x p.2.1) + dist (x p.2.1) (x p.2.2)) ^ 2 := by ring
        _ = μ p * (dist (x p.1) (x p.2.1) + dist (x p.2.1) (x p.2.2)) ^ 2 := by rw [Real.sq_sqrt (hμ_nn p)]
    rw [hfac]
    exact mul_le_mul_of_nonneg_left htri2 (hμ_nn p)
  have hu2 : ∑ p : Fin n × Fin n × Fin n, u p ^ 2 = stepDistSq A π x r := by
    dsimp [u, μ, stepDistSq]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hterm : ∀ k : Fin n,
        (Real.sqrt (π i * (A ^ r) i j * (A ^ s) j k) * dist (x i) (x j)) ^ 2 =
        (π i * (A ^ r) i j * dist (x i) (x j) ^ 2) * (A ^ s) j k := by
      intro k
      rw [mul_pow, Real.sq_sqrt (hμ_nn (i, j, k))]
      ring
    simp_rw [hterm, ← Finset.mul_sum, matPow_row_sum hStoch s j, mul_one]
  have hv2 : ∑ p : Fin n × Fin n × Fin n, v p ^ 2 = stepDistSq A π x s := by
    dsimp [v, μ, stepDistSq]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ i j k : Fin n,
        (Real.sqrt (π i * (A ^ r) i j * (A ^ s) j k) * dist (x j) (x k)) ^ 2 =
        (π i * (A ^ r) i j) * ((A ^ s) j k * dist (x j) (x k) ^ 2) := by
      intro i j k
      rw [mul_pow, Real.sq_sqrt (hμ_nn (i, j, k))]
      ring
    simp_rw [Fintype.sum_prod_type, hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_mul, matPow_stationary hStat r j, mul_assoc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n × Fin n)) u v
  have huv : ∑ p, u p * v p ≤ Real.sqrt (stepDistSq A π x r) * Real.sqrt (stepDistSq A π x s) := by
    rw [hu2, hv2] at hcs
    have hsq : (∑ p, u p * v p) ^ 2 ≤ (Real.sqrt (stepDistSq A π x r) * Real.sqrt (stepDistSq A π x s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x r),
          Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x s)]
      exact hcs
    have hrhs_nn : 0 ≤ Real.sqrt (stepDistSq A π x r) * Real.sqrt (stepDistSq A π x s) := by positivity
    nlinarith [le_abs_self (∑ p, u p * v p)]
  have hexp : ∑ p, (u p + v p) ^ 2 = stepDistSq A π x r + 2 * (∑ p, u p * v p) + stepDistSq A π x s := by
    have h1 : ∀ p, (u p + v p) ^ 2 = u p ^ 2 + 2 * (u p * v p) + v p ^ 2 := fun p => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hu2, hv2]
  have hsq_goal : stepDistSq A π x (r + s) ≤
      (Real.sqrt (stepDistSq A π x r) + Real.sqrt (stepDistSq A π x s)) ^ 2 := by
    have hrhs : (Real.sqrt (stepDistSq A π x r) + Real.sqrt (stepDistSq A π x s)) ^ 2 =
        stepDistSq A π x r + 2 * (Real.sqrt (stepDistSq A π x r) * Real.sqrt (stepDistSq A π x s)) +
        stepDistSq A π x s := by
      have h1 := Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x r)
      have h2 := Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x s)
      nlinarith
    linarith
  have hnn : 0 ≤ Real.sqrt (stepDistSq A π x r) + Real.sqrt (stepDistSq A π x s) := by positivity
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq_goal

/-- Quadratic subadditivity: `D(r + s) ≤ 2 * D(r) + 2 * D(s)`. -/
lemma stepDistSq_add_le_two {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (r s : ℕ) :
    stepDistSq A π x (r + s) ≤ 2 * stepDistSq A π x r + 2 * stepDistSq A π x s := by
  have h1 := sqrt_stepDistSq_add_le hStoch hStat x r s
  have hnn : 0 ≤ Real.sqrt (stepDistSq A π x (r + s)) := Real.sqrt_nonneg _
  have hsq := pow_le_pow_left₀ hnn h1 2
  rw [Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x (r + s))] at hsq
  have ha := Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x r)
  have hb := Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x s)
  nlinarith [sq_nonneg (Real.sqrt (stepDistSq A π x r) - Real.sqrt (stepDistSq A π x s))]

lemma stepDistSq_mul_le_sq {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (s : ℕ) :
    stepDistSq A π x s ≤ (s : ℝ) ^ 2 * stepDistSq A π x 1 := by
  have hsqrt : ∀ k : ℕ, Real.sqrt (stepDistSq A π x k) ≤ (k : ℝ) * Real.sqrt (stepDistSq A π x 1) := by
    intro k
    induction k with
    | zero => simp [stepDistSq_zero]
    | succ k ih =>
      have h := sqrt_stepDistSq_add_le hStoch hStat x k 1
      push_cast; linarith
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt s) 2
  rw [Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x s), mul_pow,
      Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x 1)] at h1
  exact h1

lemma stepDistSq_le_bound {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (s : ℕ) :
    stepDistSq A π x s ≤ ∑ i : Fin n, ∑ j : Fin n, dist (x i) (x j) ^ 2 := by
  dsimp [stepDistSq]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  have hπ1 : π i ≤ 1 := by
    have := Finset.single_le_sum (fun k _ => hStat.1 k) (Finset.mem_univ i)
    linarith [hStat.2.1]
  have hA1 : (A ^ s) i j ≤ 1 := by
    have := Finset.single_le_sum (fun k _ => matPow_nonneg hStoch s i k) (Finset.mem_univ j)
    linarith [matPow_row_sum hStoch s i]
  have hmul : π i * (A ^ s) i j ≤ 1 := by nlinarith [hStat.1 i, matPow_nonneg hStoch s i j]
  nlinarith [sq_nonneg (dist (x i) (x j))]

lemma summable_geom_stepDistSq {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Summable (fun s : ℕ => p * (1 - p) ^ s * stepDistSq A π x s) := by
  have hq_nn : 0 ≤ 1 - p := by linarith
  have hq_lt : 1 - p < 1 := by linarith
  refine Summable.of_nonneg_of_le
    (fun s => mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg hq_nn s))
      (stepDistSq_nonneg hStoch hStat x s))
    (fun s => mul_le_mul_of_nonneg_left (stepDistSq_le_bound hStoch hStat x s)
      (mul_nonneg (le_of_lt hp0) (pow_nonneg hq_nn s)))
    (((summable_geometric_of_lt_one hq_nn hq_lt).mul_left p).mul_right _)

end MetricComparison

/-! ## Elementary Real & Exponential Lemmas for Inverse-Geometric Upper-Window Averaging -/

section ElementaryBounds

/-- Core 3-line exponential inequality: for `0 ≤ y < 1`, `exp (2 * y) ≤ (1 + y) / (1 - y)`. -/
lemma exp_two_mul_le_div {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.exp (2 * y) ≤ (1 + y) / (1 - y) := by
  -- Show `g y := (1 + y) * exp (-y) - (1 - y) * exp y ≥ 0` on `[0, ∞)` since `g 0 = 0` and `g' y = y * (e^y - e^{-y}) ≥ 0`!
  let g : ℝ → ℝ := fun u => (1 + u) * Real.exp (-u) - (1 - u) * Real.exp u
  have hderiv : ∀ u : ℝ, HasDerivAt g (u * (Real.exp u - Real.exp (-u))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by simpa using (hasDerivAt_id u).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
      have := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
      have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      simpa [Pi.sub_def] using this
    have h4 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
    have hcomb := (h1.mul h2).sub (h3.mul h4)
    convert hcomb using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
    · exact (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
    · intro u hu
      rw [(hderiv u).deriv]
      have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
      have hexp : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg hu0 (sub_nonneg.mpr hexp)
  have hg0 : g 0 = 0 := by simp [g]
  have hgy : 0 ≤ g y := by
    rw [← hg0]
    exact hmono (le_refl (0 : ℝ)) hy0 hy0
  -- `(1 - y) * exp y ≤ (1 + y) * exp (-y)` ⇒ `exp (2y) ≤ (1 + y) / (1 - y)`
  have h1 : (1 - y) * Real.exp y ≤ (1 + y) * Real.exp (-y) := by dsimp [g] at hgy; linarith
  have h1y : 0 < 1 - y := by linarith
  rw [le_div_iff₀ h1y]
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos y))
  have hL : (1 - y) * Real.exp y * Real.exp y = Real.exp (2 * y) * (1 - y) := by
    rw [mul_assoc, ← Real.exp_add, show y + y = 2 * y by ring]; ring
  have hR : (1 + y) * Real.exp (-y) * Real.exp y = 1 + y := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- For every `t ≥ 1`, `q = t / (t + 2) ≤ exp (-2 / (t + 1))`. -/
lemma q_le_exp_neg {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) / ((t : ℝ) + 2) ≤ Real.exp (-(2 / ((t : ℝ) + 1))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hy0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hy1 : 1 / ((t : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h := exp_two_mul_le_div hy0 hy1
  have hrat : (1 + 1 / ((t : ℝ) + 1)) / (1 - 1 / ((t : ℝ) + 1)) = ((t : ℝ) + 2) / (t : ℝ) := by
    have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
    have h3 : 1 - 1 / ((t : ℝ) + 1) ≠ 0 := by linarith
    rw [div_eq_div_iff h3 h2]
    field_simp; ring
  have h2y : 2 * (1 / ((t : ℝ) + 1)) = 2 / ((t : ℝ) + 1) := by ring
  rw [hrat, h2y] at h
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (Real.exp_pos _) h
  simpa [inv_div] using hinv

/-- Exact cancellation lemma: for EVERY `t ≥ 1`,
    `((t + 2) / (2 * t)) * ((t + 2) / t) ^ t ≥ (1 / 2) * exp 2`! -/
lemma exact_inv_q_pow_cancellation {t : ℕ} (ht : 1 ≤ t) :
    (1 / 2 : ℝ) * Real.exp 2 ≤ (((t : ℝ) + 2) / (2 * (t : ℝ))) * (((t : ℝ) + 2) / (t : ℝ)) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hq := q_le_exp_neg ht
  have hinv : Real.exp (2 / ((t : ℝ) + 1)) ≤ ((t : ℝ) + 2) / (t : ℝ) := by
    have hpos : 0 < (t : ℝ) / ((t : ℝ) + 2) := by positivity
    have h1 := inv_anti₀ hpos hq
    simpa [Real.exp_neg, inv_inv, inv_div] using h1
  have hpow : (Real.exp (2 / ((t : ℝ) + 1))) ^ t ≤ (((t : ℝ) + 2) / (t : ℝ)) ^ t :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hinv t
  have hmul := mul_le_mul hinv hpow (pow_nonneg (le_of_lt (Real.exp_pos _)) t) (by positivity)
  have hlhs : Real.exp (2 / ((t : ℝ) + 1)) * (Real.exp (2 / ((t : ℝ) + 1))) ^ t = Real.exp 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have hne : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hrhs : (((t : ℝ) + 2) / (t : ℝ)) * (((t : ℝ) + 2) / (t : ℝ)) ^ t =
      2 * ((((t : ℝ) + 2) / (2 * (t : ℝ))) * (((t : ℝ) + 2) / (t : ℝ)) ^ t) := by ring
  linarith

/-- Elementary upper bound: for `0 ≤ u ≤ 1`, `exp u ≤ 1 + u + u ^ 2`. -/
lemma exp_le_one_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; exact hu1) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, zero_add, div_one] at hb
  have hle := (abs_le.mp hb).2
  have hrem : |u| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) = (3 / 4 : ℝ) * u ^ 2 := by
    rw [abs_of_nonneg hu0]; norm_num; ring
  have h1 : Real.exp u ≤ 1 + u + (3 / 4 : ℝ) * u ^ 2 := by
    have : 0 + 1 + u = 1 + u := by ring
    linarith [hle, hrem]
  nlinarith [sq_nonneg u]

/-- Numerical bounds on `e²` and `e^{0.8}` from Mathlib's `Real.exp_one_gt_d9` / `Real.exp_one_lt_d9`. -/
lemma exp_two_gt : (7.389 : ℝ) < Real.exp 2 := by
  have he := Real.exp_one_gt_d9
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]; nlinarith

lemma exp_two_lt : Real.exp 2 < (7.3891 : ℝ) := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]; nlinarith

lemma exp_neg_two_lt : Real.exp (-2) < (0.13534 : ℝ) := by
  rw [Real.exp_neg]
  have h := exp_two_gt
  rw [inv_lt_comm₀ (by positivity) (by norm_num)]
  norm_num; linarith

/-- Fast 4th-order Taylor lower bound on `exp x` for `x ≥ 0` (tiny denominators for `norm_num`!). -/
lemma exp_ge_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h
  linarith

lemma exp_neg_le_of_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (exp_ge_taylor4 hx)

/-- 6th-order Taylor lower bound on `exp x` (used only at `x = 6/5`). -/
lemma exp_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h
  linarith

lemma exp_08_gt : (2.22 : ℝ) < Real.exp (4 / 5) := by
  have h := exp_ge_taylor4 (x := (4 / 5 : ℝ)) (by norm_num)
  norm_num at h; linarith

lemma exp_076_gt : (2.135 : ℝ) < Real.exp (19 / 25) := by
  have h := exp_ge_taylor4 (x := (19 / 25 : ℝ)) (by norm_num)
  norm_num at h; linarith

lemma exp_neg_076_le : Real.exp (-(19 / 25 : ℝ)) ≤ 0.469 := by
  have h := exp_neg_le_of_taylor4 (x := (19 / 25 : ℝ)) (by norm_num)
  norm_num at h; linarith

lemma exp_neg_114_le : Real.exp (-(57 / 50 : ℝ)) ≤ 0.322 := by
  have h := exp_neg_le_of_taylor4 (x := (57 / 50 : ℝ)) (by norm_num)
  norm_num at h; linarith

lemma exp_neg_072_le : Real.exp (-(18 / 25 : ℝ)) ≤ 0.488 := by
  have h := exp_neg_le_of_taylor4 (x := (18 / 25 : ℝ)) (by norm_num)
  norm_num at h; linarith

lemma exp_neg_078_le : Real.exp (-(39 / 50 : ℝ)) ≤ 0.459 := by
  have h := exp_neg_le_of_taylor4 (x := (39 / 50 : ℝ)) (by norm_num)
  norm_num at h; linarith

lemma exp_neg_118_le : Real.exp (-(59 / 50 : ℝ)) ≤ 0.310 := by
  have h := exp_neg_le_of_taylor4 (x := (59 / 50 : ℝ)) (by norm_num)
  norm_num at h; linarith

lemma exp_neg_12_lt : Real.exp (-(6 / 5)) < (0.3015 : ℝ) := by
  have h := inv_anti₀ (by positivity : (0 : ℝ) < 1 + (6 / 5 : ℝ) + (6 / 5) ^ 2 / 2 + (6 / 5) ^ 3 / 6 +
    (6 / 5) ^ 4 / 24 + (6 / 5) ^ 5 / 120 + (6 / 5) ^ 6 / 720) (exp_ge_taylor6 (x := (6 / 5 : ℝ)) (by norm_num))
  rw [← Real.exp_neg] at h
  norm_num at h; linarith

/-- Reusable 2-line derivative helper for `u ↦ exp (a * u)`. -/
lemma hasDerivAt_exp_const_mul (a u : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (a * x)) (a * Real.exp (a * u)) u := by
  have hlin : HasDerivAt (fun x : ℝ => a * x) a u := by
    simpa using (hasDerivAt_id u).const_mul a
  have hcomp : HasDerivAt (Real.exp ∘ fun x : ℝ => a * x) (Real.exp (a * u) * a) u :=
    (Real.hasDerivAt_exp (a * u)).comp u hlin
  simpa [Function.comp_def, mul_comm] using hcomp

/-- Any `C²` function with `f'' ≥ 0` on `[a, b]` achieves its maximum at the endpoints. -/
lemma convex_max_of_deriv2_nonneg {a b : ℝ} {f f' f'' : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ u, HasDerivAt f (f' u) u) (hf' : ∀ u, HasDerivAt f' (f'' u) u)
    (hf'' : ∀ u ∈ Set.Icc a b, 0 ≤ f'' u) :
    ∀ u ∈ Set.Icc a b, f u ≤ max (f a) (f b) := by
  intro u hu
  have hconv : ConvexOn ℝ (Set.Icc a b) f := by
    refine convexOn_of_deriv2_nonneg (convex_Icc a b)
      (fun v _ => (hf v).continuousAt.continuousWithinAt)
      (fun v _ => (hf v).differentiableAt.differentiableWithinAt)
      (fun v _ => ?_) ?_
    · have heq : deriv f = f' := funext (fun w => (hf w).deriv)
      rw [heq]; exact (hf' v).differentiableAt.differentiableWithinAt
    · intro v hv
      have heq1 : deriv f = f' := funext (fun w => (hf w).deriv)
      have heq2 : deriv f' = f'' := funext (fun w => (hf' w).deriv)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [heq1, heq2]
      exact hf'' v (interior_subset hv)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hua : u = a := le_antisymm hu.2 hu.1
    rw [hua]; exact le_max_left _ _
  · let θ : ℝ := (u - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hu.1]) (by linarith)
    have hθ1 : 0 ≤ 1 - θ := by
      dsimp [θ]; rw [sub_nonneg, div_le_one (by linarith)]; linarith [hu.2]
    have hu_comb : (1 - θ) • a + θ • b = u := by
      change (1 - θ) * a + θ * b = u
      dsimp [θ]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    have hle := hconv.2 ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hθ1 hθ0 (by ring)
    rw [hu_comb, smul_eq_mul, smul_eq_mul] at hle
    have hma : f a ≤ max (f a) (f b) := le_max_left _ _
    have hmb : f b ≤ max (f a) (f b) := le_max_right _ _
    nlinarith

/-- Coupled monotonicity of `g_t(x) = (1/2) e² (1 - e^{-2x}) - 2 ((t+1)/t) x` on `[0, 19/25]`
    for `t ≥ 22` gives `(Z - 2 * L) / t ≥ 1.38 - 1.7 / t`! -/
lemma denom_lower_bound_ge_22 {t : ℕ} (ht : 22 ≤ t) :
    let m : ℕ := (2 * t + 2) / 5
    let L : ℕ := t - m
    let p : ℝ := 2 / ((t : ℝ) + 2)
    let q : ℝ := (t : ℝ) / ((t : ℝ) + 2)
    let Z : ℝ := (q⁻¹) ^ t * (1 - q ^ L) / p
    (1.38 : ℝ) - 1.7 / (t : ℝ) ≤ (Z - 2 * (L : ℝ)) / (t : ℝ) := by
  intro m L p q Z
  have ht_r : (22 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hq_pos : 0 < q := by dsimp [q]; positivity
  -- Bounds on `L = t - (2t + 2)/5`: `3t - 2 ≤ 5L ≤ 3t + 2`
  have hm_le : 5 * m ≤ 2 * t + 2 := Nat.mul_div_le (2 * t + 2) 5
  have hm_ge : 2 * t - 2 ≤ 5 * m := by omega
  have hL_le_nat : 5 * L ≤ 3 * t + 2 := by omega
  have hL_ge_nat : 3 * t - 2 ≤ 5 * L := by omega
  have hL_le : (L : ℝ) ≤ (3 * (t : ℝ) + 2) / 5 := by
    have : (5 : ℝ) * (L : ℝ) ≤ 3 * (t : ℝ) + 2 := by exact_mod_cast hL_le_nat
    linarith
  have hL_ge : (3 * (t : ℝ) - 2) / 5 ≤ (L : ℝ) := by
    have h1 : 3 * t ≤ 5 * L + 2 := by omega
    have h2 : (3 : ℝ) * (t : ℝ) ≤ 5 * (L : ℝ) + 2 := by exact_mod_cast h1
    linarith
  -- Step 1: `Z / t ≥ (1/2) * e² * (1 - exp (-2 * L / (t + 1)))`
  have hZ_ge : (1 / 2 : ℝ) * Real.exp 2 * (1 - Real.exp (-(2 * (L : ℝ) / ((t : ℝ) + 1)))) ≤ Z / (t : ℝ) := by
    have hZ_rew : Z / (t : ℝ) = (((t : ℝ) + 2) / (2 * (t : ℝ))) * (((t : ℝ) + 2) / (t : ℝ)) ^ t * (1 - q ^ L) := by
      dsimp [Z, p, q]; rw [inv_div]; field_simp
    rw [hZ_rew]
    have hqL : q ^ L ≤ Real.exp (-(2 * (L : ℝ) / ((t : ℝ) + 1))) := by
      have hq1 := q_le_exp_neg (by omega : 1 ≤ t)
      calc q ^ L ≤ (Real.exp (-(2 / ((t : ℝ) + 1)))) ^ L := pow_le_pow_left₀ (le_of_lt hq_pos) hq1 L
        _ = Real.exp (-(2 * (L : ℝ) / ((t : ℝ) + 1))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h1qL : 0 ≤ 1 - Real.exp (-(2 * (L : ℝ) / ((t : ℝ) + 1))) := by
      have : -(2 * (L : ℝ) / ((t : ℝ) + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith [Real.exp_le_one_iff.mpr this]
    have hcan := exact_inv_q_pow_cancellation (by omega : 1 ≤ t)
    exact mul_le_mul hcan (by linarith) h1qL (by positivity)
  -- Step 2: `g(x) = (1/2) e² (1 - e^{-2x}) - 2 ((t+1)/t) x` is increasing on `[0, 31/50]`!
  let x : ℝ := (L : ℝ) / ((t : ℝ) + 1)
  let x0 : ℝ := (3 * (t : ℝ) - 2) / (5 * ((t : ℝ) + 1))
  have hx0_le_x : x0 ≤ x := by
    dsimp [x, x0]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hL_ge]
  have hx_le : x ≤ 31 / 50 := by
    dsimp [x]
    rw [div_le_iff₀ (by positivity)]
    linarith [hL_le]
  have hx0_nn : 0 ≤ x0 := div_nonneg (by linarith) (by positivity)
  let g : ℝ → ℝ := fun u => (1 / 2 : ℝ) * Real.exp 2 * (1 - Real.exp (-2 * u)) - 2 * (((t : ℝ) + 1) / (t : ℝ)) * u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.exp (2 - 2 * u) - 2 * (((t : ℝ) + 1) / (t : ℝ))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * u)) u :=
      hasDerivAt_exp_const_mul (-2) u
    have h2 : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.exp 2 * (1 - Real.exp (-2 * u)))
        ((1 / 2 : ℝ) * Real.exp 2 * (2 * Real.exp (-2 * u))) u := by
      have hsub : HasDerivAt (fun u : ℝ => 1 - Real.exp (-2 * u)) (0 - (-2 * Real.exp (-2 * u))) u :=
        (hasDerivAt_const u (1 : ℝ)).sub h1
      have hsub' : HasDerivAt (fun u : ℝ => 1 - Real.exp (-2 * u)) (2 * Real.exp (-2 * u)) u := by
        simpa using hsub
      exact hsub'.const_mul ((1 / 2 : ℝ) * Real.exp 2)
    have h3 : HasDerivAt (fun u : ℝ => 2 * (((t : ℝ) + 1) / (t : ℝ)) * u) (2 * (((t : ℝ) + 1) / (t : ℝ))) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * (((t : ℝ) + 1) / (t : ℝ)))
    have hcomb : HasDerivAt g
        ((1 / 2 : ℝ) * Real.exp 2 * (2 * Real.exp (-2 * u)) - 2 * (((t : ℝ) + 1) / (t : ℝ))) u :=
      h2.sub h3
    have hval : (1 / 2 : ℝ) * Real.exp 2 * (2 * Real.exp (-2 * u)) - 2 * (((t : ℝ) + 1) / (t : ℝ)) =
        Real.exp (2 - 2 * u) - 2 * (((t : ℝ) + 1) / (t : ℝ)) := by
      have hexp : Real.exp 2 * Real.exp (-2 * u) = Real.exp (2 - 2 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rwa [hval] at hcomb
  have hg_mono : MonotoneOn g (Set.Icc 0 (31 / 50)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (31 / 50))
      (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hg_deriv u).deriv]
    have hu_mem : u ∈ Set.Ioo (0 : ℝ) (31 / 50) := by simpa [interior_Icc] using hu
    have hu_le : u ≤ 31 / 50 := le_of_lt hu_mem.2
    have h2u : (19 / 25 : ℝ) ≤ 2 - 2 * u := by linarith
    have he1 : (2.135 : ℝ) ≤ Real.exp (2 - 2 * u) := le_trans (le_of_lt exp_076_gt) (Real.exp_le_exp.mpr h2u)
    have ht1 : 2 * (((t : ℝ) + 1) / (t : ℝ)) ≤ 2.1 := by
      rw [mul_div_assoc', div_le_iff₀ ht_pos]; linarith
    linarith
  have hgx0_le_gx : g x0 ≤ g x := hg_mono ⟨hx0_nn, le_trans hx0_le_x hx_le⟩ ⟨le_trans hx0_nn hx0_le_x, hx_le⟩ hx0_le_x
  have hgx_le_denom : g x ≤ (Z - 2 * (L : ℝ)) / (t : ℝ) := by
    have h1 : 2 * (((t : ℝ) + 1) / (t : ℝ)) * x = 2 * (L : ℝ) / (t : ℝ) := by
      dsimp [x]; have hne : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have h2 : -2 * x = -(2 * (L : ℝ) / ((t : ℝ) + 1)) := by dsimp [x]; ring
    dsimp [g]
    rw [h1, h2, sub_div]
    linarith [hZ_ge]
  -- Step 3: Elementary lower bound on `g x0`:
  -- `2 * x0 = 6/5 - 2 / (t + 1)`, so `exp (-2 * x0) = exp (-6/5) * exp (2 / (t + 1))`!
  have hg_x0_ge : (1.38 : ℝ) - 1.7 / (t : ℝ) ≤ g x0 := by
    have h2x0 : -2 * x0 = -(6 / 5 : ℝ) + 2 / ((t : ℝ) + 1) := by
      dsimp [x0]; have hne : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hu_le1 : 2 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hexp_u : Real.exp (2 / ((t : ℝ) + 1)) ≤ 1 + 2 / ((t : ℝ) + 1) + (2 / ((t : ℝ) + 1)) ^ 2 :=
      exp_le_one_add_sq (by positivity) hu_le1
    have hsq_u : (2 / ((t : ℝ) + 1)) ^ 2 ≤ 0.2 / ((t : ℝ) + 1) := by
      have hne : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [sq, div_mul_div_comm, div_le_div_iff₀ (by positivity) hne]
      nlinarith [ht_r]
    have hadd_u : 2 / ((t : ℝ) + 1) + 0.2 / ((t : ℝ) + 1) = 2.2 / ((t : ℝ) + 1) := by ring
    have hexp_u2 : Real.exp (2 / ((t : ℝ) + 1)) ≤ 1 + 2.2 / ((t : ℝ) + 1) := by linarith
    have hexp_2x0 : Real.exp (-2 * x0) ≤ (0.3015 : ℝ) * (1 + 2.2 / ((t : ℝ) + 1)) := by
      rw [h2x0, Real.exp_add]
      exact mul_le_mul (le_of_lt exp_neg_12_lt) hexp_u2 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h1m : 1 - (0.3015 : ℝ) * (1 + 2.2 / ((t : ℝ) + 1)) ≤ 1 - Real.exp (-2 * x0) := by linarith
    have h1m_nn : 0 ≤ 1 - (0.3015 : ℝ) * (1 + 2.2 / ((t : ℝ) + 1)) := by
      have : 2.2 / ((t : ℝ) + 1) ≤ 0.1 := by rw [div_le_iff₀ (by positivity)]; linarith [ht_r]
      linarith
    have hterm1 : (1 / 2 : ℝ) * 7.389 * (1 - 0.3015 * (1 + 2.2 / ((t : ℝ) + 1))) ≤
        (1 / 2 : ℝ) * Real.exp 2 * (1 - Real.exp (-2 * x0)) := by
      exact mul_le_mul (by linarith [exp_two_gt]) h1m h1m_nn (by positivity)
    have hterm2 : 2 * (((t : ℝ) + 1) / (t : ℝ)) * x0 = 1.2 - 0.8 / (t : ℝ) := by
      dsimp [x0]; have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
      field_simp; ring
    have h22_le : 2.2 / ((t : ℝ) + 1) ≤ 2.2 / (t : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) ht_pos (by linarith)
    have ht_inv_nn : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
    have hterm1_t : (1 / 2 : ℝ) * 7.389 * (1 - 0.3015 * (1 + 2.2 / (t : ℝ))) ≤
        (1 / 2 : ℝ) * Real.exp 2 * (1 - Real.exp (-2 * x0)) := by linarith [hterm1, h22_le]
    dsimp [g]
    rw [hterm2]
    have hlin_t : (1.38 : ℝ) - 1.7 * (1 / (t : ℝ)) ≤
        (1 / 2 : ℝ) * 7.389 * (1 - 0.3015 * (1 + 2.2 * (1 / (t : ℝ)))) - (1.2 - 0.8 * (1 / (t : ℝ))) := by
      nlinarith [ht_inv_nn]
    have hrew1 : 1.7 / (t : ℝ) = 1.7 * (1 / (t : ℝ)) := by ring
    have hrew2 : 2.2 / (t : ℝ) = 2.2 * (1 / (t : ℝ)) := by ring
    have hrew3 : 0.8 / (t : ℝ) = 0.8 * (1 / (t : ℝ)) := by ring
    linarith [hterm1_t, hlin_t, hrew1, hrew2, hrew3]
  linarith

set_option maxHeartbeats 600000 in
/-- Convex-endpoint upper bound for `t ≥ 22` and `k ∈ {1..t}`: `t * C(t, m, k) ≤ 2`! -/
lemma coeff_bound_ge_22 {t k : ℕ} (ht : 22 ≤ t) (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    let m : ℕ := (2 * t + 2) / 5
    let L : ℕ := t - m
    let p : ℝ := 2 / ((t : ℝ) + 2)
    let q : ℝ := (t : ℝ) / ((t : ℝ) + 2)
    let Z : ℝ := (q⁻¹) ^ t * (1 - q ^ L) / p
    0 < Z - 2 * (L : ℝ) ∧
    (t : ℝ) * (p * q ^ k +
      (2 * ((min k L : ℕ) : ℝ) * p * q ^ k +
        (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) / (Z - 2 * (L : ℝ))) ≤ 2 := by
  intro m L p q Z
  have ht_r : (22 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hden := denom_lower_bound_ge_22 ht
  dsimp only at hden
  have hden_pos_lin : (0 : ℝ) < 1.38 - 1.7 / (t : ℝ) := by
    have : 1.7 / (t : ℝ) ≤ 1.7 / 22 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht_r
    linarith
  have hZL_pos : 0 < Z - 2 * (L : ℝ) := by
    have : 0 < (Z - 2 * (L : ℝ)) / (t : ℝ) := lt_of_lt_of_le hden_pos_lin hden
    exact (div_pos_iff_of_pos_right ht_pos).mp this
  refine ⟨hZL_pos, ?_⟩
  let D : ℝ := 2 / (1.38 - 1.7 / (t : ℝ))
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_le : D ≤ 1.536 := by
    dsimp [D]
    rw [div_le_iff₀ hden_pos_lin]
    have : 1.7 / (t : ℝ) ≤ 1.7 / 22 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht_r
    nlinarith
  have h2t_div : 2 * (t : ℝ) / (Z - 2 * (L : ℝ)) ≤ D := by
    dsimp [D]
    rw [show 2 * (t : ℝ) / (Z - 2 * (L : ℝ)) = 2 / ((Z - 2 * (L : ℝ)) / (t : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) hden_pos_lin hden
  -- Case 1: `k ≤ m` (pure Bernoulli `(1 + 2/t)^k ≥ 1 + 2k/t` + `D ≤ 2`!)
  by_cases hkm : m + 1 ≤ k
  swap
  · simp only [hkm, ↓reduceIte, add_zero]
    have hmin_le : ((min k L : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.min_le_left k L
    have hstep1 : (t : ℝ) * (p * q ^ k + 2 * ((min k L : ℕ) : ℝ) * p * q ^ k / (Z - 2 * (L : ℝ))) ≤
        ((t : ℝ) * p) * q ^ k * (1 + D * ((k : ℝ) / (t : ℝ))) := by
      have hfac : (t : ℝ) * (p * q ^ k + 2 * ((min k L : ℕ) : ℝ) * p * q ^ k / (Z - 2 * (L : ℝ))) =
          ((t : ℝ) * p) * q ^ k * (1 + (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * (((min k L : ℕ) : ℝ) / (t : ℝ))) := by
        have hne1 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
        have hne2 : Z - 2 * (L : ℝ) ≠ 0 := ne_of_gt hZL_pos
        field_simp
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * (((min k L : ℕ) : ℝ) / (t : ℝ)) ≤
          D * ((k : ℝ) / (t : ℝ)) :=
        mul_le_mul h2t_div (div_le_div_of_nonneg_right hmin_le (le_of_lt ht_pos)) (by positivity) (le_of_lt hD_pos)
      linarith
    have htp : (t : ℝ) * p ≤ 2 := by
      dsimp [p]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    have hbern : 1 + 2 * ((k : ℝ) / (t : ℝ)) ≤ (q⁻¹) ^ k := by
      have hqinv : q⁻¹ = 1 + 2 / (t : ℝ) := by
        dsimp [q]; rw [inv_div]; have hne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos; field_simp
      rw [hqinv]
      have h2t_nn : (0 : ℝ) ≤ 2 / (t : ℝ) := by positivity
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 2 / (t : ℝ)) k
      have hrew : (k : ℝ) * (2 / (t : ℝ)) = 2 * ((k : ℝ) / (t : ℝ)) := by ring
      linarith
    have hq_inv_le : q ^ k * (1 + D * ((k : ℝ) / (t : ℝ))) ≤ 1 := by
      have hle2 : 1 + D * ((k : ℝ) / (t : ℝ)) ≤ 1 + 2 * ((k : ℝ) / (t : ℝ)) := by
        have hkn : (0 : ℝ) ≤ (k : ℝ) / (t : ℝ) := by positivity
        nlinarith [hD_le]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hle2 hbern) (pow_nonneg (le_of_lt hq_pos) k)
      have hcancel : q ^ k * (q⁻¹) ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hq_pos), one_pow]
      linarith
    calc (t : ℝ) * (p * q ^ k + 2 * ((min k L : ℕ) : ℝ) * p * q ^ k / (Z - 2 * (L : ℝ)))
        ≤ ((t : ℝ) * p) * (q ^ k * (1 + D * ((k : ℝ) / (t : ℝ)))) := by linarith [hstep1]
      _ ≤ 2 * 1 := mul_le_mul htp hq_inv_le (by positivity) (by norm_num)
      _ = 2 := mul_one 2
  -- Case 2: `m + 1 ≤ k ≤ t` — factor out `t / (t + 2)` and use convexity on `[0.4, L_hi]` & `[L_hi, 1]`!
  · simp only [hkm, ↓reduceIte]
    have hfac_t : (t : ℝ) * (p * q ^ k + (2 * ((min k L : ℕ) : ℝ) * p * q ^ k + 2 * q ^ (t + 1 - k)) / (Z - 2 * (L : ℝ))) =
        ((t : ℝ) / ((t : ℝ) + 2)) *
        (2 * q ^ k * (1 + (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * (((min k L : ℕ) : ℝ) / (t : ℝ))) +
          (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * q ^ (t - k)) := by
      have hpow_split : q ^ (t + 1 - k) = q * q ^ (t - k) := by
        have hsub : t + 1 - k = (t - k) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hpow_split]
      dsimp [p, q]
      have h1 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
      have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
      have h3 : Z - 2 * (L : ℝ) ≠ 0 := ne_of_gt hZL_pos
      field_simp; ring
    rw [hfac_t]
    -- Need `inner ≤ 2 + 4 / t` (since `(t / (t + 2)) * (2 + 4 / t) = 2`)!
    suffices hinner : 2 * q ^ k * (1 + (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * (((min k L : ℕ) : ℝ) / (t : ℝ))) +
        (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * q ^ (t - k) ≤ 2 + 4 / (t : ℝ) by
      have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (t : ℝ) / ((t : ℝ) + 2))
      have heq : ((t : ℝ) / ((t : ℝ) + 2)) * (2 + 4 / (t : ℝ)) = 2 := by
        have h1 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
        have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      linarith
    -- Replace `q^k`, `q^(t-k)`, `2t/(Z-2L)` by `exp(-c*x)`, `exp(-c*(1-x))`, `D`
    let c : ℝ := 2 * (t : ℝ) / ((t : ℝ) + 1)
    let x : ℝ := (k : ℝ) / (t : ℝ)
    let Lhi : ℝ := 3 / 5 + 2 / (5 * (t : ℝ))
    have hc_ge : (44 / 23 : ℝ) ≤ c := by
      dsimp [c]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hc_le : c ≤ 2 := by
      dsimp [c]; rw [div_le_iff₀ (by positivity)]; linarith
    have hqk_exp : q ^ k ≤ Real.exp (-c * x) := by
      have hq1 := q_le_exp_neg (by omega : 1 ≤ t)
      calc q ^ k ≤ (Real.exp (-(2 / ((t : ℝ) + 1)))) ^ k := pow_le_pow_left₀ (le_of_lt hq_pos) hq1 k
        _ = Real.exp (-c * x) := by
          rw [← Real.exp_nat_mul]; congr 1
          dsimp [c, x]; have h1 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos; field_simp
    have hqtk_exp : q ^ (t - k) ≤ Real.exp (-c * (1 - x)) := by
      have hq1 := q_le_exp_neg (by omega : 1 ≤ t)
      calc q ^ (t - k) ≤ (Real.exp (-(2 / ((t : ℝ) + 1)))) ^ (t - k) :=
            pow_le_pow_left₀ (le_of_lt hq_pos) hq1 (t - k)
        _ = Real.exp (-c * (1 - x)) := by
          rw [← Real.exp_nat_mul]; congr 1
          have hsub : ((t - k : ℕ) : ℝ) = (t : ℝ) - (k : ℝ) := Nat.cast_sub hkt
          rw [hsub]
          dsimp [c, x]; have h1 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos; field_simp
    have hL_le_hi : (L : ℝ) / (t : ℝ) ≤ Lhi := by
      have hL_le_nat : 5 * L ≤ 3 * t + 2 := by omega
      have hL_le : (5 : ℝ) * (L : ℝ) ≤ 3 * (t : ℝ) + 2 := by exact_mod_cast hL_le_nat
      dsimp [Lhi]
      have hne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
      rw [div_le_iff₀ ht_pos]
      have : (3 / 5 + 2 / (5 * (t : ℝ))) * (t : ℝ) = (3 * (t : ℝ) + 2) / 5 := by field_simp
      linarith
    have hmin_le : ((min k L : ℕ) : ℝ) / (t : ℝ) ≤ min x Lhi := by
      rw [le_min_iff]
      constructor
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left k L) (le_of_lt ht_pos)
      · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right k L) (le_of_lt ht_pos)) hL_le_hi
    have hstep_exp :
        2 * q ^ k * (1 + (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * (((min k L : ℕ) : ℝ) / (t : ℝ))) +
          (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * q ^ (t - k) ≤
        2 * Real.exp (-c * x) * (1 + D * min x Lhi) + D * Real.exp (-c * (1 - x)) := by
      have h1 : 1 + (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * (((min k L : ℕ) : ℝ) / (t : ℝ)) ≤
          1 + D * min x Lhi := by
        have := mul_le_mul h2t_div hmin_le (by positivity) (le_of_lt hD_pos)
        linarith
      have hA : 2 * q ^ k * (1 + (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * (((min k L : ℕ) : ℝ) / (t : ℝ))) ≤
          2 * Real.exp (-c * x) * (1 + D * min x Lhi) :=
        mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      have hB : (2 * (t : ℝ) / (Z - 2 * (L : ℝ))) * q ^ (t - k) ≤ D * Real.exp (-c * (1 - x)) :=
        mul_le_mul h2t_div hqtk_exp (pow_nonneg (le_of_lt hq_pos) _) (le_of_lt hD_pos)
      linarith
    refine le_trans hstep_exp ?_
    -- Show `x ∈ [2/5, 1]` and evaluate the two convex subintervals `[2/5, Lhi]` and `[Lhi, 1]`!
    have hx_ge : (2 / 5 : ℝ) ≤ x := by
      have hk_ge_nat : 2 * t ≤ 5 * k := by omega
      have hk_ge : (2 : ℝ) * (t : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast hk_ge_nat
      dsimp [x]; rw [div_le_div_iff₀ (by norm_num) ht_pos]; linarith
    have hx_le1 : x ≤ 1 := by
      dsimp [x]; rw [div_le_one ht_pos]; exact_mod_cast hkt
    have hLhi_ge : (2 / 5 : ℝ) ≤ Lhi := by
      dsimp [Lhi]
      have hpos : (0 : ℝ) ≤ 2 / (5 * (t : ℝ)) := by positivity
      linarith
    have hLhi_le : Lhi ≤ (62 / 100 : ℝ) := by
      dsimp [Lhi]
      have : 2 / (5 * (t : ℝ)) ≤ 2 / (5 * 22) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [ht_r])
      linarith
    have hexp_c04 : Real.exp (-c * (2 / 5)) ≤ 0.469 :=
      le_trans (Real.exp_le_exp.mpr (by nlinarith only [hc_ge])) exp_neg_076_le
    have hexp_c06 : Real.exp (-c * (3 / 5)) ≤ 0.322 :=
      le_trans (Real.exp_le_exp.mpr (by nlinarith only [hc_ge])) exp_neg_114_le
    have hexp_cLhi : Real.exp (-c * Lhi) ≤ 0.322 := by
      have h1 : (3 / 5 : ℝ) ≤ Lhi := by
        dsimp [Lhi]
        have hpos : (0 : ℝ) ≤ 2 / (5 * (t : ℝ)) := by positivity
        linarith
      exact le_trans (Real.exp_le_exp.mpr (by nlinarith only [hc_ge, h1])) hexp_c06
    have hexp_c1Lhi : Real.exp (-c * (1 - Lhi)) ≤ 0.488 := by
      have h1 : (38 / 100 : ℝ) ≤ 1 - Lhi := by linarith only [hLhi_le]
      exact le_trans (Real.exp_le_exp.mpr (by nlinarith only [hc_ge, h1])) exp_neg_072_le
    -- Tight `t`-dependent bound at `u = 1`!
    -- `2 * exp (-c) * (1 + D * Lhi) + D ≤ 2 + 4 / t`!
    -- Since `c = 2 - 2 / (t + 1)`, `exp (-c) = exp (-2) * exp (2 / (t + 1)) ≤ 0.13534 * (1 + 2.2 / t)`!
    have hexp_c1 : Real.exp (-c * 1) ≤ (0.13534 : ℝ) * (1 + 2.2 / (t : ℝ)) := by
      have hc_eq : -c * 1 = -2 + 2 / ((t : ℝ) + 1) := by
        dsimp [c]
        have hne : (t : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hc_eq, Real.exp_add]
      have hu_le1 : 2 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [ht_r]
      have hexp_u := exp_le_one_add_sq (by positivity) hu_le1
      have hsq_u : (2 / ((t : ℝ) + 1)) ^ 2 ≤ 0.2 / ((t : ℝ) + 1) := by
        rw [sq, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [ht_r]
      have hadd_u : 2 / ((t : ℝ) + 1) + 0.2 / ((t : ℝ) + 1) = 2.2 / ((t : ℝ) + 1) := by ring
      have hinv_le : 2.2 / ((t : ℝ) + 1) ≤ 2.2 / (t : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) ht_pos (by linarith only [])
      exact mul_le_mul (le_of_lt exp_neg_two_lt) (by linarith only [hexp_u, hsq_u, hadd_u, hinv_le])
        (le_of_lt (Real.exp_pos _)) (by norm_num)
    -- Endpoint `x = 1`: `2 * exp(-c) * (1 + D * Lhi) + D ≤ 2 + 4 / t`!
    have hend_1 : 2 * Real.exp (-c * 1) * (1 + D * Lhi) + D * Real.exp (-c * (1 - 1)) ≤ 2 + 4 / (t : ℝ) := by
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      -- Bound `D = 2 / (1.38 - 1.7/t) ≤ 1.4493 + 2 / t`!
      have hD_lin : D ≤ 1.4493 + 2 / (t : ℝ) := by
        dsimp [D]
        rw [div_le_iff₀ hden_pos_lin]
        have h1 : 1 / (t : ℝ) ≤ 1 / 22 := one_div_le_one_div_of_le (by norm_num) ht_r
        have hsq : (1 / (t : ℝ)) ^ 2 ≤ (1 / 22 : ℝ) * (1 / (t : ℝ)) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hmul : (1.4493 + 2 / (t : ℝ)) * (1.38 - 1.7 / (t : ℝ)) =
            1.4493 * 1.38 + (2 * 1.38 - 1.4493 * 1.7) * (1 / (t : ℝ)) - 3.4 * (1 / (t : ℝ)) ^ 2 := by ring
        have hinv_nn : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
        linarith only [hmul, hsq, hinv_nn]
      have hDL : 1 + D * Lhi ≤ 1 + 1.536 * 0.62 := by nlinarith only [hD_le, hLhi_le, hD_pos, hLhi_ge]
      have hterm1 : 2 * Real.exp (-c) * (1 + D * Lhi) ≤
          2 * (0.13534 * (1 + 2.2 / (t : ℝ))) * (1 + 1.536 * 0.62) := by
        have hexp_c1' : Real.exp (-c) ≤ (0.13534 : ℝ) * (1 + 2.2 / (t : ℝ)) := by
          simpa [mul_one] using hexp_c1
        exact mul_le_mul (by linarith only [hexp_c1']) hDL (by positivity) (by positivity)
      have hinv_nn : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
      have h4eq : 4 / (t : ℝ) = 4 * (1 / (t : ℝ)) := by ring
      have h20eq : 2 / (t : ℝ) = 2 * (1 / (t : ℝ)) := by ring
      have h22eq : 2.2 / (t : ℝ) = 2.2 * (1 / (t : ℝ)) := by ring
      linarith only [hterm1, hD_lin, hinv_nn, h4eq, h20eq, h22eq]
    -- Endpoint `x = 2/5` and `x = Lhi`: split `t ≤ 60` (`4/t ≥ 1/15`) vs `61 ≤ t` (`c ≥ 61/31`, `D ≤ 1.48`)!
    have hend_04 : 2 * Real.exp (-c * (2 / 5)) * (1 + D * (2 / 5)) + D * Real.exp (-c * (1 - 2 / 5)) ≤ 2 + 4 / (t : ℝ) := by
      have hsub : (1 - 2 / 5 : ℝ) = 3 / 5 := by norm_num
      rw [hsub]
      by_cases ht60 : t ≤ 60
      · have ht60_r : (t : ℝ) ≤ 60 := by exact_mod_cast ht60
        have h4t : (1 / 15 : ℝ) ≤ 4 / (t : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) ht_pos]; linarith only [ht60_r]
        have h1 : 2 * Real.exp (-c * (2 / 5)) * (1 + D * (2 / 5)) ≤ 2 * 0.469 * (1 + 1.536 * (2 / 5)) :=
          mul_le_mul (by linarith only [hexp_c04]) (by linarith only [hD_le]) (by positivity) (by positivity)
        have h2 : D * Real.exp (-c * (3 / 5)) ≤ 1.536 * 0.322 :=
          mul_le_mul hD_le hexp_c06 (le_of_lt (Real.exp_pos _)) (by norm_num)
        linarith only [h1, h2, h4t]
      · have ht61 : (61 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 61 ≤ t by omega)
        have hc61 : (61 / 31 : ℝ) ≤ c := by
          dsimp [c]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [ht61]
        have hD61 : D ≤ 1.48 := by
          dsimp [D]; rw [div_le_iff₀ hden_pos_lin]
          have h1 : 1.7 / (t : ℝ) ≤ 1.7 / 61 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht61
          linarith only [h1]
        have he04 : Real.exp (-c * (2 / 5)) ≤ 0.459 :=
          le_trans (Real.exp_le_exp.mpr (by nlinarith only [hc61])) exp_neg_078_le
        have he06 : Real.exp (-c * (3 / 5)) ≤ 0.310 :=
          le_trans (Real.exp_le_exp.mpr (by nlinarith only [hc61])) exp_neg_118_le
        have h1 : 2 * Real.exp (-c * (2 / 5)) * (1 + D * (2 / 5)) ≤ 2 * 0.459 * (1 + 1.48 * (2 / 5)) :=
          mul_le_mul (by linarith only [he04]) (by linarith only [hD61]) (by positivity) (by positivity)
        have h2 : D * Real.exp (-c * (3 / 5)) ≤ 1.48 * 0.310 :=
          mul_le_mul hD61 he06 (le_of_lt (Real.exp_pos _)) (by norm_num)
        have ht4 : 0 ≤ 4 / (t : ℝ) := by positivity
        linarith only [h1, h2, ht4]
    have hend_Lhi : 2 * Real.exp (-c * Lhi) * (1 + D * Lhi) + D * Real.exp (-c * (1 - Lhi)) ≤ 2 + 4 / (t : ℝ) := by
      by_cases ht60 : t ≤ 60
      · have ht60_r : (t : ℝ) ≤ 60 := by exact_mod_cast ht60
        have h4t : (1 / 15 : ℝ) ≤ 4 / (t : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) ht_pos]; linarith only [ht60_r]
        have h1 : 2 * Real.exp (-c * Lhi) * (1 + D * Lhi) ≤ 2 * 0.322 * (1 + 1.536 * 0.62) :=
          mul_le_mul (by linarith only [hexp_cLhi]) (by nlinarith only [hD_le, hLhi_le, hD_pos, hLhi_ge]) (by positivity) (by positivity)
        have h2 : D * Real.exp (-c * (1 - Lhi)) ≤ 1.536 * 0.488 :=
          mul_le_mul hD_le hexp_c1Lhi (le_of_lt (Real.exp_pos _)) (by norm_num)
        linarith only [h1, h2, h4t]
      · have ht61 : (61 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 61 ≤ t by omega)
        have hc61 : (61 / 31 : ℝ) ≤ c := by
          dsimp [c]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [ht61]
        have hD61 : D ≤ 1.48 := by
          dsimp [D]; rw [div_le_iff₀ hden_pos_lin]
          have h1 : 1.7 / (t : ℝ) ≤ 1.7 / 61 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht61
          linarith only [h1]
        have hLhi61 : Lhi ≤ (61 / 100 : ℝ) := by
          dsimp [Lhi]
          have h1 : 2 / (5 * (t : ℝ)) ≤ 2 / (5 * 61) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [ht61])
          linarith only [h1]
        have heL : Real.exp (-c * Lhi) ≤ 0.310 := by
          have h1 : (3 / 5 : ℝ) ≤ Lhi := by
            dsimp [Lhi]
            have hpos : (0 : ℝ) ≤ 2 / (5 * (t : ℝ)) := by positivity
            linarith only [hpos]
          exact le_trans (Real.exp_le_exp.mpr (by nlinarith only [hc61, h1])) exp_neg_118_le
        have he1L : Real.exp (-c * (1 - Lhi)) ≤ 0.469 := by
          have h1 : (39 / 100 : ℝ) ≤ 1 - Lhi := by linarith only [hLhi61]
          exact le_trans (Real.exp_le_exp.mpr (by nlinarith only [hc61, h1])) exp_neg_076_le
        have h1 : 2 * Real.exp (-c * Lhi) * (1 + D * Lhi) ≤ 2 * 0.310 * (1 + 1.48 * 0.61) :=
          mul_le_mul (by linarith only [heL]) (by nlinarith only [hD61, hLhi61, hD_pos, hLhi_ge]) (by positivity) (by positivity)
        have h2 : D * Real.exp (-c * (1 - Lhi)) ≤ 1.48 * 0.469 :=
          mul_le_mul hD61 he1L (le_of_lt (Real.exp_pos _)) (by norm_num)
        have ht4 : 0 ≤ 4 / (t : ℝ) := by positivity
        linarith only [h1, h2, ht4]
    -- Shared derivatives for `exp (-c * u)` and `exp (-c * (1 - u))`
    have he1_deriv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-c * u)) (-c * Real.exp (-c * u)) u :=
      fun u => hasDerivAt_exp_const_mul (-c) u
    have he2_deriv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-c * (1 - u))) (c * Real.exp (-c * (1 - u))) u := by
      intro u
      have hrew : (fun x : ℝ => Real.exp (-c * (1 - x))) = (fun x : ℝ => Real.exp (-c) * Real.exp (c * x)) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      have h := (hasDerivAt_exp_const_mul c u).const_mul (Real.exp (-c))
      have hval : Real.exp (-c) * (c * Real.exp (c * u)) = c * Real.exp (-c * (1 - u)) := by
        have hex : Real.exp (-c) * Real.exp (c * u) = Real.exp (-c * (1 - u)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← mul_left_comm, hex]
      simpa [hval] using h
    -- Split into `x ≤ Lhi` vs `Lhi ≤ x` and apply `convex_max_of_deriv2_nonneg`!
    rcases le_total x Lhi with hxL | hLx
    · rw [min_eq_left hxL]
      let f1 : ℝ → ℝ := fun u => 2 * Real.exp (-c * u) * (1 + D * u) + D * Real.exp (-c * (1 - u))
      let f1' : ℝ → ℝ := fun u =>
        2 * Real.exp (-c * u) * (D - c - c * D * u) + D * c * Real.exp (-c * (1 - u))
      let f1'' : ℝ → ℝ := fun u =>
        2 * c * Real.exp (-c * u) * (c + c * D * u - 2 * D) + D * c ^ 2 * Real.exp (-c * (1 - u))
      have hf1 : ∀ u, HasDerivAt f1 (f1' u) u := by
        intro u
        have hlin2 : HasDerivAt (fun u : ℝ => 1 + D * u) D u := by
          have := ((hasDerivAt_id u).const_mul D).const_add (1 : ℝ)
          simpa using this
        have hcomb := (((he1_deriv u).const_mul 2).mul hlin2).add ((he2_deriv u).const_mul D)
        convert hcomb using 1; dsimp [f1']; ring
      have hf1' : ∀ u, HasDerivAt f1' (f1'' u) u := by
        intro u
        have hlin2 : HasDerivAt (fun u : ℝ => D - c - c * D * u) (-(c * D)) u := by
          have h1 : HasDerivAt (fun u : ℝ => c * D * u) (c * D) u := by
            simpa using (hasDerivAt_id u).const_mul (c * D)
          have := (hasDerivAt_const u (D - c)).sub h1
          simpa [Pi.sub_def] using this
        have hcomb := (((he1_deriv u).const_mul 2).mul hlin2).add ((he2_deriv u).const_mul (D * c))
        convert hcomb using 1; dsimp [f1'']; ring
      have hf1''_nn : ∀ u ∈ Set.Icc (2 / 5 : ℝ) Lhi, 0 ≤ f1'' u := by
        intro u hu
        dsimp [f1'']
        have hcoef : 0 ≤ c + c * D * u - 2 * D := by
          have hcu : (44 / 23 : ℝ) * (2 / 5) ≤ c * u := by nlinarith only [hu.1, hc_ge]
          have h1 : c * u - 2 ≤ 0 := by nlinarith only [hu.2, hLhi_le, hc_le, hu.1, hc_ge]
          nlinarith only [hc_ge, hcu, hD_le, h1]
        have hA : 0 ≤ 2 * c * Real.exp (-c * u) * (c + c * D * u - 2 * D) := by
          have hc0 : 0 ≤ c := by linarith only [hc_ge]
          have he0 : 0 ≤ Real.exp (-c * u) := le_of_lt (Real.exp_pos _)
          exact mul_nonneg (mul_nonneg (by linarith only [hc0]) he0) hcoef
        have hB : 0 ≤ D * c ^ 2 * Real.exp (-c * (1 - u)) :=
          mul_nonneg (mul_nonneg (le_of_lt hD_pos) (sq_nonneg c)) (le_of_lt (Real.exp_pos _))
        linarith only [hA, hB]
      have hmax := convex_max_of_deriv2_nonneg hLhi_ge hf1 hf1' hf1''_nn x ⟨hx_ge, hxL⟩
      exact le_trans hmax (max_le hend_04 hend_Lhi)
    · rw [min_eq_right hLx]
      let f2 : ℝ → ℝ := fun u => 2 * Real.exp (-c * u) * (1 + D * Lhi) + D * Real.exp (-c * (1 - u))
      let f2' : ℝ → ℝ := fun u => -2 * c * (1 + D * Lhi) * Real.exp (-c * u) + D * c * Real.exp (-c * (1 - u))
      let f2'' : ℝ → ℝ := fun u => 2 * c ^ 2 * (1 + D * Lhi) * Real.exp (-c * u) + D * c ^ 2 * Real.exp (-c * (1 - u))
      have hf2 : ∀ u, HasDerivAt f2 (f2' u) u := by
        intro u
        have hcomb := (((he1_deriv u).const_mul 2).mul_const (1 + D * Lhi)).add ((he2_deriv u).const_mul D)
        convert hcomb using 1; dsimp [f2']; ring
      have hf2' : ∀ u, HasDerivAt f2' (f2'' u) u := by
        intro u
        have hcomb := ((he1_deriv u).const_mul (-2 * c * (1 + D * Lhi))).add ((he2_deriv u).const_mul (D * c))
        convert hcomb using 1; dsimp [f2'']; ring
      have hf2''_nn : ∀ u ∈ Set.Icc Lhi 1, 0 ≤ f2'' u := by
        intro u _
        dsimp [f2'']
        have hDL0 : 0 ≤ 1 + D * Lhi := by nlinarith only [hD_pos, hLhi_ge]
        have hA : 0 ≤ 2 * c ^ 2 * (1 + D * Lhi) * Real.exp (-c * u) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c)) hDL0) (le_of_lt (Real.exp_pos _))
        have hB : 0 ≤ D * c ^ 2 * Real.exp (-c * (1 - u)) :=
          mul_nonneg (mul_nonneg (le_of_lt hD_pos) (sq_nonneg c)) (le_of_lt (Real.exp_pos _))
        linarith only [hA, hB]
      have hmax := convex_max_of_deriv2_nonneg (by linarith only [hLhi_le]) hf2 hf2' hf2''_nn x ⟨hLx, hx_le1⟩
      exact le_trans hmax (max_le hend_Lhi hend_1)

/-- Exact pure-`ℕ` decidable verification for small `t ∈ {2..21}` (`m = t / 3` for `t ≥ 3`, `m = 1` for `t = 2`).
    Clearing denominators by `2 * t^t * (t+2)^(t+1)` eliminates `ℚ` entirely so kernel `decide` runs in milliseconds! -/
private def smallM (t : ℕ) : ℕ :=
  if t ≤ 2 then 1 else t / 3

private def smallCoeffOkNat (t k : ℕ) : Bool :=
  let m : ℕ := smallM t
  let L : ℕ := t - m
  let A : ℕ := t + 2
  let B : ℕ := t
  let lhsD : ℕ := A ^ (m + 1) * (A ^ L - B ^ L)
  let rhsD : ℕ := 4 * L * B ^ t
  let D : ℕ := lhsD - rhsD
  let ck : ℕ := min k L
  let N1 : ℕ := 2 * B ^ k * A ^ (t - k)
  let N2 : ℕ := if m + 1 ≤ k then 2 * B ^ (t + 1 - k) * A ^ k else 0
  Nat.blt rhsD lhsD &&
    Nat.ble (t * (N1 * D + 2 * B ^ t * (2 * ck * N1 + N2))) (2 * A ^ (t + 1) * D)

private def checkSmallRange : Bool :=
  (List.range 20).all fun dt =>
    let t := dt + 2
    (List.range t).all fun dk =>
      smallCoeffOkNat t (dk + 1)

private lemma checkSmallRange_eq_true : checkSmallRange = true := by
  decide

private lemma smallCoeffOkNat_all {t k : ℕ} (ht2 : 2 ≤ t) (ht21 : t ≤ 21) (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    smallCoeffOkNat t k = true := by
  have hall := checkSmallRange_eq_true
  dsimp only [checkSmallRange] at hall
  rw [List.all_eq_true] at hall
  have ht_mem : t - 2 ∈ List.range 20 := List.mem_range.mpr (by omega)
  have h1 := hall (t - 2) ht_mem
  have ht_eq : t - 2 + 2 = t := by omega
  rw [ht_eq, List.all_eq_true] at h1
  have hk_mem : k - 1 ∈ List.range t := List.mem_range.mpr (by omega)
  have h2 := h1 (k - 1) hk_mem
  have hk_eq : k - 1 + 1 = k := by omega
  rwa [hk_eq] at h2

/-- Transfer pure-`ℕ` kernel check `smallCoeffOkNat` to `ℝ` for `2 ≤ t ≤ 21`. -/
lemma coeff_bound_small {t k : ℕ} (ht2 : 2 ≤ t) (ht21 : t ≤ 21) (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    let m : ℕ := smallM t
    let L : ℕ := t - m
    let p : ℝ := 2 / ((t : ℝ) + 2)
    let q : ℝ := (t : ℝ) / ((t : ℝ) + 2)
    let Z : ℝ := (q⁻¹) ^ t * (1 - q ^ L) / p
    0 < Z - 2 * (L : ℝ) ∧
    (t : ℝ) * (p * q ^ k +
      (2 * ((min k L : ℕ) : ℝ) * p * q ^ k +
        (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) / (Z - 2 * (L : ℝ))) ≤ 2 := by
  intro m L p q Z
  have hok := smallCoeffOkNat_all ht2 ht21 hk1 hkt
  dsimp only [smallCoeffOkNat] at hok
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
  rcases hok with ⟨hDnat, hTnat⟩
  have hm_lt : m < t := by dsimp [m, smallM]; split_ifs <;> omega
  have hL_le_t : L ≤ t := Nat.sub_le t m
  have hmL : m + 1 + L = t + 1 := by omega
  let A : ℕ := t + 2
  let B : ℕ := t
  have hA_r : (A : ℝ) = (t : ℝ) + 2 := by dsimp [A]; push_cast; ring
  have hB_r : (B : ℝ) = (t : ℝ) := rfl
  have hA_pos : (0 : ℝ) < (A : ℝ) := by rw [hA_r]; positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := by rw [hB_r]; exact_mod_cast (show 0 < t by omega)
  have hBL_le : B ^ L ≤ A ^ L := Nat.pow_le_pow_left (by omega) L
  -- Algebraic identity: `2 * B^t * (Z - 2*L) = (D : ℝ)`!
  have hZ_eq : (2 : ℝ) * (B : ℝ) ^ t * (Z - 2 * (L : ℝ)) =
      ((A ^ (m + 1) * (A ^ L - B ^ L) - 4 * L * B ^ t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hDnat), Nat.cast_mul, Nat.cast_sub hBL_le]
    push_cast
    dsimp [Z, p, q]
    rw [← hA_r, ← hB_r, inv_div, div_pow, div_pow]
    have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
    have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
    have hpowA : (A : ℝ) ^ t * (A : ℝ) = (A : ℝ) ^ (m + 1) * (A : ℝ) ^ L := by
      rw [← pow_succ, ← pow_add, hmL]
    field_simp
    linear_combination ((A : ℝ) ^ L - (B : ℝ) ^ L) * hpowA
  let Dnat : ℕ := A ^ (m + 1) * (A ^ L - B ^ L) - 4 * L * B ^ t
  have hD_pos_nat : 0 < Dnat := Nat.sub_pos_of_lt hDnat
  have hD_pos : (0 : ℝ) < (Dnat : ℝ) := by exact_mod_cast hD_pos_nat
  have hDen_pos : 0 < Z - 2 * (L : ℝ) := by
    have h2B_pos : (0 : ℝ) < 2 * (B : ℝ) ^ t := by positivity
    nlinarith [hZ_eq, hD_pos]
  refine ⟨hDen_pos, ?_⟩
  -- Transfer `hTnat` to `ℝ` and divide by `(A : ℝ)^(t+1) * (Dnat : ℝ) > 0`!
  have hT_r : ((t * ((2 * B ^ k * A ^ (t - k)) * Dnat +
      2 * B ^ t * (2 * min k L * (2 * B ^ k * A ^ (t - k)) +
        (if m + 1 ≤ k then 2 * B ^ (t + 1 - k) * A ^ k else 0))) : ℕ) : ℝ) ≤
      ((2 * A ^ (t + 1) * Dnat : ℕ) : ℝ) := by exact_mod_cast hTnat
  have hN1 : (2 * (B : ℝ) ^ k * (A : ℝ) ^ (t - k)) / (A : ℝ) ^ (t + 1) = p * q ^ k := by
    dsimp [p, q]; rw [← hA_r, ← hB_r, div_pow]
    have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
    have hpowA : (A : ℝ) ^ (t - k) * (A : ℝ) ^ (k + 1) = (A : ℝ) ^ (t + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [div_eq_iff (pow_ne_zero _ hA_ne)]
    calc (2 * (B : ℝ) ^ k * (A : ℝ) ^ (t - k))
        = (2 / (A : ℝ) * ((B : ℝ) ^ k / (A : ℝ) ^ k)) * ((A : ℝ) ^ (t - k) * (A : ℝ) ^ (k + 1)) := by
          rw [pow_succ]; field_simp
      _ = 2 / (A : ℝ) * ((B : ℝ) ^ k / (A : ℝ) ^ k) * (A : ℝ) ^ (t + 1) := by rw [hpowA]
  have hN2 : ((if m + 1 ≤ k then 2 * B ^ (t + 1 - k) * A ^ k else 0 : ℕ) : ℝ) / (A : ℝ) ^ (t + 1) =
      (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0) := by
    split_ifs
    · push_cast; dsimp [q]; rw [← hA_r, ← hB_r, div_pow]
      have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
      have hpowA : (A : ℝ) ^ k * (A : ℝ) ^ (t + 1 - k) = (A : ℝ) ^ (t + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [div_eq_iff (pow_ne_zero _ hA_ne)]
      calc 2 * (B : ℝ) ^ (t + 1 - k) * (A : ℝ) ^ k
          = 2 * ((B : ℝ) ^ (t + 1 - k) / (A : ℝ) ^ (t + 1 - k)) * ((A : ℝ) ^ k * (A : ℝ) ^ (t + 1 - k)) := by
            field_simp
        _ = 2 * ((B : ℝ) ^ (t + 1 - k) / (A : ℝ) ^ (t + 1 - k)) * (A : ℝ) ^ (t + 1) := by rw [hpowA]
    · simp
  have hinvDen : 1 / (Z - 2 * (L : ℝ)) = 2 * (B : ℝ) ^ t / (Dnat : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hDen_pos) (ne_of_gt hD_pos)]
    linarith [hZ_eq]
  have hLHS_eq : (t : ℝ) * (p * q ^ k +
      (2 * ((min k L : ℕ) : ℝ) * p * q ^ k +
        (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) / (Z - 2 * (L : ℝ))) =
      ((t * ((2 * B ^ k * A ^ (t - k)) * Dnat +
        2 * B ^ t * (2 * min k L * (2 * B ^ k * A ^ (t - k)) +
          (if m + 1 ≤ k then 2 * B ^ (t + 1 - k) * A ^ k else 0))) : ℕ) : ℝ) /
      ((A : ℝ) ^ (t + 1) * (Dnat : ℝ)) := by
    rw [div_eq_mul_one_div, hinvDen, mul_assoc (2 * ((min k L : ℕ) : ℝ)) p (q ^ k), ← hN1, ← hN2]
    have hA_ne : (A : ℝ) ^ (t + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hA_pos)
    have hD_ne : (Dnat : ℝ) ≠ 0 := ne_of_gt hD_pos
    push_cast [Nat.cast_ite]
    split_ifs <;> field_simp
  rw [hLHS_eq, div_le_iff₀ (mul_pos (pow_pos hA_pos _) hD_pos)]
  calc _ ≤ ((2 * A ^ (t + 1) * Dnat : ℕ) : ℝ) := hT_r
    _ = 2 * ((A : ℝ) ^ (t + 1) * (Dnat : ℝ)) := by push_cast; ring

end ElementaryBounds

/-! ## Master Inverse-Geometric Upper-Window Averaging Theorem (`G(2/(t+2)) ≤ 2·W`) -/

/-- Exact geometric-series identity: `∑ u ∈ Icc (m+1) t, (q⁻¹)^u = (q⁻¹)^t * (1 - q^(t - m)) / (1 - q)`. -/
lemma sum_inv_pow_Icc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m t : ℕ} (hmt : m ≤ t) :
    ∑ u ∈ Finset.Icc (m + 1) t, (q⁻¹) ^ u = (q⁻¹) ^ t * (1 - q ^ (t - m)) / (1 - q) := by
  have h1q : 1 - q ≠ 0 := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  rw [eq_div_iff h1q]
  have hmul : (∑ u ∈ Finset.Icc (m + 1) t, (q⁻¹) ^ u) * (1 - q) =
      ∑ u ∈ Finset.Icc (m + 1) t, ((q⁻¹) ^ u - (q⁻¹) ^ (u - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hu1 : 1 ≤ u := le_trans (Nat.succ_le_succ (Nat.zero_le m)) (Finset.mem_Icc.mp hu).1
    have hpow : (q⁻¹) ^ u * q = (q⁻¹) ^ (u - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hu1]
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hqne, mul_one]
    linarith
  rw [hmul]
  have htel : ∑ u ∈ Finset.Icc (m + 1) t, ((q⁻¹) ^ u - (q⁻¹) ^ (u - 1)) = (q⁻¹) ^ t - (q⁻¹) ^ m := by
    have hbij : Finset.Icc (m + 1) t = (Finset.range (t - m)).image (fun j => m + 1 + j) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨u - (m + 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
    have hrew : ∀ j, (q⁻¹) ^ (m + 1 + j) - (q⁻¹) ^ (m + 1 + j - 1) =
        (q⁻¹) ^ (m + (j + 1)) - (q⁻¹) ^ (m + j) := fun j => by
      congr 2 <;> omega
    simp_rw [hrew]
    rw [Finset.sum_range_sub (fun j => (q⁻¹) ^ (m + j)) (t - m)]
    rw [Nat.add_sub_of_le hmt, add_zero]
  rw [htel]
  have hcan : (q⁻¹) ^ t * q ^ (t - m) = (q⁻¹) ^ m := by
    have hpow : (q⁻¹) ^ t = (q⁻¹) ^ m * (q⁻¹) ^ (t - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmt]
    rw [hpow, mul_assoc, ← mul_pow, inv_mul_cancel₀ hqne, one_pow, mul_one]
  linarith

/-- Exact algebraic tail reduction for ANY subadditive sequence `D : ℕ → ℝ` (`D(r+s) ≤ 2D(r) + 2D(s)`),
    ANY `0 < p < 1`, and ANY window cutoff `m < t` with `2 * (t - m) < Z`! -/
lemma inverse_geom_window_reduction {D : ℕ → ℝ} {p : ℝ} {t m : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hmt : m < t)
    (hD0 : D 0 = 0) (_hDnn : ∀ s, 0 ≤ D s)
    (hDadd : ∀ r s, D (r + s) ≤ 2 * D r + 2 * D s)
    (hSum : Summable (fun s : ℕ => p * (1 - p) ^ s * D s))
    (hZL : 0 < ((1 - p)⁻¹) ^ t * (1 - (1 - p) ^ (t - m)) / p - 2 * ((t - m : ℕ) : ℝ)) :
    let q : ℝ := 1 - p
    let L : ℕ := t - m
    let Z : ℝ := (q⁻¹) ^ t * (1 - q ^ L) / p
    ∑' s : ℕ, p * q ^ s * D s ≤
      ∑ k ∈ Finset.Icc 1 t,
        (p * q ^ k +
          (2 * ((min k L : ℕ) : ℝ) * p * q ^ k +
            (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) / (Z - 2 * (L : ℝ))) * D k := by
  intro q L Z
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have h1q : 1 - q = p := by dsimp [q]; ring
  have hZ_eq : ∑ u ∈ Finset.Icc (m + 1) t, (q⁻¹) ^ u = Z := by
    rw [sum_inv_pow_Icc hq0 hq1 (le_of_lt hmt), h1q]
  -- Split `G = S₀ + T`, where `S₀ = ∑_{s=0}^t p q^s D(s) = ∑_{k=1}^t p q^k D(k)` and `T = ∑'_{j=0}^∞ p q^{j+t+1} D(j+t+1)`.
  let f : ℕ → ℝ := fun s => p * q ^ s * D s
  have hsplit : ∑' s : ℕ, f s = (∑ s ∈ Finset.range (t + 1), f s) + ∑' j : ℕ, f (j + (t + 1)) :=
    (hSum.sum_add_tsum_nat_add (t + 1)).symm
  have hS0 : ∑ s ∈ Finset.range (t + 1), f s = ∑ k ∈ Finset.Icc 1 t, p * q ^ k * D k := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos t)]
    have hf0 : f 0 = 0 := by simp [f, hD0]
    rw [hf0, zero_add]
    have hset : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by ext s; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hset]
  let T : ℝ := ∑' j : ℕ, f (j + (t + 1))
  have hSum_T : Summable (fun j : ℕ => f (j + (t + 1))) := (summable_nat_add_iff (t + 1)).mpr hSum
  -- For every `u ∈ Icc (m+1) t` and `j : ℕ`, `D (j + t + 1) ≤ 2 * D (j + (t + 1 - u)) + 2 * D u`
  have hpoint : ∀ u ∈ Finset.Icc (m + 1) t, ∀ j : ℕ,
      (q⁻¹) ^ u * f (j + (t + 1)) ≤ 2 * f (j + (t + 1 - u)) + 2 * ((q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * D u) := by
    intro u hu j
    have hut : u ≤ t := (Finset.mem_Icc.mp hu).2
    have hadd_idx : (j + (t + 1 - u)) + u = j + (t + 1) := by omega
    have hDle : D (j + (t + 1)) ≤ 2 * D (j + (t + 1 - u)) + 2 * D u := by
      rw [← hadd_idx]; exact hDadd _ _
    have hqpow : (q⁻¹) ^ u * q ^ (j + (t + 1)) = q ^ (j + (t + 1 - u)) := by
      have hpow : q ^ (j + (t + 1)) = q ^ (j + (t + 1 - u)) * q ^ u := by rw [← pow_add, hadd_idx]
      rw [hpow, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hqne, one_pow, mul_one]
    dsimp [f]
    have hnn : 0 ≤ (q⁻¹) ^ u * (p * q ^ (j + (t + 1))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hDle hnn
    calc (q⁻¹) ^ u * (p * q ^ (j + (t + 1)) * D (j + (t + 1)))
        = (q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * D (j + (t + 1)) := by ring
      _ ≤ (q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * (2 * D (j + (t + 1 - u)) + 2 * D u) := hmul
      _ = 2 * (p * ((q⁻¹) ^ u * q ^ (j + (t + 1))) * D (j + (t + 1 - u))) +
            2 * ((q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * D u) := by ring
      _ = 2 * (p * q ^ (j + (t + 1 - u)) * D (j + (t + 1 - u))) +
            2 * ((q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * D u) := by rw [hqpow]
  -- Sum over `j : ℕ` for each `u ∈ Icc (m+1) t`
  have hsum_u : ∀ u ∈ Finset.Icc (m + 1) t,
      (q⁻¹) ^ u * T ≤ 2 * (∑ k ∈ Finset.Icc (t + 1 - u) t, f k) + 2 * T + 2 * q ^ (t + 1 - u) * D u := by
    intro u hu
    have hut : u ≤ t := (Finset.mem_Icc.mp hu).2
    have hS1 : Summable (fun j : ℕ => 2 * f (j + (t + 1 - u))) :=
      ((summable_nat_add_iff (t + 1 - u)).mpr hSum).mul_left 2
    have hS2 : Summable (fun j : ℕ => 2 * ((q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * D u)) := by
      have hgeom : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one (le_of_lt hq0) hq1
      have hrew : (fun j : ℕ => 2 * ((q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * D u)) =
          (fun j : ℕ => (2 * (q⁻¹) ^ u * p * q ^ (t + 1) * D u) * q ^ j) := by
        ext j; rw [pow_add]; ring
      rw [hrew]; exact hgeom.mul_left _
    have htsum_le := Summable.tsum_le_tsum (hpoint u hu) (hSum_T.mul_left ((q⁻¹) ^ u)) (hS1.add hS2)
    rw [tsum_mul_left, hS1.tsum_add hS2, tsum_mul_left] at htsum_le
    -- Evaluate `∑' j, f (j + (t + 1 - u)) = ∑_{k = t+1-u}^t f k + T`
    have hshift : ∑' j : ℕ, f (j + (t + 1 - u)) = (∑ k ∈ Finset.Icc (t + 1 - u) t, f k) + T := by
      have hsplit_u := ((summable_nat_add_iff (t + 1 - u)).mpr hSum).sum_add_tsum_nat_add u
      have hshift_eq : (fun j : ℕ => f (j + u + (t + 1 - u))) = (fun j : ℕ => f (j + (t + 1))) := by
        ext j; congr 1; omega
      rw [hshift_eq] at hsplit_u
      rw [← hsplit_u]
      congr 1
      have hbij : Finset.Icc (t + 1 - u) t = (Finset.range u).image (fun j => j + (t + 1 - u)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - (t + 1 - u), by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
    -- Evaluate `∑' j, 2 * ((q⁻¹)^u * (p * q^(j + t + 1)) * D u) = 2 * q^(t + 1 - u) * D u`
    have htail_geom : ∑' j : ℕ, 2 * ((q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * D u) =
        2 * q ^ (t + 1 - u) * D u := by
      have hrew : (fun j : ℕ => 2 * ((q⁻¹) ^ u * (p * q ^ (j + (t + 1))) * D u)) =
          (fun j : ℕ => (2 * (q⁻¹) ^ u * p * q ^ (t + 1) * D u) * q ^ j) := by
        ext j; rw [pow_add]; ring
      rw [hrew, tsum_mul_left, (hasSum_geometric_of_lt_one (le_of_lt hq0) hq1).tsum_eq, h1q]
      have hqpow : (q⁻¹) ^ u * q ^ (t + 1) = q ^ (t + 1 - u) := by
        have hadd : (t + 1 - u) + u = t + 1 := by omega
        have hpow : q ^ (t + 1) = q ^ (t + 1 - u) * q ^ u := by rw [← pow_add, hadd]
        rw [hpow, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hqne, one_pow, mul_one]
      have hpne : p ≠ 0 := ne_of_gt hp0
      calc 2 * (q⁻¹) ^ u * p * q ^ (t + 1) * D u * p⁻¹
          = 2 * ((q⁻¹) ^ u * q ^ (t + 1)) * D u * (p * p⁻¹) := by ring
        _ = 2 * q ^ (t + 1 - u) * D u := by rw [hqpow, mul_inv_cancel₀ hpne, mul_one]
    rw [hshift, htail_geom] at htsum_le
    linarith
  -- Sum over `u ∈ Icc (m + 1) t`!
  have hsum_all := Finset.sum_le_sum hsum_u
  rw [← Finset.sum_mul, hZ_eq] at hsum_all
  have hcardL : (Finset.Icc (m + 1) t).card = L := by
    rw [Nat.card_Icc]; dsimp [L]; omega
  -- Swap double sum `∑ u ∈ Icc (m+1) t, ∑ k ∈ Icc (t+1-u) t, f k = ∑ k ∈ Icc 1 t, min k L * f k`!
  have hswap : ∑ u ∈ Finset.Icc (m + 1) t, ∑ k ∈ Finset.Icc (t + 1 - u) t, f k =
      ∑ k ∈ Finset.Icc 1 t, ((min k L : ℕ) : ℝ) * f k := by
    have h1 : ∀ u ∈ Finset.Icc (m + 1) t,
        ∑ k ∈ Finset.Icc (t + 1 - u) t, f k =
        ∑ k ∈ Finset.Icc 1 t, (if t + 1 - u ≤ k then f k else 0) := by
      intro u hu
      have hu1 : 1 ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
      have hut : u ≤ t := (Finset.mem_Icc.mp hu).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkt : k ≤ t := (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.Icc (m + 1) t).filter (fun u => t + 1 - u ≤ k) =
        Finset.Icc (max (m + 1) (t + 1 - k)) t := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]; omega
    rw [hfilt, Nat.card_Icc]
    congr 1
    dsimp [L]; omega
  -- Simplify RHS of `hsum_all`
  have hRHS_eq : ∑ u ∈ Finset.Icc (m + 1) t,
      (2 * (∑ k ∈ Finset.Icc (t + 1 - u) t, f k) + 2 * T + 2 * q ^ (t + 1 - u) * D u) =
      2 * (∑ k ∈ Finset.Icc 1 t, ((min k L : ℕ) : ℝ) * f k) + 2 * (L : ℝ) * T +
        ∑ k ∈ Finset.Icc 1 t, (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0) * D k := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcardL, nsmul_eq_mul, hswap]
    congr 1
    · ring
    · simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 t).filter (fun k => m + 1 ≤ k) = Finset.Icc (m + 1) t := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
  rw [hRHS_eq] at hsum_all
  have hT_le : T ≤ (∑ k ∈ Finset.Icc 1 t,
      (2 * ((min k L : ℕ) : ℝ) * p * q ^ k + (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) * D k) /
      (Z - 2 * (L : ℝ)) := by
    rw [le_div_iff₀ hZL]
    have hcomb : 2 * (∑ k ∈ Finset.Icc 1 t, ((min k L : ℕ) : ℝ) * f k) +
        ∑ k ∈ Finset.Icc 1 t, (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0) * D k =
        ∑ k ∈ Finset.Icc 1 t,
          (2 * ((min k L : ℕ) : ℝ) * p * q ^ k + (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) * D k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by dsimp [f]; ring)
    linarith
  -- Combine `G = S₀ + T`!
  rw [hsplit, hS0]
  have hS0T : (∑ k ∈ Finset.Icc 1 t, p * q ^ k * D k) +
      (∑ k ∈ Finset.Icc 1 t,
        (2 * ((min k L : ℕ) : ℝ) * p * q ^ k + (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) * D k) /
      (Z - 2 * (L : ℝ)) =
      ∑ k ∈ Finset.Icc 1 t,
        (p * q ^ k +
          (2 * ((min k L : ℕ) : ℝ) * p * q ^ k +
            (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) / (Z - 2 * (L : ℝ))) * D k := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  linarith

/-- Exact geometric second moment `∑' s : ℕ, p * (1 - p)^s * s² = (1 - p) * (2 - p) / p²`. -/
lemma tsum_geom_sq_gen {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' s : ℕ, p * (1 - p) ^ s * (s : ℝ) ^ 2 = (1 - p) * (2 - p) / p ^ 2 := by
  let q : ℝ := 1 - p
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have h1q : 1 - q = p := by dsimp [q]; ring
  have hpne : p ≠ 0 := ne_of_gt hp0
  -- First moment `∑' s, s * q^s = q / (1 - q)^2` via `hasSum_coe_mul_geometric_of_norm_lt_one`
  have h1 : HasSum (fun s : ℕ => (s : ℝ) * q ^ s) (q / (1 - q) ^ 2) := by
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg (le_of_lt hq0)]; exact hq1
    simpa using hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  -- Second moment via `s^2 = s*(s-1) + s` or shift `∑' s, ((s+1)^2 - s^2) * q^(s+1) = ...`
  have hS2 : Summable (fun s : ℕ => (s : ℝ) ^ 2 * q ^ s) := by
    have h1_sum : Summable (fun s : ℕ => (s : ℝ) * (Real.sqrt q) ^ s) := by
      have hnorm : ‖Real.sqrt q‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg q)]
        have : Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hq0) hq1
        simpa using this
      exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
    have hbound : ∀ s : ℕ, (s : ℝ) ^ 2 * q ^ s = ((s : ℝ) * (Real.sqrt q) ^ s) ^ 2 := by
      intro s
      rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt (le_of_lt hq0)]
    simp_rw [hbound]
    exact (by
        have htend := h1_sum.tendsto_atTop_zero
        have hev : ∀ᶠ s : ℕ in Filter.atTop, (s : ℝ) * (Real.sqrt q) ^ s < 1 :=
          htend.eventually (gt_mem_nhds zero_lt_one)
        rw [Filter.eventually_atTop] at hev
        rcases hev with ⟨N, hN⟩
        rw [← summable_nat_add_iff N]
        refine Summable.of_nonneg_of_le (fun s => sq_nonneg _) (fun s => ?_)
          ((summable_nat_add_iff N).mpr h1_sum)
        have hle := le_of_lt (hN (s + N) (Nat.le_add_left N s))
        have hnn : 0 ≤ ((s + N : ℕ) : ℝ) * (Real.sqrt q) ^ (s + N) := by positivity
        nlinarith)
  -- Shift identity: `(1 - q) * ∑' s, s^2 * q^s = q * ∑' s, (2*s + 1) * q^s`!
  have hshift : (1 - q) * ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ s = q * ∑' s : ℕ, (2 * (s : ℝ) + 1) * q ^ s := by
    have h0 : ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ s = ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * q ^ (s + 1) := by
      rw [hS2.tsum_eq_zero_add]; simp
    have hdiff : ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * q ^ (s + 1) -
        ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ (s + 1) =
        ∑' s : ℕ, q * ((2 * (s : ℝ) + 1) * q ^ s) := by
      have hS_succ : Summable (fun s : ℕ => ((s + 1 : ℕ) : ℝ) ^ 2 * q ^ (s + 1)) :=
        (summable_nat_add_iff 1).mpr hS2
      have hS_mul : Summable (fun s : ℕ => (s : ℝ) ^ 2 * q ^ (s + 1)) := by
        have hrew : (fun s : ℕ => (s : ℝ) ^ 2 * q ^ (s + 1)) = (fun s : ℕ => q * ((s : ℝ) ^ 2 * q ^ s)) := by
          ext s; rw [pow_succ]; ring
        rw [hrew]; exact hS2.mul_left q
      rw [← hS_succ.tsum_sub hS_mul]
      refine tsum_congr (fun s => ?_)
      push_cast; rw [pow_succ]; ring
    have hqmul : ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ (s + 1) = q * ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ s := by
      have hrew : (fun s : ℕ => (s : ℝ) ^ 2 * q ^ (s + 1)) = (fun s : ℕ => q * ((s : ℝ) ^ 2 * q ^ s)) := by
        ext s; rw [pow_succ]; ring
      rw [hrew, tsum_mul_left]
    rw [tsum_mul_left] at hdiff
    linarith
  have hlin : ∑' s : ℕ, (2 * (s : ℝ) + 1) * q ^ s = 2 * (q / (1 - q) ^ 2) + (1 - q)⁻¹ := by
    have hA : Summable (fun s : ℕ => 2 * ((s : ℝ) * q ^ s)) := h1.summable.mul_left 2
    have hB : Summable (fun s : ℕ => q ^ s) := summable_geometric_of_lt_one (le_of_lt hq0) hq1
    have hrew : (fun s : ℕ => (2 * (s : ℝ) + 1) * q ^ s) =
        (fun s : ℕ => 2 * ((s : ℝ) * q ^ s) + q ^ s) := by ext s; ring
    rw [hrew, hA.tsum_add hB, tsum_mul_left, h1.tsum_eq,
      (hasSum_geometric_of_lt_one (le_of_lt hq0) hq1).tsum_eq]
  rw [hlin, h1q] at hshift
  have hgoal : ∑' s : ℕ, p * q ^ s * (s : ℝ) ^ 2 = p * ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ s := by
    have hrew : (fun s : ℕ => p * q ^ s * (s : ℝ) ^ 2) = (fun s : ℕ => p * ((s : ℝ) ^ 2 * q ^ s)) := by
      ext s; ring
    rw [hrew, tsum_mul_left]
  rw [hgoal]
  have heq : q * (2 * (q / p ^ 2) + p⁻¹) = q * (2 - p) / p ^ 2 := by
    dsimp [q]; field_simp; ring
  linarith

/-- **SHARP GEOMETRIC-TO-CESÀRO COMPARISON THEOREM (`G(2/(t+2)) ≤ 2 · W`)**:
    For ANY pseudometric space `(X, d)`, ANY stationary (non-reversible) Markov chain `(π, A)`,
    and EVERY `t ≥ 1`, letting `p = 2 / (t + 2)` and `q = 1 - p = t / (t + 2)`:
      `∑' s : ℕ, p * q ^ s * D(s) ≤ 2 * W`!
    This is a **14×** improvement over OpenAI's `28 · W` and **12×** over our prior `24 · W`,
    within `4/3×` of the exact `3/2 · W` lower bound achieved by `D(s) = s²`! -/
theorem geometric_half_le_2_cesaro {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X)
    {t : ℕ} (ht : 1 ≤ t) :
    let p : ℝ := 2 / ((t : ℝ) + 2)
    let q : ℝ := 1 - p
    ∑' s : ℕ, p * q ^ s * stepDistSq A π x s ≤ 2 * cesaroDistSq A π x t := by
  intro p q
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hq_eq : q = (t : ℝ) / ((t : ℝ) + 2) := by
    dsimp [q, p]; field_simp; ring
  have hSum := summable_geom_stepDistSq hStoch hStat x hp0 (le_of_lt hp1)
  -- Case `t = 1`: exact `∑' s, (2/3)(1/3)^s * s² = 1 ≤ 2`!
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hpoint : ∀ s : ℕ, p * q ^ s * stepDistSq A π x s ≤ p * q ^ s * ((s : ℝ) ^ 2 * stepDistSq A π x 1) := by
      intro s
      exact mul_le_mul_of_nonneg_left (stepDistSq_mul_le_sq hStoch hStat x s)
        (mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) s))
    have hSum2 : Summable (fun s : ℕ => (p * q ^ s * (s : ℝ) ^ 2) * stepDistSq A π x 1) := by
      have hSsq : Summable (fun s : ℕ => p * q ^ s * (s : ℝ) ^ 2) := by
        -- From `tsum_geom_sq_gen` proof: `q = 1/3 < 1`, bound `s^2 * (1/3)^s` by `2 * (2/3)^s`!
        refine Summable.of_nonneg_of_le (fun s => by positivity)
          (fun s => ?_) ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).mul_left (2 * p))
        have hq3 : q = 1 / 3 := by rw [hq_eq]; norm_num
        rw [hq3]
        have hpow : (s : ℝ) ^ 2 * (1 / 3 : ℝ) ^ s ≤ 2 * (2 / 3 : ℝ) ^ s := by
          have h2s : (s : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ s := by
            have hnat : ∀ n : ℕ, n ^ 2 ≤ 2 * 2 ^ n := by
              intro n
              induction n with
              | zero => decide
              | succ k ih =>
                rcases k with _ | _ | _ | k
                · decide
                · decide
                · decide
                · change (k + 3) ^ 2 ≤ 2 * 2 ^ (k + 3) at ih
                  change (k + 4) ^ 2 ≤ 2 * 2 ^ (k + 4)
                  have h1 : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
                    have hdiff : 2 * (k + 3) ^ 2 = (k + 4) ^ 2 + (k ^ 2 + 4 * k + 2) := by ring
                    omega
                  have h2 : (k + 4) ^ 2 ≤ 2 * (2 * 2 ^ (k + 3)) := by omega
                  simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2
            exact_mod_cast hnat s
          have h3 : (2 / 3 : ℝ) ^ s = (2 : ℝ) ^ s * (1 / 3 : ℝ) ^ s := by
            rw [← mul_pow]; ring_nf
          rw [h3]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) s]
        nlinarith [hp0]
      exact hSsq.mul_right _
    have hle := Summable.tsum_le_tsum (fun s => by linarith [hpoint s]) hSum hSum2
    rw [tsum_mul_right, tsum_geom_sq_gen hp0 hp1] at hle
    have hval : (1 - p) * (2 - p) / p ^ 2 = 1 := by
      dsimp [p]; norm_num
    have hW1 : cesaroDistSq A π x 1 = stepDistSq A π x 1 := by
      simp [cesaroDistSq]
    rw [hval, one_mul, ← hW1] at hle
    linarith [cesaroDistSq_nonneg hStoch hStat x 1]
  -- Case `t ≥ 2`: split into `2 ≤ t ≤ 21` (kernel rational check) and `22 ≤ t` (convex-endpoint proof)!
  · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    by_cases ht21 : t ≤ 21
    · let m : ℕ := smallM t
      have hmt : m < t := by dsimp [m, smallM]; split_ifs <;> omega
      have ht2_ge : 2 ≤ t := by omega
      have hcb := fun (k : ℕ) (hk1 : 1 ≤ k) (hkt : k ≤ t) => coeff_bound_small ht2_ge ht21 hk1 hkt
      have hZL : 0 < (q⁻¹) ^ t * (1 - q ^ (t - m)) / p - 2 * ((t - m : ℕ) : ℝ) := by
        rw [hq_eq]; exact (hcb 1 (le_refl 1) ht).1
      have hred := inverse_geom_window_reduction hp0 hp1 hmt (stepDistSq_zero A π x)
        (stepDistSq_nonneg hStoch hStat x) (stepDistSq_add_le_two hStoch hStat x) hSum hZL
      refine le_trans hred ?_
      have hW_eq : 2 * cesaroDistSq A π x t = ∑ k ∈ Finset.Icc 1 t, (2 / (t : ℝ)) * stepDistSq A π x k := by
        dsimp [cesaroDistSq]; rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hW_eq]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hkb := (hcb k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).2
      have hc_le : p * q ^ k +
          (2 * ((min k (t - m) : ℕ) : ℝ) * p * q ^ k + (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) /
          ((q⁻¹) ^ t * (1 - q ^ (t - m)) / p - 2 * ((t - m : ℕ) : ℝ)) ≤ 2 / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos, mul_comm, hq_eq]
        exact hkb
      exact mul_le_mul_of_nonneg_right hc_le (stepDistSq_nonneg hStoch hStat x k)
    · have ht22 : 22 ≤ t := by omega
      let m : ℕ := (2 * t + 2) / 5
      have hmt : m < t := by dsimp [m]; omega
      have hcb := fun (k : ℕ) (hk1 : 1 ≤ k) (hkt : k ≤ t) => coeff_bound_ge_22 ht22 hk1 hkt
      have hZL : 0 < (q⁻¹) ^ t * (1 - q ^ (t - m)) / p - 2 * ((t - m : ℕ) : ℝ) := by
        rw [hq_eq]; exact (hcb 1 (le_refl 1) ht).1
      have hred := inverse_geom_window_reduction hp0 hp1 hmt (stepDistSq_zero A π x)
        (stepDistSq_nonneg hStoch hStat x) (stepDistSq_add_le_two hStoch hStat x) hSum hZL
      refine le_trans hred ?_
      have hW_eq : 2 * cesaroDistSq A π x t = ∑ k ∈ Finset.Icc 1 t, (2 / (t : ℝ)) * stepDistSq A π x k := by
        dsimp [cesaroDistSq]; rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hW_eq]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hkb := (hcb k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).2
      have hc_le : p * q ^ k +
          (2 * ((min k (t - m) : ℕ) : ℝ) * p * q ^ k + (if m + 1 ≤ k then 2 * q ^ (t + 1 - k) else 0)) /
          ((q⁻¹) ^ t * (1 - q ^ (t - m)) / p - 2 * ((t - m : ℕ) : ℝ)) ≤ 2 / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos, mul_comm, hq_eq]
        exact hkb
      exact mul_le_mul_of_nonneg_right hc_le (stepDistSq_nonneg hStoch hStat x k)

/-- **MATCHING SUBADDITIVE LOWER BOUND (`3t / (2t + 1) → 3/2`)**:
    For the linear subadditive sequence `D(s) = s²`, the exact ratio of the geometric expectation
    at `p = 2 / (t + 2)` to the Cesàro average is `3t / (2t + 1) → 3 / 2`. -/
theorem linear_subadditive_exact_ratio {t : ℕ} (ht : 1 ≤ t) :
    let p : ℝ := 2 / ((t : ℝ) + 2)
    let q : ℝ := 1 - p
    ∑' s : ℕ, p * q ^ s * (s : ℝ) ^ 2 =
      (3 * (t : ℝ) / (2 * (t : ℝ) + 1)) * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ 2) := by
  intro p q
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  rw [tsum_geom_sq_gen hp0 hp1]
  have hsum_sq : ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ 2 = (t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6 := by
    clear p q hp0 hp1 ht
    induction t with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      push_cast; ring
  rw [hsum_sq]
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have h2t1 : 2 * (t : ℝ) + 1 ≠ 0 := by positivity
  dsimp [p]
  field_simp; ring

end SharpBallCotype.Comparison
