import Mathlib

/-!
# MarkovCotype.Comparison — Stationary Markov Chains & Sharp `24·W` Geometric-to-Cesàro Endpoint Bound

Purely algebraic, measure-free formalization of Section 4 (`lem:comparison`) for ANY metric space `(X, d)`
and ANY stationary (not necessarily reversible!) finite Markov chain `(Fin n, π, A)`:
1. `matPow_nonneg`, `matPow_row_sum`, `matPow_stationary`: basic invariants of stochastic matrix powers `A^s`.
2. `sqrt_D_add_le`: subadditivity `√D(r + s) ≤ √D(r) + √D(s)` via triangle inequality, stationarity, and Cauchy–Schwarz.
3. `D_t_le_four_W`: `D(t) ≤ 4 · W` where `W = (1 / t) ∑_{s=1}^t D(s)`.
4. `tsum_geom_sq`: exact geometric second moment `∑' s : ℕ, p * q^s * s² = 2 t² + t` (`p = 1/(t+1)`, `q = t/(t+1)`).
5. **Sharpened Lemma 4.1 (`geometric_le_24_cesaro`)**:
   `∑' s : ℕ, p * q^s * D(s) ≤ 24 · W` (strictly sharpening the paper's `28 · W` via `(a + b)² ≤ (3/2) a² + 3 b²`!).
-/

namespace MarkovCotype.Comparison

open scoped BigOperators
open Finset

section StationaryChain

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}

/-- Stochastic matrix predicate: nonnegative entries and unit row sums. -/
def IsStochastic (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j : Fin n, A i j = 1)

/-- Stationary probability vector predicate: `π ≥ 0`, `∑ π = 1`, `π A = π` (reversibility NOT required!). -/
def IsStationary (A : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i : Fin n, π i = 1) ∧ (∀ j, ∑ i : Fin n, π i * A i j = π j)

/-- Reversible probability vector implies stationary probability vector (`π_i A_{ij} = π_j A_{ji} ⇒ π A = π`). -/
theorem isStationary_of_reversible
    (hStoch : IsStochastic A) (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hRev : ∀ i j, π i * A i j = π j * A j i) :
    IsStationary A π := by
  refine ⟨hπ_nn, hπ_sum, ?_⟩
  intro j
  calc ∑ i : Fin n, π i * A i j = ∑ i : Fin n, π j * A j i := Finset.sum_congr rfl (fun i _ => hRev i j)
    _ = π j * ∑ i : Fin n, A j i := (Finset.mul_sum _ _ _).symm
    _ = π j * 1 := by rw [hStoch.2 j]
    _ = π j := mul_one _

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
          refine Finset.sum_congr rfl ?_
          intro k _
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

/-- Subadditivity of `√D(s)`: `√D(r + s) ≤ √D(r) + √D(s)` (`eq:subadditivity`). -/
theorem sqrt_stepDistSq_add_le {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (r s : ℕ) :
    Real.sqrt (stepDistSq A π x (r + s)) ≤
      Real.sqrt (stepDistSq A π x r) + Real.sqrt (stepDistSq A π x s) := by
  -- Expand `(A ^ (r + s)) i k = ∑ j, (A ^ r) i j * (A ^ s) j k` and use triple sum over `(i, j, k)`
  let μ : Fin n × Fin n × Fin n → ℝ := fun p => π p.1 * (A ^ r) p.1 p.2.1 * (A ^ s) p.2.1 p.2.2
  have hμ_nn : ∀ p, 0 ≤ μ p := fun p =>
    mul_nonneg (mul_nonneg (hStat.1 p.1) (matPow_nonneg hStoch r p.1 p.2.1))
      (matPow_nonneg hStoch s p.2.1 p.2.2)
  let u : Fin n × Fin n × Fin n → ℝ := fun p => Real.sqrt (μ p) * dist (x p.1) (x p.2.1)
  let v : Fin n × Fin n × Fin n → ℝ := fun p => Real.sqrt (μ p) * dist (x p.2.1) (x p.2.2)
  -- Express `D(r + s)` as `≤ ∑ (u p + v p)²`
  have hDrs_le : stepDistSq A π x (r + s) ≤ ∑ p : Fin n × Fin n × Fin n, (u p + v p) ^ 2 := by
    have hD_eq : stepDistSq A π x (r + s) =
        ∑ p : Fin n × Fin n × Fin n, μ p * dist (x p.1) (x p.2.2) ^ 2 := by
      dsimp [stepDistSq, μ]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp_rw [pow_add, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    rw [hD_eq]
    refine Finset.sum_le_sum ?_
    intro p _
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
  -- Compute `∑ u² = D(r)` and `∑ v² = D(s)` using row sums = 1 and stationarity!
  have hu2 : ∑ p : Fin n × Fin n × Fin n, u p ^ 2 = stepDistSq A π x r := by
    dsimp [u, μ, stepDistSq]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro j _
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
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← Finset.sum_mul, matPow_stationary hStat r j, mul_assoc]
  -- Finish by Cauchy–Schwarz: `∑ (u + v)² ≤ (√(∑ u²) + √(∑ v²))²`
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

/-- Iterated subadditivity: `√D(j * t) ≤ j * √D(t)`. -/
lemma sqrt_stepDistSq_mul_le {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (j t : ℕ) :
    Real.sqrt (stepDistSq A π x (j * t)) ≤ (j : ℝ) * Real.sqrt (stepDistSq A π x t) := by
  induction j with
  | zero => simp [stepDistSq_zero]
  | succ j ih =>
    have hadd : (j + 1) * t = j * t + t := by ring
    rw [hadd]
    have h1 := sqrt_stepDistSq_add_le hStoch hStat x (j * t) t
    push_cast
    linarith

/-- Endpoint bound `D(t) ≤ 4 · W` (`eq:Dt`). -/
theorem stepDistSq_le_four_cesaro {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) {t : ℕ} (ht : 1 ≤ t) :
    stepDistSq A π x t ≤ 4 * cesaroDistSq A π x t := by
  have hpair : ∀ r ∈ Finset.Icc 1 t, stepDistSq A π x t ≤ 2 * stepDistSq A π x r + 2 * stepDistSq A π x (t - r) := by
    intro r hr
    have hrle : r ≤ t := (Finset.mem_Icc.mp hr).2
    have hsub := sqrt_stepDistSq_add_le hStoch hStat x r (t - r)
    rw [Nat.add_sub_cancel' hrle] at hsub
    have hnn_t := stepDistSq_nonneg hStoch hStat x t
    have hnn_r := stepDistSq_nonneg hStoch hStat x r
    have hnn_tr := stepDistSq_nonneg hStoch hStat x (t - r)
    have hsq : stepDistSq A π x t ≤ (Real.sqrt (stepDistSq A π x r) + Real.sqrt (stepDistSq A π x (t - r))) ^ 2 := by
      have h1 : 0 ≤ Real.sqrt (stepDistSq A π x t) := Real.sqrt_nonneg _
      have h2 : Real.sqrt (stepDistSq A π x t) ^ 2 = stepDistSq A π x t := Real.sq_sqrt hnn_t
      nlinarith
    have h2ab : (Real.sqrt (stepDistSq A π x r) + Real.sqrt (stepDistSq A π x (t - r))) ^ 2 ≤
        2 * stepDistSq A π x r + 2 * stepDistSq A π x (t - r) := by
      have h1 := Real.sq_sqrt hnn_r
      have h2 := Real.sq_sqrt hnn_tr
      nlinarith [sq_nonneg (Real.sqrt (stepDistSq A π x r) - Real.sqrt (stepDistSq A π x (t - r)))]
    exact le_trans hsq h2ab
  have hsum : (t : ℝ) * stepDistSq A π x t ≤
      2 * (∑ r ∈ Finset.Icc 1 t, stepDistSq A π x r) +
      2 * (∑ r ∈ Finset.Icc 1 t, stepDistSq A π x (t - r)) := by
    have hcard : (Finset.Icc 1 t).card = t := by simp
    have hL : (t : ℝ) * stepDistSq A π x t = ∑ _r ∈ Finset.Icc 1 t, stepDistSq A π x t := by
      simp [hcard]
    rw [hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun r hr => hpair r hr)
  -- Reindex `∑_{r=1}^t D(t - r) = ∑_{k=0}^{t-1} D(k) ≤ ∑_{k=1}^t D(k)` since `D(0) = 0` and `D(t) ≥ 0`!
  have hreindex : ∑ r ∈ Finset.Icc 1 t, stepDistSq A π x (t - r) ≤ ∑ s ∈ Finset.Icc 1 t, stepDistSq A π x s := by
    have hbij : ∑ r ∈ Finset.Icc 1 t, stepDistSq A π x (t - r) = ∑ k ∈ Finset.range t, stepDistSq A π x k := by
      refine Finset.sum_nbij (fun r => t - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂; dsimp at heq; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨t - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hrange_sub : Finset.range t = insert 0 (Finset.Icc 1 (t - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange_sub, Finset.sum_insert (by simp), stepDistSq_zero, zero_add]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => stepDistSq_nonneg hStoch hStat x s)
    intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have h4 : (t : ℝ) * stepDistSq A π x t ≤ 4 * ∑ s ∈ Finset.Icc 1 t, stepDistSq A π x s := by linarith
  dsimp [cesaroDistSq]
  have heq : 4 * (1 / (t : ℝ) * ∑ s ∈ Finset.Icc 1 t, stepDistSq A π x s) =
      (4 * ∑ s ∈ Finset.Icc 1 t, stepDistSq A π x s) / (t : ℝ) := by ring
  rw [heq, le_div_iff₀ htpos]
  linarith

/-- Sharpened block bound (`α = 1/2`): `D(j * t + r) ≤ (3/2) j² D(t) + 3 D(r)`. -/
lemma stepDistSq_mul_add_le_sharp {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X) (j t r : ℕ) :
    stepDistSq A π x (j * t + r) ≤
      (3 / 2 : ℝ) * (j : ℝ) ^ 2 * stepDistSq A π x t + 3 * stepDistSq A π x r := by
  have h1 := sqrt_stepDistSq_add_le hStoch hStat x (j * t) r
  have h2 := sqrt_stepDistSq_mul_le hStoch hStat x j t
  have hcomb : Real.sqrt (stepDistSq A π x (j * t + r)) ≤
      (j : ℝ) * Real.sqrt (stepDistSq A π x t) + Real.sqrt (stepDistSq A π x r) := by linarith
  have hsq : stepDistSq A π x (j * t + r) ≤
      ((j : ℝ) * Real.sqrt (stepDistSq A π x t) + Real.sqrt (stepDistSq A π x r)) ^ 2 := by
    have hnn1 : 0 ≤ Real.sqrt (stepDistSq A π x (j * t + r)) := Real.sqrt_nonneg _
    have hsq1 := Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x (j * t + r))
    nlinarith
  -- Exact SOS: `(3/2) a² + 3 b² - (a + b)² = (1/2) (a - 2 b)² ≥ 0`!
  have hsos : ((j : ℝ) * Real.sqrt (stepDistSq A π x t) + Real.sqrt (stepDistSq A π x r)) ^ 2 ≤
      (3 / 2 : ℝ) * ((j : ℝ) * Real.sqrt (stepDistSq A π x t)) ^ 2 +
      3 * (Real.sqrt (stepDistSq A π x r)) ^ 2 := by
    set a := (j : ℝ) * Real.sqrt (stepDistSq A π x t)
    set b := Real.sqrt (stepDistSq A π x r)
    nlinarith [sq_nonneg (a - 2 * b)]
  rw [mul_pow, Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x t),
      Real.sq_sqrt (stepDistSq_nonneg hStoch hStat x r)] at hsos
  linarith

/-- Elementary geometric series second-moment identity:
    for `0 ≤ q < 1`, `∑' s : ℕ, (s : ℝ)² * q^s = q * (1 + q) / (1 - q)³`. -/
lemma hasSum_sq_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun s : ℕ => (s : ℝ) ^ 2 * q ^ s) (q * (1 + q) / (1 - q) ^ 3) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have h0 : HasSum (fun s : ℕ => q ^ s) ((1 - q)⁻¹) := hasSum_geometric_of_lt_one hq0 hq1
  have h1 : HasSum (fun s : ℕ => (s : ℝ) * q ^ s) (q / (1 - q) ^ 2) := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    simpa [div_eq_mul_inv] using this
  -- Use `s² = s*(s-1) + s`, or telescoping `(1 - q) * ∑_{s=0}^{N-1} s² q^s`:
  -- Better: `hasSum_iff_tendsto_nat_of_nonneg` via exact finite telescoping identity!
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun s => by positivity)]
  -- Exact closed form for partial sum `S_N = ∑_{s=0}^{N-1} s² q^s`:
  -- `(1 - q)³ S_N = q(1 + q) - q^N * (N² (1 - q)² + 2 N q (1 - q) + q (1 + q))`
  have hclosed : ∀ N : ℕ,
      (1 - q) ^ 3 * (∑ s ∈ Finset.range N, (s : ℝ) ^ 2 * q ^ s) =
        q * (1 + q) - q ^ N * ((N : ℝ) ^ 2 * (1 - q) ^ 2 + 2 * (N : ℝ) * q * (1 - q) + q * (1 + q)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have h1q : 0 < 1 - q := by linarith
  have h1q3 : (1 - q) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt h1q)
  have hlim_qN : Filter.Tendsto (fun N : ℕ => q ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim_NqN : Filter.Tendsto (fun N : ℕ => (N : ℝ) * q ^ N) Filter.atTop (nhds 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact h1.summable.tendsto_cofinite_zero
  -- Also `(N : ℝ)² * q^N → 0` via `√q`:
  have hlim_N2qN : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * q ^ N) Filter.atTop (nhds 0) := by
    have hsq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hsq1 : Real.sqrt q < 1 := by
      have : Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq0 hq1
      simpa using this
    have hsq_norm : ‖Real.sqrt q‖ < 1 := by rw [Real.norm_of_nonneg hsq0]; exact hsq1
    have hsq_lim : Filter.Tendsto (fun N : ℕ => (N : ℝ) * (Real.sqrt q) ^ N) Filter.atTop (nhds 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact (hasSum_coe_mul_geometric_of_norm_lt_one hsq_norm).summable.tendsto_cofinite_zero
    have hsq_prod := hsq_lim.mul hsq_lim
    have heq : (fun N : ℕ => ((N : ℝ) * (Real.sqrt q) ^ N) * ((N : ℝ) * (Real.sqrt q) ^ N)) =
        (fun N : ℕ => (N : ℝ) ^ 2 * q ^ N) := by
      ext N
      calc ((N : ℝ) * (Real.sqrt q) ^ N) * ((N : ℝ) * (Real.sqrt q) ^ N)
          = (N : ℝ) ^ 2 * ((Real.sqrt q) ^ 2) ^ N := by rw [← pow_mul, mul_comm 2 N, pow_mul]; ring
        _ = (N : ℝ) ^ 2 * q ^ N := by rw [Real.sq_sqrt hq0]
    rw [heq, mul_zero] at hsq_prod
    exact hsq_prod
  have hEqFun : (fun N : ℕ => ∑ s ∈ Finset.range N, (s : ℝ) ^ 2 * q ^ s) =
      (fun N : ℕ => q * (1 + q) / (1 - q) ^ 3 -
        (((N : ℝ) ^ 2 * q ^ N) * (1 - q) ^ 2 + 2 * ((N : ℝ) * q ^ N) * q * (1 - q) +
         q ^ N * (q * (1 + q))) / (1 - q) ^ 3) := by
    ext N
    have h := hclosed N
    field_simp [h1q3] at h ⊢
    linarith
  rw [hEqFun]
  have hzero : Filter.Tendsto (fun N : ℕ =>
      (((N : ℝ) ^ 2 * q ^ N) * (1 - q) ^ 2 + 2 * ((N : ℝ) * q ^ N) * q * (1 - q) +
       q ^ N * (q * (1 + q))) / (1 - q) ^ 3) Filter.atTop (nhds 0) := by
    have hA : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ 2 * q ^ N) * (1 - q) ^ 2) Filter.atTop (nhds 0) := by
      simpa using hlim_N2qN.mul_const ((1 - q) ^ 2)
    have hB : Filter.Tendsto (fun N : ℕ => 2 * ((N : ℝ) * q ^ N) * q * (1 - q)) Filter.atTop (nhds 0) := by
      have := ((hlim_NqN.const_mul 2).mul_const q).mul_const (1 - q)
      simpa [mul_assoc] using this
    have hC : Filter.Tendsto (fun N : ℕ => q ^ N * (q * (1 + q))) Filter.atTop (nhds 0) := by
      simpa using hlim_qN.mul_const (q * (1 + q))
    simpa using ((hA.add hB).add hC).div_const ((1 - q) ^ 3)
  simpa using tendsto_const_nhds.sub hzero

/-- **Sharpened Lemma 4.1 (`24 · W` instead of `28 · W`)**:
    For ANY metric space `(X, d)`, ANY stationary stochastic matrix `(π, A)`, and ANY `t ≥ 1`,
    letting `p = 1 / (t + 1)` and `q = 1 - p = t / (t + 1)`:
    `∑' s : ℕ, p * q^s * D(s) ≤ 24 · W`. -/
theorem geometric_le_24_cesaro {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π) (x : Fin n → X)
    {t : ℕ} (ht : 1 ≤ t) :
    let p : ℝ := 1 / ((t : ℝ) + 1)
    let q : ℝ := 1 - p
    Summable (fun s : ℕ => p * q ^ s * stepDistSq A π x s) ∧
    (∑' s : ℕ, p * q ^ s * stepDistSq A π x s) ≤ 24 * cesaroDistSq A π x t := by
  intro p q
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_eq : q = (t : ℝ) / ((t : ℝ) + 1) := by dsimp [q, p]; field_simp; ring
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have h1q : 1 - q = p := by dsimp [q]; ring
  -- Bound every `D(s)` uniformly by `(3/2) * (s/t)² * D(t) + 3 * D(s % t)`
  let D : ℕ → ℝ := stepDistSq A π x
  let W : ℝ := cesaroDistSq A π x t
  have hD_nn : ∀ s, 0 ≤ D s := fun s => stepDistSq_nonneg hStoch hStat x s
  have hDt_le : D t ≤ 4 * W := stepDistSq_le_four_cesaro hStoch hStat x ht
  have hW_nn : 0 ≤ W := cesaroDistSq_nonneg hStoch hStat x t
  -- Pointwise domination for summability + partial sum bound
  let M : ℝ := ∑ r ∈ Finset.range t, D r
  have hM_le : M ≤ (t : ℝ) * W := by
    dsimp [M, W, cesaroDistSq]
    have hrange : Finset.range t = insert 0 (Finset.Icc 1 (t - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h1 : ∑ r ∈ Finset.range t, D r ≤ ∑ s ∈ Finset.Icc 1 t, D s := by
      rw [hrange, Finset.sum_insert (by simp), show D 0 = 0 from stepDistSq_zero A π x, zero_add]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => hD_nn s)
      intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    have h2 : (t : ℝ) * (1 / (t : ℝ) * ∑ s ∈ Finset.Icc 1 t, D s) = ∑ s ∈ Finset.Icc 1 t, D s := by
      field_simp
    linarith
  have hD_bound : ∀ s : ℕ, D s ≤ (3 / 2 : ℝ) * ((s / t : ℕ) : ℝ) ^ 2 * D t + 3 * D (s % t) := by
    intro s
    have hdiv : s = (s / t) * t + s % t := by
      have := Nat.div_add_mod s t; linarith
    conv_lhs => rw [hdiv]
    exact stepDistSq_mul_add_le_sharp hStoch hStat x (s / t) t (s % t)
  have hdiv_le : ∀ s : ℕ, ((s / t : ℕ) : ℝ) ≤ (s : ℝ) / (t : ℝ) := by
    intro s
    rw [le_div_iff₀ htpos]
    have hnat : (s / t) * t ≤ s := Nat.div_mul_le_self s t
    exact_mod_cast hnat
  have hdiv_sq_le : ∀ s : ℕ, ((s / t : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
    intro s
    have h1 := hdiv_le s
    have hnn : 0 ≤ ((s / t : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((s / t : ℕ) : ℝ) ^ 2 ≤ ((s : ℝ) / (t : ℝ)) ^ 2 := by nlinarith
    rwa [div_pow] at h2
  -- Summability of `p * q^s * D(s)` by comparison with `C1 * s² q^s + C2 * q^s`
  have hSum_sq : Summable (fun s : ℕ => (s : ℝ) ^ 2 * q ^ s) := (hasSum_sq_mul_geom hq_nn hq_lt).summable
  have hSum_g : Summable (fun s : ℕ => q ^ s) := summable_geometric_of_lt_one hq_nn hq_lt
  have hSum_D : Summable (fun s : ℕ => p * q ^ s * D s) := by
    refine Summable.of_nonneg_of_le (fun s => mul_nonneg (mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn s)) (hD_nn s)) ?_
      ((hSum_sq.mul_left (p * ((3 / 2 : ℝ) * D t / (t : ℝ) ^ 2))).add (hSum_g.mul_left (p * (3 * M))))
    intro s
    have hrem : D (s % t) ≤ M :=
      Finset.single_le_sum (fun r _ => hD_nn r) (Finset.mem_range.mpr (Nat.mod_lt s (by omega)))
    have h1 := hD_bound s
    have h2 := hdiv_sq_le s
    have h3 : D s ≤ (3 / 2 : ℝ) * ((s : ℝ) ^ 2 / (t : ℝ) ^ 2) * D t + 3 * M := by
      have hDt_nn := hD_nn t
      nlinarith
    have hpq_nn : 0 ≤ p * q ^ s := mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn s)
    have h4 : p * q ^ s * D s ≤ p * q ^ s * ((3 / 2 : ℝ) * ((s : ℝ) ^ 2 / (t : ℝ) ^ 2) * D t + 3 * M) :=
      mul_le_mul_of_nonneg_left h3 hpq_nn
    exact le_trans h4 (le_of_eq (by ring))
  refine ⟨hSum_D, ?_⟩
  -- Bound via partial sums `∑_{s < K * t} p * q^s * D(s) ≤ 24 * W` for ALL `K : ℕ`!
  -- Notice `∑_{s=0}^{K*t-1} p * q^s * D(s) ≤ (3/2) * (D(t)/t²) * ∑_{s=0}^∞ p * q^s * s² + 3 * ∑_{r < t} D(r) * ∑_{j=0}^{K-1} p * q^{j*t + r}`!
  have hqt_le : q ^ t ≤ 1 / 2 := by
    have hinv : 1 + 1 / (t : ℝ) = q⁻¹ := by
      rw [hq_eq]; field_simp
    have hbern : (2 : ℝ) ≤ (1 + 1 / (t : ℝ)) ^ t := by
      have hb := one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity] : (-2 : ℝ) ≤ 1 / (t : ℝ)) t
      have hmul : (t : ℝ) * (1 / (t : ℝ)) = 1 := by field_simp
      linarith
    rw [hinv, inv_pow] at hbern
    have hqt_pos : 0 < q ^ t := by
      have hq_pos : 0 < q := by rw [hq_eq]; positivity
      exact pow_pos hq_pos t
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_le_mul_of_nonneg_right hbern (le_of_lt hqt_pos)
    rw [inv_mul_cancel₀ (ne_of_gt hqt_pos)] at h1
    linarith
  have hPart : ∀ K : ℕ, ∑ s ∈ Finset.range (K * t), p * q ^ s * D s ≤ 24 * W := by
    intro K
    -- Part A: `(3/2) * (D t / t²) * ∑_{s < K*t} p * q^s * s² ≤ 18 * W`
    have hPartA : ∑ s ∈ Finset.range (K * t), p * q ^ s * ((3 / 2 : ℝ) * ((s / t : ℕ) : ℝ) ^ 2 * D t) ≤ 18 * W := by
      have hstep1 : ∑ s ∈ Finset.range (K * t), p * q ^ s * ((3 / 2 : ℝ) * ((s / t : ℕ) : ℝ) ^ 2 * D t) ≤
          (3 / 2 : ℝ) * (D t / (t : ℝ) ^ 2) * (p * ∑ s ∈ Finset.range (K * t), (s : ℝ) ^ 2 * q ^ s) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro s _
        have hsq := hdiv_sq_le s
        have hpq : 0 ≤ p * q ^ s := mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn s)
        have hDt_nn := hD_nn t
        have h1 : (3 / 2 : ℝ) * ((s / t : ℕ) : ℝ) ^ 2 * D t ≤ (3 / 2 : ℝ) * ((s : ℝ) ^ 2 / (t : ℝ) ^ 2) * D t := by
          nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 hpq
        exact le_trans h2 (le_of_eq (by ring))
      have hsum_le_tsum : ∑ s ∈ Finset.range (K * t), (s : ℝ) ^ 2 * q ^ s ≤ q * (1 + q) / (1 - q) ^ 3 := by
        rw [← (hasSum_sq_mul_geom hq_nn hq_lt).tsum_eq]
        exact hSum_sq.sum_le_tsum (Finset.range (K * t)) (fun s _ => by positivity)
      have hgeom_val : p * (q * (1 + q) / (1 - q) ^ 3) = 2 * (t : ℝ) ^ 2 + (t : ℝ) := by
        rw [h1q]
        have hp_ne : p ≠ 0 := ne_of_gt hp_pos
        dsimp [q, p]
        field_simp
        ring
      have h3 : (2 * (t : ℝ) ^ 2 + (t : ℝ)) / (t : ℝ) ^ 2 ≤ 3 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ 2)]
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        nlinarith
      have h4 : (3 / 2 : ℝ) * (D t / (t : ℝ) ^ 2) * (p * ∑ s ∈ Finset.range (K * t), (s : ℝ) ^ 2 * q ^ s) ≤
          (3 / 2 : ℝ) * (D t / (t : ℝ) ^ 2) * (2 * (t : ℝ) ^ 2 + (t : ℝ)) := by
        have hc : 0 ≤ (3 / 2 : ℝ) * (D t / (t : ℝ) ^ 2) := by positivity [hD_nn t]
        have hmul := mul_le_mul_of_nonneg_left hsum_le_tsum (le_of_lt hp_pos)
        rw [hgeom_val] at hmul
        exact mul_le_mul_of_nonneg_left hmul hc
      have h5 : (3 / 2 : ℝ) * (D t / (t : ℝ) ^ 2) * (2 * (t : ℝ) ^ 2 + (t : ℝ)) ≤ 18 * W := by
        have heq : (3 / 2 : ℝ) * (D t / (t : ℝ) ^ 2) * (2 * (t : ℝ) ^ 2 + (t : ℝ)) =
            (3 / 2 : ℝ) * D t * ((2 * (t : ℝ) ^ 2 + (t : ℝ)) / (t : ℝ) ^ 2) := by ring
        rw [heq]
        have hDt_nn := hD_nn t
        nlinarith
      linarith
    -- Part B: `∑_{s < K*t} p * q^s * (3 * D(s % t)) ≤ 6 * W`
    have hPartB : ∑ s ∈ Finset.range (K * t), p * q ^ s * (3 * D (s % t)) ≤ 6 * W := by
      -- Reindex `s = j * t + r` for `(j, r) ∈ range K ×ˢ range t`
      have hbij : ∑ s ∈ Finset.range (K * t), p * q ^ s * (3 * D (s % t)) =
          ∑ r ∈ Finset.range t, (3 * D r) * (∑ j ∈ Finset.range K, p * q ^ (j * t + r)) := by
        have hprod : ∑ s ∈ Finset.range (K * t), p * q ^ s * (3 * D (s % t)) =
            ∑ jr ∈ (Finset.range K) ×ˢ (Finset.range t), p * q ^ (jr.1 * t + jr.2) * (3 * D jr.2) := by
          refine Finset.sum_nbij (fun s => (s / t, s % t)) ?_ ?_ ?_ ?_
          · intro s hs
            rw [Finset.mem_range] at hs
            refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt s (by omega))⟩
            exact Nat.div_lt_of_lt_mul (by linarith)
          · intro s₁ _ s₂ _ hEq
            have hd : s₁ / t = s₂ / t := congrArg Prod.fst hEq
            have hm : s₁ % t = s₂ % t := congrArg Prod.snd hEq
            have h1 := Nat.div_add_mod s₁ t
            have h2 := Nat.div_add_mod s₂ t
            rw [← h1, ← h2, hd, hm]
          · intro ⟨j, r⟩ hjr
            rcases Finset.mem_product.mp hjr with ⟨hj, hr⟩
            rw [Finset.mem_range] at hj hr
            refine ⟨j * t + r, Finset.mem_range.mpr ?_, ?_⟩
            · have : (j + 1) * t ≤ K * t := Nat.mul_le_mul_right t hj
              linarith
            · ext
              · dsimp; rw [mul_comm j t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr, add_zero]
              · dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
          · intro s _
            dsimp
            have hdiv : (s / t) * t + s % t = s := by have := Nat.div_add_mod s t; linarith
            rw [hdiv]
        rw [hprod, Finset.sum_product_right]
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hbij]
      have hgeom_r : ∀ r : ℕ, ∑ j ∈ Finset.range K, p * q ^ (j * t + r) ≤ 2 / (t : ℝ) := by
        intro r
        have hfac : ∑ j ∈ Finset.range K, p * q ^ (j * t + r) =
            (p * q ^ r) * ∑ j ∈ Finset.range K, (q ^ t) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [pow_add, mul_comm j t, pow_mul]
          ring
        rw [hfac]
        have hqt_nn : 0 ≤ q ^ t := pow_nonneg hq_nn t
        have hqt_lt1 : q ^ t < 1 := by linarith
        have hsum_le : ∑ j ∈ Finset.range K, (q ^ t) ^ j ≤ (1 - q ^ t)⁻¹ := by
          rw [← (hasSum_geometric_of_lt_one hqt_nn hqt_lt1).tsum_eq]
          exact (summable_geometric_of_lt_one hqt_nn hqt_lt1).sum_le_tsum (Finset.range K)
            (fun j _ => pow_nonneg hqt_nn j)
        have hinv_le : (1 - q ^ t)⁻¹ ≤ 2 := by
          have hpos : 0 < 1 - q ^ t := by linarith
          rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hqr_le : q ^ r ≤ 1 := pow_le_one₀ hq_nn (le_of_lt hq_lt)
        have hp_le : p ≤ 1 / (t : ℝ) := by
          dsimp [p]
          exact one_div_le_one_div_of_le htpos (by linarith)
        have hqr_nn : 0 ≤ q ^ r := pow_nonneg hq_nn r
        have hpqr_le : p * q ^ r ≤ p := by nlinarith
        have h2 : ∑ j ∈ Finset.range K, (q ^ t) ^ j ≤ 2 := le_trans hsum_le hinv_le
        have h3 : 0 ≤ ∑ j ∈ Finset.range K, (q ^ t) ^ j := Finset.sum_nonneg (fun j _ => pow_nonneg hqt_nn j)
        have h4 : p * q ^ r * ∑ j ∈ Finset.range K, (q ^ t) ^ j ≤ p * 2 := by nlinarith
        have h5 : p * 2 ≤ 2 / (t : ℝ) := by
          have h2t : (2 : ℝ) / (t : ℝ) = (1 / (t : ℝ)) * 2 := by ring
          rw [h2t]; linarith
        linarith
      calc ∑ r ∈ Finset.range t, (3 * D r) * (∑ j ∈ Finset.range K, p * q ^ (j * t + r))
          ≤ ∑ r ∈ Finset.range t, (3 * D r) * (2 / (t : ℝ)) :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hgeom_r r) (by linarith [hD_nn r]))
        _ = (6 / (t : ℝ)) * M := by
            dsimp [M]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
        _ ≤ (6 / (t : ℝ)) * ((t : ℝ) * W) := mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = 6 * W := by field_simp
    -- Combine Part A and Part B
    have hsplit : ∑ s ∈ Finset.range (K * t), p * q ^ s * D s ≤
        (∑ s ∈ Finset.range (K * t), p * q ^ s * ((3 / 2 : ℝ) * ((s / t : ℕ) : ℝ) ^ 2 * D t)) +
        (∑ s ∈ Finset.range (K * t), p * q ^ s * (3 * D (s % t))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro s _
      have hpq : 0 ≤ p * q ^ s := mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn s)
      have h1 := mul_le_mul_of_nonneg_left (hD_bound s) hpq
      linarith
    linarith
  -- Pass to `tsum` via `le_of_tendsto` along the subsequence `K ↦ K * t`!
  have hTend : Filter.Tendsto (fun K : ℕ => ∑ s ∈ Finset.range (K * t), p * q ^ s * D s)
      Filter.atTop (nhds (∑' s : ℕ, p * q ^ s * D s)) := by
    have hNat := hSum_D.hasSum.tendsto_sum_nat
    have hMul : Filter.Tendsto (fun K : ℕ => K * t) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun K hK => ?_⟩
      calc b ≤ K := hK
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * t := Nat.mul_le_mul_left K ht
    exact hNat.comp hMul
  exact le_of_tendsto hTend (Filter.Eventually.of_forall hPart)

end MetricComparison

end MarkovCotype.Comparison
