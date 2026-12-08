import Mathlib
import L1Extension.Comparison

/-!
# L1Extension.Resolvent — Geometric Resolvent Kernel for Finite Stochastic Matrices

Self-contained definitions and harmonic identities for `G(t) = p (I - q A)⁻¹`
(`p = 1/(t+1)`, `q = 1 - p`), used by `L1Extension.LpMarkovCotype`.
-/

namespace L1Extension.Resolvent

open scoped BigOperators
open Finset L1Extension.Comparison

section Resolvent

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- Geometric resolvent matrix `G(t)_{ij} = ∑' s : ℕ, p * q^s * (A^s)_{ij}` (`p = 1/(t+1)`, `q = 1 - p`). -/
noncomputable def resolvent (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (i j : Fin n) : ℝ :=
  let p : ℝ := 1 / ((t : ℝ) + 1)
  let q : ℝ := 1 - p
  ∑' s : ℕ, p * q ^ s * (A ^ s) i j

lemma matPow_le_one (hStoch : IsStochastic A) (s : ℕ) (i j : Fin n) : (A ^ s) i j ≤ 1 := by
  have h1 : (A ^ s) i j ≤ ∑ k : Fin n, (A ^ s) i k :=
    Finset.single_le_sum (fun k _ => matPow_nonneg hStoch s i k) (Finset.mem_univ j)
  rwa [matPow_row_sum hStoch s i] at h1

lemma resolvent_summable (hStoch : IsStochastic A) (t : ℕ) (i j : Fin n) :
    let p : ℝ := 1 / ((t : ℝ) + 1)
    let q : ℝ := 1 - p
    Summable (fun s : ℕ => p * q ^ s * (A ^ s) i j) := by
  intro p q
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_eq : q = (t : ℝ) / ((t : ℝ) + 1) := by dsimp [q, p]; field_simp; ring
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have hq_lt : q < 1 := by dsimp [q]; linarith
  refine Summable.of_nonneg_of_le
    (fun s => mul_nonneg (mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn s)) (matPow_nonneg hStoch s i j))
    (fun s => by
      have hle := matPow_le_one hStoch s i j
      have hpq : 0 ≤ p * q ^ s := mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn s)
      calc p * q ^ s * (A ^ s) i j ≤ p * q ^ s * 1 := mul_le_mul_of_nonneg_left hle hpq
        _ = p * q ^ s := mul_one _)
    ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left p)

lemma resolvent_nonneg (hStoch : IsStochastic A) (t : ℕ) (i j : Fin n) :
    0 ≤ resolvent A t i j := by
  dsimp [resolvent]
  have hp_nn : 0 ≤ (1 : ℝ) / ((t : ℝ) + 1) := by positivity
  have hq_nn : 0 ≤ 1 - (1 : ℝ) / ((t : ℝ) + 1) := by
    have : 1 - (1 : ℝ) / ((t : ℝ) + 1) = (t : ℝ) / ((t : ℝ) + 1) := by field_simp; ring
    rw [this]; positivity
  exact tsum_nonneg (fun s => mul_nonneg (mul_nonneg hp_nn (pow_nonneg hq_nn s)) (matPow_nonneg hStoch s i j))

lemma resolvent_row_sum (hStoch : IsStochastic A) (t : ℕ) (i : Fin n) :
    ∑ j : Fin n, resolvent A t i j = 1 := by
  let p : ℝ := 1 / ((t : ℝ) + 1)
  let q : ℝ := 1 - p
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_eq : q = (t : ℝ) / ((t : ℝ) + 1) := by dsimp [q, p]; field_simp; ring
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have hq_lt : q < 1 := by dsimp [q]; linarith
  dsimp [resolvent]
  change ∑ j : Fin n, ∑' s : ℕ, p * q ^ s * (A ^ s) i j = 1
  rw [← Summable.tsum_finsetSum (fun j _ => resolvent_summable hStoch t i j)]
  have hinner : ∀ s : ℕ, ∑ j : Fin n, p * q ^ s * (A ^ s) i j = p * q ^ s := by
    intro s
    rw [← Finset.mul_sum, matPow_row_sum hStoch s i, mul_one]
  rw [tsum_congr hinner, tsum_mul_left, (hasSum_geometric_of_lt_one hq_nn hq_lt).tsum_eq]
  have h1q : 1 - q = p := by dsimp [q]; ring
  rw [h1q, mul_inv_cancel₀ (ne_of_gt hp_pos)]

/-- Exact first-step harmonic identity (`eq:harmonic`):
    `G i j = p * δ_{ij} + q * ∑ k, A i k * G k j`. -/
lemma resolvent_harmonic (hStoch : IsStochastic A) (t : ℕ) (i j : Fin n) :
    let p : ℝ := 1 / ((t : ℝ) + 1)
    let q : ℝ := 1 - p
    resolvent A t i j = p * (if i = j then 1 else 0) + q * ∑ k : Fin n, A i k * resolvent A t k j := by
  intro p q
  dsimp [resolvent]
  change ∑' s : ℕ, p * q ^ s * (A ^ s) i j = _
  rw [(resolvent_summable hStoch t i j).tsum_eq_zero_add]
  have h0 : p * q ^ 0 * (A ^ 0) i j = p * (if i = j then 1 else 0) := by
    simp [pow_zero, Matrix.one_apply]
  rw [h0]
  congr 1
  have hstep : ∀ s : ℕ, p * q ^ (s + 1) * (A ^ (s + 1)) i j =
      ∑ k : Fin n, (q * A i k) * (p * q ^ s * (A ^ s) k j) := by
    intro s
    rw [pow_succ' A s, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [pow_succ]
    ring
  rw [tsum_congr hstep]
  rw [Summable.tsum_finsetSum (fun k _ => (resolvent_summable hStoch t k j).mul_left (q * A i k))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [tsum_mul_left]
  ring

end Resolvent

end L1Extension.Resolvent
