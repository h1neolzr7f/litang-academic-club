import Mathlib
import SharpBallCotype.Comparison

/-!
# SharpBallCotype.Resolvent — Generalized Geometric Resolvent Kernel `G_p = p (I - (1 - p) A)⁻¹`

Self-contained definitions and harmonic identities for `G(A, p) = ∑' s, p * (1 - p)^s * A^s`
for any `0 < p < 1` (in particular, `p = 2 / (t + 2)` with `q / p = t / 2`).
-/

namespace SharpBallCotype.Resolvent

open scoped BigOperators
open Finset SharpBallCotype.Comparison

section ResolventGen

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- Generalized geometric resolvent matrix `G(A, p)_{ij} = ∑' s : ℕ, p * (1 - p)^s * (A^s)_{ij}`. -/
noncomputable def resolventGen (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (i j : Fin n) : ℝ :=
  ∑' s : ℕ, p * (1 - p) ^ s * (A ^ s) i j

lemma matPow_le_one (hStoch : IsStochastic A) (s : ℕ) (i j : Fin n) : (A ^ s) i j ≤ 1 := by
  have h1 : (A ^ s) i j ≤ ∑ k : Fin n, (A ^ s) i k :=
    Finset.single_le_sum (fun k _ => matPow_nonneg hStoch s i k) (Finset.mem_univ j)
  rwa [matPow_row_sum hStoch s i] at h1

lemma resolventGen_summable (hStoch : IsStochastic A) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (i j : Fin n) :
    Summable (fun s : ℕ => p * (1 - p) ^ s * (A ^ s) i j) := by
  have hq_nn : 0 ≤ 1 - p := by linarith
  have hq_lt : 1 - p < 1 := by linarith
  refine Summable.of_nonneg_of_le
    (fun s => mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg hq_nn s)) (matPow_nonneg hStoch s i j))
    (fun s => by
      have hle := matPow_le_one hStoch s i j
      have hpq : 0 ≤ p * (1 - p) ^ s := mul_nonneg (le_of_lt hp0) (pow_nonneg hq_nn s)
      calc p * (1 - p) ^ s * (A ^ s) i j ≤ p * (1 - p) ^ s * 1 := mul_le_mul_of_nonneg_left hle hpq
        _ = p * (1 - p) ^ s := mul_one _)
    ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left p)

lemma resolventGen_nonneg (hStoch : IsStochastic A) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (i j : Fin n) :
    0 ≤ resolventGen A p i j := by
  dsimp [resolventGen]
  have hq_nn : 0 ≤ 1 - p := by linarith
  exact tsum_nonneg (fun s => mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg hq_nn s))
    (matPow_nonneg hStoch s i j))

lemma resolventGen_row_sum (hStoch : IsStochastic A) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (i : Fin n) :
    ∑ j : Fin n, resolventGen A p i j = 1 := by
  have hq_nn : 0 ≤ 1 - p := by linarith
  have hq_lt : 1 - p < 1 := by linarith
  dsimp [resolventGen]
  rw [← Summable.tsum_finsetSum (fun j _ => resolventGen_summable hStoch hp0 hp1 i j)]
  have hinner : ∀ s : ℕ, ∑ j : Fin n, p * (1 - p) ^ s * (A ^ s) i j = p * (1 - p) ^ s := by
    intro s
    rw [← Finset.mul_sum, matPow_row_sum hStoch s i, mul_one]
  rw [tsum_congr hinner, tsum_mul_left, (hasSum_geometric_of_lt_one hq_nn hq_lt).tsum_eq]
  have h1q : 1 - (1 - p) = p := by ring
  rw [h1q, mul_inv_cancel₀ (ne_of_gt hp0)]

/-- Exact first-step harmonic identity for arbitrary `0 < p ≤ 1`:
    `G_p i j = p * δ_{ij} + (1 - p) * ∑ k, A i k * G_p k j`. -/
lemma resolventGen_harmonic (hStoch : IsStochastic A) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (i j : Fin n) :
    resolventGen A p i j =
      p * (if i = j then 1 else 0) + (1 - p) * ∑ k : Fin n, A i k * resolventGen A p k j := by
  dsimp [resolventGen]
  rw [(resolventGen_summable hStoch hp0 hp1 i j).tsum_eq_zero_add]
  have h0 : p * (1 - p) ^ 0 * (A ^ 0) i j = p * (if i = j then 1 else 0) := by
    simp [pow_zero, Matrix.one_apply]
  rw [h0]
  congr 1
  have hstep : ∀ s : ℕ, p * (1 - p) ^ (s + 1) * (A ^ (s + 1)) i j =
      ∑ k : Fin n, ((1 - p) * A i k) * (p * (1 - p) ^ s * (A ^ s) k j) := by
    intro s
    rw [pow_succ' A s, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pow_succ]
    ring
  rw [tsum_congr hstep]
  rw [Summable.tsum_finsetSum (fun k _ => (resolventGen_summable hStoch hp0 hp1 k j).mul_left ((1 - p) * A i k))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [tsum_mul_left]
  ring

end ResolventGen

end SharpBallCotype.Resolvent
