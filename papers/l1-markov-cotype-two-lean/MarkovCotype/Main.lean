import Mathlib
import MarkovCotype.FlatPotential
import MarkovCotype.Comparison
import MarkovCotype.Cuts

/-!
# MarkovCotype.Main — Complete End-to-End Proof of Metric Markov Cotype Two of `ℓ₁(ℝ)` & `ℓ₁(ℂ)`

Resolves Mendel & Naor's 2013 open problem (Family 332) completely from Mathlib with ZERO `sorry`,
ZERO custom axioms, and ZERO external black-box theorems — PLUS strictly sharpens the constants
and generalizes to arbitrary index sets `ι` and arbitrary non-reversible stationary chains:
1. `metric_markov_cotype_two_lp1_real_sharp`:
   For ANY index type `ι`, ANY `n, t ≥ 1`, ANY stationary stochastic matrix `(π, A)`, and ANY
   `x : Fin n → lp (fun _ : ι => ℝ) 1`, there exist `y : Fin n → lp (fun _ : ι => ℝ) 1` satisfying:
     `∑ i, π i * ‖x i - y i‖² + t * ∑ i, ∑ j, π i * A i j * ‖y i - y j‖² ≤ 1944 * W`
   (i.e. `N₂(ℓ₁(ι, ℝ)) ≤ 18√6`, strictly sharpening OpenAI's `12√21 = √3024` by 35.7% in `C²`!),
   realized explicitly by the expected coordinatewise median `y i k = ∑ G_{i j₁} G_{i j₂} G_{i j₃} med3 (x j₁ k) (x j₂ k) (x j₃ k)`.
2. `theorem_1_2_l1_real`: Exact specialization to `ℓ₁(ℝ) = lp (fun _ : ℕ => ℝ) 1` with `C = 12√21` (`C² = 3024`)
   for reversible Markov chains (OpenAI Theorem 1.2 verbatim).
3. `metric_markov_cotype_two_lp1_complex_sharp` & `corollary_5_1_l1_complex`:
   Complex `lp (fun _ : ι => ℂ) 1` with sharp `C² = 3888` (`36√3`) and OpenAI Corollary 5.1 (`C² = 6048`, `12√42`).
-/

namespace MarkovCotype.Main

open scoped BigOperators
open Finset
open MarkovCotype.FlatPotential
open MarkovCotype.Comparison
open MarkovCotype.Cuts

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

section RealMain

variable {ι : Type*}

/-- **Measure-Free Algebraic Martingale Telescoping Bound** (`eq:stopped-bound` + `eq:jump-identity` sharpened to `81`):
    Let `h i B = ∑ j, G i j * z j B` and `B_cost = ∑ i, π i * ‖z i - Φ(h i)‖_{1,w}²`,
    `E_A = ∑ i, ∑ j, π i * A i j * ‖Φ(h i) - Φ(h j)‖_{1,w}²`.
    Then `B_cost + t * E_A ≤ 81 * ∑' s, p * q^s * stepDistSq A π x s`! -/
private theorem resolvent_telescoping_bound {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → L1Space ι) :
    let p : ℝ := 1 / ((t : ℝ) + 1)
    let q : ℝ := 1 - p
    let w : CutSet n → ℝ := cutWeight x
    let z : Fin n → CutSet n → ℝ := cutInd
    let h : Fin n → CutSet n → ℝ := fun i B => ∑ j : Fin n, resolvent A t i j * z j B
    let Φh : Fin n → CutSet n → ℝ := fun i B => phi (h i B)
    (∑ i : Fin n, π i * (wL1 w (fun B => z i B - Φh i B)) ^ 2) +
      (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2) ≤
      81 * (∑' s : ℕ, p * q ^ s * stepDistSq A π x s) := by
  intro p q w z h Φh
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_eq : q = (t : ℝ) / ((t : ℝ) + 1) := by dsimp [q, p]; field_simp; ring
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have hw_nn : ∀ B : CutSet n, 0 ≤ w B := cutWeight_nonneg x
  -- Bounds `h i B ∈ [0, 1]` and harmonic equation `p (z i B - h i B) + q ∑ j A i j (h j B - h i B) = 0`
  have hh_Icc : ∀ i B, 0 ≤ h i B ∧ h i B ≤ 1 := by
    intro i B
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (resolvent_nonneg hStoch t i j)
        (by dsimp [z, cutInd]; split_ifs <;> norm_num))
    · calc ∑ j : Fin n, resolvent A t i j * z j B
          ≤ ∑ j : Fin n, resolvent A t i j * 1 :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
              (by dsimp [z, cutInd]; split_ifs <;> norm_num) (resolvent_nonneg hStoch t i j))
        _ = 1 := by simp [resolvent_row_sum hStoch t i]
  have hz_Icc : ∀ i B, 0 ≤ z i B ∧ z i B ≤ 1 := fun i B => by
    dsimp [z, cutInd]; split_ifs <;> norm_num
  have hh_harm : ∀ i B, h i B = p * z i B + q * ∑ j : Fin n, A i j * h j B := by
    intro i B
    dsimp [h]
    have h1 : ∑ j : Fin n, resolvent A t i j * z j B =
        ∑ j : Fin n, (p * (if i = j then 1 else 0) + q * ∑ k : Fin n, A i k * resolvent A t k j) * z j B :=
      Finset.sum_congr rfl (fun j _ => by rw [resolvent_harmonic hStoch t i j])
    rw [h1]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine congrArg (q * ·) (Finset.sum_congr rfl ?_)
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
  have hh_diff_zero : ∀ i B, p * (z i B - h i B) + q * ∑ j : Fin n, A i j * (h j B - h i B) = 0 := by
    intro i B
    have hsumA : ∑ j : Fin n, A i j * (h j B - h i B) = (∑ j : Fin n, A i j * h j B) - h i B := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hStoch.2 i, one_mul]
    rw [hsumA]
    have h1 := hh_harm i B
    have hpq : p + q = 1 := by dsimp [q]; ring
    nlinarith
  -- Step 1: One-step martingale inequality for EVERY anchor `k` and current state `i`!
  have hone_step : ∀ k i : Fin n,
      p * (wL1 w (fun B => z i B - Φh i B)) ^ 2 +
      q * ∑ j : Fin n, A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        81 * (p * quarticPot w (z k) (z i) +
              q * ∑ j : Fin n, A i j * quarticPot w (z k) (h j) -
              quarticPot w (z k) (h i)) := by
    intro k i
    have hphi_z : ∀ B, phi (z i B) = z i B := fun B => by
      rcases cutInd_binary i B with h0 | h1
      · simp [z, h0, phi_zero]
      · simp [z, h1, phi_one]
    have hB1 : (wL1 w (fun B => z i B - Φh i B)) ^ 2 ≤
        81 * (quarticPot w (z k) (z i) - quarticPot w (z k) (h i) -
              4 * wH2 w (fun B => h i B - z k B) * wInner w (fun B => h i B - z k B) (fun B => z i B - h i B)) := by
      have hfb := flat_quartic_bound_81 hw_nn (hh_Icc i) (hz_Icc i) (cutInd_binary k)
      have hEq : (fun B => phi (z i B) - phi (h i B)) = (fun B => z i B - Φh i B) := by
        ext B; simp [Φh, hphi_z B]
      rwa [hEq] at hfb
    have hE1 : ∀ j : Fin n, (wL1 w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        81 * (quarticPot w (z k) (h j) - quarticPot w (z k) (h i) -
              4 * wH2 w (fun B => h i B - z k B) * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B)) := by
      intro j
      have hfb := flat_quartic_bound_81 hw_nn (hh_Icc i) (hh_Icc j) (cutInd_binary k)
      have hEq : wL1 w (fun B => phi (h j B) - phi (h i B)) = wL1 w (fun B => Φh i B - Φh j B) := by
        dsimp [wL1, Φh]; refine Finset.sum_congr rfl (fun B _ => by rw [abs_sub_comm])
      rwa [hEq] at hfb
    -- Combine `p * hB1 + q * ∑ j A i j * hE1 j`: the `wInner` linear term vanishes identically!
    have hlin_zero :
        p * wInner w (fun B => h i B - z k B) (fun B => z i B - h i B) +
        q * ∑ j : Fin n, A i j * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B) = 0 := by
      dsimp [wInner]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (CutSet n)))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero ?_
      intro B _
      have hfac : p * (w B * ((h i B - z k B) * (z i B - h i B))) +
          ∑ j : Fin n, q * (A i j * (w B * ((h i B - z k B) * (h j B - h i B)))) =
          w B * (h i B - z k B) * (p * (z i B - h i B) + q * ∑ j : Fin n, A i j * (h j B - h i B)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hfac, hh_diff_zero i B, mul_zero]
    have hcomb1 := mul_le_mul_of_nonneg_left hB1 (le_of_lt hp_pos)
    have hcomb2 : q * ∑ j : Fin n, A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        q * ∑ j : Fin n, A i j * (81 * (quarticPot w (z k) (h j) - quarticPot w (z k) (h i) -
              4 * wH2 w (fun B => h i B - z k B) * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B))) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hE1 j) (hStoch.1 i j))) hq_nn
    have hsum_simp : ∑ j : Fin n, A i j * (81 * (quarticPot w (z k) (h j) - quarticPot w (z k) (h i) -
            4 * wH2 w (fun B => h i B - z k B) * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B))) =
        81 * ((∑ j : Fin n, A i j * quarticPot w (z k) (h j)) - quarticPot w (z k) (h i) -
              4 * wH2 w (fun B => h i B - z k B) *
                ∑ j : Fin n, A i j * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B)) := by
      have hterm : ∀ j : Fin n,
          A i j * (81 * (quarticPot w (z k) (h j) - quarticPot w (z k) (h i) -
            4 * wH2 w (fun B => h i B - z k B) * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B))) =
          81 * (A i j * quarticPot w (z k) (h j)) -
          81 * (A i j * quarticPot w (z k) (h i)) -
          (81 * 4 * wH2 w (fun B => h i B - z k B)) * (A i j * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B)) := by
        intro j; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hStoch.2 i, one_mul]
      ring
    rw [hsum_simp] at hcomb2
    have hpq : p + q = 1 := by dsimp [q]; ring
    have hcancel : 81 * (p * (quarticPot w (z k) (z i) - quarticPot w (z k) (h i) -
            4 * wH2 w (fun B => h i B - z k B) * wInner w (fun B => h i B - z k B) (fun B => z i B - h i B))) +
        q * (81 * ((∑ j : Fin n, A i j * quarticPot w (z k) (h j)) - quarticPot w (z k) (h i) -
            4 * wH2 w (fun B => h i B - z k B) *
              ∑ j : Fin n, A i j * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B))) =
        81 * (p * quarticPot w (z k) (z i) + q * ∑ j : Fin n, A i j * quarticPot w (z k) (h j) -
            quarticPot w (z k) (h i)) := by
      have h0 : 81 * 4 * wH2 w (fun B => h i B - z k B) *
          (p * wInner w (fun B => h i B - z k B) (fun B => z i B - h i B) +
           q * ∑ j : Fin n, A i j * wInner w (fun B => h i B - z k B) (fun B => h j B - h i B)) = 0 := by
        rw [hlin_zero, mul_zero]
      nlinarith
    nlinarith
  -- Step 2: Average `hone_step` against `π k * (A ^ m) k i` and telescope over `m = 0, ..., L - 1`!
  let Bcost : ℝ := ∑ i : Fin n, π i * (wL1 w (fun B => z i B - Φh i B)) ^ 2
  let EA : ℝ := ∑ i : Fin n, ∑ j : Fin n, π i * A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2
  let Pot : ℕ → ℝ := fun m => ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i * quarticPot w (z k) (h i)
  have hPot_nonneg : ∀ m, 0 ≤ Pot m := fun m =>
    Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (hStat.1 k) (matPow_nonneg hStoch m k i)) (sq_nonneg _)))
  have hPot_le : ∀ m, Pot m ≤ (∑ B : CutSet n, w B) ^ 2 := by
    intro m
    have hq_le : ∀ k i : Fin n, quarticPot w (z k) (h i) ≤ (∑ B : CutSet n, w B) ^ 2 := by
      intro k i
      dsimp [quarticPot]
      have hH2_le : wH2 w (fun B => h i B - z k B) ≤ ∑ B : CutSet n, w B := by
        dsimp [wH2]
        refine Finset.sum_le_sum ?_
        intro B _
        have h1 : (h i B - z k B) ^ 2 ≤ 1 := by
          have := hh_Icc i B
          have := hz_Icc k B
          nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (hw_nn B)
        linarith
      have hnn1 : 0 ≤ wH2 w (fun B => h i B - z k B) := wH2_nonneg hw_nn _
      have hnn2 : 0 ≤ ∑ B : CutSet n, w B := Finset.sum_nonneg (fun B _ => hw_nn B)
      nlinarith
    calc Pot m ≤ ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i * (∑ B : CutSet n, w B) ^ 2 :=
          Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (hq_le k i) (mul_nonneg (hStat.1 k) (matPow_nonneg hStoch m k i))))
      _ = (∑ k : Fin n, π k * (∑ i : Fin n, (A ^ m) k i)) * (∑ B : CutSet n, w B) ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (∑ B : CutSet n, w B) ^ 2 := by
          simp_rw [matPow_row_sum hStoch m, mul_one, hStat.2.1, one_mul]
  -- For each `m`, show `q^m * (p * Bcost + q * EA) ≤ 81 * (p * q^m * D(m) + q^(m+1) * Pot(m+1) - q^m * Pot(m))`
  have hm_step : ∀ m : ℕ,
      q ^ m * (p * Bcost + q * EA) ≤
        81 * (p * q ^ m * stepDistSq A π x m + q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) := by
    intro m
    have hsum_ki :
        ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
          (p * (wL1 w (fun B => z i B - Φh i B)) ^ 2 +
           q * ∑ j : Fin n, A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2) ≤
        ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
          (81 * (p * quarticPot w (z k) (z i) +
                 q * ∑ j : Fin n, A i j * quarticPot w (z k) (h j) -
                 quarticPot w (z k) (h i))) :=
      Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hone_step k i) (mul_nonneg (hStat.1 k) (matPow_nonneg hStoch m k i))))
    -- Simplify LHS via stationarity `∑ k, π k * (A ^ m) k i = π i`!
    have hLHS_eq :
        ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
          (p * (wL1 w (fun B => z i B - Φh i B)) ^ 2 +
           q * ∑ j : Fin n, A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2) =
        p * Bcost + q * EA := by
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin n,
          ∑ k : Fin n, π k * (A ^ m) k i *
            (p * (wL1 w (fun B => z i B - Φh i B)) ^ 2 +
             q * ∑ j : Fin n, A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2) =
          π i * (p * (wL1 w (fun B => z i B - Φh i B)) ^ 2 +
             q * ∑ j : Fin n, A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2) := by
        intro i
        rw [← Finset.sum_mul, matPow_stationary hStat m i]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      dsimp [Bcost, EA]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    -- Simplify RHS: `quarticPot w (z k) (z i) = ‖x k - x i‖²` and `∑ i (A^m) k i * A i j = (A^(m+1)) k j`!
    have hq_dist : ∀ k i : Fin n, quarticPot w (z k) (z i) = dist (x k) (x i) ^ 2 := by
      intro k i
      dsimp [quarticPot, wH2]
      have hd := (cut_distance hn x i k).2
      rw [dist_eq_norm, norm_sub_rev (x k) (x i), hd]
    have hRHS_eq :
        ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
          (81 * (p * quarticPot w (z k) (z i) +
                 q * ∑ j : Fin n, A i j * quarticPot w (z k) (h j) -
                 quarticPot w (z k) (h i))) =
        81 * (p * stepDistSq A π x m + q * Pot (m + 1) - Pot m) := by
      have hsplit : ∀ k i : Fin n,
          π k * (A ^ m) k i * (81 * (p * quarticPot w (z k) (z i) +
              q * ∑ j : Fin n, A i j * quarticPot w (z k) (h j) - quarticPot w (z k) (h i))) =
          81 * p * (π k * (A ^ m) k i * dist (x k) (x i) ^ 2) +
          81 * q * (∑ j : Fin n, π k * ((A ^ m) k i * A i j) * quarticPot w (z k) (h j)) -
          81 * (π k * (A ^ m) k i * quarticPot w (z k) (h i)) := by
        intro k i
        rw [hq_dist k i]
        have hmid : π k * (A ^ m) k i * (81 * (q * ∑ j : Fin n, A i j * quarticPot w (z k) (h j))) =
            81 * q * ∑ j : Fin n, π k * ((A ^ m) k i * A i j) * quarticPot w (z k) (h j) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        calc π k * (A ^ m) k i * (81 * (p * dist (x k) (x i) ^ 2 +
              q * ∑ j : Fin n, A i j * quarticPot w (z k) (h j) - quarticPot w (z k) (h i)))
            = 81 * p * (π k * (A ^ m) k i * dist (x k) (x i) ^ 2) +
              π k * (A ^ m) k i * (81 * (q * ∑ j : Fin n, A i j * quarticPot w (z k) (h j))) -
              81 * (π k * (A ^ m) k i * quarticPot w (z k) (h i)) := by ring
          _ = 81 * p * (π k * (A ^ m) k i * dist (x k) (x i) ^ 2) +
              81 * q * (∑ j : Fin n, π k * ((A ^ m) k i * A i j) * quarticPot w (z k) (h j)) -
              81 * (π k * (A ^ m) k i * quarticPot w (z k) (h i)) := by rw [hmid]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hPot_succ : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, π k * ((A ^ m) k i * A i j) * quarticPot w (z k) (h j) =
          Pot (m + 1) := by
        dsimp [Pot]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [hPot_succ]
      dsimp [stepDistSq, Pot]
      ring
    rw [hLHS_eq, hRHS_eq] at hsum_ki
    have hmul := mul_le_mul_of_nonneg_left hsum_ki (pow_nonneg hq_nn m)
    have hR : q ^ m * (81 * (p * stepDistSq A π x m + q * Pot (m + 1) - Pot m)) =
        81 * (p * q ^ m * stepDistSq A π x m + q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) := by
      rw [pow_succ]; ring
    linarith
  -- Step 3: Sum `hm_step` over `m ∈ Finset.range L` and pass to `L → ∞`!
  have hL_bound : ∀ L : ℕ,
      (1 - q ^ L) * (Bcost + (t : ℝ) * EA) ≤
        81 * (∑ m ∈ Finset.range L, p * q ^ m * stepDistSq A π x m) +
        81 * q ^ L * (∑ B : CutSet n, w B) ^ 2 := by
    intro L
    have hsum := Finset.sum_le_sum (s := Finset.range L) (fun m _ => hm_step m)
    -- LHS sum: `(∑_{m < L} q^m) * (p * Bcost + q * EA) = (1 - q^L) * (Bcost + t * EA)`
    have hLHS_L : ∑ m ∈ Finset.range L, q ^ m * (p * Bcost + q * EA) =
        (1 - q ^ L) * (Bcost + (t : ℝ) * EA) := by
      rw [← Finset.sum_mul]
      have hgeom : (∑ m ∈ Finset.range L, q ^ m) * p = 1 - q ^ L := by
        have h1q : 1 - q = p := by dsimp [q]; ring
        have := geom_sum_mul_neg q L
        rwa [h1q] at this
      have hqp : q = (t : ℝ) * p := by rw [hq_eq]; dsimp [p]; field_simp
      calc (∑ m ∈ Finset.range L, q ^ m) * (p * Bcost + q * EA)
          = ((∑ m ∈ Finset.range L, q ^ m) * p) * (Bcost + (t : ℝ) * EA) := by rw [hqp]; ring
        _ = (1 - q ^ L) * (Bcost + (t : ℝ) * EA) := by rw [hgeom]
    -- RHS sum telescopes `q^(m+1) * Pot (m+1) - q^m * Pot m` to `q^L * Pot L - Pot 0`!
    have hRHS_L : ∑ m ∈ Finset.range L,
          81 * (p * q ^ m * stepDistSq A π x m + q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) =
        81 * (∑ m ∈ Finset.range L, p * q ^ m * stepDistSq A π x m) +
        81 * (q ^ L * Pot L - Pot 0) := by
      have htel : ∑ m ∈ Finset.range L, (q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) =
          q ^ L * Pot L - Pot 0 := by
        have := Finset.sum_range_sub (fun m => q ^ m * Pot m) L
        simpa [pow_zero, one_mul] using this
      rw [← Finset.mul_sum]
      have hsp : ∑ m ∈ Finset.range L, (p * q ^ m * stepDistSq A π x m + q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) =
          (∑ m ∈ Finset.range L, p * q ^ m * stepDistSq A π x m) +
          ∑ m ∈ Finset.range L, (q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun m _ => by ring)
      rw [hsp, htel]; ring
    rw [hLHS_L, hRHS_L] at hsum
    have hPot0 := hPot_nonneg 0
    have hPotL := hPot_le L
    have hqL_nn : 0 ≤ q ^ L := pow_nonneg hq_nn L
    nlinarith
  -- Pass `L → ∞`!
  have hSum_D := (geometric_le_24_cesaro hStoch hStat x ht).1
  have hq_lim : Filter.Tendsto (fun L : ℕ => q ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  have hTend_L : Filter.Tendsto (fun L : ℕ => (1 - q ^ L) * (Bcost + (t : ℝ) * EA))
      Filter.atTop (nhds (Bcost + (t : ℝ) * EA)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim).mul_const (Bcost + (t : ℝ) * EA)
    simpa using this
  have hTend_R : Filter.Tendsto (fun L : ℕ =>
      81 * (∑ m ∈ Finset.range L, p * q ^ m * stepDistSq A π x m) +
      81 * q ^ L * (∑ B : CutSet n, w B) ^ 2)
      Filter.atTop (nhds (81 * ∑' s : ℕ, p * q ^ s * stepDistSq A π x s)) := by
    have h1 := hSum_D.hasSum.tendsto_sum_nat.const_mul 81
    have h2 : Filter.Tendsto (fun L : ℕ => 81 * q ^ L * (∑ B : CutSet n, w B) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (hq_lim.const_mul 81).mul_const ((∑ B : CutSet n, w B) ^ 2)
    rw [← add_zero (81 * ∑' s : ℕ, p * q ^ s * stepDistSq A π x s)]
    exact h1.add h2
  exact le_of_tendsto_of_tendsto hTend_L hTend_R (Filter.Eventually.of_forall hL_bound)

/-- **MAIN THEOREM (SHARP & GENERALIZED — Real `lp (fun _ : ι => ℝ) 1`, Stationary Chains, `C² = 1944`)**:
    For ANY index type `ι`, ANY `n, t ≥ 1`, ANY stationary stochastic matrix `(π, A)`, and ANY
    `x : Fin n → lp (fun _ : ι => ℝ) 1`, there exist `y : Fin n → lp (fun _ : ι => ℝ) 1` satisfying:
    1. Sharp Metric Markov Cotype 2 inequality with `C² = 1944` (`C = 18√6`, vs OpenAI's `12√21 = √3024`):
       `∑ i, π i * ‖x i - y i‖² + t * ∑ i, ∑ j, π i * A i j * ‖y i - y j‖² ≤ 1944 * W`;
    2. Explicit expected-median formula (`eq:median`) coordinatewise! -/
theorem metric_markov_cotype_two_lp1_real_sharp {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → L1Space ι) :
    ∃ y : Fin n → L1Space ι,
      (∀ (i : Fin n) (k : ι),
        y i k = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          resolvent A t i j₁ * resolvent A t i j₂ * resolvent A t i j₃ *
            med3 (x j₁ k) (x j₂ k) (x j₃ k)) ∧
      (∑ i : Fin n, π i * dist (x i) (y i) ^ 2) +
        (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2) ≤
        1944 * cesaroDistSq A π x t := by
  let w : CutSet n → ℝ := cutWeight x
  let z : Fin n → CutSet n → ℝ := cutInd
  let h : Fin n → CutSet n → ℝ := fun i B => ∑ j : Fin n, resolvent A t i j * z j B
  let Φh : Fin n → CutSet n → ℝ := fun i B => phi (h i B)
  let y : Fin n → L1Space ι := fun i => cutRecon hn x (Φh i)
  refine ⟨y, ?_, ?_⟩
  · -- Expected-median interpretation!
    intro i k
    exact cut_expected_median hn x (resolvent A t i) (resolvent_row_sum hStoch t i) k
  · -- Contractivity transfers `B_cost + t * E_A` to `ℓ₁`!
    have hApprox : ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 ≤
        ∑ i : Fin n, π i * (wL1 w (fun B => z i B - Φh i B)) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      refine mul_le_mul_of_nonneg_left ?_ (hStat.1 i)
      have hcon : dist (x i) (y i) ≤ wL1 w (fun B => z i B - Φh i B) := by
        rw [dist_eq_norm, ← cut_reconstruct hn x i]
        exact cut_contraction hn x (z i) (Φh i)
      have hnn1 : 0 ≤ dist (x i) (y i) := dist_nonneg
      have hnn2 : 0 ≤ wL1 w (fun B => z i B - Φh i B) := wL1_nonneg (cutWeight_nonneg x) _
      nlinarith
    have hStep : ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, π i * A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2 := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hStat.1 i) (hStoch.1 i j))
      have hcon : dist (y i) (y j) ≤ wL1 w (fun B => Φh i B - Φh j B) := by
        rw [dist_eq_norm]
        exact cut_contraction hn x (Φh i) (Φh j)
      have hnn1 : 0 ≤ dist (y i) (y j) := dist_nonneg
      have hnn2 : 0 ≤ wL1 w (fun B => Φh i B - Φh j B) := wL1_nonneg (cutWeight_nonneg x) _
      nlinarith
    have hTel := resolvent_telescoping_bound hn ht hStoch hStat x
    have hComp := (geometric_le_24_cesaro hStoch hStat x ht).2
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hStep_t : (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * (wL1 w (fun B => Φh i B - Φh j B)) ^ 2 :=
      mul_le_mul_of_nonneg_left hStep ht_nn
    linarith

/-- **OpenAI Theorem 1.2 (Verbatim on `ℓ₁(ℝ) = lp (fun _ : ℕ => ℝ) 1`, `C = 12√21`, `C² = 3024`)**:
    Immediate corollary of `metric_markov_cotype_two_lp1_real_sharp` (since `1944 ≤ 3024`). -/
theorem theorem_1_2_l1_real {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hRev : ∀ i j, π i * A i j = π j * A j i)
    (x : Fin n → L1Space ℕ) :
    ∃ y : Fin n → L1Space ℕ,
      (∑ i : Fin n, π i * dist (x i) (y i) ^ 2) +
        (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2) ≤
        (12 * Real.sqrt 21) ^ 2 * cesaroDistSq A π x t := by
  have hStat := isStationary_of_reversible hStoch hπ_nn hπ_sum hRev
  obtain ⟨y, _, hy⟩ := metric_markov_cotype_two_lp1_real_sharp hn ht hStoch hStat x
  refine ⟨y, ?_⟩
  have hc : (12 * Real.sqrt 21) ^ 2 = 3024 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hc]
  have hW := cesaroDistSq_nonneg hStoch hStat x t
  linarith

end RealMain

section ComplexMain

variable {ι : Type*}

/-- Ambient complex `ℓ₁(ι, ℂ)` space. -/
abbrev L1Complex (ι : Type*) : Type _ := ↥(lp (fun _ : ι => ℂ) 1)

private lemma cplx_abs_bounds (z : ℂ) :
    ‖z‖ ≤ |z.re| + |z.im| ∧ |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  constructor
  · have h1 : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
      rw [hsq]; nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
    have hnn1 : 0 ≤ ‖z‖ := norm_nonneg z
    have hnn2 : 0 ≤ |z.re| + |z.im| := by positivity
    nlinarith
  · have h1 : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]
      nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]
    have hnn1 : 0 ≤ |z.re| + |z.im| := by positivity
    have hnn2 : 0 ≤ Real.sqrt 2 * ‖z‖ := by positivity
    nlinarith

/-- Real-linear embedding `J : ℓ₁(ι, ℂ) → ℓ₁(ι ⊕ ι, ℝ)` splitting real and imaginary parts. -/
noncomputable def cplxToReal (x : L1Complex ι) : L1Space (ι ⊕ ι) :=
  ⟨Sum.elim (fun k => (x k).re) (fun k => (x k).im), by
    change Memℓp (Sum.elim (fun k => (x k).re) (fun k => (x k).im)) 1
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h1pos]
    have hx : Summable (fun k : ι => ‖x k‖) := by
      simpa [ENNReal.toReal_one, Real.rpow_one] using (memℓp_gen_iff h1pos).mp x.2
    refine Summable.sum (f := fun s : ι ⊕ ι => ‖Sum.elim (fun k => (x k).re) (fun k => (x k).im) s‖ ^ (1 : ENNReal).toReal) ?_ ?_
    · refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _) (fun k => ?_) hx
      simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using Complex.abs_re_le_norm (x k)
    · refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _) (fun k => ?_) hx
      simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using Complex.abs_im_le_norm (x k)⟩

/-- Inverse map `J⁻¹ : ℓ₁(ι ⊕ ι, ℝ) → ℓ₁(ι, ℂ)`. -/
noncomputable def realToCplx (y : L1Space (ι ⊕ ι)) : L1Complex ι :=
  ⟨fun k => ⟨y (Sum.inl k), y (Sum.inr k)⟩, by
    change Memℓp (fun k => (⟨y (Sum.inl k), y (Sum.inr k)⟩ : ℂ)) 1
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h1pos]
    have hy : Summable (fun s : ι ⊕ ι => |y s|) := by
      simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using (memℓp_gen_iff h1pos).mp y.2
    have h1 : Summable (fun k : ι => |y (Sum.inl k)|) := hy.comp_injective Sum.inl_injective
    have h2 : Summable (fun k : ι => |y (Sum.inr k)|) := hy.comp_injective Sum.inr_injective
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h1.add h2)
    simpa [ENNReal.toReal_one, Real.rpow_one] using (cplx_abs_bounds ⟨y (Sum.inl k), y (Sum.inr k)⟩).1⟩

lemma realToCplx_cplxToReal (x : L1Complex ι) : realToCplx (cplxToReal x) = x := by
  ext k; simp [realToCplx, cplxToReal]

lemma cplxToReal_sub (x y : L1Complex ι) : cplxToReal (x - y) = cplxToReal x - cplxToReal y := by
  ext s
  rw [lp.coeFn_sub, Pi.sub_apply]
  cases s <;> simp [cplxToReal]

lemma realToCplx_sub (u v : L1Space (ι ⊕ ι)) : realToCplx (u - v) = realToCplx u - realToCplx v := by
  ext k
  rw [lp.coeFn_sub, Pi.sub_apply]
  apply Complex.ext <;> simp [realToCplx]

lemma cplxToReal_norm_bounds (x : L1Complex ι) :
    ‖x‖ ≤ ‖cplxToReal x‖ ∧ ‖cplxToReal x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hx_norm : ‖x‖ = ∑' k : ι, ‖x k‖ := by
    simpa [ENNReal.toReal_one, Real.rpow_one] using lp.norm_rpow_eq_tsum h1pos x
  have hSumm : Summable (fun s : ι ⊕ ι => |(cplxToReal x) s|) := by
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using (memℓp_gen_iff h1pos).mp (cplxToReal x).2
  have hL : Summable ((fun s : ι ⊕ ι => |(cplxToReal x) s|) ∘ Sum.inl) := hSumm.comp_injective Sum.inl_injective
  have hR : Summable ((fun s : ι ⊕ ι => |(cplxToReal x) s|) ∘ Sum.inr) := hSumm.comp_injective Sum.inr_injective
  have hL' : Summable (fun k : ι => |(x k).re|) := hL
  have hR' : Summable (fun k : ι => |(x k).im|) := hR
  have hJ_norm : ‖cplxToReal x‖ = ∑' k : ι, (|(x k).re| + |(x k).im|) := by
    rw [l1_norm_eq_tsum_abs, hL.tsum_sum hR]
    change (∑' k : ι, |(x k).re|) + (∑' k : ι, |(x k).im|) = ∑' k : ι, (|(x k).re| + |(x k).im|)
    exact (hL'.tsum_add hR').symm
  have hx_sum : Summable (fun k : ι => ‖x k‖) := by
    simpa [ENNReal.toReal_one, Real.rpow_one] using (memℓp_gen_iff h1pos).mp x.2
  have hJ_sum : Summable (fun k : ι => |(x k).re| + |(x k).im|) := hL'.add hR'
  rw [hx_norm, hJ_norm]
  constructor
  · exact hx_sum.tsum_le_tsum (fun k => (cplx_abs_bounds (x k)).1) hJ_sum
  · rw [← tsum_mul_left]
    exact hJ_sum.tsum_le_tsum (fun k => (cplx_abs_bounds (x k)).2) (hx_sum.mul_left _)

/-- **MAIN THEOREM (SHARP & GENERALIZED — Complex `lp (fun _ : ι => ℂ) 1`, Stationary Chains, `C² = 3888`)**:
    Strictly sharpens OpenAI's Corollary 5.1 (`C² = 6048`) to `C² = 3888` (`36√3`) for ANY index set `ι`
    and ANY stationary stochastic matrix! -/
theorem metric_markov_cotype_two_lp1_complex_sharp {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → L1Complex ι) :
    ∃ y : Fin n → L1Complex ι,
      (∑ i : Fin n, π i * dist (x i) (y i) ^ 2) +
        (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2) ≤
        3888 * cesaroDistSq A π x t := by
  let xR : Fin n → L1Space (ι ⊕ ι) := fun i => cplxToReal (x i)
  obtain ⟨yR, _, hyR⟩ := metric_markov_cotype_two_lp1_real_sharp hn ht hStoch hStat xR
  let y : Fin n → L1Complex ι := fun i => realToCplx (yR i)
  refine ⟨y, ?_⟩
  have hdist_pull : ∀ u v : L1Space (ι ⊕ ι), dist (realToCplx u) (realToCplx v) ≤ dist u v := by
    intro u v
    rw [dist_eq_norm, dist_eq_norm, ← realToCplx_sub]
    have h1 := (cplxToReal_norm_bounds (realToCplx (u - v))).1
    have hEq : cplxToReal (realToCplx (u - v)) = u - v := by
      ext s; cases s <;> simp [cplxToReal, realToCplx]
    rwa [hEq] at h1
  have hdist_push : ∀ i j : Fin n, dist (xR i) (xR j) ^ 2 ≤ 2 * dist (x i) (x j) ^ 2 := by
    intro i j
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : ‖xR i - xR j‖ ≤ Real.sqrt 2 * ‖x i - x j‖ := by
      dsimp [xR]; rw [← cplxToReal_sub]; exact (cplxToReal_norm_bounds (x i - x j)).2
    have hnn1 : 0 ≤ ‖xR i - xR j‖ := norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt 2 * ‖x i - x j‖ := by positivity
    have hsq : ‖xR i - xR j‖ ^ 2 ≤ (Real.sqrt 2 * ‖x i - x j‖) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hL1 : ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 ≤ ∑ i : Fin n, π i * dist (xR i) (yR i) ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hStat.1 i))
    have hle : dist (x i) (y i) ≤ dist (xR i) (yR i) := by
      have hx_eq : x i = realToCplx (xR i) := (realToCplx_cplxToReal (x i)).symm
      rw [hx_eq]; exact hdist_pull (xR i) (yR i)
    have hnn1 : 0 ≤ dist (x i) (y i) := dist_nonneg
    have hnn2 : 0 ≤ dist (xR i) (yR i) := dist_nonneg
    nlinarith
  have hL2 : ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (yR i) (yR j) ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hStat.1 i) (hStoch.1 i j))))
    have hle := hdist_pull (yR i) (yR j)
    have hnn1 : 0 ≤ dist (y i) (y j) := dist_nonneg
    have hnn2 : 0 ≤ dist (yR i) (yR j) := dist_nonneg
    nlinarith
  have hR_le : cesaroDistSq A π xR t ≤ 2 * cesaroDistSq A π x t := by
    dsimp [cesaroDistSq, stepDistSq]
    have hstep : ∀ s : ℕ, ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (xR i) (xR j) ^ 2 ≤
        2 * ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2 := by
      intro s
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h1 := mul_le_mul_of_nonneg_left (hdist_push i j) (mul_nonneg (hStat.1 i) (matPow_nonneg hStoch s i j))
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.Icc 1 t) (fun s _ => hstep s)
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
    linarith
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hL2_t := mul_le_mul_of_nonneg_left hL2 ht_nn
  linarith

/-- **OpenAI Corollary 5.1 (Verbatim on `ℓ₁(ℂ) = lp (fun _ : ℕ => ℂ) 1`, `C = 12√42`, `C² = 6048`)**. -/
theorem corollary_5_1_l1_complex {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hRev : ∀ i j, π i * A i j = π j * A j i)
    (x : Fin n → L1Complex ℕ) :
    ∃ y : Fin n → L1Complex ℕ,
      (∑ i : Fin n, π i * dist (x i) (y i) ^ 2) +
        (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2) ≤
        (12 * Real.sqrt 42) ^ 2 * cesaroDistSq A π x t := by
  have hStat := isStationary_of_reversible hStoch hπ_nn hπ_sum hRev
  obtain ⟨y, hy⟩ := metric_markov_cotype_two_lp1_complex_sharp hn ht hStoch hStat x
  refine ⟨y, ?_⟩
  have hc : (12 * Real.sqrt 42) ^ 2 = 6048 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hc]
  have hW := cesaroDistSq_nonneg hStoch hStat x t
  linarith

end ComplexMain

end MarkovCotype.Main
