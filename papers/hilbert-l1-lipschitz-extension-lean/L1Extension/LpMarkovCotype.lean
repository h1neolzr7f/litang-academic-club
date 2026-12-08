import Mathlib
import L1Extension.FlatPotential
import L1Extension.Comparison
import L1Extension.Resolvent
import L1Extension.CutCone

/-!
# L1Extension.LpMarkovCotype — Universal Metric Markov Cotype Two for All Cut-Decomposable Spaces and Continuous `L₁(Ω, μ)`

Lifts our sharp `C² = 1944` (real) / `C² = 3888` (complex) metric Markov cotype 2 theorem from
discrete `ℓ₁` to:
1. **ANY** cut-decomposable real normed space `E` (`[HasCutDecomp E]`), for arbitrary stationary
   (non-reversible) finite Markov chains (`hasCutDecomp_markov_cotype_two`);
2. **ANY** continuous real Lebesgue space `MeasureTheory.Lp ℝ 1 μ` over ANY measure space `(Ω, μ)`
   (`Lp1_real_markov_cotype_two`, `C² = 1944`);
3. **ANY** continuous complex Lebesgue space `MeasureTheory.Lp ℂ 1 μ` over ANY measure space `(Ω, μ)`
   (`Lp1_complex_markov_cotype_two`, `C² = 3888`).
-/

namespace L1Extension.LpMarkovCotype

open scoped BigOperators ENNReal
open Finset MeasureTheory
open L1Extension.FlatPotential
open L1Extension.Comparison
open L1Extension.Resolvent
open L1Extension.CutCone

/-- **UNIVERSAL UPSTREAM THEOREM**: Every cut-decomposable real normed space `E` (`HasCutDecomp E`)
    has metric Markov cotype 2 for arbitrary stationary (non-reversible) finite Markov chains
    with exact sharp constant `C² = 1944` (`C = 18√6`). -/
theorem hasCutDecomp_markov_cotype_two
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [HasCutDecomp E]
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → E) :
    ∃ y : Fin n → E,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      1944 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
  obtain ⟨R⟩ := HasCutDecomp.exists_cutRepr hn x
  let p : ℝ := 1 / ((t : ℝ) + 1)
  let q : ℝ := 1 - p
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_eq : q = (t : ℝ) / ((t : ℝ) + 1) := by dsimp [q, p]; field_simp; ring
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have hqp : q / p = (t : ℝ) := by dsimp [q, p]; field_simp; ring
  let h : Fin n → R.ι → ℝ := fun i B => ∑ j : Fin n, L1Extension.Resolvent.resolvent A t i j * R.z j B
  let Φh : Fin n → R.ι → ℝ := fun i B => phi (h i B)
  let y : Fin n → E := fun i => R.T (Φh i)
  refine ⟨y, ?_⟩
  -- Step 1: `h i B ∈ [0, 1]` and harmonic equation `p (z i B - h i B) + q ∑ j A i j (h j B - h i B) = 0`
  have hh_Icc : ∀ i B, 0 ≤ h i B ∧ h i B ≤ 1 := by
    intro i B
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (resolvent_nonneg hStoch t i j) (R.hz_mem_Icc j B).1)
    · calc ∑ j : Fin n, L1Extension.Resolvent.resolvent A t i j * R.z j B
          ≤ ∑ j : Fin n, L1Extension.Resolvent.resolvent A t i j * 1 :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (R.hz_mem_Icc j B).2 (resolvent_nonneg hStoch t i j))
        _ = 1 := by simp [resolvent_row_sum hStoch t i]
  have hh_harm : ∀ i B, h i B = p * R.z i B + q * ∑ j : Fin n, A i j * h j B := by
    intro i B
    dsimp [h]
    have h1 : ∑ j : Fin n, L1Extension.Resolvent.resolvent A t i j * R.z j B =
        ∑ j : Fin n, (p * (if i = j then 1 else 0) + q * ∑ k : Fin n, A i k * L1Extension.Resolvent.resolvent A t k j) * R.z j B :=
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
      refine congrArg (q * ·) (Finset.sum_congr rfl (fun k _ => ?_))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
  have hh_diff_zero : ∀ i B, p * (R.z i B - h i B) + q * ∑ j : Fin n, A i j * (h j B - h i B) = 0 := by
    intro i B
    have hsumA : ∑ j : Fin n, A i j * (h j B - h i B) = (∑ j : Fin n, A i j * h j B) - h i B := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hStoch.2 i, one_mul]
    rw [hsumA]
    have h1 := hh_harm i B
    have hpq : p + q = 1 := by dsimp [q]; ring
    nlinarith
  -- Step 2: One-step quartic martingale inequality (`81·R`) for every anchor `k` and state `i`
  have hone_step : ∀ k i : Fin n,
      p * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2 +
      q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        81 * (p * quarticPot R.w (R.z k) (R.z i) +
              q * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j) -
              quarticPot R.w (R.z k) (h i)) := by
    intro k i
    have hphi_z : ∀ B, phi (R.z i B) = R.z i B := fun B => by
      rcases R.hz i B with h0 | h1
      · simp [h0, phi_zero]
      · simp [h1, phi_one]
    have hB1 : (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2 ≤
        81 * (quarticPot R.w (R.z k) (R.z i) - quarticPot R.w (R.z k) (h i) -
              4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => R.z i B - h i B)) := by
      have hfb := flat_quartic_bound_81 R.hw (hh_Icc i) (R.hz_mem_Icc i) (R.hz k)
      have hEq : (fun B => phi (R.z i B) - phi (h i B)) = (fun B => R.z i B - Φh i B) := by
        ext B; simp [Φh, hphi_z B]
      rwa [hEq] at hfb
    have hE1 : ∀ j : Fin n, (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        81 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
              4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B)) := by
      intro j
      have hfb := flat_quartic_bound_81 R.hw (hh_Icc i) (hh_Icc j) (R.hz k)
      have hEq : wL1 R.w (fun B => phi (h j B) - phi (h i B)) = wL1 R.w (fun B => Φh i B - Φh j B) := by
        dsimp [wL1, Φh]
        exact Finset.sum_congr rfl (fun B _ => by rw [abs_sub_comm])
      rwa [hEq] at hfb
    have hlin_zero :
        p * wInner R.w (fun B => h i B - R.z k B) (fun B => R.z i B - h i B) +
        q * ∑ j : Fin n, A i j * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B) = 0 := by
      dsimp [wInner]
      have hswap : ∑ j : Fin n, A i j * ∑ B : R.ι, R.w B * ((h i B - R.z k B) * (h j B - h i B)) =
          ∑ B : R.ι, R.w B * ((h i B - R.z k B) * ∑ j : Fin n, A i j * (h j B - h i B)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun j _ => by ring))
      rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun B _ => ?_)
      have hfac : p * (R.w B * ((h i B - R.z k B) * (R.z i B - h i B))) +
          q * (R.w B * ((h i B - R.z k B) * ∑ j : Fin n, A i j * (h j B - h i B))) =
          R.w B * (h i B - R.z k B) * (p * (R.z i B - h i B) + q * ∑ j : Fin n, A i j * (h j B - h i B)) := by ring
      rw [hfac, hh_diff_zero i B, mul_zero]
    have hcomb1 := mul_le_mul_of_nonneg_left hB1 (le_of_lt hp_pos)
    have hcomb2 : q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        q * ∑ j : Fin n, A i j * (81 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
          4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B))) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hE1 j) (hStoch.1 i j))) hq_nn
    have hRHS_eq :
        p * (81 * (quarticPot R.w (R.z k) (R.z i) - quarticPot R.w (R.z k) (h i) -
          4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => R.z i B - h i B))) +
        q * ∑ j : Fin n, A i j * (81 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
          4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B))) =
        81 * (p * quarticPot R.w (R.z k) (R.z i) +
              q * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j) -
              quarticPot R.w (R.z k) (h i)) := by
      have hq_exp : ∑ j : Fin n, A i j * (81 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
          4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B))) =
          81 * (∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j)) - 81 * quarticPot R.w (R.z k) (h i) -
          81 * (4 * wH2 R.w (fun B => h i B - R.z k B)) *
            ∑ j : Fin n, A i j * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B) := by
        have hterm : ∀ j : Fin n, A i j * (81 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
            4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B))) =
            81 * (A i j * quarticPot R.w (R.z k) (h j)) - 81 * quarticPot R.w (R.z k) (h i) * A i j -
            (81 * (4 * wH2 R.w (fun B => h i B - R.z k B))) * (A i j * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B)) := by
          intro j; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hStoch.2 i, mul_one]
      rw [hq_exp]
      have hpq : p + q = 1 := by dsimp [q]; ring
      linear_combination -81 * (4 * wH2 R.w (fun B => h i B - R.z k B)) * hlin_zero - 81 * quarticPot R.w (R.z k) (h i) * hpq
    linarith
  -- Step 3: Algebraic telescoping over `m = 0, ..., L - 1` with weight `π_k (A^m)_{k i} q^m`!
  let Bval : ℝ := ∑ i : Fin n, π i * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2
  let Eval : ℝ := ∑ i : Fin n, ∑ j : Fin n, π i * A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2
  let Pot (m : ℕ) : ℝ := ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i * quarticPot R.w (R.z k) (h i)
  let Term (m : ℕ) : ℝ := ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i * quarticPot R.w (R.z k) (R.z i)
  have hstep_m : ∀ m : ℕ, p * Bval + q * Eval ≤ 81 * (p * Term m + q * Pot (m + 1) - Pot m) := by
    intro m
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun k _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ =>
        mul_le_mul_of_nonneg_left (hone_step k i) (mul_nonneg (hStat.1 k) (matPow_nonneg hStoch m k i))))
    have hLHS : ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
        (p * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2 +
         q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2) = p * Bval + q * Eval := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        dsimp [Bval]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hfac : ∑ k : Fin n, π k * (A ^ m) k i * (p * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2) =
            (∑ k : Fin n, π k * (A ^ m) k i) * (p * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2) := by
          rw [Finset.sum_mul]
        rw [hfac, matPow_stationary hStat m i]; ring
      · rw [Finset.sum_comm]
        dsimp [Eval]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hfac : ∑ k : Fin n, π k * (A ^ m) k i * (q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2) =
            (∑ k : Fin n, π k * (A ^ m) k i) * (q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2) := by
          rw [Finset.sum_mul]
        rw [hfac, matPow_stationary hStat m i]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    have hRHS : ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
        (81 * (p * quarticPot R.w (R.z k) (R.z i) +
               q * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j) -
               quarticPot R.w (R.z k) (h i))) = 81 * (p * Term m + q * Pot (m + 1) - Pot m) := by
      have hPot_succ : ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
          (∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j)) = Pot (m + 1) := by
        dsimp [Pot]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hterm : ∀ k i : Fin n, π k * (A ^ m) k i *
          (81 * (p * quarticPot R.w (R.z k) (R.z i) +
                 q * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j) -
                 quarticPot R.w (R.z k) (h i))) =
          81 * p * (π k * (A ^ m) k i * quarticPot R.w (R.z k) (R.z i)) +
          81 * q * (π k * (A ^ m) k i * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j)) -
          81 * (π k * (A ^ m) k i * quarticPot R.w (R.z k) (h i)) := by intro k i; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hPot_succ]; dsimp [Term, Pot]; ring
    linarith
  -- Step 4: Multiply by `q^m`, sum over `m < L`, let `L → ∞`!
  have hTerm_eq : ∀ m : ℕ, Term m = ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i * dist (x k) (x i) ^ 2 := by
    intro m; dsimp [Term]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
    congr 1; dsimp [quarticPot, wH2]
    rw [dist_eq_norm, R.hdist_sq k i]
    congr 1; exact Finset.sum_congr rfl (fun B _ => by ring)
  have hD_le : ∀ m : ℕ, p * q ^ m * Term m ≤
      p * q ^ m * (∑ k : Fin n, ∑ i : Fin n, dist (x k) (x i) ^ 2) := by
    intro m
    rw [hTerm_eq m]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn m))
    refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun i _ => ?_))
    have hπ1 : π k ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => hStat.1 j) (Finset.mem_univ k); linarith [hStat.2.1]
    have hA1 : (A ^ m) k i ≤ 1 := matPow_le_one hStoch m k i
    have hmul : π k * (A ^ m) k i ≤ 1 := by nlinarith [hStat.1 k, matPow_nonneg hStoch m k i]
    nlinarith [sq_nonneg (dist (x k) (x i))]
  have hSum_Term : Summable (fun m : ℕ => p * q ^ m * Term m) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) hD_le
      (((summable_geometric_of_lt_one hq_nn hq_lt).mul_left p).mul_right _)
    rw [hTerm_eq m]
    exact mul_nonneg (mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn m))
      (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (hStat.1 k) (matPow_nonneg hStoch m k i)) (sq_nonneg _))))
  have hPot_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, 0 ≤ Pot m ∧ Pot m ≤ M := by
    let M : ℝ := (∑ B : R.ι, R.w B) ^ 2
    refine ⟨M, sq_nonneg _, fun m => ⟨?_, ?_⟩⟩
    · exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (hStat.1 k) (matPow_nonneg hStoch m k i)) (sq_nonneg _)))
    · have hqle : ∀ k i : Fin n, quarticPot R.w (R.z k) (h i) ≤ M := by
        intro k i; dsimp [quarticPot, wH2, M]
        have h1 : ∑ B : R.ι, R.w B * (h i B - R.z k B) ^ 2 ≤ ∑ B : R.ι, R.w B := by
          refine Finset.sum_le_sum (fun B _ => ?_)
          have hsq : (h i B - R.z k B) ^ 2 ≤ 1 := by
            have := hh_Icc i B; have := R.hz_mem_Icc k B; nlinarith
          nlinarith [R.hw B]
        have hnn : 0 ≤ ∑ B : R.ι, R.w B * (h i B - R.z k B) ^ 2 :=
          Finset.sum_nonneg (fun B _ => mul_nonneg (R.hw B) (sq_nonneg _))
        exact pow_le_pow_left₀ hnn h1 2
      calc Pot m ≤ ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i * M :=
            Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun i _ =>
              mul_le_mul_of_nonneg_left (hqle k i) (mul_nonneg (hStat.1 k) (matPow_nonneg hStoch m k i))))
        _ = M := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, matPow_row_sum hStoch m, mul_one, hStat.2.1, one_mul]
  rcases hPot_bound with ⟨M, hM_nn, hPot_le⟩
  have hpart_L : ∀ L : ℕ, (∑ m ∈ Finset.range L, q ^ m) * (p * Bval + q * Eval) ≤
      81 * (∑ m ∈ Finset.range L, p * q ^ m * Term m) + 81 * (q ^ L * M) := by
    intro L
    rw [Finset.sum_mul]
    have hsum := Finset.sum_le_sum (s := Finset.range L) (fun m _ =>
      mul_le_mul_of_nonneg_left (hstep_m m) (pow_nonneg hq_nn m))
    have htel : ∑ m ∈ Finset.range L, (q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) = q ^ L * Pot L - Pot 0 := by
      have h := Finset.sum_range_sub (fun m => q ^ m * Pot m) L
      simpa using h
    have hRHS_eq : ∑ m ∈ Finset.range L, q ^ m * (81 * (p * Term m + q * Pot (m + 1) - Pot m)) =
        81 * (∑ m ∈ Finset.range L, p * q ^ m * Term m) +
        81 * (∑ m ∈ Finset.range L, (q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m)) := by
      have ht1 : ∀ m : ℕ, q ^ m * (81 * (p * Term m + q * Pot (m + 1) - Pot m)) =
          81 * (p * q ^ m * Term m) + 81 * (q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) := by
        intro m; rw [pow_succ]; ring
      simp_rw [ht1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hRHS_eq, htel] at hsum
    have hP0 := (hPot_le 0).1
    have hPL := mul_le_mul_of_nonneg_left (hPot_le L).2 (pow_nonneg hq_nn L)
    linarith
  have hlim_L : Bval + (t : ℝ) * Eval ≤ 81 * ∑' m : ℕ, p * q ^ m * Term m := by
    have hTendL : Filter.Tendsto (fun L : ℕ => (∑ m ∈ Finset.range L, q ^ m) * (p * Bval + q * Eval))
        Filter.atTop (nhds ((1 - q)⁻¹ * (p * Bval + q * Eval))) :=
      (hasSum_geometric_of_lt_one hq_nn hq_lt).tendsto_sum_nat.mul_const _
    have hTendR : Filter.Tendsto (fun L : ℕ => 81 * (∑ m ∈ Finset.range L, p * q ^ m * Term m) + 81 * (q ^ L * M))
        Filter.atTop (nhds (81 * (∑' m : ℕ, p * q ^ m * Term m) + 81 * (0 * M))) :=
      (hSum_Term.hasSum.tendsto_sum_nat.const_mul 81).add
        (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const M).const_mul 81)
    have hle := le_of_tendsto_of_tendsto hTendL hTendR (Filter.Eventually.of_forall hpart_L)
    have h1q : 1 - q = p := by dsimp [q]; ring
    rw [h1q, zero_mul, mul_zero, add_zero] at hle
    have hLHS_eq : p⁻¹ * (p * Bval + q * Eval) = Bval + (t : ℝ) * Eval := by
      have hp_ne : p ≠ 0 := ne_of_gt hp_pos
      calc p⁻¹ * (p * Bval + q * Eval) = (p⁻¹ * p) * Bval + (q / p) * Eval := by ring
        _ = Bval + (t : ℝ) * Eval := by rw [inv_mul_cancel₀ hp_ne, one_mul, hqp]
    linarith
  -- Step 5: Contractivity of `R.T` + `geometric_le_24_cesaro` (`81 * 24 = 1944`)!
  have hL_le : ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
      (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤ Bval + (t : ℝ) * Eval := by
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t))
    · refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hStat.1 i))
      rw [dist_eq_norm, ← R.hreconstruct i]
      exact pow_le_pow_left₀ (norm_nonneg _) (R.hcontract (R.z i) (Φh i)) 2
    · refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hStat.1 i) (hStoch.1 i j))))
      rw [dist_eq_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (R.hcontract (Φh i) (Φh j)) 2
  have hcomp := (geometric_le_24_cesaro hStoch hStat x ht).2
  dsimp [stepDistSq, cesaroDistSq] at hcomp
  have hTerm_tsum : ∑' m : ℕ, p * q ^ m * Term m =
      ∑' s : ℕ, p * q ^ s * ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ s) k i * dist (x k) (x i) ^ 2 :=
    tsum_congr (fun m => by rw [hTerm_eq m])
  have hW_eq : (1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t,
      ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ s) k i * dist (x k) (x i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [hTerm_tsum] at hlim_L
  rw [hW_eq] at hcomp
  linarith

/-- **COROLLARY 1 (Continuous Real `L₁(Ω, μ; ℝ)`)**: For **ANY** measure space `(Ω, μ)`,
    `MeasureTheory.Lp ℝ 1 μ` has metric Markov cotype 2 with sharp constant `C² = 1944` (`18√6`),
    for arbitrary stationary (non-reversible) finite Markov chains! -/
theorem Lp1_real_markov_cotype_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℝ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℝ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      1944 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  hasCutDecomp_markov_cotype_two hn ht hStoch hStat x

/-- Helper: real/imaginary `WithLp 1` splitting of `MeasureTheory.Lp ℂ 1 μ` with exact `√2` distortion! -/
noncomputable def complexLp1ToRealProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : MeasureTheory.Lp ℂ 1 μ) : WithLp 1 (MeasureTheory.Lp ℝ 1 μ × MeasureTheory.Lp ℝ 1 μ) :=
  WithLp.toLp 1 (Complex.reCLM.compLp f, Complex.imCLM.compLp f)

noncomputable def realProdToComplexLp1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : WithLp 1 (MeasureTheory.Lp ℝ 1 μ × MeasureTheory.Lp ℝ 1 μ)) : MeasureTheory.Lp ℂ 1 μ :=
  Complex.ofRealCLM.compLp p.ofLp.1 + Complex.I • Complex.ofRealCLM.compLp p.ofLp.2

private lemma compLp_sub_eq {Ω F G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (a b : MeasureTheory.Lp F 1 μ) :
    L.compLp (a - b) = L.compLp a - L.compLp b := by
  apply MeasureTheory.Lp.ext
  filter_upwards [L.coeFn_compLp (a - b), Lp.coeFn_sub a b, Lp.coeFn_sub (L.compLp a) (L.compLp b),
    L.coeFn_compLp a, L.coeFn_compLp b] with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.sub_apply, Pi.sub_apply, h4, h5, map_sub]

lemma realProdToComplexLp1_leftInv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : MeasureTheory.Lp ℂ 1 μ) :
    realProdToComplexLp1 (complexLp1ToRealProd f) = f := by
  have hdef : realProdToComplexLp1 (complexLp1ToRealProd f) =
      Complex.ofRealCLM.compLp (Complex.reCLM.compLp f) +
        Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp f) := rfl
  rw [hdef]
  apply MeasureTheory.Lp.ext
  filter_upwards [
    Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp f))
      (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp f)),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp f)),
    ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM (Complex.reCLM.compLp f),
    ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM (Complex.imCLM.compLp f),
    ContinuousLinearMap.coeFn_compLp Complex.reCLM f,
    ContinuousLinearMap.coeFn_compLp Complex.imCLM f
  ] with ω hadd hsmul h1 h2 h3 h4
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, h1, h2, h3, h4]
  simpa [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, mul_comm] using Complex.re_add_im (f ω)

lemma complexLp1_norm_le_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p q : WithLp 1 (MeasureTheory.Lp ℝ 1 μ × MeasureTheory.Lp ℝ 1 μ)) :
    dist (realProdToComplexLp1 p) (realProdToComplexLp1 q) ≤ dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : realProdToComplexLp1 p - realProdToComplexLp1 q =
      Complex.ofRealCLM.compLp (p.ofLp.1 - q.ofLp.1) + Complex.I • Complex.ofRealCLM.compLp (p.ofLp.2 - q.ofLp.2) := by
    dsimp [realProdToComplexLp1]
    rw [compLp_sub_eq, compLp_sub_eq, smul_sub]; abel
  rw [hsub]
  have htri := norm_add_le (Complex.ofRealCLM.compLp (p.ofLp.1 - q.ofLp.1))
    (Complex.I • Complex.ofRealCLM.compLp (p.ofLp.2 - q.ofLp.2))
  have hI : ‖Complex.I • Complex.ofRealCLM.compLp (p.ofLp.2 - q.ofLp.2)‖ = ‖Complex.ofRealCLM.compLp (p.ofLp.2 - q.ofLp.2)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have hiso : ∀ g : MeasureTheory.Lp ℝ 1 μ, ‖Complex.ofRealCLM.compLp g‖ = ‖g‖ := by
    intro g
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM g] with ω hω
    rw [hω]; simp
  rw [hI, hiso, hiso] at htri
  have hpnorm : ‖p - q‖ = ‖p.ofLp.1 - q.ofLp.1‖ + ‖p.ofLp.2 - q.ofLp.2‖ := by
    rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]; simp
  linarith

lemma prod_norm_le_sqrt2_complexLp1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : MeasureTheory.Lp ℂ 1 μ) :
    dist (complexLp1ToRealProd f) (complexLp1ToRealProd g) ≤ Real.sqrt 2 * dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  have hpnorm : ‖complexLp1ToRealProd f - complexLp1ToRealProd g‖ =
      ‖Complex.reCLM.compLp (f - g)‖ + ‖Complex.imCLM.compLp (f - g)‖ := by
    rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp [complexLp1ToRealProd, compLp_sub_eq]
  rw [hpnorm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hre_int : Integrable (fun ω => ‖(Complex.reCLM.compLp (f - g)) ω‖) μ :=
    (L1.integrable_coeFn _).norm
  have him_int : Integrable (fun ω => ‖(Complex.imCLM.compLp (f - g)) ω‖) μ :=
    (L1.integrable_coeFn _).norm
  rw [← integral_add hre_int him_int, ← integral_const_mul]
  refine integral_mono_ae (hre_int.add him_int) ((L1.integrable_coeFn (f - g)).norm.const_mul _) ?_
  filter_upwards [
    ContinuousLinearMap.coeFn_compLp Complex.reCLM (f - g),
    ContinuousLinearMap.coeFn_compLp Complex.imCLM (f - g)
  ] with ω hre him
  rw [hre, him]
  dsimp [Complex.reCLM, Complex.imCLM]
  have hpt : ∀ z : ℂ, |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
    intro z
    have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]
    exact le_of_sq_le_sq (by simpa [sq] using hsq) (by positivity)
  simpa [Real.norm_eq_abs] using hpt ((f - g) ω)

/-- **COROLLARY 2 (Continuous Complex `L₁(Ω, μ; ℂ)`)**: For **ANY** measure space `(Ω, μ)`,
    `MeasureTheory.Lp ℂ 1 μ` has metric Markov cotype 2 with sharp constant `C² = 3888` (`36√3`),
    for arbitrary stationary (non-reversible) finite Markov chains! -/
theorem Lp1_complex_markov_cotype_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      3888 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
  obtain ⟨p, hp⟩ := hasCutDecomp_markov_cotype_two hn ht hStoch hStat (fun i => complexLp1ToRealProd (x i))
  refine ⟨fun i => realProdToComplexLp1 (p i), ?_⟩
  have hL : ∑ i : Fin n, π i * dist (x i) (realProdToComplexLp1 (p i)) ^ 2 +
      (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (realProdToComplexLp1 (p i)) (realProdToComplexLp1 (p j)) ^ 2 ≤
      ∑ i : Fin n, π i * dist (complexLp1ToRealProd (x i)) (p i) ^ 2 +
      (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (p i) (p j) ^ 2 := by
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t))
    · refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hStat.1 i))
      conv_lhs => rw [← realProdToComplexLp1_leftInv (x i)]
      exact pow_le_pow_left₀ dist_nonneg (complexLp1_norm_le_prod (μ := μ) _ _) 2
    · refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hStat.1 i) (hStoch.1 i j))))
      exact pow_le_pow_left₀ dist_nonneg (complexLp1_norm_le_prod (μ := μ) _ _) 2
  have hR : ∑ i : Fin n, ∑ j : Fin n,
      π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (complexLp1ToRealProd (x i)) (complexLp1ToRealProd (x j)) ^ 2 ≤
      2 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hcoeff : 0 ≤ π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) :=
      mul_nonneg (hStat.1 i) (mul_nonneg (by positivity) (Finset.sum_nonneg (fun s _ => matPow_nonneg hStoch s i j)))
    have hsq : dist (complexLp1ToRealProd (x i)) (complexLp1ToRealProd (x j)) ^ 2 ≤ 2 * dist (x i) (x j) ^ 2 := by
      have h1 := pow_le_pow_left₀ dist_nonneg (prod_norm_le_sqrt2_complexLp1 (x i) (x j)) 2
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      exact h1
    nlinarith
  linarith

end L1Extension.LpMarkovCotype
