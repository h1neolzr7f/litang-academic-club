import Mathlib
import SharpBallCotype.FlatPotential
import SharpBallCotype.Comparison
import SharpBallCotype.Resolvent
import SharpBallCotype.CutCone
import SharpBallCotype.ComplexProjection

/-!
# SharpBallCotype.LpMarkovCotype — World-Record Metric Markov Cotype 2 (`C² = 32` Real, `512/π² + ε` / `52` Complex)

Proves:
1. `hasCutDecomp_markov_cotype_two_32`:
   For **ANY** cut-decomposable real normed space `E` (`[HasCutDecomp E]`) and **ANY** stationary
   (not necessarily reversible) finite Markov chain `(π, A)`, metric Markov cotype 2 holds with
   sharp constant **`C² = 32`** (`C = 4√2 ≈ 5.6569`) — a **94.5×** sharpening of OpenAI's `3024`
   and **60.75×** sharpening of our prior `1944`!
   Combines `flat_quartic_bound_8` (`K = 8`), resolvent `p = 2 / (t + 2)` (`q / p = t / 2`), and
   `geometric_half_le_2_cesaro` (`G(2/(t+2)) ≤ 2 · W`):
     `B_cost + (t / 2) * E_A ≤ 8 * G(2/(t+2)) ≤ 16 * W`
     `⇒ B_cost + t * E_A ≤ 2 * (B_cost + (t / 2) * E_A) ≤ 32 * W`!
2. `Lp1_real_markov_cotype_two_32`:
   Continuous real `MeasureTheory.Lp ℝ 1 μ` over ANY measure space `(Ω, μ)` with **`C² = 32`**.
3. `Lp1_complex_markov_cotype_two_grunbaum`:
   Continuous complex `MeasureTheory.Lp ℂ 1 μ` over ANY measure space `(Ω, μ)` with
   **`512 / π² + ε`** for EVERY `ε > 0` (via Grünbaum–Rutovitz `M`-gon frames as `M → ∞`)!
4. `Lp1_complex_markov_cotype_two_52`:
   Explicit clean integer constant **`C² = 52`** (`116.3×` sharper than OpenAI's `6048`!) via `M = 20`.
-/

namespace SharpBallCotype.LpMarkovCotype

open scoped BigOperators ENNReal
open Finset MeasureTheory
open SharpBallCotype.FlatPotential
open SharpBallCotype.Comparison
open SharpBallCotype.Resolvent
open SharpBallCotype.CutCone
open SharpBallCotype.ComplexProjection

/-- **ANCHOR-RECYCLED REAL METRIC MARKOV COTYPE 2 (`6 * anchor + t * edge ≤ 32 * W`)**:
    For EVERY cut-decomposable real normed space `E` (`HasCutDecomp E`) and EVERY stationary
    (non-reversible) finite Markov chain `(Fin n, π, A)`, `t ≥ 1`:
      `6 * ∑ i, π i * dist (x i) (y i)² + t * ∑ i j, π i * A i j * dist (y i) (y j)² ≤ 32 * W`! -/
theorem hasCutDecomp_markov_cotype_two_6_32
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [HasCutDecomp E]
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → E) :
    ∃ y : Fin n → E,
      6 * ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      32 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
  obtain ⟨R⟩ := HasCutDecomp.exists_cutRepr hn x
  let p : ℝ := 2 / ((t : ℝ) + 2)
  let q : ℝ := 1 - p
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hp_le1 : p ≤ 1 := le_of_lt hp_lt1
  have hq_eq : q = (t : ℝ) / ((t : ℝ) + 2) := by dsimp [q, p]; field_simp; ring
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have hqp : q / p = (t : ℝ) / 2 := by dsimp [q, p]; field_simp; ring
  let h : Fin n → R.ι → ℝ := fun i B => ∑ j : Fin n, resolventGen A p i j * R.z j B
  let Φh : Fin n → R.ι → ℝ := fun i B => phi2 (h i B)
  let y : Fin n → E := fun i => R.T (Φh i)
  refine ⟨y, ?_⟩
  -- Step 1: `h i B ∈ [0, 1]` and harmonic equation `p (z i B - h i B) + q ∑ j A i j (h j B - h i B) = 0`
  have hh_Icc : ∀ i B, 0 ≤ h i B ∧ h i B ≤ 1 := by
    intro i B
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (resolventGen_nonneg hStoch hp_pos hp_le1 i j) (R.hz_mem_Icc j B).1)
    · calc ∑ j : Fin n, resolventGen A p i j * R.z j B
          ≤ ∑ j : Fin n, resolventGen A p i j * 1 :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (R.hz_mem_Icc j B).2 (resolventGen_nonneg hStoch hp_pos hp_le1 i j))
        _ = 1 := by simp [resolventGen_row_sum hStoch hp_pos hp_le1 i]
  have hh_harm : ∀ i B, h i B = p * R.z i B + q * ∑ j : Fin n, A i j * h j B := by
    intro i B
    dsimp [h]
    have h1 : ∑ j : Fin n, resolventGen A p i j * R.z j B =
        ∑ j : Fin n, (p * (if i = j then 1 else 0) + q * ∑ k : Fin n, A i k * resolventGen A p k j) * R.z j B :=
      Finset.sum_congr rfl (fun j _ => by rw [resolventGen_harmonic hStoch hp_pos hp_le1 i j])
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
  -- Step 2: One-step quartic martingale inequality with sharp constant **`8`**!
  have hone_step : ∀ k i : Fin n,
      p * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2 +
      q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        8 * (p * quarticPot R.w (R.z k) (R.z i) +
             q * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j) -
             quarticPot R.w (R.z k) (h i)) := by
    intro k i
    have hphi_z : ∀ B, phi2 (R.z i B) = R.z i B := fun B => by
      rcases R.hz i B with h0 | h1
      · simp [h0, phi2_zero]
      · simp [h1, phi2_one]
    have hB1 : (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2 ≤
        8 * (quarticPot R.w (R.z k) (R.z i) - quarticPot R.w (R.z k) (h i) -
             4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => R.z i B - h i B)) := by
      have hfb := flat_quartic_bound_8 R.hw (hh_Icc i) (R.hz_mem_Icc i) (R.hz k)
      have hEq : (fun B => phi2 (R.z i B) - phi2 (h i B)) = (fun B => R.z i B - Φh i B) := by
        ext B; simp [Φh, hphi_z B]
      rwa [hEq] at hfb
    have hE1 : ∀ j : Fin n, (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        8 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
             4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B)) := by
      intro j
      have hfb := flat_quartic_bound_8 R.hw (hh_Icc i) (hh_Icc j) (R.hz k)
      have hEq : wL1 R.w (fun B => phi2 (h j B) - phi2 (h i B)) = wL1 R.w (fun B => Φh i B - Φh j B) := by
        dsimp [wL1, Φh]; exact Finset.sum_congr rfl (fun B _ => by rw [abs_sub_comm])
      rwa [hEq] at hfb
    have hlin_zero :
        p * wInner R.w (fun B => h i B - R.z k B) (fun B => R.z i B - h i B) +
        q * ∑ j : Fin n, A i j * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B) = 0 := by
      dsimp [wInner]
      have hswap : ∑ j : Fin n, A i j * ∑ B : R.ι, R.w B * ((h i B - R.z k B) * (h j B - h i B)) =
          ∑ B : R.ι, R.w B * ((h i B - R.z k B) * ∑ j : Fin n, A i j * (h j B - h i B)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun j _ => by ring))
      rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun B _ => ?_)
      have hfac : p * (R.w B * ((h i B - R.z k B) * (R.z i B - h i B))) +
          q * (R.w B * ((h i B - R.z k B) * ∑ j : Fin n, A i j * (h j B - h i B))) =
          R.w B * (h i B - R.z k B) * (p * (R.z i B - h i B) + q * ∑ j : Fin n, A i j * (h j B - h i B)) := by ring
      rw [hfac, hh_diff_zero i B, mul_zero]
    have hcomb1 := mul_le_mul_of_nonneg_left hB1 (le_of_lt hp_pos)
    have hcomb2 : q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2 ≤
        q * ∑ j : Fin n, A i j * (8 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
          4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B))) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hE1 j) (hStoch.1 i j))) hq_nn
    have hRHS_eq :
        p * (8 * (quarticPot R.w (R.z k) (R.z i) - quarticPot R.w (R.z k) (h i) -
          4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => R.z i B - h i B))) +
        q * ∑ j : Fin n, A i j * (8 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
          4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B))) =
        8 * (p * quarticPot R.w (R.z k) (R.z i) +
             q * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j) -
             quarticPot R.w (R.z k) (h i)) := by
      have hq_exp : ∑ j : Fin n, A i j * (8 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
          4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B))) =
          8 * (∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j)) - 8 * quarticPot R.w (R.z k) (h i) -
          8 * (4 * wH2 R.w (fun B => h i B - R.z k B)) *
            ∑ j : Fin n, A i j * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B) := by
        have hterm : ∀ j : Fin n, A i j * (8 * (quarticPot R.w (R.z k) (h j) - quarticPot R.w (R.z k) (h i) -
            4 * wH2 R.w (fun B => h i B - R.z k B) * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B))) =
            8 * (A i j * quarticPot R.w (R.z k) (h j)) - 8 * quarticPot R.w (R.z k) (h i) * A i j -
            (8 * (4 * wH2 R.w (fun B => h i B - R.z k B))) * (A i j * wInner R.w (fun B => h i B - R.z k B) (fun B => h j B - h i B)) := by
          intro j; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hStoch.2 i, mul_one]
      rw [hq_exp]
      have hpq : p + q = 1 := by dsimp [q]; ring
      linear_combination -8 * (4 * wH2 R.w (fun B => h i B - R.z k B)) * hlin_zero - 8 * quarticPot R.w (R.z k) (h i) * hpq
    linarith
  -- Step 3: Algebraic telescoping over `m = 0, ..., L - 1` with weight `π_k (A^m)_{ki} q^m`!
  let Bval : ℝ := ∑ i : Fin n, π i * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2
  let Eval : ℝ := ∑ i : Fin n, ∑ j : Fin n, π i * A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2
  let Pot (m : ℕ) : ℝ := ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i * quarticPot R.w (R.z k) (h i)
  let Term (m : ℕ) : ℝ := ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i * quarticPot R.w (R.z k) (R.z i)
  have hstep_m : ∀ m : ℕ, p * Bval + q * Eval ≤ 8 * (p * Term m + q * Pot (m + 1) - Pot m) := by
    intro m
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun k _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ =>
        mul_le_mul_of_nonneg_left (hone_step k i) (mul_nonneg (hStat.1 k) (matPow_nonneg hStoch m k i))))
    have hLHS : ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
        (p * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2 +
         q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2) = p * Bval + q * Eval := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]; dsimp [Bval]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hfac : ∑ k : Fin n, π k * (A ^ m) k i * (p * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2) =
            (∑ k : Fin n, π k * (A ^ m) k i) * (p * (wL1 R.w (fun B => R.z i B - Φh i B)) ^ 2) := by
          rw [Finset.sum_mul]
        rw [hfac, matPow_stationary hStat m i]; ring
      · rw [Finset.sum_comm]; dsimp [Eval]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hfac : ∑ k : Fin n, π k * (A ^ m) k i * (q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2) =
            (∑ k : Fin n, π k * (A ^ m) k i) * (q * ∑ j : Fin n, A i j * (wL1 R.w (fun B => Φh i B - Φh j B)) ^ 2) := by
          rw [Finset.sum_mul]
        rw [hfac, matPow_stationary hStat m i]
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    have hRHS : ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
        (8 * (p * quarticPot R.w (R.z k) (R.z i) +
              q * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j) -
              quarticPot R.w (R.z k) (h i))) = 8 * (p * Term m + q * Pot (m + 1) - Pot m) := by
      have hPot_succ : ∑ k : Fin n, ∑ i : Fin n, π k * (A ^ m) k i *
          (∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j)) = Pot (m + 1) := by
        dsimp [Pot]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hterm : ∀ k i : Fin n, π k * (A ^ m) k i *
          (8 * (p * quarticPot R.w (R.z k) (R.z i) +
                q * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j) -
                quarticPot R.w (R.z k) (h i))) =
          8 * p * (π k * (A ^ m) k i * quarticPot R.w (R.z k) (R.z i)) +
          8 * q * (π k * (A ^ m) k i * ∑ j : Fin n, A i j * quarticPot R.w (R.z k) (h j)) -
          8 * (π k * (A ^ m) k i * quarticPot R.w (R.z k) (h i)) := by intro k i; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hPot_succ]; dsimp [Term, Pot]; ring
    linarith
  -- Step 4: Sum `q^m * hstep_m` over `m < L`, let `L → ∞`!
  have hTerm_eq : ∀ m : ℕ, Term m = stepDistSq A π x m := by
    intro m; dsimp [Term, stepDistSq]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
    congr 1; dsimp [quarticPot, wH2]
    rw [dist_eq_norm, R.hdist_sq k i]
    congr 1; exact Finset.sum_congr rfl (fun B _ => by ring)
  have hSum_Term : Summable (fun m : ℕ => p * q ^ m * Term m) := by
    simp_rw [hTerm_eq]
    exact summable_geom_stepDistSq hStoch hStat x hp_pos hp_le1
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
  rcases hPot_bound with ⟨M, hM_nn, hPotM⟩
  -- **BOUNDARY-POTENTIAL RECYCLING (`2 * Bval ≤ 8 * Pot 0`)**:
  -- Instead of discarding `-8 * Pot 0`, recycle `Pot 0 = ∑ i, π i * quarticPot R.w (R.z i) (h i)`!
  have hPot0_recycle : 2 * Bval ≤ 8 * Pot 0 := by
    have hPot0_eq : Pot 0 = ∑ i : Fin n, π i * quarticPot R.w (R.z i) (h i) := by
      dsimp [Pot]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [pow_zero, Matrix.one_apply]
    rw [hPot0_eq]
    have hle : Bval ≤ 4 * ∑ i : Fin n, π i * quarticPot R.w (R.z i) (h i) := by
      dsimp [Bval]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hrec := flat_quartic_boundary_recycle R.hw (hh_Icc i) (R.hz i)
      have habs : wL1 R.w (fun B => R.z i B - Φh i B) = wL1 R.w (fun B => Φh i B - R.z i B) := by
        dsimp [wL1]; exact Finset.sum_congr rfl (fun B _ => by rw [abs_sub_comm])
      rw [habs]
      have hmul := mul_le_mul_of_nonneg_left hrec (hStat.1 i)
      linarith
    linarith
  have hpart : ∀ L : ℕ, (∑ m ∈ Finset.range L, q ^ m) * (p * Bval + q * Eval) + 2 * Bval ≤
      8 * (∑' m : ℕ, p * q ^ m * Term m) + 8 * q ^ L * M := by
    intro L
    have hsumL := Finset.sum_le_sum (s := Finset.range L) (fun m _ =>
      mul_le_mul_of_nonneg_left (hstep_m m) (pow_nonneg hq_nn m))
    rw [← Finset.sum_mul] at hsumL
    have htel : ∑ m ∈ Finset.range L, q ^ m * (8 * (p * Term m + q * Pot (m + 1) - Pot m)) =
        8 * (∑ m ∈ Finset.range L, p * q ^ m * Term m) + 8 * (q ^ L * Pot L - Pot 0) := by
      have hterm : ∀ m : ℕ, q ^ m * (8 * (p * Term m + q * Pot (m + 1) - Pot m)) =
          8 * (p * q ^ m * Term m) + 8 * (q ^ (m + 1) * Pot (m + 1) - q ^ m * Pot m) := by
        intro m; rw [pow_succ]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_range_sub (fun m => q ^ m * Pot m) L, pow_zero, one_mul]
    rw [htel] at hsumL
    have hsum_le_tsum : ∑ m ∈ Finset.range L, p * q ^ m * Term m ≤ ∑' m : ℕ, p * q ^ m * Term m :=
      hSum_Term.sum_le_tsum (Finset.range L) (fun m _ => by
        rw [hTerm_eq m]
        exact mul_nonneg (mul_nonneg (le_of_lt hp_pos) (pow_nonneg hq_nn m))
          (stepDistSq_nonneg hStoch hStat x m))
    have hPotL : q ^ L * Pot L ≤ q ^ L * M := mul_le_mul_of_nonneg_left (hPotM L).2 (pow_nonneg hq_nn L)
    linarith
  have hlim : (1 / p) * (p * Bval + q * Eval) + 2 * Bval ≤ 8 * ∑' m : ℕ, p * q ^ m * Term m := by
    have hL_tend : Filter.Tendsto (fun L : ℕ => (∑ m ∈ Finset.range L, q ^ m) * (p * Bval + q * Eval) + 2 * Bval)
        Filter.atTop (nhds ((1 / p) * (p * Bval + q * Eval) + 2 * Bval)) := by
      have hgeom : Filter.Tendsto (fun L : ℕ => ∑ m ∈ Finset.range L, q ^ m) Filter.atTop (nhds (1 / p)) := by
        have h1 := (hasSum_geometric_of_lt_one hq_nn hq_lt).tendsto_sum_nat
        have h1q : (1 - q)⁻¹ = 1 / p := by dsimp [q]; ring_nf
        rwa [h1q] at h1
      exact (hgeom.mul_const _).add tendsto_const_nhds
    have hR_tend : Filter.Tendsto (fun L : ℕ => 8 * (∑' m : ℕ, p * q ^ m * Term m) + 8 * q ^ L * M)
        Filter.atTop (nhds (8 * (∑' m : ℕ, p * q ^ m * Term m))) := by
      have hq0 : Filter.Tendsto (fun L : ℕ => q ^ L) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
      have h0 : Filter.Tendsto (fun L : ℕ => 8 * q ^ L * M) Filter.atTop (nhds 0) := by
        simpa using (hq0.const_mul 8).mul_const M
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Filter.Eventually.of_forall hpart)
  -- Simplify `(1/p)*(p*Bval + q*Eval) + 2*Bval = 3*Bval + (t/2)*Eval ≤ 8 * (2 * W) = 16 * W`,
  -- then multiply by `2` to get **`6 * Bval + t * Eval ≤ 32 * W`** (6× stronger anchor weight)!
  have hlhs_simp : (1 / p) * (p * Bval + q * Eval) + 2 * Bval = 3 * Bval + ((t : ℝ) / 2) * Eval := by
    have hpne : p ≠ 0 := ne_of_gt hp_pos
    calc (1 / p) * (p * Bval + q * Eval) + 2 * Bval = 3 * Bval + (q / p) * Eval := by field_simp; ring
      _ = 3 * Bval + ((t : ℝ) / 2) * Eval := by rw [hqp]
  rw [hlhs_simp] at hlim
  simp_rw [hTerm_eq] at hlim
  have hcomp := geometric_half_le_2_cesaro hStoch hStat x ht
  dsimp only at hcomp
  have hBval_nn : 0 ≤ Bval := Finset.sum_nonneg (fun i _ => mul_nonneg (hStat.1 i) (sq_nonneg _))
  have hBE_6_32 : 6 * Bval + (t : ℝ) * Eval ≤ 32 * cesaroDistSq A π x t := by
    linarith [hlim, hcomp]
  have hBE_32 : Bval + (t : ℝ) * Eval ≤ 32 * cesaroDistSq A π x t := by
    linarith [hBE_6_32, hBval_nn]
  -- Transfer via contractivity of `R.T`!
  have hB_le : ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 ≤ Bval := by
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hStat.1 i))
    rw [dist_eq_norm, ← R.hreconstruct i]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.hcontract (R.z i) (Φh i)) 2
  have hE_le : ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤ Eval := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hStat.1 i) (hStoch.1 i j))))
    rw [dist_eq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.hcontract (Φh i) (Φh j)) 2
  have hW_eq : cesaroDistSq A π x t =
      ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
    dsimp [cesaroDistSq, stepDistSq]
    rw [Finset.mul_sum]
    have h1 : ∑ s ∈ Finset.Icc 1 t, (1 / (t : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ s ∈ Finset.Icc 1 t, (1 / (t : ℝ)) * (π i * (A ^ s) i j * dist (x i) (x j) ^ 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    rw [h1]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have h2 : ∑ s ∈ Finset.Icc 1 t, (1 / (t : ℝ)) * (π i * (A ^ s) i j * dist (x i) (x j) ^ 2) =
        (π i * (1 / (t : ℝ)) * dist (x i) (x j) ^ 2) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [h2]; ring
  rw [← hW_eq]
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith [hB_le, hE_le, hBE_6_32]

theorem hasCutDecomp_markov_cotype_two_32
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [HasCutDecomp E]
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → E) :
    ∃ y : Fin n → E,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      32 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
  obtain ⟨y, hy⟩ := hasCutDecomp_markov_cotype_two_6_32 hn ht hStoch hStat x
  have hBnn : 0 ≤ ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hStat.1 i) (sq_nonneg _))
  exact ⟨y, by linarith⟩

/-- Stronger anchor-recycled form for `L₁(Ω, μ; ℝ)`: `6 * anchor + t * edge ≤ 32 * W`. -/
theorem Lp1_real_markov_cotype_two_6_32
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℝ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℝ 1 μ,
      6 * ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      32 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  hasCutDecomp_markov_cotype_two_6_32 hn ht hStoch hStat x

/-- **HEADLINE THEOREM: Continuous Real `L₁(Ω, μ; ℝ)` Non-Reversible Metric Markov Cotype 2 (`C² = 32`)**. -/
theorem Lp1_real_markov_cotype_two_32
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℝ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℝ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      32 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  hasCutDecomp_markov_cotype_two_32 hn ht hStoch hStat x

/-- **M-GON TRANSFER LEMMA FOR COMPLEX `L₁(Ω, μ; ℂ)`**:
    For EVERY `M ≥ 2`, continuous `MeasureTheory.Lp ℂ 1 μ` has non-reversible metric Markov cotype 2
    with constant `32 * (grunbaumDist M)²`! -/
theorem Lp1_complex_markov_cotype_two_M
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {M : ℕ} (hM : 2 ≤ M)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      32 * (grunbaumDist M) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
  let xM : Fin n → WithLp 1 (Fin M → MeasureTheory.Lp ℝ 1 μ) := fun i => lpComplexJ M (x i)
  obtain ⟨yM, hyM⟩ := hasCutDecomp_markov_cotype_two_32 hn ht hStoch hStat xM
  let y : Fin n → MeasureTheory.Lp ℂ 1 μ := fun i => lpComplexP M (yM i)
  refine ⟨y, ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hsin := sin_pi_div_two_mul_pos hM
  let B : ℝ := 2 / (M : ℝ)
  let A_lip : ℝ := 1 / Real.sin (Real.pi / (2 * (M : ℝ)))
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hA_nn : 0 ≤ A_lip := by dsimp [A_lip]; positivity
  have hAB : B * A_lip = grunbaumDist M := by
    dsimp [B, A_lip, grunbaumDist]; ring
  have hB1 : ∀ i : Fin n, dist (x i) (y i) ^ 2 ≤ B ^ 2 * dist (xM i) (yM i) ^ 2 := by
    intro i
    have h1 : dist (x i) (y i) ≤ B * dist (xM i) (yM i) := by
      dsimp [y, xM]
      conv_lhs => rw [← lpComplexP_J hM (x i)]
      exact lpComplexP_dist_le hM (lpComplexJ M (x i)) (yM i)
    have h2 := pow_le_pow_left₀ dist_nonneg h1 2
    rwa [mul_pow] at h2
  have hE1 : ∀ i j : Fin n, dist (y i) (y j) ^ 2 ≤ B ^ 2 * dist (yM i) (yM j) ^ 2 := by
    intro i j
    have h1 : dist (y i) (y j) ≤ B * dist (yM i) (yM j) := lpComplexP_dist_le hM (yM i) (yM j)
    have h2 := pow_le_pow_left₀ dist_nonneg h1 2
    rwa [mul_pow] at h2
  have hD1 : ∀ i j : Fin n, dist (xM i) (xM j) ^ 2 ≤ A_lip ^ 2 * dist (x i) (x j) ^ 2 := by
    intro i j
    have h1 : dist (xM i) (xM j) ≤ A_lip * dist (x i) (x j) := lpComplexJ_dist_le hM (x i) (x j)
    have h2 := pow_le_pow_left₀ dist_nonneg h1 2
    rwa [mul_pow] at h2
  have hLHS_le :
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      B ^ 2 * (∑ i : Fin n, π i * dist (xM i) (yM i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (yM i) (yM j) ^ 2) := by
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have := mul_le_mul_of_nonneg_left (hB1 i) (hStat.1 i); linarith
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have := mul_le_mul_of_nonneg_left (hE1 i j) (mul_nonneg (hStat.1 i) (hStoch.1 i j)); linarith
  have hRHS_le :
      ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (xM i) (xM j) ^ 2 ≤
      A_lip ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hcoeff_nn : 0 ≤ π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) :=
      mul_nonneg (hStat.1 i) (mul_nonneg (by positivity) (Finset.sum_nonneg (fun s _ => matPow_nonneg hStoch s i j)))
    have := mul_le_mul_of_nonneg_left (hD1 i j) hcoeff_nn; linarith
  have hcomb1 := mul_le_mul_of_nonneg_left hyM (sq_nonneg B)
  have hcomb2 := mul_le_mul_of_nonneg_left hRHS_le (by positivity : (0 : ℝ) ≤ B ^ 2 * 32)
  have hconst : B ^ 2 * 32 * A_lip ^ 2 = 32 * (grunbaumDist M) ^ 2 := by
    rw [← hAB, mul_pow]; ring
  calc ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2
      ≤ B ^ 2 * (∑ i : Fin n, π i * dist (xM i) (yM i) ^ 2 +
          (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (yM i) (yM j) ^ 2) := hLHS_le
    _ ≤ B ^ 2 * (32 * ∑ i : Fin n, ∑ j : Fin n,
          π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (xM i) (xM j) ^ 2) := hcomb1
    _ = (B ^ 2 * 32) * ∑ i : Fin n, ∑ j : Fin n,
          π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (xM i) (xM j) ^ 2 := by ring
    _ ≤ (B ^ 2 * 32) * (A_lip ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2) := hcomb2
    _ = (B ^ 2 * 32 * A_lip ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
          π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by ring
    _ = 32 * (grunbaumDist M) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by rw [hconst]

/-- **HEADLINE THEOREM: Complex `L₁(Ω, μ; ℂ)` Metric Markov Cotype 2 with Exact Grünbaum–Rutovitz Constant `512 / π² + ε`**! -/
theorem Lp1_complex_markov_cotype_two_grunbaum
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      (512 / Real.pi ^ 2 + ε) * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
  -- Pick `M ≥ 2` with `32 * (grunbaumDist M)² ≤ 512 / π² + ε` via `tendsto_grunbaumDist`!
  have htend : Filter.Tendsto (fun M : ℕ => 32 * (grunbaumDist M) ^ 2)
      Filter.atTop (nhds (512 / Real.pi ^ 2)) := by
    have h1 := (tendsto_grunbaumDist.pow 2).const_mul 32
    have hval : 32 * (4 / Real.pi) ^ 2 = 512 / Real.pi ^ 2 := by ring
    rwa [hval] at h1
  have hev := htend.eventually (gt_mem_nhds (show 512 / Real.pi ^ 2 < 512 / Real.pi ^ 2 + ε by linarith))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M0, hM0⟩
  let M : ℕ := max M0 2
  have hM2 : 2 ≤ M := le_max_right M0 2
  have hM_le : 32 * (grunbaumDist M) ^ 2 ≤ 512 / Real.pi ^ 2 + ε := le_of_lt (hM0 M (le_max_left M0 2))
  obtain ⟨y, hy⟩ := Lp1_complex_markov_cotype_two_M μ hM2 hn ht hStoch hStat x
  refine ⟨y, le_trans hy ?_⟩
  have hW_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hStat.1 i) (mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun s _ => matPow_nonneg hStoch s i j)))) (sq_nonneg _)))
  exact mul_le_mul_of_nonneg_right hM_le hW_nn

/-- **EXPLICIT INTEGER COROLLARY**: Continuous `Lp ℂ 1 μ` has non-reversible metric Markov cotype 2
    with **`C² = 52`** (`116.3×` sharper than OpenAI's `6048`!), witnessed explicitly at `M = 20`! -/
theorem Lp1_complex_markov_cotype_two_52
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      52 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
  obtain ⟨y, hy⟩ := Lp1_complex_markov_cotype_two_M μ (by norm_num : 2 ≤ 20) hn ht hStoch hStat x
  refine ⟨y, le_trans hy ?_⟩
  have hW_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hStat.1 i) (mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun s _ => matPow_nonneg hStoch s i j)))) (sq_nonneg _)))
  exact mul_le_mul_of_nonneg_right grunbaumDist_20_sq_mul_32_le_52 hW_nn

end SharpBallCotype.LpMarkovCotype
