import Mathlib
import HaldaneGap.SpinAlgebra
import HaldaneGap.AsymmetricBootstrap

/-!
# HaldaneGap.TrotterTransfer — 100% Original Finite-Dimensional Trotterization Proof of Spatial Transfer Positivity

Eliminates infinite-dimensional measure spaces (`L²(Ω_b, μ)`), Hilbert–Schmidt integral operators,
and trace-class spectral theory completely! For ANY real-factorizable nearest-neighbor quantum spin chain
`-h = ∑_{α=1}^d A_α ⊗ A_α` (`A_α ∈ M_q(ℝ)`), establishes:

1. **Exact Finite-Dimensional Trotter Space-Time Swap** (`trotter_trace_eq_spatial_moment`):
   `Tr((K_even(r, ε) K_odd(r, ε))^M) = Tr((T_M T_Mᵀ)^r) = ∑_i μ_i(M)^r` with `μ_i(M) ≥ 0`!
2. **Elementary Finite-Dimensional Lie–Trotter Convergence** (`trotter_trace_tendsto_partition`):
   `Tr((K_even(r, b/M) K_odd(r, b/M))^M) → ∑_k exp(-b E_k)` as `M → ∞` using the self-contained
   maximum row-sum norm `rowNorm` and finite-dimensional real spectral decomposition.
3. **Unconditional `SpatialTransferFamily` Construction**:
   Proves all four spatial-moment purity and Hölder interpolation inequalities for EVERY
   real-factorizable spin chain (`realFactorizableSpatialTransferFamily`), and specifically
   for the exact periodic spin-1 Heisenberg chain (`heisenbergSpatialTransferFamily`)!
-/

namespace HaldaneGap.TrotterTransfer

open scoped BigOperators Matrix
open Finset Matrix HaldaneGap.SpinAlgebra HaldaneGap.AsymmetricBootstrap

/-! ## Section 1: Self-Contained Maximum Row-Sum Matrix Norm & Exponential Approximation -/

/-- Maximum row-sum (`L∞` operator) norm on finite real square matrices. -/
noncomputable def rowNorm {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : ι, |A i j|)

lemma rowNorm_row_le {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) (i : ι) :
    ∑ j : ι, |A i j| ≤ rowNorm A :=
  Finset.le_sup' (f := fun i => ∑ j : ι, |A i j|) (Finset.mem_univ i)

lemma rowNorm_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ} {C : ℝ} :
    rowNorm A ≤ C ↔ ∀ i : ι, ∑ j : ι, |A i j| ≤ C := by
  simp [rowNorm]

lemma rowNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    0 ≤ rowNorm A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_trans (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (rowNorm_row_le A i₀)

lemma rowNorm_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    rowNorm (0 : Matrix ι ι ℝ) = 0 :=
  le_antisymm (rowNorm_le_iff.mpr (fun _ => by simp)) (rowNorm_nonneg _)

lemma rowNorm_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    rowNorm (1 : Matrix ι ι ℝ) = 1 := by
  apply le_antisymm
  · rw [rowNorm_le_iff]; intro i
    have h1 : ∀ j : ι, |(1 : Matrix ι ι ℝ) i j| = if i = j then 1 else 0 := fun j => by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h := rowNorm_row_le (1 : Matrix ι ι ℝ) i₀
    have h1 : ∀ j : ι, |(1 : Matrix ι ι ℝ) i₀ j| = if i₀ = j then 1 else 0 := fun j => by
      by_cases hij : i₀ = j <;> simp [Matrix.one_apply, hij]
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    exact h

lemma rowNorm_add {ι : Type*} [Fintype ι] [Nonempty ι] (A B : Matrix ι ι ℝ) :
    rowNorm (A + B) ≤ rowNorm A + rowNorm B := by
  rw [rowNorm_le_iff]; intro i
  calc ∑ j : ι, |(A + B) i j|
      ≤ ∑ j : ι, (|A i j| + |B i j|) :=
        Finset.sum_le_sum (fun j _ => abs_add_le (A i j) (B i j))
    _ = (∑ j : ι, |A i j|) + ∑ j : ι, |B i j| := Finset.sum_add_distrib
    _ ≤ rowNorm A + rowNorm B := add_le_add (rowNorm_row_le A i) (rowNorm_row_le B i)

lemma rowNorm_smul {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) (A : Matrix ι ι ℝ) :
    rowNorm (c • A) = |c| * rowNorm A := by
  apply le_antisymm
  · rw [rowNorm_le_iff]; intro i
    calc ∑ j : ι, |(c • A) i j|
        = |c| * ∑ j : ι, |A i j| := by
          simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
      _ ≤ |c| * rowNorm A := mul_le_mul_of_nonneg_left (rowNorm_row_le A i) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [rowNorm_zero]
    · have hcp : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcp, rowNorm_le_iff]; intro i
      rw [le_div_iff₀' hcp]
      have h := rowNorm_row_le (c • A) i
      simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum] at h
      exact h

lemma rowNorm_neg {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    rowNorm (-A) = rowNorm A := by
  have h : -A = (-1 : ℝ) • A := by ext i j; simp
  rw [h, rowNorm_smul]; simp

lemma rowNorm_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] (A B C : Matrix ι ι ℝ) :
    rowNorm (A - C) ≤ rowNorm (A - B) + rowNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]; exact rowNorm_add _ _

lemma rowNorm_mul {ι : Type*} [Fintype ι] [Nonempty ι] (A B : Matrix ι ι ℝ) :
    rowNorm (A * B) ≤ rowNorm A * rowNorm B := by
  rw [rowNorm_le_iff]; intro i
  calc ∑ k : ι, |(A * B) i k|
      ≤ ∑ k : ι, ∑ j : ι, |A i j * B j k| :=
        Finset.sum_le_sum (fun k _ => by rw [Matrix.mul_apply]; exact Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j : ι, |A i j| * ∑ k : ι, |B j k| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp_rw [abs_mul, ← Finset.mul_sum]
    _ ≤ ∑ j : ι, |A i j| * rowNorm B :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (rowNorm_row_le B j) (abs_nonneg _))
    _ = (∑ j : ι, |A i j|) * rowNorm B := (Finset.sum_mul _ _ _).symm
    _ ≤ rowNorm A * rowNorm B := mul_le_mul_of_nonneg_right (rowNorm_row_le A i) (rowNorm_nonneg B)

lemma rowNorm_pow_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (m : ℕ) {M : ℝ} (hM1 : 1 ≤ M) (hAM : rowNorm A ≤ M) :
    rowNorm (A ^ m) ≤ M ^ m := by
  induction m with
  | zero => simp [rowNorm_one]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (rowNorm_mul _ _) (mul_le_mul ih hAM (rowNorm_nonneg _) (by positivity))

lemma rowNorm_pow_sub_pow {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (m : ℕ) {M : ℝ} (hM1 : 1 ≤ M) (hAM : rowNorm A ≤ M) (hBM : rowNorm B ≤ M) :
    rowNorm (A ^ m - B ^ m) ≤ (m : ℝ) * M ^ m * rowNorm (A - B) := by
  induction m with
  | zero => simp [rowNorm_zero]
  | succ m ih =>
    have hsplit : A ^ (m + 1) - B ^ (m + 1) = (A - B) * A ^ m + B * (A ^ m - B ^ m) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit]
    have h1 : rowNorm ((A - B) * A ^ m) ≤ rowNorm (A - B) * M ^ m :=
      le_trans (rowNorm_mul _ _) (mul_le_mul_of_nonneg_left (rowNorm_pow_le A m hM1 hAM) (rowNorm_nonneg _))
    have h2 : rowNorm (B * (A ^ m - B ^ m)) ≤ M * ((m : ℝ) * M ^ m * rowNorm (A - B)) :=
      le_trans (rowNorm_mul _ _) (mul_le_mul hBM ih (rowNorm_nonneg _) (by positivity))
    have hMm : M ^ m ≤ M ^ (m + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hM1
    have h1' : rowNorm (A - B) * M ^ m ≤ rowNorm (A - B) * M ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hMm (rowNorm_nonneg _)
    have hadd := rowNorm_add ((A - B) * A ^ m) (B * (A ^ m - B ^ m))
    push_cast
    have hpow : M * ((m : ℝ) * M ^ m * rowNorm (A - B)) = (m : ℝ) * M ^ (m + 1) * rowNorm (A - B) := by
      rw [pow_succ]; ring
    linarith

lemma rowNorm_diagonal_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) :
    rowNorm (Matrix.diagonal d) ≤ C := by
  rw [rowNorm_le_iff]; intro i
  have h1 : ∀ j : ι, |Matrix.diagonal d i j| = if i = j then |d i| else 0 := fun j => by
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact hd i

lemma abs_trace_le_card_mul_rowNorm {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    |Matrix.trace A| ≤ (Fintype.card ι : ℝ) * rowNorm A := by
  dsimp [Matrix.trace, Matrix.diag]
  calc |∑ i : ι, A i i|
      ≤ ∑ i : ι, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |A i j| :=
        Finset.sum_le_sum (fun i _ => Finset.single_le_sum (fun j _ => abs_nonneg (A i j)) (Finset.mem_univ i))
    _ ≤ ∑ _i : ι, rowNorm A := Finset.sum_le_sum (fun i _ => rowNorm_row_le A i)
    _ = (Fintype.card ι : ℝ) * rowNorm A := by simp

/-- Elementary Taylor remainder bound: `|exp x - (1 + x)| ≤ 2 * x²` for all `|x| ≤ 1`. -/
lemma abs_exp_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x)| ≤ 2 * x ^ 2 := by
  have hlo : 0 ≤ Real.exp x - (1 + x) := by linarith [Real.add_one_le_exp x]
  rw [abs_of_nonneg hlo]
  have hhi : Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
    by_cases hx0 : x ≤ 0
    · -- On `x ≤ 0`, `t = -x ≥ 0`, use `1 - t + t²/2 ≥ exp(-t)`!
      let g : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)
      have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-s) - (1 - s)) s := by
        intro s _
        have hA : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + s) s :=
          (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
            ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by norm_num)
        have hB : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
          have h : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-s) * -1) s :=
            (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
          simpa [mul_neg_one] using h
        exact (hA.sub hB).congr_deriv (by ring)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hderiv s (interior_subset hs)).deriv]; linarith [Real.add_one_le_exp (-s)])
      have hge := hmono Set.self_mem_Ici (by linarith : 0 ≤ -x) (by linarith)
      simp only [g, neg_zero, Real.exp_zero, neg_neg] at hge
      nlinarith [sq_nonneg x]
    · -- On `0 ≤ x ≤ 1`, `(1 + x + 2 x²) - exp x` has nonnegative 2nd derivative `4 - exp x ≥ 4 - e > 0`!
      push_neg at hx0
      have hx1 : x ≤ 1 := (abs_le.mp hx).2
      have h4e : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 4 - Real.exp s := fun s hs => by
        have h1 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs.2
        have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        linarith
      let g1 : ℝ → ℝ := fun s => 1 + 4 * s - Real.exp s
      have hg1_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g1 (4 - Real.exp s) s := fun s _ => by
        have hA : HasDerivAt (fun u : ℝ => 1 + 4 * u) 4 s := by
          have h0 := (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul 4)
          exact h0.congr_deriv (by ring)
        exact hA.sub (Real.hasDerivAt_exp s)
      have hg1_mono : MonotoneOn g1 (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun s hs => (hg1_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg1_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hg1_deriv s (interior_subset hs)).deriv]; exact h4e s (interior_subset hs))
      let g2 : ℝ → ℝ := fun s => 1 + s + 2 * s ^ 2 - Real.exp s
      have hg2_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g2 (g1 s) s := fun s _ => by
        have hA0 := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).const_mul 2)
        have hA : HasDerivAt (fun u : ℝ => 1 + u + 2 * u ^ 2) (1 + 4 * s) s :=
          hA0.congr_deriv (by norm_num; ring)
        exact hA.sub (Real.hasDerivAt_exp s)
      have hg2_mono : MonotoneOn g2 (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun s hs => (hg2_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg2_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hg2_deriv s (interior_subset hs)).deriv]
            have h0 := hg1_mono ⟨le_refl 0, by norm_num⟩ (interior_subset hs) (interior_subset hs).1
            simpa [g1] using h0)
      have hge := hg2_mono ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt hx0, hx1⟩ (le_of_lt hx0)
      simpa [g2] using hge
  linarith

/-- Conjugated power identity `(U * D * Uᵀ)^m = U * D^m * Uᵀ` for orthogonal `U` (`Uᵀ * U = 1`). -/
lemma conj_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U D : Matrix ι ι ℝ) (hUU : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (m : ℕ) :
    (U * D * Uᵀ) ^ m = U * D ^ m * Uᵀ := by
  induction m with
  | zero => simp [hUU]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    calc (U * D ^ m * Uᵀ) * (U * D * Uᵀ)
        = U * D ^ m * (Uᵀ * U) * D * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (D ^ m * D) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp [Matrix.mul_assoc]

/-- **FINITE-DIMENSIONAL LIE–TROTTER CONVERGENCE FOR REAL SYMMETRIC MATRICES**:
    If `A M = 1 - (b/M) H + O(1/M²)`, then `Tr((A M)^M) → ∑ k, exp(-b * eigenvalues_H k)`. -/
theorem hermitian_trotter_trace_tendsto {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) {b : ℝ} (hb : 0 < b)
    (A : ℕ → Matrix ι ι ℝ)
    (hApprox : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → b / (M : ℝ) ≤ 1 →
      rowNorm (A M - (1 + (-(b / (M : ℝ))) • H)) ≤ C * (b / (M : ℝ)) ^ 2) :
    Filter.Tendsto (fun M : ℕ => Matrix.trace ((A M) ^ M)) Filter.atTop
      (nhds (∑ k : ι, Real.exp (-b * hH.eigenvalues k))) := by
  rcases hApprox with ⟨C0, hC0_nn, hA_approx⟩
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hSpec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
           Function.comp_def] using h
  -- Exact spectral step `E M = U * diag(exp(-(b/M) λ_k)) * Uᵀ`
  let E : ℕ → Matrix ι ι ℝ := fun M =>
    U * Matrix.diagonal (fun k => Real.exp (-(b / (M : ℝ)) * hH.eigenvalues k)) * Uᵀ
  have hE_trace : ∀ M : ℕ, 1 ≤ M → Matrix.trace ((E M) ^ M) = ∑ k : ι, Real.exp (-b * hH.eigenvalues k) := by
    intro M hM
    dsimp [E]
    rw [conj_pow_eq U _ hUU hUtU M]
    have hdiag_pow : (Matrix.diagonal (fun k => Real.exp (-(b / (M : ℝ)) * hH.eigenvalues k))) ^ M =
        Matrix.diagonal (fun k => Real.exp (-b * hH.eigenvalues k)) := by
      rw [Matrix.diagonal_pow]
      congr 1; ext k
      rw [Pi.pow_apply, ← Real.exp_nat_mul]
      congr 1
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      field_simp [hM_ne]
    rw [hdiag_pow]
    have htr : Matrix.trace (U * Matrix.diagonal (fun k => Real.exp (-b * hH.eigenvalues k)) * Uᵀ) =
        Matrix.trace (Uᵀ * U * Matrix.diagonal (fun k => Real.exp (-b * hH.eigenvalues k))) := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rw [htr, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  -- Bound maximum eigenvalue `λmax := sup_k |λ_k|`
  let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k => |hH.eigenvalues k|)
  have hlam_nn : 0 ≤ lamMax := by
    obtain ⟨k0⟩ := ‹Nonempty ι›
    exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun k => |hH.eigenvalues k|) (Finset.mem_univ k0))
  have hlam_le : ∀ k : ι, |hH.eigenvalues k| ≤ lamMax := fun k =>
    Finset.le_sup' (f := fun k => |hH.eigenvalues k|) (Finset.mem_univ k)
  let C1 : ℝ := rowNorm U * (2 * lamMax ^ 2) * rowNorm Uᵀ
  have hC1_nn : 0 ≤ C1 := by
    have := rowNorm_nonneg U; have := rowNorm_nonneg Uᵀ; positivity
  let C2 : ℝ := (C0 + C1) * b ^ 2
  have hC2_nn : 0 ≤ C2 := by positivity
  let B : ℝ := b * rowNorm H + (C0 + C1) * b ^ 2
  have hB_nn : 0 ≤ B := by have := rowNorm_nonneg H; positivity
  -- Threshold `M₀` so that `b / M ≤ 1` and `(b / M) * lamMax ≤ 1` for all `M ≥ M₀`!
  obtain ⟨M0, hM0⟩ := exists_nat_gt (max 1 (max b (b * lamMax)))
  have hbound : ∀ M : ℕ, M0 ≤ M →
      |Matrix.trace ((A M) ^ M) - ∑ k : ι, Real.exp (-b * hH.eigenvalues k)| ≤
        ((Fintype.card ι : ℝ) * Real.exp B * C2) / (M : ℝ) := by
    intro M hMM0
    have hM_gt : max 1 (max b (b * lamMax)) < (M : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast hMM0)
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_of_lt hM_gt))
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
      exact_mod_cast le_of_lt this
    have hbM_le1 : b / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]
      exact le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM_gt)
    have hblM_le1 : (b / (M : ℝ)) * lamMax ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hM_pos]
      exact le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hM_gt)
    have hE_diff : E M - (1 + (-(b / (M : ℝ))) • H) =
        U * Matrix.diagonal (fun k =>
          Real.exp (-(b / (M : ℝ)) * hH.eigenvalues k) - (1 + (-(b / (M : ℝ)) * hH.eigenvalues k))) * Uᵀ := by
      have h1 : (1 : Matrix ι ι ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
      have hHsmul : (-(b / (M : ℝ))) • H =
          U * Matrix.diagonal (fun k => -(b / (M : ℝ)) * hH.eigenvalues k) * Uᵀ := by
        conv_lhs => rw [hSpec]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      dsimp [E]
      rw [h1, hHsmul]
      have hD : Matrix.diagonal (fun k => Real.exp (-(b / (M : ℝ)) * hH.eigenvalues k)) -
          (Matrix.diagonal (fun _ => (1 : ℝ)) + Matrix.diagonal (fun k => -(b / (M : ℝ)) * hH.eigenvalues k)) =
          Matrix.diagonal (fun k =>
            Real.exp (-(b / (M : ℝ)) * hH.eigenvalues k) - (1 + (-(b / (M : ℝ)) * hH.eigenvalues k))) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      rw [← hD]; noncomm_ring
    have hE_approx : rowNorm (E M - (1 + (-(b / (M : ℝ))) • H)) ≤ C1 * (b / (M : ℝ)) ^ 2 := by
      rw [hE_diff]
      have hdiag_le : rowNorm (Matrix.diagonal (fun k =>
          Real.exp (-(b / (M : ℝ)) * hH.eigenvalues k) - (1 + (-(b / (M : ℝ)) * hH.eigenvalues k)))) ≤
          2 * lamMax ^ 2 * (b / (M : ℝ)) ^ 2 := by
        refine rowNorm_diagonal_le _ (by positivity) (fun k => ?_)
        have harg : |-(b / (M : ℝ)) * hH.eigenvalues k| ≤ 1 := by
          rw [abs_mul, abs_neg, abs_of_pos (div_pos hb hM_pos)]
          exact le_trans (mul_le_mul_of_nonneg_left (hlam_le k) (by positivity)) hblM_le1
        have htb := abs_exp_sub_one_sub_le harg
        have hsq : (-(b / (M : ℝ)) * hH.eigenvalues k) ^ 2 ≤ lamMax ^ 2 * (b / (M : ℝ)) ^ 2 := by
          have hk2 : hH.eigenvalues k ^ 2 ≤ lamMax ^ 2 := by
            rw [← sq_abs (hH.eigenvalues k)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hlam_le k) 2
          calc (-(b / (M : ℝ)) * hH.eigenvalues k) ^ 2
              = hH.eigenvalues k ^ 2 * (b / (M : ℝ)) ^ 2 := by ring
            _ ≤ lamMax ^ 2 * (b / (M : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
        linarith
      calc rowNorm (U * Matrix.diagonal _ * Uᵀ)
          ≤ rowNorm U * rowNorm (Matrix.diagonal _) * rowNorm Uᵀ :=
            le_trans (rowNorm_mul _ _) (mul_le_mul_of_nonneg_right (rowNorm_mul _ _) (rowNorm_nonneg _))
        _ ≤ rowNorm U * (2 * lamMax ^ 2 * (b / (M : ℝ)) ^ 2) * rowNorm Uᵀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiag_le (rowNorm_nonneg U)) (rowNorm_nonneg Uᵀ)
        _ = C1 * (b / (M : ℝ)) ^ 2 := by dsimp [C1]; ring
    have hAE_diff : rowNorm (A M - E M) ≤ C2 / (M : ℝ) ^ 2 := by
      have h1 := rowNorm_sub_le (A M) (1 + (-(b / (M : ℝ))) • H) (E M)
      have h2 : rowNorm ((1 + (-(b / (M : ℝ))) • H) - E M) = rowNorm (E M - (1 + (-(b / (M : ℝ))) • H)) := by
        rw [← rowNorm_neg]; congr 1; abel
      rw [h2] at h1
      have h3 := hA_approx M hM1 hbM_le1
      have h4 : (C0 + C1) * (b / (M : ℝ)) ^ 2 = C2 / (M : ℝ) ^ 2 := by dsimp [C2]; ring
      linarith
    have hLin : rowNorm (1 + (-(b / (M : ℝ))) • H) ≤ 1 + (b * rowNorm H) / (M : ℝ) := by
      calc rowNorm (1 + (-(b / (M : ℝ))) • H)
          ≤ rowNorm (1 : Matrix ι ι ℝ) + rowNorm ((-(b / (M : ℝ))) • H) := rowNorm_add _ _
        _ = 1 + |-(b / (M : ℝ))| * rowNorm H := by rw [rowNorm_one, rowNorm_smul]
        _ = 1 + (b * rowNorm H) / (M : ℝ) := by rw [abs_neg, abs_of_pos (div_pos hb hM_pos)]; ring
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hM2_ge_M : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hAM_le : rowNorm (A M) ≤ Real.exp (B / (M : ℝ)) := by
      have h1 : rowNorm (A M) ≤ rowNorm (1 + (-(b / (M : ℝ))) • H) + rowNorm (A M - (1 + (-(b / (M : ℝ))) • H)) := by
        have : A M = (1 + (-(b / (M : ℝ))) • H) + (A M - (1 + (-(b / (M : ℝ))) • H)) := by abel
        conv_lhs => rw [this]
        exact rowNorm_add _ _
      have h2 := hA_approx M hM1 hbM_le1
      have h3 : C0 * (b / (M : ℝ)) ^ 2 ≤ ((C0 + C1) * b ^ 2) / (M : ℝ) := by
        calc C0 * (b / (M : ℝ)) ^ 2
            = (C0 * b ^ 2) / (M : ℝ) ^ 2 := by ring
          _ ≤ ((C0 + C1) * b ^ 2) / (M : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by nlinarith [sq_nonneg b]) (sq_nonneg _)
          _ ≤ ((C0 + C1) * b ^ 2) / (M : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hM_pos hM2_ge_M
      have hB_div : B / (M : ℝ) = (b * rowNorm H) / (M : ℝ) + ((C0 + C1) * b ^ 2) / (M : ℝ) := by
        dsimp [B]; ring
      have h4 : 1 + B / (M : ℝ) ≤ Real.exp (B / (M : ℝ)) := by linarith [Real.add_one_le_exp (B / (M : ℝ))]
      linarith
    have hEM_le : rowNorm (E M) ≤ Real.exp (B / (M : ℝ)) := by
      have h1 : rowNorm (E M) ≤ rowNorm (1 + (-(b / (M : ℝ))) • H) + rowNorm (E M - (1 + (-(b / (M : ℝ))) • H)) := by
        have : E M = (1 + (-(b / (M : ℝ))) • H) + (E M - (1 + (-(b / (M : ℝ))) • H)) := by abel
        conv_lhs => rw [this]
        exact rowNorm_add _ _
      have h3 : C1 * (b / (M : ℝ)) ^ 2 ≤ ((C0 + C1) * b ^ 2) / (M : ℝ) := by
        calc C1 * (b / (M : ℝ)) ^ 2
            = (C1 * b ^ 2) / (M : ℝ) ^ 2 := by ring
          _ ≤ ((C0 + C1) * b ^ 2) / (M : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by nlinarith [sq_nonneg b]) (sq_nonneg _)
          _ ≤ ((C0 + C1) * b ^ 2) / (M : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hM_pos hM2_ge_M
      have hB_div : B / (M : ℝ) = (b * rowNorm H) / (M : ℝ) + ((C0 + C1) * b ^ 2) / (M : ℝ) := by
        dsimp [B]; ring
      have h4 : 1 + B / (M : ℝ) ≤ Real.exp (B / (M : ℝ)) := by linarith [Real.add_one_le_exp (B / (M : ℝ))]
      linarith
    have hexp_ge1 : 1 ≤ Real.exp (B / (M : ℝ)) := Real.one_le_exp (div_nonneg hB_nn (le_of_lt hM_pos))
    have hpow_diff := rowNorm_pow_sub_pow (A M) (E M) M hexp_ge1 hAM_le hEM_le
    have hexp_pow : (Real.exp (B / (M : ℝ))) ^ M = Real.exp B := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [ne_of_gt hM_pos]
    rw [hexp_pow] at hpow_diff
    rw [← hE_trace M hM1, ← Matrix.trace_sub]
    calc |Matrix.trace ((A M) ^ M - (E M) ^ M)|
        ≤ (Fintype.card ι : ℝ) * rowNorm ((A M) ^ M - (E M) ^ M) := abs_trace_le_card_mul_rowNorm _
      _ ≤ (Fintype.card ι : ℝ) * ((M : ℝ) * Real.exp B * rowNorm (A M - E M)) :=
          mul_le_mul_of_nonneg_left hpow_diff (Nat.cast_nonneg _)
      _ ≤ (Fintype.card ι : ℝ) * ((M : ℝ) * Real.exp B * (C2 / (M : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAE_diff (by positivity)) (Nat.cast_nonneg _)
      _ = ((Fintype.card ι : ℝ) * Real.exp B * C2) / (M : ℝ) := by
          field_simp [ne_of_gt hM_pos]
  -- Conclude `Tendsto` from `O(1 / M) → 0`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := (Fintype.card ι : ℝ) * Real.exp B * C2
  obtain ⟨N1, hN1⟩ := exists_nat_gt (K / ε)
  refine ⟨max M0 (N1 + 1), fun M hM => ?_⟩
  have hMM0 : M0 ≤ M := le_trans (le_max_left _ _) hM
  have hMN1 : N1 + 1 ≤ M := le_trans (le_max_right _ _) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rw [Real.dist_eq]
  have hb1 := hbound M hMM0
  have hlt : K / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hM_pos]
    have hK_lt : K / ε < (M : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast (by omega : N1 ≤ M))
    have h1 := (div_lt_iff₀ hε).mp hK_lt
    linarith
  exact lt_of_le_of_lt hb1 hlt

/-! ## Section 2: General Real-Factorizable Spin Chain & Exact Finite-Dim Trotter Space-Time Swap -/

/-- Configuration space on a periodic ring of `L` sites with local dimension `q`. -/
abbrev SpinCfg (q L : ℕ) := Fin L → Fin q

/-- Embed a two-site `q² × q²` real matrix onto distinct sites `(j, k)` of an `L`-site ring. -/
def bondOpGen (q L : ℕ) (j k : Fin L) (M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ) :
    Matrix (SpinCfg q L) (SpinCfg q L) ℝ :=
  Matrix.of fun x y =>
    if ∀ r : Fin L, r ≠ j → r ≠ k → x r = y r then
      M (x j, x k) (y j, y k)
    else 0

/-- General real-factorizable two-site interaction `h = -∑_{α : Fin d} A_α ⊗ A_α`. -/
def hInt (q d : ℕ) (A : Fin d → Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  Matrix.of fun p r => - ∑ α : Fin d, A α p.1 r.1 * A α p.2 r.2

/-- Periodic nearest-neighbor Hamiltonian `H_L = ∑_{j=0}^{L-1} h_{j, j+1}` on `SpinCfg q L`. -/
def ringHam (q d : ℕ) (A : Fin d → Matrix (Fin q) (Fin q) ℝ) (L : ℕ) :
    Matrix (SpinCfg q L) (SpinCfg q L) ℝ :=
  ∑ j : Fin L, bondOpGen q L j (nextSite j) (hInt q d A)

lemma bondOpGen_transpose {q L : ℕ} (j k : Fin L) {M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ}
    (hM : Mᵀ = M) : (bondOpGen q L j k M)ᵀ = bondOpGen q L j k M := by
  ext x y
  dsimp [bondOpGen, Matrix.transpose_apply]
  have hiff : (∀ r : Fin L, r ≠ j → r ≠ k → y r = x r) ↔ (∀ r : Fin L, r ≠ j → r ≠ k → x r = y r) :=
    ⟨fun h r hj hk => (h r hj hk).symm, fun h r hj hk => (h r hj hk).symm⟩
  by_cases h1 : ∀ r : Fin L, r ≠ j → r ≠ k → y r = x r
  · rw [if_pos h1, if_pos (hiff.mp h1)]
    exact congrFun (congrFun hM (x j, x k)) (y j, y k)
  · rw [if_neg h1, if_neg (mt hiff.mpr h1)]

lemma ringHam_isHermitian {q d : ℕ} {A : Fin d → Matrix (Fin q) (Fin q) ℝ}
    (hSym : (hInt q d A)ᵀ = hInt q d A) (L : ℕ) : (ringHam q d A L).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  dsimp [ringHam]
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl (fun j _ => bondOpGen_transpose j (nextSite j) hSym)

/-- Channel-indexed single-site matrices (`none ↦ I_q`, `some α ↦ √ε • A_α`). -/
noncomputable def chanMat {q d : ℕ} (ε : ℝ) (A : Fin d → Matrix (Fin q) (Fin q) ℝ) :
    Option (Fin d) → Matrix (Fin q) (Fin q) ℝ
  | none => 1
  | some α => Real.sqrt ε • A α

/-- Linearized two-site bond transfer operator `K₂(ε) = I - ε h = I + ε ∑ A_α ⊗ A_α`. -/
def K2 {q : ℕ} (ε : ℝ) (h : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  1 + (-ε) • h

lemma K2_eq_sum_chanMat {q d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (A : Fin d → Matrix (Fin q) (Fin q) ℝ) (a b c d' : Fin q) :
    K2 ε (hInt q d A) (a, b) (c, d') =
      ∑ γ : Option (Fin d), chanMat ε A γ a c * chanMat ε A γ b d' := by
  rw [Fintype.sum_option]
  dsimp [K2, hInt, chanMat]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Prod.mk.injEq, Matrix.of_apply, mul_neg, neg_mul, neg_neg]
  have h1 : (if a = c ∧ b = d' then (1 : ℝ) else 0) =
      (if a = c then (1 : ℝ) else 0) * (if b = d' then (1 : ℝ) else 0) := by
    by_cases ha : a = c <;> by_cases hb : b = d' <;> simp [ha, hb]
  rw [h1, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun α _ => ?_)
  have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε
  calc ε * (A α a c * A α b d')
      = (Real.sqrt ε * Real.sqrt ε) * (A α a c * A α b d') := by rw [hsq]
    _ = (Real.sqrt ε * A α a c) * (Real.sqrt ε * A α b d') := by ring

/-- Even-bond Trotter layer `K_even(r, ε)` on a ring of length `2 r`. -/
def KEven (q r : ℕ) (ε : ℝ) (h : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ) :
    Matrix (SpinCfg q (2 * r)) (SpinCfg q (2 * r)) ℝ :=
  Matrix.of fun x y =>
    ∏ p : Fin r, K2 ε h
      (x ⟨2 * p.1, by omega⟩, x ⟨2 * p.1 + 1, by omega⟩)
      (y ⟨2 * p.1, by omega⟩, y ⟨2 * p.1 + 1, by omega⟩)

/-- Odd-bond Trotter layer `K_odd(r, ε)` on a ring of length `2 r` (`r ≥ 1`). -/
def KOdd (q r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (h : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ) :
    Matrix (SpinCfg q (2 * r)) (SpinCfg q (2 * r)) ℝ :=
  Matrix.of fun x y =>
    ∏ p : Fin r, K2 ε h
      (x ⟨2 * p.1 + 1, by omega⟩, x ⟨(2 * p.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩)
      (y ⟨2 * p.1 + 1, by omega⟩, y ⟨(2 * p.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩)

/-- Universal finite-matrix trace-of-product expansion:
    `Tr(f 0 * f 1 * ⋯ * f (m-1)) = ∑_{x : Fin m → α} ∏_{t : Fin m} f t (x t) (x (nextSite t))`! -/
lemma trace_ofFn_prod_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) (f : Fin m → Matrix α α ℝ) :
    Matrix.trace ((List.ofFn f).prod) =
      ∑ x : Fin m → α, ∏ t : Fin m, f t (x t) (x (nextSite t)) := by
  -- Helper for open product `(List.ofFn g).prod a b` for `k ≥ 1`!
  have hopen : ∀ (k : ℕ) (g : Fin (k + 1) → Matrix α α ℝ) (a b : α),
      (List.ofFn g).prod a b =
        ∑ y : Fin k → α,
          ∏ t : Fin (k + 1),
            g t (if h0 : t.1 = 0 then a else y ⟨t.1 - 1, by omega⟩)
                (if hk : t.1 = k then b else y ⟨t.1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro g a b
      simp [List.ofFn_succ]
    | succ k ih =>
      intro g a b
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      have htail : ∀ z : α, (List.ofFn (fun i : Fin (k + 1) => g i.succ)).prod z b =
          ∑ y : Fin k → α,
            ∏ t : Fin (k + 1),
              g t.succ (if h0 : t.1 = 0 then z else y ⟨t.1 - 1, by omega⟩)
                       (if hk : t.1 = k then b else y ⟨t.1, by omega⟩) := fun z =>
        ih (fun i => g i.succ) z b
      simp_rw [htail, Finset.mul_sum]
      let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) :=
        { toFun := fun p i => if h0 : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
          invFun := fun w => (w 0, fun i => w i.succ)
          left_inv := fun ⟨z, y⟩ => by
            ext
            · simp
            · rename_i i; simp
          right_inv := fun w => by
            ext ⟨i, hi⟩
            cases i with
            | zero => simp
            | succ j => simp }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, Nat.zero_ne_add_one, e, Equiv.coe_fn_symm_mk]
      congr 1
      refine Finset.prod_congr rfl (fun t _ => ?_)
      have hne0 : t.succ.1 ≠ 0 := Nat.succ_ne_zero t.1
      rw [dif_neg hne0]
      by_cases ht0 : t.1 = 0
      · rw [dif_pos ht0]
        have heq0 : (⟨t.succ.1 - 1, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp [ht0]
        rw [heq0]
        by_cases htk : t.1 = k
        · have htk' : t.succ.1 = k + 1 := by simp [htk]
          rw [dif_pos htk, dif_pos htk']
        · have htk' : t.succ.1 ≠ k + 1 := by simp [htk]
          rw [dif_neg htk, dif_neg htk']; rfl
      · rw [dif_neg ht0]
        have hidx1 : (⟨t.succ.1 - 1, by omega⟩ : Fin (k + 1)) = (⟨t.1 - 1, by omega⟩ : Fin k).succ := by
          ext; simp; omega
        rw [hidx1]
        by_cases htk : t.1 = k
        · have htk' : t.succ.1 = k + 1 := by simp [htk]
          rw [dif_pos htk, dif_pos htk']
        · have htk' : t.succ.1 ≠ k + 1 := by simp [htk]
          rw [dif_neg htk, dif_neg htk']; rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  dsimp [Matrix.trace, Matrix.diag]
  simp_rw [hopen k f]
  let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) :=
    { toFun := fun p i => if h0 : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      invFun := fun w => (w 0, fun i => w i.succ)
      left_inv := fun ⟨z, y⟩ => by
        ext
        · simp
        · rename_i i; simp
      right_inv := fun w => by
        ext ⟨i, hi⟩
        cases i with
        | zero => simp
        | succ j => simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  refine Finset.prod_congr rfl (fun t _ => ?_)
  have h1 : (if h0 : t.1 = 0 then w 0 else w (⟨t.1 - 1, by omega⟩ : Fin k).succ) = w t := by
    split_ifs with h0
    · congr 1; ext; exact h0.symm
    · congr 1; ext; simp; omega
  have h2 : (if hk : t.1 = k then w 0 else w (⟨t.1, by omega⟩ : Fin k).succ) = w (nextSite t) := by
    split_ifs with hk
    · congr 1; ext; dsimp [nextSite]; rw [hk, Nat.mod_self]
    · congr 1; ext; dsimp [nextSite]; exact (Nat.mod_eq_of_lt (by omega)).symm
  simp only [e, Equiv.coe_fn_symm_mk]
  rw [h1, h2]

lemma trace_pow_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) (W : Matrix α α ℝ) :
    Matrix.trace (W ^ m) = ∑ x : Fin m → α, ∏ t : Fin m, W (x t) (x (nextSite t)) := by
  have hpow : W ^ m = (List.ofFn (fun _ : Fin m => W)).prod := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [hpow]
  exact trace_ofFn_prod_eq_sum hm (fun _ => W)

/-- **FINITE-DIMENSIONAL SPATIAL TRANSFER MATRIX** `T_M(u, v) = Tr(∏_{t=0}^{M-1} chanMat(v t) * chanMat(u t))`
    indexed by finite channel trajectories `Fin M → Option (Fin d)`! -/
noncomputable def spatialT (q d M : ℕ) (ε : ℝ) (A : Fin d → Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin M → Option (Fin d)) (Fin M → Option (Fin d)) ℝ :=
  Matrix.of fun u v =>
    Matrix.trace ((List.ofFn fun t : Fin M => chanMat ε A (v t) * chanMat ε A (u t)).prod)

set_option maxHeartbeats 800000 in
/-- **EXACT FINITE-DIMENSIONAL TROTTER SPACE-TIME SWAP IDENTITY (100% ORIGINAL)**:
    `Tr((K_even(r, ε) K_odd(r, ε))^M) = Tr((T_M T_Mᵀ)^r)` for ALL `q, d, M ≥ 1, r ≥ 1, ε ≥ 0`! -/
theorem trotter_trace_eq_spatial_moment {q d M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 ≤ ε) (A : Fin d → Matrix (Fin q) (Fin q) ℝ) :
    Matrix.trace ((KEven q r ε (hInt q d A) * KOdd q r hr ε (hInt q d A)) ^ M) =
      Matrix.trace ((spatialT q d M ε A * (spatialT q d M ε A)ᵀ) ^ r) := by
  classical
  let h := hInt q d A
  let Ke := KEven q r ε h
  let Ko := KOdd q r hr ε h
  let T := spatialT q d M ε A
  -- Expand LHS via `trace_pow_eq_sum` + intermediate `y : Fin M → SpinCfg q (2 * r)`!
  rw [trace_pow_eq_sum hM (Ke * Ko)]
  have hLHS1 : ∑ x : Fin M → SpinCfg q (2 * r), ∏ t : Fin M, (Ke * Ko) (x t) (x (nextSite t)) =
      ∑ x : Fin M → SpinCfg q (2 * r), ∑ y : Fin M → SpinCfg q (2 * r),
        ∏ t : Fin M, Ke (x t) (y t) * Ko (y t) (x (nextSite t)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp_rw [Matrix.mul_apply, Fintype.prod_sum]
  rw [hLHS1]
  -- Expand `Ke` and `Ko` into products over `p : Fin r` and channel sums `e, o : Fin r → Fin M → Option (Fin d)`!
  have hKe_exp : ∀ (x y : SpinCfg q (2 * r)),
      Ke x y = ∑ e : Fin r → Option (Fin d),
        ∏ p : Fin r,
          chanMat ε A (e p) (x ⟨2 * p.1, by omega⟩) (y ⟨2 * p.1, by omega⟩) *
          chanMat ε A (e p) (x ⟨2 * p.1 + 1, by omega⟩) (y ⟨2 * p.1 + 1, by omega⟩) := fun x y => by
    dsimp [Ke, KEven, h]
    simp_rw [K2_eq_sum_chanMat hε A, Fintype.prod_sum]
  have hKo_exp : ∀ (y x' : SpinCfg q (2 * r)),
      Ko y x' = ∑ o : Fin r → Option (Fin d),
        ∏ p : Fin r,
          chanMat ε A (o p) (y ⟨2 * p.1 + 1, by omega⟩) (x' ⟨2 * p.1 + 1, by omega⟩) *
          chanMat ε A (o p) (y ⟨(2 * p.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩)
                            (x' ⟨(2 * p.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩) := fun y x' => by
    dsimp [Ko, KOdd, h]
    simp_rw [K2_eq_sum_chanMat hε A, Fintype.prod_sum]
  -- Helper: single-site trace formula for `T u v`!
  have hT_exp : ∀ (u v : Fin M → Option (Fin d)),
      T u v = ∑ s : Fin M → Fin q, ∑ s' : Fin M → Fin q,
        ∏ t : Fin M, chanMat ε A (v t) (s t) (s' t) * chanMat ε A (u t) (s' t) (s (nextSite t)) := by
    intro u v
    dsimp [T, spatialT]
    rw [trace_ofFn_prod_eq_sum hM]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp_rw [Matrix.mul_apply, Fintype.prod_sum]
  -- Expand RHS via `trace_pow_eq_sum` on `T * Tᵀ`!
  rw [trace_pow_eq_sum hr (T * Tᵀ)]
  have hRHS1 : ∑ o : Fin r → (Fin M → Option (Fin d)), ∏ p : Fin r, (T * Tᵀ) (o p) (o (nextSite p)) =
      ∑ o : Fin r → (Fin M → Option (Fin d)), ∑ e : Fin r → (Fin M → Option (Fin d)),
        ∏ p : Fin r, T (o p) (e p) * T (o (nextSite p)) (e p) := by
    refine Finset.sum_congr rfl (fun o _ => ?_)
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum]
  rw [hRHS1]
  -- Swap `o` by cyclic shift (`o' p := o (nextSite p)` so `o p` is on odd bond `(2p-1, 2p)` and `o (nextSite p)` is on `(2p+1, 2p+2)`!)
  -- Wait: in `hKo_exp`, odd bond `p` connects `(2p+1, (2p+2)%(2r))`, which is `(2p+1)` and `(2*(nextSite p))`!
  -- CHECK THAT! `2 * (nextSite p).1 = (2 * p.1 + 2) % (2 * r)`!!
  have h2next : ∀ p : Fin r, (2 * (nextSite p).1 : ℕ) = (2 * p.1 + 2) % (2 * r) := fun p => by
    dsimp [nextSite]
    by_cases hlt : p.1 + 1 < r
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
    · have heq : p.1 + 1 = r := by omega
      rw [heq, Nat.mod_self, show 2 * p.1 + 2 = 2 * r by omega, Nat.mod_self]
  -- Reindex `o` on RHS using the bijection `nextSite : Fin r → Fin r` so that:
  -- `T (o p) (e (nextSite p))` sits at even site `2 * (nextSite p)` and `T (o p) (e p)` sits at odd site `2 * p + 1`!
  -- Wait: on RHS we ALREADY have `∏ p, T (o p) (e p) * T (o (nextSite p)) (e p)`!
  -- Compare with reindexing `e` by `nextSite` on `o`:
  -- `∏ p, T (o p) (e (nextSite p)) * T (o p) (e p)`? Let's check!
  -- `∏ p, T (o (nextSite p)) (e p) = ∏ p, T (o p) (e (prev p))`, OR simply shift `e`? No, shift `o`!
  -- Let `shiftO (o : Fin r → Path) : Fin r → Path := fun p => o (nextSite p)`.
  -- For `o' = shiftO o`, `o' p = o (nextSite p)`, and `∏ p, T (o p) (e p) * T (o (nextSite p)) (e p)`:
  -- Wait: in `∏ p, T (o p) (e p) * T (o (nextSite p)) (e p)`:
  --   Factor 1 (`T (o p) (e p)`): pairs `e p` with `o p`!
  --   Factor 2 (`T (o (nextSite p)) (e p)`): pairs `e p` with `o (nextSite p)`!
  -- Now look at LHS:
  --   Odd site `2p + 1` has `e p` (from `Ke`) and `o p` (from `Ko`) -> `T (o p) (e p)`!!
  --   Even site `2*(nextSite p)` has `e (nextSite p)` (from `Ke`) and `o p` (from `Ko`) -> `T (o p) (e (nextSite p))`!!
  -- Check `∏ p, T (o p) (e (nextSite p)) * T (o p) (e p)` vs RHS `∏ p, T (o p) (e p) * T (o (nextSite p)) (e p)`:
  -- Product over `p` of `T (o p) (e (nextSite p))` EQUALS product over `p` of `T (o (prev p)) (e p)`!
  -- Wait: `prev` on `o`: define `prevR : Fin r ≃ Fin r` as the inverse of `nextSite`!
  have hnext_inj : Function.Injective (nextSite (L := r)) := by
    intro a b h
    have hval : (a.1 + 1) % r = (b.1 + 1) % r := congrArg Fin.val h
    have ha := a.2; have hb := b.2; ext
    by_cases ha1 : a.1 + 1 < r <;> by_cases hb1 : b.1 + 1 < r
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hval; omega
    · have : b.1 + 1 = r := by omega
      rw [Nat.mod_eq_of_lt ha1, this, Nat.mod_self] at hval; omega
    · have : a.1 + 1 = r := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hval; omega
    · omega
  have hnext_bij : Function.Bijective (nextSite (L := r)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hnext_inj, rfl⟩
  let nextEquiv : Fin r ≃ Fin r := Equiv.ofBijective nextSite hnext_bij
  -- Reindex `o` on RHS by `o ↦ fun p => o (nextEquiv.symm p)`!
  -- Wait: even simpler! In `∏ p, T (o p) (e p) * T (o (nextSite p)) (e p)`:
  --   split product: `(∏ p, T (o p) (e p)) * (∏ p, T (o (nextSite p)) (e p))`
  --   In the SECOND product, change variable `p ↦ nextEquiv.symm p`? Wait: that gives `∏ p, T (o p) (e (nextEquiv.symm p))`!
  --   Wait: for `o ↦ o ∘ nextEquiv.symm` on the WHOLE sum, the two factors become:
  --   `T (o (nextEquiv.symm p)) (e p)` and `T (o p) (e p)`!
  --   AND change variable `p ↦ nextEquiv p` in `∏ p, T (o (nextEquiv.symm p)) (e p)` gives `∏ p, T (o p) (e (nextSite p))`!!
  have hRHS_shift :
      (∑ o : Fin r → (Fin M → Option (Fin d)), ∑ e : Fin r → (Fin M → Option (Fin d)),
        ∏ p : Fin r, T (o p) (e p) * T (o (nextSite p)) (e p)) =
      ∑ o : Fin r → (Fin M → Option (Fin d)), ∑ e : Fin r → (Fin M → Option (Fin d)),
        ∏ p : Fin r, T (o p) (e (nextSite p)) * T (o p) (e p) := by
    let rotO : (Fin r → (Fin M → Option (Fin d))) ≃ (Fin r → (Fin M → Option (Fin d))) :=
      Equiv.arrowCongr nextEquiv (Equiv.refl _)
    rw [← Equiv.sum_comp rotO]
    refine Finset.sum_congr rfl (fun o _ => Finset.sum_congr rfl (fun e _ => ?_))
    simp_rw [Finset.prod_mul_distrib]
    have h1 : ∀ p : Fin r, rotO o (nextSite p) = o p := fun p => by
      dsimp [rotO, nextEquiv]
      change o (nextEquiv.symm (nextEquiv p)) = o p
      rw [Equiv.symm_apply_apply]
    have h2 : ∏ p : Fin r, T (rotO o p) (e p) = ∏ p : Fin r, T (o p) (e (nextSite p)) := by
      rw [← Equiv.prod_comp nextEquiv]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      change T (rotO o (nextSite p)) (e (nextSite p)) = T (o p) (e (nextSite p))
      rw [h1 p]
    rw [h2]
    simp_rw [h1]
    try rw [mul_comm]
  rw [hRHS_shift]
  -- Now expand `T` on RHS and equate term-by-term with LHS via the canonical site-time transpose equivalence!
  -- Equivalence splitting `Fin M → SpinCfg q (2 * r)` into `(evenSites, oddSites) : (Fin r → Fin M → Fin q) × (Fin r → Fin M → Fin q)`:
  let splitEO : (Fin M → SpinCfg q (2 * r)) ≃ (Fin r → Fin M → Fin q) × (Fin r → Fin M → Fin q) :=
    { toFun := fun x =>
        (fun p t => x t ⟨2 * (nextSite p).1, by omega⟩,
         fun p t => x t ⟨2 * p.1 + 1, by omega⟩)
      invFun := fun fg t j =>
        if hj : j.1 % 2 = 0 then
          fg.1 (nextEquiv.symm ⟨j.1 / 2, by omega⟩) t
        else
          fg.2 ⟨j.1 / 2, by omega⟩ t
      left_inv := fun x => by
        funext t j
        rcases j with ⟨j, hj⟩
        by_cases hpar : j % 2 = 0
        · simp only [dif_pos hpar]
          congr 1; apply Fin.ext
          have hns : (nextSite (nextEquiv.symm ⟨j / 2, by omega⟩)).1 = j / 2 := by
            have := Equiv.apply_symm_apply nextEquiv (⟨j / 2, by omega⟩ : Fin r)
            exact congrArg Fin.val this
          dsimp; rw [hns]; omega
        · simp only [dif_neg hpar]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · funext p t
          simp only [Nat.mul_mod_right, ↓reduceDIte]
          have hdiv : (⟨2 * (nextSite p).1 / 2, by omega⟩ : Fin r) = nextEquiv p := by
            apply Fin.ext; dsimp [nextEquiv]; exact Nat.mul_div_right _ (by norm_num)
          rw [hdiv, Equiv.symm_apply_apply]
        · funext p t
          have hodd : (2 * p.1 + 1) % 2 ≠ 0 := by omega
          simp only [dif_neg hodd]
          have hdiv : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin r) = p := by apply Fin.ext; dsimp; omega
          rw [hdiv] }
  -- Expand LHS completely over `x, y, e, o`!
  have hLHS_full :
      (∑ x : Fin M → SpinCfg q (2 * r), ∑ y : Fin M → SpinCfg q (2 * r),
        ∏ t : Fin M, Ke (x t) (y t) * Ko (y t) (x (nextSite t))) =
      ∑ o : Fin r → (Fin M → Option (Fin d)), ∑ e : Fin r → (Fin M → Option (Fin d)),
        ∑ x : Fin M → SpinCfg q (2 * r), ∑ y : Fin M → SpinCfg q (2 * r),
          ∏ p : Fin r,
            (∏ t : Fin M,
              chanMat ε A (e (nextSite p) t) (x t ⟨2 * (nextSite p).1, by omega⟩) (y t ⟨2 * (nextSite p).1, by omega⟩) *
              chanMat ε A (o p t) (y t ⟨2 * (nextSite p).1, by omega⟩) (x (nextSite t) ⟨2 * (nextSite p).1, by omega⟩)) *
            (∏ t : Fin M,
              chanMat ε A (e p t) (x t ⟨2 * p.1 + 1, by omega⟩) (y t ⟨2 * p.1 + 1, by omega⟩) *
              chanMat ε A (o p t) (y t ⟨2 * p.1 + 1, by omega⟩) (x (nextSite t) ⟨2 * p.1 + 1, by omega⟩)) := by
    -- First expand `Ke` and `Ko` inside `∏ t`, turning `(Fin M → Fin r → Option)` into `(Fin r → Fin M → Option)`!
    let flip : (Fin M → Fin r → Option (Fin d)) ≃ (Fin r → Fin M → Option (Fin d)) :=
      { toFun := fun f p t => f t p
        invFun := fun f t p => f p t
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hinner : ∀ x y : Fin M → SpinCfg q (2 * r),
        (∏ t : Fin M, Ke (x t) (y t) * Ko (y t) (x (nextSite t))) =
        ∑ o : Fin r → (Fin M → Option (Fin d)), ∑ e : Fin r → (Fin M → Option (Fin d)),
          ∏ p : Fin r,
            (∏ t : Fin M,
              chanMat ε A (e (nextSite p) t) (x t ⟨2 * (nextSite p).1, by omega⟩) (y t ⟨2 * (nextSite p).1, by omega⟩) *
              chanMat ε A (o p t) (y t ⟨2 * (nextSite p).1, by omega⟩) (x (nextSite t) ⟨2 * (nextSite p).1, by omega⟩)) *
            (∏ t : Fin M,
              chanMat ε A (e p t) (x t ⟨2 * p.1 + 1, by omega⟩) (y t ⟨2 * p.1 + 1, by omega⟩) *
              chanMat ε A (o p t) (y t ⟨2 * p.1 + 1, by omega⟩) (x (nextSite t) ⟨2 * p.1 + 1, by omega⟩)) := by
      intro x y
      simp_rw [Finset.prod_mul_distrib, hKe_exp, hKo_exp, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
      rw [← Equiv.sum_comp flip.symm]
      simp_rw [← Equiv.sum_comp flip.symm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun o _ => Finset.sum_congr rfl (fun e _ => ?_))
      dsimp [flip]
      -- Swap `∏ t, ∏ p` to `∏ p, ∏ t` and align site `2 * (nextSite p)`!
      simp_rw [Finset.prod_mul_distrib]
      have hSwap1 : (∏ t : Fin M, ∏ p : Fin r, chanMat ε A (e p t) (x t ⟨2 * p.1, by omega⟩) (y t ⟨2 * p.1, by omega⟩)) =
          ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e (nextSite p) t) (x t ⟨2 * (nextSite p).1, by omega⟩) (y t ⟨2 * (nextSite p).1, by omega⟩) := by
        rw [Finset.prod_comm, ← Equiv.prod_comp nextEquiv]; rfl
      have hSwap2 : (∏ t : Fin M, ∏ p : Fin r, chanMat ε A (e p t) (x t ⟨2 * p.1 + 1, by omega⟩) (y t ⟨2 * p.1 + 1, by omega⟩)) =
          ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e p t) (x t ⟨2 * p.1 + 1, by omega⟩) (y t ⟨2 * p.1 + 1, by omega⟩) :=
        Finset.prod_comm
      have hSwap3 : (∏ t : Fin M, ∏ p : Fin r, chanMat ε A (o p t) (y t ⟨2 * p.1 + 1, by omega⟩) (x (nextSite t) ⟨2 * p.1 + 1, by omega⟩)) =
          ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (o p t) (y t ⟨2 * p.1 + 1, by omega⟩) (x (nextSite t) ⟨2 * p.1 + 1, by omega⟩) :=
        Finset.prod_comm
      have hSwap4 : (∏ t : Fin M, ∏ p : Fin r, chanMat ε A (o p t) (y t ⟨(2 * p.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩)
            (x (nextSite t) ⟨(2 * p.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩)) =
          ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (o p t) (y t ⟨2 * (nextSite p).1, by omega⟩) (x (nextSite t) ⟨2 * (nextSite p).1, by omega⟩) := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl (fun p _ => Finset.prod_congr rfl (fun t _ => ?_))
        have hidx : (⟨(2 * p.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩ : Fin (2 * r)) =
            ⟨2 * (nextSite p).1, by omega⟩ := Fin.ext (h2next p).symm
        rw [hidx]
      rw [hSwap1, hSwap2, hSwap3, hSwap4]
      ring
    simp_rw [hinner]
    calc ∑ x, ∑ y, ∑ o, ∑ e, _
        = ∑ x, ∑ o, ∑ y, ∑ e, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ o, ∑ x, ∑ y, ∑ e, _ := Finset.sum_comm
      _ = ∑ o, ∑ x, ∑ e, ∑ y, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ o, ∑ e, ∑ x, ∑ y, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hLHS_full]
  refine Finset.sum_congr rfl (fun o _ => Finset.sum_congr rfl (fun e _ => ?_))
  -- Apply `splitEO` to both `x` and `y`, then factor via `Fintype.prod_sum`!
  rw [← Equiv.sum_comp splitEO.symm]
  simp_rw [← Equiv.sum_comp splitEO.symm, Fintype.sum_prod_type]
  -- Simplify `(splitEO.symm (f, g)) t (2 * nextSite p)` and `(2 * p + 1)`!
  have hEv : ∀ (f g : Fin r → Fin M → Fin q) (p : Fin r) (t : Fin M),
      splitEO.symm (f, g) t ⟨2 * (nextSite p).1, by omega⟩ = f p t := fun f g p t => by
    have := congrFun (congrFun (congrArg Prod.fst (splitEO.right_inv (f, g))) p) t
    exact this
  have hOd : ∀ (f g : Fin r → Fin M → Fin q) (p : Fin r) (t : Fin M),
      splitEO.symm (f, g) t ⟨2 * p.1 + 1, by omega⟩ = g p t := fun f g p t => by
    have := congrFun (congrFun (congrArg Prod.snd (splitEO.right_inv (f, g))) p) t
    exact this
  simp_rw [hEv, hOd]
  -- Expand LHS outer `∏ p` and RHS `∏ p, T * T` without splitting inner `∏ t`!
  have hRHS_exp :
      (∏ p : Fin r, T (o p) (e (nextSite p)) * T (o p) (e p)) =
      (∑ f : Fin r → Fin M → Fin q, ∑ f' : Fin r → Fin M → Fin q,
          ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e (nextSite p) t) (f p t) (f' p t) *
            chanMat ε A (o p t) (f' p t) (f p (nextSite t))) *
      (∑ g : Fin r → Fin M → Fin q, ∑ g' : Fin r → Fin M → Fin q,
          ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e p t) (g p t) (g' p t) *
            chanMat ε A (o p t) (g' p t) (g p (nextSite t))) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · calc ∏ p : Fin r, T (o p) (e (nextSite p))
          = ∏ p : Fin r, ∑ s : Fin M → Fin q, ∑ s' : Fin M → Fin q,
              ∏ t : Fin M, chanMat ε A (e (nextSite p) t) (s t) (s' t) *
                chanMat ε A (o p t) (s' t) (s (nextSite t)) :=
            Finset.prod_congr rfl (fun p _ => hT_exp _ _)
        _ = ∑ f : Fin r → Fin M → Fin q, ∏ p : Fin r, ∑ s' : Fin M → Fin q,
              ∏ t : Fin M, chanMat ε A (e (nextSite p) t) (f p t) (s' t) *
                chanMat ε A (o p t) (s' t) (f p (nextSite t)) := Fintype.prod_sum _
        _ = ∑ f : Fin r → Fin M → Fin q, ∑ f' : Fin r → Fin M → Fin q,
              ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e (nextSite p) t) (f p t) (f' p t) *
                chanMat ε A (o p t) (f' p t) (f p (nextSite t)) :=
            Finset.sum_congr rfl (fun f _ => Fintype.prod_sum _)
    · calc ∏ p : Fin r, T (o p) (e p)
          = ∏ p : Fin r, ∑ s : Fin M → Fin q, ∑ s' : Fin M → Fin q,
              ∏ t : Fin M, chanMat ε A (e p t) (s t) (s' t) *
                chanMat ε A (o p t) (s' t) (s (nextSite t)) :=
            Finset.prod_congr rfl (fun p _ => hT_exp _ _)
        _ = ∑ g : Fin r → Fin M → Fin q, ∏ p : Fin r, ∑ s' : Fin M → Fin q,
              ∏ t : Fin M, chanMat ε A (e p t) (g p t) (s' t) *
                chanMat ε A (o p t) (s' t) (g p (nextSite t)) := Fintype.prod_sum _
        _ = ∑ g : Fin r → Fin M → Fin q, ∑ g' : Fin r → Fin M → Fin q,
              ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e p t) (g p t) (g' p t) *
                chanMat ε A (o p t) (g' p t) (g p (nextSite t)) :=
            Finset.sum_congr rfl (fun g _ => Fintype.prod_sum _)
  rw [hRHS_exp]
  have hLHS_split :
      (∑ f : Fin r → Fin M → Fin q, ∑ g : Fin r → Fin M → Fin q,
        ∑ f' : Fin r → Fin M → Fin q, ∑ g' : Fin r → Fin M → Fin q,
          ∏ p : Fin r,
            (∏ t : Fin M, chanMat ε A (e (nextSite p) t) (f p t) (f' p t) *
              chanMat ε A (o p t) (f' p t) (f p (nextSite t))) *
            (∏ t : Fin M, chanMat ε A (e p t) (g p t) (g' p t) *
              chanMat ε A (o p t) (g' p t) (g p (nextSite t)))) =
      ∑ f : Fin r → Fin M → Fin q, ∑ g : Fin r → Fin M → Fin q,
        ∑ f' : Fin r → Fin M → Fin q, ∑ g' : Fin r → Fin M → Fin q,
          (∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e (nextSite p) t) (f p t) (f' p t) *
            chanMat ε A (o p t) (f' p t) (f p (nextSite t))) *
          (∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e p t) (g p t) (g' p t) *
            chanMat ε A (o p t) (g' p t) (g p (nextSite t))) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
  rw [hLHS_split]
  -- Reorder the four independent sums `(f, g, f', g')`!
  calc ∑ f : Fin r → Fin M → Fin q, ∑ g : Fin r → Fin M → Fin q,
        ∑ f' : Fin r → Fin M → Fin q, ∑ g' : Fin r → Fin M → Fin q,
          (∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e (nextSite p) t) (f p t) (f' p t) *
            chanMat ε A (o p t) (f' p t) (f p (nextSite t))) *
          (∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e p t) (g p t) (g' p t) *
            chanMat ε A (o p t) (g' p t) (g p (nextSite t)))
      = (∑ f : Fin r → Fin M → Fin q, ∑ f' : Fin r → Fin M → Fin q,
          ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e (nextSite p) t) (f p t) (f' p t) *
            chanMat ε A (o p t) (f' p t) (f p (nextSite t))) *
        (∑ g : Fin r → Fin M → Fin q, ∑ g' : Fin r → Fin M → Fin q,
          ∏ p : Fin r, ∏ t : Fin M, chanMat ε A (e p t) (g p t) (g' p t) *
            chanMat ε A (o p t) (g' p t) (g p (nextSite t))) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_comm]

/-! ## Section 3: Second-Order Trotter Approximation `KEven * KOdd = I - ε H + O(ε²)` -/

/-- General paired-bond Trotter layer `∏_{p : Fin r} K₂(ε)` on a partition `(idx1, idx2)` of `Fin (2 * r)`. -/
def KLayer (q r : ℕ) (idx1 idx2 : Fin r → Fin (2 * r)) (ε : ℝ)
    (h : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ) :
    Matrix (SpinCfg q (2 * r)) (SpinCfg q (2 * r)) ℝ :=
  Matrix.of fun x y =>
    ∏ p : Fin r, K2 ε h (x (idx1 p), x (idx2 p)) (y (idx1 p), y (idx2 p))

/-- General paired-bond Hamiltonian layer `∑_{p : Fin r} bondOpGen (idx1 p) (idx2 p) h`. -/
def HLayer (q r : ℕ) (idx1 idx2 : Fin r → Fin (2 * r))
    (h : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ) :
    Matrix (SpinCfg q (2 * r)) (SpinCfg q (2 * r)) ℝ :=
  ∑ p : Fin r, bondOpGen q (2 * r) (idx1 p) (idx2 p) h

/-- First-order expansion with uniform `O(ε²)` remainder for ANY disjoint-pair layer `KLayer`. -/
lemma KLayer_approx {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (idx1 idx2 : Fin r → Fin (2 * r))
    (hpair_ne : ∀ p, idx1 p ≠ idx2 p)
    (hinj1 : Function.Injective idx1)
    (hinj2 : Function.Injective idx2)
    (hdisj12 : ∀ p p', idx1 p ≠ idx2 p')
    (hcover : ∀ j : Fin (2 * r), (∃ p, j = idx1 p) ∨ (∃ p, j = idx2 p))
    (h : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ) :
    haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      rowNorm (KLayer q r idx1 idx2 ε h - (1 + (-ε) • HLayer q r idx1 idx2 h)) ≤ C * ε ^ 2 := by
  classical
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let hMax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun pq : (Fin q × Fin q) × (Fin q × Fin q) => |h pq.1 pq.2|)
  have hhMax_nn : 0 ≤ hMax :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun pq : (Fin q × Fin q) × (Fin q × Fin q) => |h pq.1 pq.2|)
        (Finset.mem_univ ((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩))))
  have hh_le : ∀ a b, |h a b| ≤ hMax := fun a b =>
    Finset.le_sup' (f := fun pq : (Fin q × Fin q) × (Fin q × Fin q) => |h pq.1 pq.2|) (Finset.mem_univ (a, b))
  let M : ℝ := max 1 hMax
  have hM1 : 1 ≤ M := le_max_left _ _
  let C0 : ℝ := (Fintype.card (SpinCfg q (2 * r)) : ℝ) * ((2 ^ r : ℕ) : ℝ) * M ^ r
  refine ⟨C0, by positivity, fun ε hε0 hε1 => ?_⟩
  rw [rowNorm_le_iff]; intro x
  -- Entrywise bound: `|(KLayer - (1 + (-ε) • HLayer)) x y| ≤ 2^r * M^r * ε²`
  have hentry : ∀ y : SpinCfg q (2 * r),
      |(KLayer q r idx1 idx2 ε h - (1 + (-ε) • HLayer q r idx1 idx2 h)) x y| ≤
        ((2 ^ r : ℕ) : ℝ) * M ^ r * ε ^ 2 := by
    intro y
    let δ : Fin r → ℝ := fun p =>
      if x (idx1 p) = y (idx1 p) ∧ x (idx2 p) = y (idx2 p) then 1 else 0
    let w : Fin r → ℝ := fun p =>
      (-ε) * h (x (idx1 p), x (idx2 p)) (y (idx1 p), y (idx2 p))
    have hK_eq : KLayer q r idx1 idx2 ε h x y =
        ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p) := by
      have hterm : ∀ p : Fin r,
          K2 ε h (x (idx1 p), x (idx2 p)) (y (idx1 p), y (idx2 p)) = w p + δ p := fun p => by
        simp only [K2, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq, w, δ]
        ring
      simp only [KLayer, Matrix.of_apply, hterm, Finset.prod_add]
    have hEmpty : (∏ p ∈ (∅ : Finset (Fin r)), w p) * (∏ p ∈ Finset.univ \ ∅, δ p) =
        (1 : Matrix (SpinCfg q (2 * r)) (SpinCfg q (2 * r)) ℝ) x y := by
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; rw [if_pos rfl]
        exact Finset.prod_eq_one (fun p _ => by simp [δ])
      · rw [if_neg hxy]
        have hex : ∃ j : Fin (2 * r), x j ≠ y j := by
          by_contra hall; push_neg at hall; exact hxy (funext hall)
        rcases hex with ⟨j, hj⟩
        rcases hcover j with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [δ, hj])
        · exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [δ, hj])
    have hSing : ∀ p₀ : Fin r,
        (∏ p ∈ ({p₀} : Finset (Fin r)), w p) * (∏ p ∈ Finset.univ \ {p₀}, δ p) =
        (-ε) * bondOpGen q (2 * r) (idx1 p₀) (idx2 p₀) h x y := by
      intro p₀
      rw [Finset.prod_singleton]
      dsimp [w, bondOpGen]
      by_cases hrest : ∀ j : Fin (2 * r), j ≠ idx1 p₀ → j ≠ idx2 p₀ → x j = y j
      · rw [if_pos hrest]
        have hprod1 : ∏ p ∈ Finset.univ \ {p₀}, δ p = 1 := by
          refine Finset.prod_eq_one (fun p hp => ?_)
          have hpne : p ≠ p₀ := by simpa using hp
          have h1 : x (idx1 p) = y (idx1 p) :=
            hrest (idx1 p) (fun h => hpne (hinj1 h)) (hdisj12 p p₀)
          have h2 : x (idx2 p) = y (idx2 p) :=
            hrest (idx2 p) (Ne.symm (hdisj12 p₀ p)) (fun h => hpne (hinj2 h))
          simp [δ, h1, h2]
        rw [hprod1, mul_one]
      · rw [if_neg hrest, mul_zero]
        push_neg at hrest
        rcases hrest with ⟨j, hj1, hj2, hne⟩
        have hprod0 : ∏ p ∈ Finset.univ \ {p₀}, δ p = 0 := by
          rcases hcover j with ⟨p, rfl⟩ | ⟨p, rfl⟩
          · have hpne : p ≠ p₀ := fun h => hj1 (by rw [h])
            exact Finset.prod_eq_zero (i := p) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, by simp [hpne]⟩)
              (by dsimp [δ]; rw [if_neg (by tauto)])
          · have hpne : p ≠ p₀ := fun h => hj2 (by rw [h])
            exact Finset.prod_eq_zero (i := p) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, by simp [hpne]⟩)
              (by dsimp [δ]; rw [if_neg (by tauto)])
        rw [hprod0, mul_zero]
    -- Partition `powerset` into `card = 0`, `card = 1`, and `2 ≤ card`!
    let P := (Finset.univ : Finset (Fin r)).powerset
    let P0 := P.filter (fun s => s.card = 0)
    let P1 := P.filter (fun s => s.card = 1)
    let P2 := P.filter (fun s => 2 ≤ s.card)
    have hP0 : ∑ s ∈ P0, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p) =
        (1 : Matrix (SpinCfg q (2 * r)) (SpinCfg q (2 * r)) ℝ) x y := by
      have hP0_eq : P0 = {∅} := by
        ext s; simp [P0, P, Finset.card_eq_zero]
      rw [hP0_eq, Finset.sum_singleton, hEmpty]
    have hP1 : ∑ s ∈ P1, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p) =
        ((-ε) • HLayer q r idx1 idx2 h) x y := by
      have hP1_eq : P1 = Finset.univ.image (fun p : Fin r => ({p} : Finset (Fin r))) := by
        ext s
        simp only [P1, P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_image, Finset.mem_univ, Finset.card_eq_one]
        constructor
        · rintro ⟨p, rfl⟩; exact ⟨p, rfl⟩
        · rintro ⟨p, rfl⟩; exact ⟨p, rfl⟩
      rw [hP1_eq, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      simp_rw [hSing]
      dsimp [HLayer]
      rw [Matrix.sum_apply, Finset.mul_sum]
    have hP_split : ∑ s ∈ P, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p) =
        (∑ s ∈ P0, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p)) +
        (∑ s ∈ P1, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p)) +
        (∑ s ∈ P2, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p)) := by
      have hdisj01 : Disjoint P0 P1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
      have hdisj012 : Disjoint (P0 ∪ P1) P2 := by
        rw [Finset.disjoint_left]
        intro s hs h2
        simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter] at hs h2
        rcases hs with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
      have hunion : P0 ∪ P1 ∪ P2 = P := by
        ext s
        simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h0 : s.card = 0
          · exact Or.inl (Or.inl ⟨h, h0⟩)
          · by_cases h1 : s.card = 1
            · exact Or.inl (Or.inr ⟨h, h1⟩)
            · exact Or.inr ⟨h, by omega⟩
      rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have hDiff : (KLayer q r idx1 idx2 ε h - (1 + (-ε) • HLayer q r idx1 idx2 h)) x y =
        ∑ s ∈ P2, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p) := by
      rw [Matrix.sub_apply, Matrix.add_apply, hK_eq, hP_split, hP0, hP1]
      ring
    rw [hDiff]
    calc |∑ s ∈ P2, (∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p)|
        ≤ ∑ s ∈ P2, |(∏ p ∈ s, w p) * (∏ p ∈ Finset.univ \ s, δ p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ P2, M ^ r * ε ^ 2 := by
          refine Finset.sum_le_sum (fun s hs => ?_)
          have hs2 : 2 ≤ s.card := (Finset.mem_filter.mp hs).2
          have hs_le : s.card ≤ r := by
            have := Finset.card_le_univ s; simpa using this
          rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
          have hδ1 : ∏ p ∈ Finset.univ \ s, |δ p| ≤ 1 := by
            have hle : ∀ t : Finset (Fin r), (∀ p ∈ t, 0 ≤ |δ p| ∧ |δ p| ≤ 1) → ∏ p ∈ t, |δ p| ≤ 1 := by
              intro t
              induction t using Finset.induction_on with
              | empty => intro _; simp
              | @insert a t ha ih =>
                intro hpt
                rw [Finset.prod_insert ha]
                have h1 := hpt a (Finset.mem_insert_self a t)
                have h2 := ih (fun p hp => hpt p (Finset.mem_insert_of_mem hp))
                have h3 : 0 ≤ ∏ p ∈ t, |δ p| := Finset.prod_nonneg (fun p _ => abs_nonneg _)
                nlinarith
            exact hle _ (fun p _ => ⟨abs_nonneg _, by dsimp [δ]; split_ifs <;> norm_num⟩)
          have hw_le : ∏ p ∈ s, |w p| ≤ M ^ r * ε ^ 2 := by
            have hterm : ∀ p ∈ s, |w p| ≤ ε * M := fun p _ => by
              dsimp [w]; rw [abs_mul, abs_neg, abs_of_nonneg hε0]
              exact mul_le_mul_of_nonneg_left (le_trans (hh_le _ _) (le_max_right _ _)) hε0
            have hprod : ∏ p ∈ s, |w p| ≤ (ε * M) ^ s.card := by
              have hle : ∀ t : Finset (Fin r), (∀ p ∈ t, |w p| ≤ ε * M) → ∏ p ∈ t, |w p| ≤ (ε * M) ^ t.card := by
                intro t
                induction t using Finset.induction_on with
                | empty => intro _; simp
                | @insert a t ha ih =>
                  intro hpt
                  rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
                  exact mul_le_mul (hpt a (Finset.mem_insert_self a t))
                    (ih (fun p hp => hpt p (Finset.mem_insert_of_mem hp)))
                    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
              exact hle s hterm
            rw [mul_pow] at hprod
            have hεpow : ε ^ s.card ≤ ε ^ 2 := pow_le_pow_of_le_one hε0 hε1 hs2
            have hMpow : M ^ s.card ≤ M ^ r := pow_le_pow_right₀ hM1 hs_le
            have hmul := mul_le_mul hεpow hMpow (by positivity) (by positivity)
            linarith
          calc (∏ p ∈ s, |w p|) * (∏ p ∈ Finset.univ \ s, |δ p|)
              ≤ (∏ p ∈ s, |w p|) * 1 := mul_le_mul_of_nonneg_left hδ1 (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
            _ = ∏ p ∈ s, |w p| := mul_one _
            _ ≤ M ^ r * ε ^ 2 := hw_le
      _ = (P2.card : ℝ) * (M ^ r * ε ^ 2) := by simp
      _ ≤ ((2 ^ r : ℕ) : ℝ) * (M ^ r * ε ^ 2) := by
          have hcard : P2.card ≤ 2 ^ r := by
            calc P2.card ≤ P.card := Finset.card_filter_le _ _
              _ = 2 ^ r := by simp [P]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = ((2 ^ r : ℕ) : ℝ) * M ^ r * ε ^ 2 := by ring
  calc ∑ y : SpinCfg q (2 * r), |(KLayer q r idx1 idx2 ε h - (1 + (-ε) • HLayer q r idx1 idx2 h)) x y|
      ≤ ∑ _y : SpinCfg q (2 * r), ((2 ^ r : ℕ) : ℝ) * M ^ r * ε ^ 2 :=
        Finset.sum_le_sum (fun y _ => hentry y)
    _ = C0 * ε ^ 2 := by simp [C0]; ring

private lemma mul_one_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (ε : ℝ) :
    (1 + (-ε) • A) * (1 + (-ε) • B) - (1 + (-ε) • (A + B)) = (ε ^ 2) • (A * B) := by
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_add]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma trotter_alg_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ke Ko He Ho : Matrix ι ι ℝ) (ε : ℝ) :
    Ke * Ko - (1 + (-ε) • (He + Ho)) =
      (Ke - (1 + (-ε) • He)) * Ko + (1 + (-ε) • He) * (Ko - (1 + (-ε) • Ho)) + (ε ^ 2) • (He * Ho) := by
  rw [sub_mul, mul_sub]
  have hP := mul_one_sub_smul He Ho ε
  ext x y
  have hPxy := congrFun (congrFun hP x) y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hPxy ⊢
  linarith

/-- General second-order product approximation for any two `KLayer` matrices whose Hamiltonians sum to `H`. -/
private lemma trotter_two_layer_approx {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Ke Ko : ℝ → Matrix ι ι ℝ) (He Ho H : Matrix ι ι ℝ)
    (hSum : He + Ho = H)
    (hE : ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → rowNorm (Ke ε - (1 + (-ε) • He)) ≤ Ce * ε ^ 2)
    (hO : ∃ Co : ℝ, 0 ≤ Co ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → rowNorm (Ko ε - (1 + (-ε) • Ho)) ≤ Co * ε ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      rowNorm (Ke ε * Ko ε - (1 + (-ε) • H)) ≤ C * ε ^ 2 := by
  rcases hE with ⟨Ce, hCe_nn, hE_bound⟩
  rcases hO with ⟨Co, hCo_nn, hO_bound⟩
  set nHe : ℝ := rowNorm He
  set nHo : ℝ := rowNorm Ho
  set nHeHo : ℝ := rowNorm (He * Ho)
  have hnHe : 0 ≤ nHe := rowNorm_nonneg He
  have hnHo : 0 ≤ nHo := rowNorm_nonneg Ho
  have hnHeHo : 0 ≤ nHeHo := rowNorm_nonneg (He * Ho)
  let C : ℝ := Ce * (1 + nHo + Co) + (1 + nHe) * Co + nHeHo
  have hC_nn : 0 ≤ C :=
    add_nonneg (add_nonneg (mul_nonneg hCe_nn (by linarith)) (mul_nonneg (by linarith) hCo_nn)) hnHeHo
  refine ⟨C, hC_nn, fun ε hε0 hε1 => ?_⟩
  let Re := Ke ε - (1 + (-ε) • He)
  let Ro := Ko ε - (1 + (-ε) • Ho)
  have hRe_le : rowNorm Re ≤ Ce * ε ^ 2 := hE_bound ε hε0 hε1
  have hRo_le : rowNorm Ro ≤ Co * ε ^ 2 := hO_bound ε hε0 hε1
  have hAlg : Ke ε * Ko ε - (1 + (-ε) • H) =
      Re * Ko ε + (1 + (-ε) • He) * Ro + (ε ^ 2) • (He * Ho) := by
    rw [← hSum]
    exact trotter_alg_split (Ke ε) (Ko ε) He Ho ε
  have hε2 : ε ^ 2 ≤ 1 := by
    have : ε ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hε0 hε1 2
    simpa using this
  have hKo_norm : rowNorm (Ko ε) ≤ 1 + nHo + Co := by
    have h1 : Ko ε = Ro + (1 + (-ε) • Ho) := (sub_add_cancel (Ko ε) (1 + (-ε) • Ho)).symm
    have h2 : rowNorm (Ko ε) ≤ rowNorm Ro + rowNorm (1 + (-ε) • Ho) := by
      rw [h1]; exact rowNorm_add _ _
    have h3 : rowNorm (1 + (-ε) • Ho) ≤ 1 + ε * nHo := by
      have h3a := rowNorm_add (1 : Matrix ι ι ℝ) ((-ε) • Ho)
      rw [rowNorm_one, rowNorm_smul, abs_neg, abs_of_nonneg hε0] at h3a
      exact h3a
    have h4 : Co * ε ^ 2 ≤ Co := mul_le_of_le_one_right hCo_nn hε2
    have h5 : ε * nHo ≤ nHo := mul_le_of_le_one_left hnHo hε1
    linarith
  have hLinE_norm : rowNorm (1 + (-ε) • He) ≤ 1 + nHe := by
    have h3a := rowNorm_add (1 : Matrix ι ι ℝ) ((-ε) • He)
    rw [rowNorm_one, rowNorm_smul, abs_neg, abs_of_nonneg hε0] at h3a
    have h5 : ε * nHe ≤ nHe := mul_le_of_le_one_left hnHe hε1
    linarith
  have hstep1 : rowNorm (Re * Ko ε + (1 + (-ε) • He) * Ro + (ε ^ 2) • (He * Ho)) ≤
      rowNorm (Re * Ko ε) + rowNorm ((1 + (-ε) • He) * Ro) + ε ^ 2 * nHeHo := by
    have ha := rowNorm_add (Re * Ko ε + (1 + (-ε) • He) * Ro) ((ε ^ 2) • (He * Ho))
    have hb := rowNorm_add (Re * Ko ε) ((1 + (-ε) • He) * Ro)
    have hc : rowNorm ((ε ^ 2) • (He * Ho)) = ε ^ 2 * nHeHo := by
      rw [rowNorm_smul, abs_of_nonneg (sq_nonneg ε)]
    linarith
  have hmul1 : rowNorm (Re * Ko ε) ≤ (Ce * ε ^ 2) * (1 + nHo + Co) :=
    le_trans (rowNorm_mul Re (Ko ε))
      (mul_le_mul hRe_le hKo_norm (rowNorm_nonneg _) (mul_nonneg hCe_nn (sq_nonneg ε)))
  have hmul2 : rowNorm ((1 + (-ε) • He) * Ro) ≤ (1 + nHe) * (Co * ε ^ 2) :=
    le_trans (rowNorm_mul (1 + (-ε) • He) Ro)
      (mul_le_mul hLinE_norm hRo_le (rowNorm_nonneg _) (by linarith))
  have hCeq : (Ce * ε ^ 2) * (1 + nHo + Co) + (1 + nHe) * (Co * ε ^ 2) + ε ^ 2 * nHeHo = C * ε ^ 2 := by
    dsimp [C]; ring
  rw [hAlg]
  linarith

/-- **SECOND-ORDER TROTTER APPROXIMATION**:
    `KEven q r ε h * KOdd q r hr ε h = 1 - ε * ringHam + O(ε²)` uniformly for `0 ≤ ε ≤ 1`! -/
lemma trotter_product_approx {q d r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (A : Fin d → Matrix (Fin q) (Fin q) ℝ) :
    haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      rowNorm (KEven q r ε (hInt q d A) * KOdd q r hr ε (hInt q d A) -
        (1 + (-ε) • ringHam q d A (2 * r))) ≤ C * ε ^ 2 := by
  classical
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let h := hInt q d A
  let idxE1 : Fin r → Fin (2 * r) := fun p => ⟨2 * p.1, by omega⟩
  let idxE2 : Fin r → Fin (2 * r) := fun p => ⟨2 * p.1 + 1, by omega⟩
  let idxO1 : Fin r → Fin (2 * r) := fun p => ⟨2 * p.1 + 1, by omega⟩
  let idxO2 : Fin r → Fin (2 * r) := fun p => ⟨(2 * p.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩
  have hE := KLayer_approx hq hr idxE1 idxE2
    (fun p h => by have := congrArg Fin.val h; dsimp [idxE1, idxE2] at this; omega)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [idxE1] at this; omega))
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [idxE2] at this; omega))
    (fun p p' h => by have := congrArg Fin.val h; dsimp [idxE1, idxE2] at this; omega)
    (fun j => by
      by_cases hpar : j.1 % 2 = 0
      · exact Or.inl ⟨⟨j.1 / 2, by omega⟩, Fin.ext (by dsimp [idxE1]; omega)⟩
      · exact Or.inr ⟨⟨j.1 / 2, by omega⟩, Fin.ext (by dsimp [idxE2]; omega)⟩)
    h
  have hO := KLayer_approx hq hr idxO1 idxO2
    (fun p h => by
      have := congrArg Fin.val h; dsimp [idxO1, idxO2] at this
      by_cases hlt : 2 * p.1 + 2 < 2 * r
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have heq : 2 * p.1 + 2 = 2 * r := by omega
        rw [heq, Nat.mod_self] at this; omega)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [idxO1] at this; omega))
    (fun a b h => by
      have hval := congrArg Fin.val h; dsimp [idxO2] at hval
      ext
      by_cases ha : 2 * a.1 + 2 < 2 * r <;> by_cases hb : 2 * b.1 + 2 < 2 * r
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
      · have : 2 * b.1 + 2 = 2 * r := by omega
        rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at hval; omega
      · have : 2 * a.1 + 2 = 2 * r := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
      · omega)
    (fun p p' h => by
      have hval := congrArg Fin.val h; dsimp [idxO1, idxO2] at hval
      by_cases hp' : 2 * p'.1 + 2 < 2 * r
      · rw [Nat.mod_eq_of_lt hp'] at hval; omega
      · have : 2 * p'.1 + 2 = 2 * r := by omega
        rw [this, Nat.mod_self] at hval; omega)
    (fun j => by
      by_cases hpar : j.1 % 2 = 0
      · by_cases hj0 : j.1 = 0
        · refine Or.inr ⟨⟨r - 1, by omega⟩, Fin.ext ?_⟩
          dsimp [idxO2]; rw [show 2 * (r - 1) + 2 = 2 * r by omega, Nat.mod_self]; exact hj0
        · refine Or.inr ⟨⟨j.1 / 2 - 1, by omega⟩, Fin.ext ?_⟩
          dsimp [idxO2]
          have hlt : 2 * (j.1 / 2 - 1) + 2 < 2 * r := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
      · exact Or.inl ⟨⟨j.1 / 2, by omega⟩, Fin.ext (by dsimp [idxO1]; omega)⟩)
    h
  have hSum_eq : HLayer q r idxE1 idxE2 h + HLayer q r idxO1 idxO2 h = ringHam q d A (2 * r) := by
    dsimp [HLayer, ringHam, h]
    have hsplit : (Finset.univ : Finset (Fin (2 * r))) =
        (Finset.univ.image idxE1) ∪ (Finset.univ.image idxO1) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases hpar : j.1 % 2 = 0
      · exact Or.inl ⟨⟨j.1 / 2, by omega⟩, Fin.ext (by dsimp [idxE1]; omega)⟩
      · exact Or.inr ⟨⟨j.1 / 2, by omega⟩, Fin.ext (by dsimp [idxO1]; omega)⟩
    have hdisj : Disjoint (Finset.univ.image idxE1) (Finset.univ.image idxO1) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨b, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp [idxE1, idxO1] at this; omega
    have hinjE : Function.Injective idxE1 :=
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [idxE1] at this; omega)
    have hinjO : Function.Injective idxO1 :=
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [idxO1] at this; omega)
    conv_rhs => rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => hinjE h), Finset.sum_image (fun a _ b _ h => hinjO h)]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hnx : nextSite (idxE1 p) = idxE2 p := by
      ext; dsimp [nextSite, idxE1, idxE2]; exact Nat.mod_eq_of_lt (by omega)
    rw [hnx]
  have hKe_eq : (fun ε => KEven q r ε h) = (fun ε => KLayer q r idxE1 idxE2 ε h) := by
    funext ε; ext x y; rfl
  have hKo_eq : (fun ε => KOdd q r hr ε h) = (fun ε => KLayer q r idxO1 idxO2 ε h) := by
    funext ε; ext x y; rfl
  have hres := trotter_two_layer_approx
    (fun ε => KLayer q r idxE1 idxE2 ε h) (fun ε => KLayer q r idxO1 idxO2 ε h)
    (HLayer q r idxE1 idxE2 h) (HLayer q r idxO1 idxO2 h) (ringHam q d A (2 * r))
    hSum_eq hE hO
  rcases hres with ⟨C, hC_nn, hC⟩
  refine ⟨C, hC_nn, fun ε h0 h1 => ?_⟩
  have h1' : KEven q r ε h = KLayer q r idxE1 idxE2 ε h := congrFun hKe_eq ε
  have h2' : KOdd q r hr ε h = KLayer q r idxO1 idxO2 ε h := congrFun hKo_eq ε
  change rowNorm (KEven q r ε h * KOdd q r hr ε h - (1 + (-ε) • ringHam q d A (2 * r))) ≤ C * ε ^ 2
  rw [h1', h2']
  exact hC ε h0 h1

/-! ## Section 4: Unconditional `SpatialTransferFamily` for ALL Real-Factorizable Spin Chains -/

/-- Elementary `ℓ^p` norm monotonicity: for `a i ≥ 0` and `p ≥ 1`, `∑ a_i^p ≤ (∑ a_i)^p`. -/
lemma sum_rpow_le_rpow_sum {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {p : ℝ} (hp : 1 ≤ p) :
    ∑ i : ι, (a i) ^ p ≤ (∑ i : ι, a i) ^ p := by
  by_cases hS0 : ∑ i : ι, a i = 0
  · have hall0 : ∀ i : ι, a i = 0 := fun i =>
      le_antisymm (le_trans (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)) (le_of_eq hS0)) (ha i)
    have hp0 : p ≠ 0 := by linarith
    simp [hall0, hS0, Real.zero_rpow hp0]
  · have hS_pos : 0 < ∑ i : ι, a i :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => ha i)) (Ne.symm hS0)
    have hdiv : ∑ i : ι, (a i / ∑ j : ι, a j) ^ p ≤ 1 := by
      calc ∑ i : ι, (a i / ∑ j : ι, a j) ^ p
          ≤ ∑ i : ι, (a i / ∑ j : ι, a j) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hw0 : 0 ≤ a i / ∑ j : ι, a j := div_nonneg (ha i) (le_of_lt hS_pos)
            have hw1 : a i / ∑ j : ι, a j ≤ 1 := by
              rw [div_le_one hS_pos]
              exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
            exact Real.rpow_le_self_of_le_one hw0 hw1 hp
        _ = (∑ i : ι, a i) / (∑ j : ι, a j) := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self (ne_of_gt hS_pos)
    have hSp_pos : 0 < (∑ i : ι, a i) ^ p := Real.rpow_pos_of_pos hS_pos p
    have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hSp_pos)
    rw [Finset.sum_mul, one_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.div_rpow (ha i) (le_of_lt hS_pos), div_mul_cancel₀ _ (ne_of_gt hSp_pos)]

/-- Every finite real matrix `T * Tᵀ` is Hermitian, PSD (`μ_i ≥ 0`), and `Tr((T * Tᵀ)^r) = ∑ μ_i^r`. -/
lemma TmulTt_trace_pow_eq_sum_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∀ r : ℕ, Matrix.trace ((T * Tᵀ) ^ r) = ∑ i : ι, (μ i) ^ r := by
  have hH : (T * Tᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
  refine ⟨hH.eigenvalues, ?_, ?_⟩
  · intro i
    let v : ι → ℝ := hH.eigenvectorBasis i
    have hv_norm : ∑ x : ι, v x ^ 2 = 1 := by
      have h1 : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hH.eigenvectorBasis i‖ ^ 2 = ∑ x : ι, (v x) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [v, Real.norm_eq_abs, sq_abs]
      linarith [show ‖hH.eigenvectorBasis i‖ ^ 2 = 1 by rw [h1]; norm_num]
    have heig : (T * Tᵀ) *ᵥ v = hH.eigenvalues i • v := by
      simpa [v] using hH.mulVec_eigenvectorBasis i
    have hdot : ∑ x : ι, v x * ((T * Tᵀ) *ᵥ v) x = hH.eigenvalues i := by
      rw [heig]
      simp_rw [Pi.smul_apply, smul_eq_mul]
      calc ∑ x : ι, v x * (hH.eigenvalues i * v x)
          = hH.eigenvalues i * ∑ x : ι, v x ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
        _ = hH.eigenvalues i := by rw [hv_norm, mul_one]
    have hsq : ∑ x : ι, v x * ((T * Tᵀ) *ᵥ v) x = ∑ y : ι, (∑ x : ι, v x * T x y) ^ 2 := by
      simp_rw [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ x : ι, v x * ∑ z : ι, (∑ y : ι, T x y * T z y) * v z
          = ∑ x : ι, ∑ z : ι, ∑ y : ι, (v x * T x y) * (v z * T z y) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun y _ => by ring)
        _ = ∑ y : ι, ∑ x : ι, ∑ z : ι, (v x * T x y) * (v z * T z y) := by
            calc ∑ x, ∑ z, ∑ y, (v x * T x y) * (v z * T z y)
                = ∑ x, ∑ y, ∑ z, (v x * T x y) * (v z * T z y) :=
                  Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
              _ = ∑ y, ∑ x, ∑ z, (v x * T x y) * (v z * T z y) := Finset.sum_comm
        _ = ∑ y : ι, (∑ x : ι, v x * T x y) ^ 2 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [← hdot, hsq]
    exact Finset.sum_nonneg (fun y _ => sq_nonneg _)
  · intro r
    let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
    have hUU : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hUtU : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hSpec : T * Tᵀ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      have h := hH.spectral_theorem
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
             Function.comp_def] using h
    conv_lhs => rw [hSpec]
    rw [conj_pow_eq U _ hUU hUtU r, Matrix.diagonal_pow]
    have htr : Matrix.trace (U * Matrix.diagonal (hH.eigenvalues ^ r) * Uᵀ) =
        Matrix.trace (Uᵀ * U * Matrix.diagonal (hH.eigenvalues ^ r)) := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rw [htr, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    simp [Pi.pow_apply]

/-- **HEADLINE THEOREM (UNCONDITIONAL FINITE-DIM TROTTER SPATIAL TRANSFER FOR ALL REAL-FACTORIZABLE SPIN CHAINS)**:
    Constructs a certified `SpatialTransferFamily` for EVERY real-factorizable nearest-neighbor spin
    chain `-h = ∑_{α : Fin d} A_α ⊗ A_α` (`A_α ∈ M_q(ℝ)`) and ANY energy shift `shift : ℝ`! -/
noncomputable def realFactorizableSpatialTransferFamily
    (q d : ℕ) (hq : 1 ≤ q) (A : Fin d → Matrix (Fin q) (Fin q) ℝ)
    (hSym : (hInt q d A)ᵀ = hInt q d A) (shift : ℝ) : SpatialTransferFamily := by
  classical
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let E_fn : ∀ L : ℕ, SpinCfg q L → ℝ := fun L => (ringHam_isHermitian hSym L).eigenvalues
  let Z0 : ℕ → ℝ → ℝ := fun L b => ∑ k : SpinCfg q L, Real.exp (-b * E_fn L k)
  let Zs : ℕ → ℝ → ℝ := fun L b => ∑ k : SpinCfg q L, Real.exp (-b * (E_fn L k + shift * (L : ℝ)))
  have hZs_eq : ∀ L b, Zs L b = Real.exp (-b * shift * (L : ℝ)) * Z0 L b := fun L b => by
    dsimp [Zs, Z0]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Real.exp_add]; congr 1; ring
  have hZ0_pos : ∀ L b, 0 < Z0 L b := fun L b =>
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  -- Trotter convergence for every even `L = 2 * r` (`r ≥ 1`) and `b > 0`!
  have hTrot : ∀ (r : ℕ) (hr : 1 ≤ r) {b : ℝ}, 0 < b →
      Filter.Tendsto
        (fun M : ℕ => Matrix.trace ((KEven q r (b / (M : ℝ)) (hInt q d A) *
          KOdd q r hr (b / (M : ℝ)) (hInt q d A)) ^ M))
        Filter.atTop (nhds (Z0 (2 * r) b)) := by
    intro r hr b hb
    obtain ⟨C, hC_nn, hC_approx⟩ := trotter_product_approx hq hr A
    refine hermitian_trotter_trace_tendsto (ringHam q d A (2 * r)) (ringHam_isHermitian hSym (2 * r)) hb
      (fun M => KEven q r (b / (M : ℝ)) (hInt q d A) * KOdd q r hr (b / (M : ℝ)) (hInt q d A)) ?_
    refine ⟨C, hC_nn, fun M hM hbM1 => ?_⟩
    exact hC_approx (b / (M : ℝ)) (by positivity) hbM1
  -- Key spatial-moment bounds for `Z0` via passing `M → ∞`!
  have hZ0_S_bounds : ∀ (r : ℕ) (hr : 1 ≤ r) {b : ℝ}, 0 < b →
      0 < Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2 ∧ Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2 ≤ 1 := by
    intro r hr b hb
    refine ⟨div_pos (hZ0_pos _ _) (sq_pos_of_pos (hZ0_pos _ _)), ?_⟩
    have ht1 := hTrot r hr hb
    have ht2 : Filter.Tendsto
        (fun M : ℕ => Matrix.trace ((KEven q (2 * r) (b / (M : ℝ)) (hInt q d A) *
          KOdd q (2 * r) (by omega) (b / (M : ℝ)) (hInt q d A)) ^ M))
        Filter.atTop (nhds (Z0 (4 * r) b)) := by
      have h := hTrot (2 * r) (by omega) hb
      have hZ : Z0 (2 * (2 * r)) b = Z0 (4 * r) b := by congr 1; ring
      rwa [hZ] at h
    -- Prove `Z_M(2r) ≤ Z_M(r)^2` for EVERY `M ≥ 1`!
    have hev : ∀ᶠ M : ℕ in Filter.atTop,
        Matrix.trace ((KEven q (2 * r) (b / (M : ℝ)) (hInt q d A) *
          KOdd q (2 * r) (by omega) (b / (M : ℝ)) (hInt q d A)) ^ M) ≤
        (Matrix.trace ((KEven q r (b / (M : ℝ)) (hInt q d A) *
          KOdd q r hr (b / (M : ℝ)) (hInt q d A)) ^ M)) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      rw [trotter_trace_eq_spatial_moment hM (by omega) (by positivity),
          trotter_trace_eq_spatial_moment hM hr (by positivity)]
      obtain ⟨μ, hμ_nn, hμ_tr⟩ := TmulTt_trace_pow_eq_sum_nonneg (spatialT q d M (b / (M : ℝ)) A)
      rw [hμ_tr (2 * r), hμ_tr r]
      have h2 : ∑ i, (μ i) ^ (2 * r) = ∑ i, ((μ i) ^ r) ^ (2 : ℝ) :=
        Finset.sum_congr rfl (fun i _ => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm])
      have hsq : (∑ i, (μ i) ^ r) ^ 2 = (∑ i, (μ i) ^ r) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2, hsq]
      exact sum_rpow_le_rpow_sum (fun i => pow_nonneg (hμ_nn i) r) (by norm_num)
    have hle : Z0 (4 * r) b ≤ (Z0 (2 * r) b) ^ 2 :=
      le_of_tendsto_of_tendsto ht2 (ht1.pow 2) hev
    exact (div_le_one (sq_pos_of_pos (hZ0_pos _ _))).mpr hle
  have hZ0_S_square : ∀ (r : ℕ) (hr : 1 ≤ r) {b : ℝ}, 0 < b →
      1 - Z0 (8 * r) b / (Z0 (4 * r) b) ^ 2 ≤ purityMap (1 - Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2) := by
    intro r hr b hb
    have ht1 := hTrot r hr hb
    have ht2 : Filter.Tendsto
        (fun M : ℕ => Matrix.trace ((KEven q (2 * r) (b / (M : ℝ)) (hInt q d A) *
          KOdd q (2 * r) (by omega) (b / (M : ℝ)) (hInt q d A)) ^ M))
        Filter.atTop (nhds (Z0 (4 * r) b)) := by
      have h := hTrot (2 * r) (by omega) hb
      have hZ : Z0 (2 * (2 * r)) b = Z0 (4 * r) b := by congr 1; ring
      rwa [hZ] at h
    have ht4 : Filter.Tendsto
        (fun M : ℕ => Matrix.trace ((KEven q (4 * r) (b / (M : ℝ)) (hInt q d A) *
          KOdd q (4 * r) (by omega) (b / (M : ℝ)) (hInt q d A)) ^ M))
        Filter.atTop (nhds (Z0 (8 * r) b)) := by
      have h := hTrot (4 * r) (by omega) hb
      have hZ : Z0 (2 * (4 * r)) b = Z0 (8 * r) b := by congr 1; ring
      rwa [hZ] at h
    let ZM : ℕ → ℕ → ℝ := fun s M =>
      if hs : 1 ≤ s then
        Matrix.trace ((KEven q s (b / (M : ℝ)) (hInt q d A) *
          KOdd q s hs (b / (M : ℝ)) (hInt q d A)) ^ M)
      else 0
    have hZMr : Filter.Tendsto (ZM r) Filter.atTop (nhds (Z0 (2 * r) b)) := by
      simpa [ZM, hr] using ht1
    have hZM2r : Filter.Tendsto (ZM (2 * r)) Filter.atTop (nhds (Z0 (4 * r) b)) := by
      simpa [ZM, show 1 ≤ 2 * r by omega] using ht2
    have hZM4r : Filter.Tendsto (ZM (4 * r)) Filter.atTop (nhds (Z0 (8 * r) b)) := by
      simpa [ZM, show 1 ≤ 4 * r by omega] using ht4
    have hSM1 : Filter.Tendsto (fun M => ZM (2 * r) M / (ZM r M) ^ 2) Filter.atTop
        (nhds (Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2)) :=
      hZM2r.div (hZMr.pow 2) (ne_of_gt (sq_pos_of_pos (hZ0_pos _ _)))
    have hSM2 : Filter.Tendsto (fun M => ZM (4 * r) M / (ZM (2 * r) M) ^ 2) Filter.atTop
        (nhds (Z0 (8 * r) b / (Z0 (4 * r) b) ^ 2)) :=
      hZM4r.div (hZM2r.pow 2) (ne_of_gt (sq_pos_of_pos (hZ0_pos _ _)))
    have hLHS_t : Filter.Tendsto (fun M => 1 - ZM (4 * r) M / (ZM (2 * r) M) ^ 2) Filter.atTop
        (nhds (1 - Z0 (8 * r) b / (Z0 (4 * r) b) ^ 2)) :=
      tendsto_const_nhds.sub hSM2
    have hS_pos : 0 < Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2 := (hZ0_S_bounds r hr hb).1
    have hRHS_t : Filter.Tendsto (fun M => purityMap (1 - ZM (2 * r) M / (ZM r M) ^ 2)) Filter.atTop
        (nhds (purityMap (1 - Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2))) := by
      dsimp [purityMap]
      have h1m : Filter.Tendsto (fun M => 1 - ZM (2 * r) M / (ZM r M) ^ 2) Filter.atTop
          (nhds (1 - Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2)) := tendsto_const_nhds.sub hSM1
      refine (h1m.pow 2).div (tendsto_const_nhds.mul ((tendsto_const_nhds.sub h1m).pow 2)) ?_
      have hne : 1 - (1 - Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2) ≠ 0 := by linarith
      positivity
    have hev_pos1 : ∀ᶠ M : ℕ in Filter.atTop, 0 < ZM r M :=
      hZMr.eventually (Ioi_mem_nhds (hZ0_pos _ _))
    have hev_pos2 : ∀ᶠ M : ℕ in Filter.atTop, 0 < ZM (2 * r) M :=
      hZM2r.eventually (Ioi_mem_nhds (hZ0_pos _ _))
    have hev_ineq : ∀ᶠ M : ℕ in Filter.atTop,
        1 - ZM (4 * r) M / (ZM (2 * r) M) ^ 2 ≤ purityMap (1 - ZM (2 * r) M / (ZM r M) ^ 2) := by
      filter_upwards [Filter.eventually_ge_atTop 1, hev_pos1, hev_pos2] with M hM hp1 hp2
      have h1 : ZM r M = Matrix.trace ((spatialT q d M (b / (M : ℝ)) A *
          (spatialT q d M (b / (M : ℝ)) A)ᵀ) ^ r) := by
        dsimp [ZM]; rw [dif_pos hr, trotter_trace_eq_spatial_moment hM hr (by positivity)]
      have h2 : ZM (2 * r) M = Matrix.trace ((spatialT q d M (b / (M : ℝ)) A *
          (spatialT q d M (b / (M : ℝ)) A)ᵀ) ^ (2 * r)) := by
        dsimp [ZM]; rw [dif_pos (by omega), trotter_trace_eq_spatial_moment hM (by omega) (by positivity)]
      have h4 : ZM (4 * r) M = Matrix.trace ((spatialT q d M (b / (M : ℝ)) A *
          (spatialT q d M (b / (M : ℝ)) A)ᵀ) ^ (4 * r)) := by
        dsimp [ZM]; rw [dif_pos (by omega), trotter_trace_eq_spatial_moment hM (by omega) (by positivity)]
      obtain ⟨μ, hμ_nn, hμ_tr⟩ := TmulTt_trace_pow_eq_sum_nonneg (spatialT q d M (b / (M : ℝ)) A)
      rw [hμ_tr] at h1 h2 h4
      let w := fun i => (μ i) ^ r / ZM r M
      have hw_nn : ∀ i, 0 ≤ w i := fun i => div_nonneg (pow_nonneg (hμ_nn i) r) (le_of_lt hp1)
      have hw_sum : ∑ i, w i = 1 := by
        dsimp [w]; rw [← Finset.sum_div, ← h1, div_self (ne_of_gt hp1)]
      have hsq := (finite_purity_squaring hw_nn hw_sum).2.2
      have hP_eq : ∑ i, w i ^ 2 = ZM (2 * r) M / (ZM r M) ^ 2 := by
        rw [h2, Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [w, div_pow, ← pow_mul, mul_comm]
      have hP'_eq : (∑ i, w i ^ 4) / (∑ i, w i ^ 2) ^ 2 = ZM (4 * r) M / (ZM (2 * r) M) ^ 2 := by
        rw [hP_eq]
        have h4w : ∑ i, w i ^ 4 = ZM (4 * r) M / (ZM r M) ^ 4 := by
          dsimp [w]; rw [h4, Finset.sum_div]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [div_pow, ← pow_mul, mul_comm]
        rw [h4w, div_pow, ← pow_mul]
        have hne1 : ZM r M ≠ 0 := ne_of_gt hp1
        have hne2 : ZM (2 * r) M ≠ 0 := ne_of_gt hp2
        field_simp [hne1, hne2]
      rw [hP'_eq, hP_eq] at hsq
      exact hsq
    exact le_of_tendsto_of_tendsto hLHS_t hRHS_t hev_ineq
  -- Interpolation inequality `Z0 (2 * r2) b ≤ (Z0 (2 * r1) b) ^ (r2 / r1)` for `1 ≤ r1 ≤ r2`!
  have hZ0_rpow : ∀ (r1 r2 : ℕ) (hr1 : 1 ≤ r1) (hle : r1 ≤ r2) {b : ℝ}, 0 < b →
      Z0 (2 * r2) b ≤ (Z0 (2 * r1) b) ^ ((r2 : ℝ) / (r1 : ℝ)) := by
    intro r1 r2 hr1 hle b hb
    have ht1 := hTrot r1 hr1 hb
    have ht2 := hTrot r2 (by omega) hb
    have hr1_pos : (0 : ℝ) < (r1 : ℝ) := by positivity
    have hp_ge1 : 1 ≤ (r2 : ℝ) / (r1 : ℝ) := (one_le_div hr1_pos).mpr (by exact_mod_cast hle)
    have hRHS_t : Filter.Tendsto
        (fun M : ℕ => (Matrix.trace ((KEven q r1 (b / (M : ℝ)) (hInt q d A) *
          KOdd q r1 hr1 (b / (M : ℝ)) (hInt q d A)) ^ M)) ^ ((r2 : ℝ) / (r1 : ℝ)))
        Filter.atTop (nhds ((Z0 (2 * r1) b) ^ ((r2 : ℝ) / (r1 : ℝ)))) :=
      ht1.rpow_const (Or.inl (ne_of_gt (hZ0_pos _ _)))
    have hev : ∀ᶠ M : ℕ in Filter.atTop,
        Matrix.trace ((KEven q r2 (b / (M : ℝ)) (hInt q d A) *
          KOdd q r2 (by omega) (b / (M : ℝ)) (hInt q d A)) ^ M) ≤
        (Matrix.trace ((KEven q r1 (b / (M : ℝ)) (hInt q d A) *
          KOdd q r1 hr1 (b / (M : ℝ)) (hInt q d A)) ^ M)) ^ ((r2 : ℝ) / (r1 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      rw [trotter_trace_eq_spatial_moment hM (by omega) (by positivity),
          trotter_trace_eq_spatial_moment hM hr1 (by positivity)]
      obtain ⟨μ, hμ_nn, hμ_tr⟩ := TmulTt_trace_pow_eq_sum_nonneg (spatialT q d M (b / (M : ℝ)) A)
      rw [hμ_tr r2, hμ_tr r1]
      have hlhs : ∑ i, (μ i) ^ r2 = ∑ i, ((μ i) ^ r1) ^ ((r2 : ℝ) / (r1 : ℝ)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Real.rpow_natCast (μ i) r1, ← Real.rpow_mul (hμ_nn i), mul_div_cancel₀ _ (ne_of_gt hr1_pos),
            Real.rpow_natCast]
      rw [hlhs]
      exact sum_rpow_le_rpow_sum (fun i => pow_nonneg (hμ_nn i) r1) hp_ge1
    exact le_of_tendsto_of_tendsto ht2 hRHS_t hev
  -- Package into `SpatialTransferFamily` (canceling `Real.exp (-b * shift * L)` cleanly)!
  refine
    { dim := fun L => SpinCfg q L
      instFintype := fun L => inferInstance
      instNonempty := fun L => inferInstance
      E := E_fn
      shift := shift
      Z := Zs
      S := fun n b => Zs (2 * n) b / (Zs n b) ^ 2
      T := fun n b => Zs n (2 * b) / (Zs n b) ^ 2
      hZ_def := fun _ _ => rfl
      hS_def := fun _ _ => rfl
      hT_def := fun _ _ => rfl
      hS_bounds := ?_
      hS_square := ?_
      hZ_interp_upper := ?_
      hZ_interp_lower := ?_ }
  · intro n b hn hne hb
    rcases hne with ⟨r, hr_eq⟩
    have hr1 : 1 ≤ r := by omega
    have hn_eq : n = 2 * r := by omega
    have h2n_eq : 2 * n = 4 * r := by omega
    have hS_eq : Zs (2 * n) b / (Zs n b) ^ 2 = Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2 := by
      rw [hZs_eq, hZs_eq, h2n_eq, hn_eq, mul_pow, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (-b * shift * ((2 * r : ℕ) : ℝ)) = -b * shift * ((4 * r : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
    rw [hS_eq]
    exact hZ0_S_bounds r hr1 hb
  · intro n b hn hne hb
    rcases hne with ⟨r, hr_eq⟩
    have hr1 : 1 ≤ r := by omega
    have hn_eq : n = 2 * r := by omega
    have h2n_eq : 2 * n = 4 * r := by omega
    have h4n_eq : 2 * (2 * n) = 8 * r := by omega
    have hS1 : Zs (2 * n) b / (Zs n b) ^ 2 = Z0 (4 * r) b / (Z0 (2 * r) b) ^ 2 := by
      rw [hZs_eq, hZs_eq, h2n_eq, hn_eq, mul_pow, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (-b * shift * ((2 * r : ℕ) : ℝ)) = -b * shift * ((4 * r : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
    have hS2 : Zs (2 * (2 * n)) b / (Zs (2 * n) b) ^ 2 = Z0 (8 * r) b / (Z0 (4 * r) b) ^ 2 := by
      rw [hZs_eq, hZs_eq, h4n_eq, h2n_eq, mul_pow, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (-b * shift * ((4 * r : ℕ) : ℝ)) = -b * shift * ((8 * r : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
    rw [hS1, hS2]
    exact hZ0_S_square r hr1 hb
  · intro n L b hn hne hLe hLn _hL2n hb
    rcases hne with ⟨r1, hr1_eq⟩; rcases hLe with ⟨r2, hr2_eq⟩
    have hn_eq : n = 2 * r1 := by omega
    have hL_eq : L = 2 * r2 := by omega
    have hr1_pos : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (by omega : 0 < r1)
    have hratio : (L : ℝ) / (n : ℝ) = (r2 : ℝ) / (r1 : ℝ) := by
      rw [hL_eq, hn_eq]; push_cast
      field_simp [ne_of_gt hr1_pos]
    rw [hZs_eq, hZs_eq, hratio, Real.mul_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt (hZ0_pos _ _)),
        ← Real.exp_mul]
    have hexp : (-b * shift * (n : ℝ)) * ((r2 : ℝ) / (r1 : ℝ)) = -b * shift * (L : ℝ) := by
      rw [hL_eq, hn_eq]; push_cast
      field_simp [ne_of_gt hr1_pos]
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    rw [hL_eq, hn_eq]
    exact hZ0_rpow r1 r2 (by omega) (by omega) hb
  · intro n L b hn hne hLe hLn hL2n hb
    rcases hne with ⟨r1, hr1_eq⟩; rcases hLe with ⟨r2, hr2_eq⟩
    have hn_eq : n = 2 * r1 := by omega
    have h2n_eq : 2 * n = 2 * (2 * r1) := by omega
    have hL_eq : L = 2 * r2 := by omega
    have hr1_pos : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (by omega : 0 < r1)
    have hr2_pos : (0 : ℝ) < (r2 : ℝ) := by exact_mod_cast (by omega : 0 < r2)
    have h2r1_pos : (0 : ℝ) < ((2 * r1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r1)
    have hratio : (L : ℝ) / ((2 * n : ℕ) : ℝ) = (r2 : ℝ) / ((2 * r1 : ℕ) : ℝ) := by
      rw [hL_eq, h2n_eq]; push_cast
      field_simp [ne_of_gt hr1_pos]
    rw [hZs_eq, hZs_eq, hratio, Real.mul_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt (hZ0_pos _ _)),
        ← Real.exp_mul]
    have hexp : (-(2 * b) * shift * ((2 * n : ℕ) : ℝ)) * ((r2 : ℝ) / ((2 * r1 : ℕ) : ℝ)) =
        -(2 * b) * shift * (L : ℝ) := by
      rw [hL_eq, h2n_eq]; push_cast
      field_simp [ne_of_gt hr1_pos]
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    rw [hL_eq, h2n_eq]
    -- Apply `hZ0_rpow r2 (2 * r1)` at `2 * b` and raise both sides to `r2 / (2 * r1) > 0`!
    have hbase := hZ0_rpow r2 (2 * r1) (by omega) (by omega) (by positivity : 0 < 2 * b)
    have hpow := Real.rpow_le_rpow (le_of_lt (hZ0_pos _ _)) hbase (div_nonneg (le_of_lt hr2_pos) (le_of_lt h2r1_pos))
    rw [← Real.rpow_mul (le_of_lt (hZ0_pos _ _))] at hpow
    have hmul : (((2 * r1 : ℕ) : ℝ) / (r2 : ℝ)) * ((r2 : ℝ) / ((2 * r1 : ℕ) : ℝ)) = 1 := by
      field_simp [ne_of_gt hr2_pos, ne_of_gt h2r1_pos]
    rw [hmul, Real.rpow_one] at hpow
    exact hpow

/-- **EXACT PERIODIC SPIN-1 HEISENBERG SPATIAL TRANSFER FAMILY**:
    Instantiates `realFactorizableSpatialTransferFamily` at `q = 3, d = 3, A = Gmat` (`-h = ∑ G_α ⊗ G_α`),
    identifying `ringHam 3 3 Gmat L = heisenbergHam L` identically! -/
lemma hInt_Gmat_eq_h2Bond : hInt 3 3 Gmat = h2Bond := by
  ext ⟨a, b⟩ ⟨c, d⟩
  dsimp [hInt]
  exact (h2Bond_eq_neg_sum_G a b c d).symm

lemma ringHam_Gmat_eq_heisenbergHam (L : ℕ) : ringHam 3 3 Gmat L = heisenbergHam L := by
  dsimp [ringHam, heisenbergHam, bondOpGen, bondOp]
  rw [hInt_Gmat_eq_h2Bond]

noncomputable def heisenbergSpatialTransferFamily (shift : ℝ) : SpatialTransferFamily :=
  realFactorizableSpatialTransferFamily 3 3 (by omega) Gmat
    (by rw [hInt_Gmat_eq_h2Bond]; exact h2Bond_symm) shift

lemma eigenvalues_eq_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues = hB.eigenvalues := by
  subst h; rfl

lemma heisenbergSpatialTransferFamily_Z_eq (shift : ℝ) (L : ℕ) (b : ℝ) :
    (heisenbergSpatialTransferFamily shift).Z L b =
      ∑ k : Config L, Real.exp (-b * ((by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact heisenbergHam_symm L : (heisenbergHam L).IsHermitian).eigenvalues k + shift * (L : ℝ))) := by
  dsimp [heisenbergSpatialTransferFamily, realFactorizableSpatialTransferFamily]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 3
  exact congrFun (eigenvalues_eq_of_eq _ _ (ringHam_Gmat_eq_heisenbergHam L)) k

end HaldaneGap.TrotterTransfer
