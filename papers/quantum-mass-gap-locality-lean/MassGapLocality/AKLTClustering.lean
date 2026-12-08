import Mathlib
import MassGapLocality.KnabeAKLT
import MassGapLocality.HastingsClustering

/-!
# MassGapLocality.AKLTClustering — Periodic AKLT Ground-State Uniqueness & Exponential Clustering

Proves **100% unconditionally** (zero external hypotheses, zero `sorry`, zero `native_decide`):

1. **Exact Open-Chain VBS Characterization (`aklt_open_ker_characterization`, `L ≥ 2`)**:
   Every zero-energy state of the open spin-1 AKLT chain of length `L ≥ 2` has the exact matrix-product
   form `ψ(x) = Tr(M σ_{x₀} ⋯ σ_{x_{L-1}})` for a `2 × 2` complex matrix `M`.
2. **Periodic Spin-1 AKLT Ground-State Uniqueness (`aklt_periodic_ground_state_unique`, `L ≥ 4`)**:
   Imposing the wrap-around bond `P_{L-1, 0}^{(2)} ψ = 0` forces `σ_0 M σ_0 = σ_1 M σ_1 = σ_2 M σ_2`,
   hence `M = c • I_2` and `ψ = c • pauliVBS L` (`dim ker H_L^AKLT = 1` for EVERY `L ≥ 4`).
3. **End-to-End Unconditional Periodic AKLT Exponential Clustering (`aklt_exponential_clustering`)**:
   Combining `dim ker H_L^AKLT = 1`, Batch #4's uniform spectral gap `γ_L ≥ 1/6`, bond operator norm
   `‖P_{j, j+1}^{(2)}‖ = 1` (`W = 4`), and our contour-free Hastings Exponential Clustering Theorem
   proves unconditional exponential decay of ALL connected ground-state correlations of the periodic
   spin-1 AKLT chain for EVERY `L ≥ 4`!
-/

namespace MassGapLocality.AKLTClustering

open scoped BigOperators Matrix ComplexOrder
open Finset Matrix
open MassGapLocality.SpinAlgebra
open MassGapLocality.KnabeAKLT
open MassGapLocality.LiebRobinson
open MassGapLocality.HastingsClustering

/-! ## Part 1: Pauli Matrix Algebra & Open-Chain Kernel Characterization (`L ≥ 2`) -/

lemma pauliMat_sq (a : Fin 3) : pauliMat a * pauliMat a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.mul_apply]

lemma pauliMat_anticomm {a b : Fin 3} (hab : a ≠ b) :
    pauliMat a * pauliMat b + pauliMat b * pauliMat a = 0 := by
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply]

/-- If `Tr(A * σ_c) = 0` for all `c : Fin 3`, then `A` is a scalar multiple of `I_2`. -/
lemma eq_smul_one_of_trace_mul_pauli_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ c : Fin 3, (A * pauliMat c).trace = 0) :
    ∃ μ : ℂ, A = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, pauliMat,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 h2
  have h10_01 : A 0 1 + A 1 0 = 0 := by linear_combination h0
  have h10_01' : Complex.I * (A 0 1 - A 1 0) = 0 := by linear_combination h1
  have hdiff : A 0 1 - A 1 0 = 0 := (mul_eq_zero.mp h10_01').resolve_left Complex.I_ne_zero
  have h01 : A 0 1 = 0 := by linear_combination (h10_01 + hdiff) / 2
  have h10 : A 1 0 = 0 := by linear_combination (h10_01 - hdiff) / 2
  have hdiag : A 0 0 = A 1 1 := by linear_combination h2
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag]

/-- If `Tr(A * σ_a * σ_b) = 0` for all `a, b : Fin 3`, then `A = 0`! -/
lemma eq_zero_of_trace_mul_pauli2_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ a b : Fin 3, (A * (pauliMat a * pauliMat b)).trace = 0) : A = 0 := by
  have htr : A.trace = 0 := by
    have := h 0 0
    rwa [pauliMat_sq 0, mul_one] at this
  have hpauli : ∀ c : Fin 3, (A * pauliMat c).trace = 0 := by
    intro c
    fin_cases c
    · have h12 := h 1 2
      have hmul : pauliMat 1 * pauliMat 2 = Complex.I • pauliMat 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply]
      rw [hmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h12
      exact (mul_eq_zero.mp h12).resolve_left Complex.I_ne_zero
    · have h20 := h 2 0
      have hmul : pauliMat 2 * pauliMat 0 = Complex.I • pauliMat 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply]
      rw [hmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h20
      exact (mul_eq_zero.mp h20).resolve_left Complex.I_ne_zero
    · have h01 := h 0 1
      have hmul : pauliMat 0 * pauliMat 1 = Complex.I • pauliMat 2 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply]
      rw [hmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h01
      exact (mul_eq_zero.mp h01).resolve_left Complex.I_ne_zero
  obtain ⟨μ, rfl⟩ := eq_smul_one_of_trace_mul_pauli_zero A hpauli
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hμ : μ = 0 := by linear_combination htr / 2
  simp [hμ]

/-- **INJECTIVITY OF `M ↦ Tr(M * pauliProd L ·)` FOR ALL `L ≥ 2`**:
    Fixing the tail spins to `0` gives an invertible matrix `σ_0^{L-2}` (its own inverse!),
    reducing to `L = 2`! -/
lemma pauliProd_trace_inj {L : ℕ} (hL : 2 ≤ L) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ x : Config L, (A * pauliProd L x).trace = 0) : A = 0 := by
  -- For any `a, b : Fin 3`, construct `x` with `x 0 = a, x 1 = b, x k = 0` for `k ≥ 2`!
  let tailMat : Matrix (Fin 2) (Fin 2) ℂ := (List.replicate (L - 2) (pauliMat 0)).prod
  have htail_sq : tailMat * tailMat = 1 := by
    dsimp [tailMat]
    generalize L - 2 = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.prod_cons]
      have hcomm : pauliMat 0 * (List.replicate k (pauliMat 0)).prod =
          (List.replicate k (pauliMat 0)).prod * pauliMat 0 := by
        clear ih
        induction k with
        | zero => simp
        | succ m ihm =>
          simp only [List.replicate_succ, List.prod_cons, Matrix.mul_assoc]
          rw [ihm]
      calc (pauliMat 0 * (List.replicate k (pauliMat 0)).prod) * (pauliMat 0 * (List.replicate k (pauliMat 0)).prod)
          = (pauliMat 0 * pauliMat 0) * ((List.replicate k (pauliMat 0)).prod * (List.replicate k (pauliMat 0)).prod) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((List.replicate k (pauliMat 0)).prod), ← hcomm]
            simp [Matrix.mul_assoc]
        _ = 1 := by rw [pauliMat_sq 0, ih, one_mul]
  have h2 : ∀ a b : Fin 3, ((tailMat * A) * (pauliMat a * pauliMat b)).trace = 0 := by
    intro a b
    let x : Config L := fun i => if i.1 = 0 then a else if i.1 = 1 then b else 0
    have hprod : pauliProd L x = (pauliMat a * pauliMat b) * tailMat := by
      dsimp [pauliProd, tailMat]
      have hlist : List.ofFn (fun i : Fin L => pauliMat (x i)) =
          pauliMat a :: pauliMat b :: List.replicate (L - 2) (pauliMat 0) := by
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 hk2
          simp only [List.getElem_ofFn]
          rcases k with _ | _ | k
          · simp [x]
          · simp [x]
          · simp [x]
      rw [hlist, List.prod_cons, List.prod_cons, Matrix.mul_assoc]
    have hx := h x
    rw [hprod, ← Matrix.mul_assoc, Matrix.trace_mul_comm] at hx
    simpa [Matrix.mul_assoc] using hx
  have hzero := eq_zero_of_trace_mul_pauli2_zero (tailMat * A) h2
  calc A = 1 * A := (one_mul A).symm
    _ = (tailMat * tailMat) * A := by rw [htail_sq]
    _ = tailMat * (tailMat * A) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hzero, mul_zero]

/-- Key `2×2` matrix lemma: if `∀ a b c : Fin 3, Tr((∑ d e, pAKLT (a, b) (d, e) • (M d * σ_e)) * σ_c) = 0`,
    then `∃ N : Matrix (Fin 2) (Fin 2) ℂ, ∀ a : Fin 3, M a = N * pauliMat a`!
    Works BOTH for `L = 3` (only `σ_c` available) AND `L ≥ 4` (full matrix zero)! -/
lemma pauli_annihilator_triple_weak (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ a b c : Fin 3,
      ((∑ d : Fin 3, ∑ e : Fin 3, (pAKLT (a, b) (d, e) : ℂ) • (M d * pauliMat e)) * pauliMat c).trace = 0) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℂ, ∀ a : Fin 3, M a = N * pauliMat a := by
  -- Define `N := (1/3) • ∑ d, M d * σ_d`.
  let N : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • (M 0 * pauliMat 0 + M 1 * pauliMat 1 + M 2 * pauliMat 2)
  -- For each `a : Fin 3`, `∑ d e, pAKLT (a, a) (d, e) • (M d * σ_e) = M a * σ_a - N`!
  have hdiag_eq : ∀ a : Fin 3,
      ∑ d : Fin 3, ∑ e : Fin 3, (pAKLT (a, a) (d, e) : ℂ) • (M d * pauliMat e) = M a * pauliMat a - N := by
    intro a
    fin_cases a <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [pAKLT, N, Fin.sum_univ_three] <;> ring
  have hscalar : ∀ a : Fin 3, ∃ μ : ℂ, M a * pauliMat a - N = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro a
    refine eq_smul_one_of_trace_mul_pauli_zero _ (fun c => ?_)
    rw [← hdiag_eq a]
    exact h a a c
  choose μ hμ using hscalar
  have hMa : ∀ a : Fin 3, M a = (N + μ a • 1) * pauliMat a := by
    intro a
    have h1 : M a * pauliMat a = N + μ a • 1 := eq_add_of_sub_eq' (hμ a)
    calc M a = M a * (pauliMat a * pauliMat a) := by rw [pauliMat_sq a, mul_one]
      _ = (M a * pauliMat a) * pauliMat a := (Matrix.mul_assoc _ _ _).symm
      _ = (N + μ a • 1) * pauliMat a := by rw [h1]
  -- Off-diagonal `a ≠ b`: `∑ d e, pAKLT (a, b) (d, e) • (M d * σ_e) = (1/2) • (M a * σ_b + M b * σ_a)`!
  have hoff_eq : ∀ {a b : Fin 3}, a ≠ b →
      ∑ d : Fin 3, ∑ e : Fin 3, (pAKLT (a, b) (d, e) : ℂ) • (M d * pauliMat e) =
        (1 / 2 : ℂ) • (M a * pauliMat b + M b * pauliMat a) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try contradiction
    all_goals
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pAKLT, Fin.sum_univ_three] <;> ring
  -- Plug `hMa` into `M a * σ_b + M b * σ_a = (μ a - μ b) • (σ_a * σ_b)`!
  have hoff_simp : ∀ {a b : Fin 3}, a ≠ b →
      M a * pauliMat b + M b * pauliMat a = (μ a - μ b) • (pauliMat a * pauliMat b) := by
    intro a b hab
    have hstep : ∀ x y : Fin 3,
        (N + μ x • 1) * pauliMat x * pauliMat y =
          N * (pauliMat x * pauliMat y) + μ x • (pauliMat x * pauliMat y) := fun x y => by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc]
      congr 1
      rw [Matrix.smul_mul, one_mul, Matrix.smul_mul]
    rw [hMa a, hMa b, hstep a b, hstep b a]
    have hanti := pauliMat_anticomm hab
    have hba : pauliMat b * pauliMat a = -(pauliMat a * pauliMat b) := eq_neg_of_add_eq_zero_right hanti
    calc N * (pauliMat a * pauliMat b) + μ a • (pauliMat a * pauliMat b) +
          (N * (pauliMat b * pauliMat a) + μ b • (pauliMat b * pauliMat a))
        = N * (pauliMat a * pauliMat b + pauliMat b * pauliMat a) +
          (μ a • (pauliMat a * pauliMat b) + μ b • (-(pauliMat a * pauliMat b))) := by
            rw [hba, mul_add]; abel
      _ = (μ a - μ b) • (pauliMat a * pauliMat b) := by
            rw [hanti, mul_zero, zero_add, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  -- Deduce `μ 0 = μ 1 = μ 2` by testing `(0, 1, 2)` and `(1, 2, 0)`!
  have hμ01 : μ 0 = μ 1 := by
    have h012 := h 0 1 2
    rw [hoff_eq (by decide : (0 : Fin 3) ≠ 1), hoff_simp (by decide : (0 : Fin 3) ≠ 1),
        smul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h012
    have htr : ((pauliMat 0 * pauliMat 1) * pauliMat 2).trace = 2 * Complex.I := by
      simp [pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]; ring
    rw [htr] at h012
    have hne : (1 / 2 : ℂ) * (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
    have hsub : (μ 0 - μ 1) * ((1 / 2 : ℂ) * (2 * Complex.I)) = 0 := by linear_combination h012
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
  have hμ12 : μ 1 = μ 2 := by
    have h120 := h 1 2 0
    rw [hoff_eq (by decide : (1 : Fin 3) ≠ 2), hoff_simp (by decide : (1 : Fin 3) ≠ 2),
        smul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h120
    have htr : ((pauliMat 1 * pauliMat 2) * pauliMat 0).trace = 2 * Complex.I := by
      simp [pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]; ring
    rw [htr] at h120
    have hne : (1 / 2 : ℂ) * (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
    have hsub : (μ 1 - μ 2) * ((1 / 2 : ℂ) * (2 * Complex.I)) = 0 := by linear_combination h120
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
  -- Sum `hμ 0 + hμ 1 + hμ 2`: LHS is `0`, RHS is `(μ 0 + μ 1 + μ 2) • 1` ⇒ `μ a = 0`!
  have hsum_zero : (μ 0 + μ 1 + μ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    rw [add_smul, add_smul, ← hμ 0, ← hμ 1, ← hμ 2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N] <;> ring
  have hentry := congrFun (congrFun hsum_zero 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at hentry
  have hμ0 : μ 0 = 0 := by linear_combination (hentry + 2 * hμ01 + hμ12) / 3
  have hμ1 : μ 1 = 0 := by linear_combination hμ0 - hμ01
  have hμ2 : μ 2 = 0 := by linear_combination hμ1 - hμ12
  refine ⟨N, fun a => ?_⟩
  rw [hMa a]
  fin_cases a <;> simp [hμ0, hμ1, hμ2]

/-- Base `L = 2` open-chain kernel characterization. -/
lemma aklt_open_ker_two (ψ : Config 2 → ℂ)
    (h : ∀ a b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      (pAKLT (a, b) (c, d) : ℂ) * ψ (fun i => if i.1 = 0 then c else d) = 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ x : Config 2, ψ x = (M * pauliProd 2 x).trace := by
  let f : Fin 3 → Fin 3 → ℂ := fun a b => ψ (fun i => if i = 0 then a else b)
  have hf_eq : ∀ x : Config 2, ψ x = f (x 0) (x 1) := by
    intro x; dsimp [f]; congr 1; funext i; fin_cases i <;> rfl
  have hf_def : ∀ a b : Fin 3, ψ (fun i : Fin 2 => if i.1 = 0 then a else b) = f a b := by
    intro a b; dsimp [f]; congr 1; funext i; fin_cases i <;> rfl
  have hf_const : ∀ a : Fin 3, ψ (fun _ : Fin 2 => a) = f a a := by
    intro a; dsimp [f]; congr 1; funext i; fin_cases i <;> rfl
  have h01 : f 0 1 + f 1 0 = 0 := by
    have := h 0 1; simp only [hf_def] at this; simp [pAKLT, Fin.sum_univ_three] at this
    linear_combination 2 * this
  have h02 : f 0 2 + f 2 0 = 0 := by
    have := h 0 2; simp only [hf_def] at this; simp [pAKLT, Fin.sum_univ_three] at this
    linear_combination 2 * this
  have h12 : f 1 2 + f 2 1 = 0 := by
    have := h 1 2; simp only [hf_def] at this; simp [pAKLT, Fin.sum_univ_three] at this
    linear_combination 2 * this
  have h00 : (2 / 3 : ℂ) * f 0 0 - (1 / 3 : ℂ) * f 1 1 - (1 / 3 : ℂ) * f 2 2 = 0 := by
    have := h 0 0; simp only [hf_def] at this; simp [pAKLT, Fin.sum_univ_three] at this
    linear_combination this
  have h11 : -(1 / 3 : ℂ) * f 0 0 + (2 / 3 : ℂ) * f 1 1 - (1 / 3 : ℂ) * f 2 2 = 0 := by
    have := h 1 1; simp only [hf_def] at this; simp [pAKLT, Fin.sum_univ_three] at this
    linear_combination this
  have hd01 : f 0 0 = f 1 1 := by linear_combination h00 - h11
  have hd02 : f 0 0 = f 2 2 := by linear_combination 2 * h00 + h11
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (f 0 0 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I / 2) • (f 1 2 • pauliMat 0 + f 2 0 • pauliMat 1 + f 0 1 • pauliMat 2)
  refine ⟨M, fun x => ?_⟩
  rw [hf_eq x]
  have hprod : pauliProd 2 x = pauliMat (x 0) * pauliMat (x 1) := by
    dsimp [pauliProd]; simp [List.ofFn_succ]
  rw [hprod]
  generalize hx0 : x 0 = a; generalize hx1 : x 1 = b
  fin_cases a <;> fin_cases b
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring_nf; simp only [Complex.I_sq]; linear_combination h02
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring_nf; simp only [Complex.I_sq]; linear_combination h01
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    linear_combination -hd01
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring_nf; simp only [Complex.I_sq]; linear_combination h12
  · simp [M, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    linear_combination -hd02

/-- **OPEN-CHAIN AKLT KERNEL CHARACTERIZATION (ALL `L ≥ 2`)**:
    If `ψ : Config L → ℂ` is annihilated by every interior AKLT bond `P_{j, j+1}` (`j + 1 < L`),
    then `∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ x : Config L, ψ x = (M * pauliProd L x).trace`! -/
theorem aklt_open_ker_characterization : ∀ (L : ℕ), 2 ≤ L →
    ∀ (ψ : Config L → ℂ),
      (∀ (j : Fin L) (hj : j.1 + 1 < L) (x : Config L),
        let j1 : Fin L := ⟨j.1 + 1, hj⟩
        ∑ c : Fin 3, ∑ d : Fin 3,
          (pAKLT (x j, x j1) (c, d) : ℂ) *
            ψ (fun r => if r = j then c else if r = j1 then d else x r) = 0) →
      ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ x : Config L, ψ x = (M * pauliProd L x).trace := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hL1 : L = 1
    · subst hL1
      intro ψ hψ
      refine aklt_open_ker_two ψ (fun a b => ?_)
      have h0 := hψ (0 : Fin 2) (by decide) (fun i => if i.1 = 0 then a else b)
      convert h0 using 1
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
      congr 2; funext r; fin_cases r <;> simp
    · have hL2 : 2 ≤ L := by omega
      intro ψ hψ
      -- For each `a : Fin 3`, slice `x ↦ ψ (Fin.cons a x)` lies in the `L`-site open AKLT kernel!
      have hslice : ∀ a : Fin 3,
          ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ x : Config L, ψ (Fin.cons a x) = (M * pauliProd L x).trace := by
        intro a
        refine ih hL2 (fun x => ψ (Fin.cons a x)) (fun j hj x => ?_)
        have hstep := hψ j.succ (by simp; omega) (Fin.cons a x)
        dsimp only at hstep ⊢
        refine Eq.trans ?_ hstep
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
        have hxj : (Fin.cons a x : Config (L + 1)) j.succ = x j := by simp only [Fin.cons_succ]
        have hxj1 : (Fin.cons a x : Config (L + 1)) ⟨j.succ.1 + 1, by simp; omega⟩ = x ⟨j.1 + 1, hj⟩ := by
          have : (⟨j.succ.1 + 1, by simp; omega⟩ : Fin (L + 1)) = (⟨j.1 + 1, hj⟩ : Fin L).succ := by
            ext; simp
          rw [this]; simp only [Fin.cons_succ]
        rw [hxj, hxj1]
        refine congrArg (fun u => (pAKLT (x j, x ⟨j.1 + 1, hj⟩) (c, d) : ℂ) * ψ u) (funext fun r => ?_)
        refine Fin.cases ?_ ?_ r
        · have hne0 : (0 : Fin (L + 1)) ≠ ⟨j.succ.1 + 1, by simp; omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [Fin.cons_zero, Fin.cons_zero, if_neg (Fin.succ_ne_zero j).symm, if_neg hne0]
        · intro k
          have h1 : (k.succ = j.succ) ↔ (k = j) := Fin.succ_inj
          have h2 : (k.succ = (⟨j.succ.1 + 1, by simp; omega⟩ : Fin (L + 1))) ↔ (k = ⟨j.1 + 1, hj⟩) := by
            simp [Fin.ext_iff]
          simp only [Fin.cons_succ, h1, h2]
      choose M hM using hslice
      -- Use bond `(0, 1)` of `Fin (L + 1)` to prove `pauli_annihilator_triple_weak M`!
      have hweak : ∀ a b c : Fin 3,
          ((∑ d : Fin 3, ∑ e : Fin 3, (pAKLT (a, b) (d, e) : ℂ) • (M d * pauliMat e)) * pauliMat c).trace = 0 := by
        intro a b c
        -- Construct `y : Config (L - 1)` with `y 0 = c` and `y k = 0` for `k ≥ 1` (since `L - 1 ≥ 1`)!
        -- Wait: if `L - 1` is odd, `tail` has `L - 2` copies of `σ_0` (even if `L` even, odd if `L` odd);
        -- simpler: pick `y : Config (L - 1)` with `y 0 = c` and all remaining `L - 2` entries `= 0` —
        -- NO, even simpler: multiply `pauliProd (L - 1)` on the right by `σ_0^{L - 2}`, which commutes? No,
        -- put `c` at the **END** or notice `L - 1 ≥ 1`:
        -- Case `L = 2`: `L - 1 = 1`, `pauliProd 1 (fun _ => c) = σ_c` DIRECTLY!
        -- Case `L ≥ 3`: `L - 1 ≥ 2`, so by `pauliProd_trace_inj (L - 1 ≥ 2)`, the ENTIRE matrix
        -- `∑ d e, pAKLT (a, b) (d, e) • (M d * σ_e)` is `0`, so its trace against `σ_c` is `0`!
        have hbond01 : ∀ (y : Config (L - 1)),
            ((∑ d : Fin 3, ∑ e : Fin 3, (pAKLT (a, b) (d, e) : ℂ) • (M d * pauliMat e)) *
              pauliProd (L - 1) y).trace = 0 := by
          intro y
          let x0 : Config L := fun i =>
            if i.1 = 0 then b else y ⟨i.1 - 1, by omega⟩
          let x0c : Config (L + 1) := Fin.cons a x0
          have hstep := hψ ⟨0, by omega⟩ (by simp; omega) x0c
          dsimp only at hstep
          have hcons_eq : ∀ d e : Fin 3,
              (fun r : Fin (L + 1) =>
                if r = ⟨0, by omega⟩ then d else if r = ⟨1, by omega⟩ then e else x0c r) =
              Fin.cons (α := fun _ => Fin 3) d (fun i : Fin L => if i.1 = 0 then e else y ⟨i.1 - 1, by omega⟩) := by
            intro d e; funext r
            refine Fin.cases ?_ ?_ r
            · simp
            · intro k
              by_cases hk0 : k.1 = 0
              · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
                have h01 : (⟨0, by omega⟩ : Fin L).succ = ⟨1, by omega⟩ := by ext; simp
                have h10 : (⟨1, by omega⟩ : Fin (L + 1)) ≠ ⟨0, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this
                rw [hk]
                simp only [Fin.cons_succ]
                rw [h01, if_neg h10, if_pos rfl]
                simp
              · have hne1 : k.succ ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
                simp [hne1, hk0, x0c, x0]
          have hprod_split : ∀ e : Fin 3,
              pauliProd L (fun i : Fin L => if i.1 = 0 then e else y ⟨i.1 - 1, by omega⟩) =
                pauliMat e * pauliProd (L - 1) y := by
            intro e
            dsimp only [pauliProd]
            have hlist : List.ofFn (fun i : Fin L => pauliMat (if i.1 = 0 then e else y ⟨i.1 - 1, by omega⟩)) =
                pauliMat e :: List.ofFn (fun i : Fin (L - 1) => pauliMat (y i)) := by
              apply List.ext_getElem
              · simp; omega
              · intro k hk1 hk2
                simp only [List.getElem_ofFn]
                rcases k with _ | k
                · simp
                · simp
            rw [hlist, List.prod_cons]
          have hLHS_eq :
              ((∑ d : Fin 3, ∑ e : Fin 3, (pAKLT (a, b) (d, e) : ℂ) • (M d * pauliMat e)) *
                pauliProd (L - 1) y).trace =
              ∑ d : Fin 3, ∑ e : Fin 3,
                (pAKLT (a, b) (d, e) : ℂ) *
                  ψ (fun r : Fin (L + 1) =>
                    if r = ⟨0, by omega⟩ then d else if r = ⟨1, by omega⟩ then e else x0c r) := by
            rw [Finset.sum_mul, Matrix.trace_sum]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            rw [Finset.sum_mul, Matrix.trace_sum]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hcons_eq d e, hM d, hprod_split e, Matrix.mul_assoc]
          rw [hLHS_eq]
          have hx0_0 : x0c 0 = a := rfl
          have hx0_1 : x0c ⟨1, by omega⟩ = b := by
            change x0 ⟨0, by omega⟩ = b; simp [x0]
          have h0eq : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
          simpa [h0eq, hx0_0, hx0_1] using hstep
        by_cases hL2eq : L = 2
        · subst hL2eq
          have h1 := hbond01 (fun _ => c)
          have hp1 : pauliProd 1 (fun _ => c) = pauliMat c := by
            dsimp [pauliProd]; simp [List.ofFn_succ]
          rwa [hp1] at h1
        · have hL3 : 2 ≤ L - 1 := by omega
          have hzero := pauliProd_trace_inj hL3 _ hbond01
          rw [hzero, zero_mul, Matrix.trace_zero]
      obtain ⟨N, hN⟩ := pauli_annihilator_triple_weak M hweak
      refine ⟨N, fun x => ?_⟩
      have hcons : x = Fin.cons (x 0) (fun i : Fin L => x i.succ) := by
        funext r; refine Fin.cases rfl (fun _ => rfl) r
      conv_lhs => rw [hcons]
      rw [hM (x 0), hN (x 0), Matrix.mul_assoc]
      congr 2
      dsimp [pauliProd]
      rw [List.ofFn_succ, List.prod_cons]

private lemma bondOp_symm (L : ℕ) (j k : Fin L) {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ}
    (hM : Mᵀ = M) : (bondOp L j k M)ᵀ = bondOp L j k M :=
  bondOp_transpose j k hM

private lemma bondOp_pAKLT_idem {L : ℕ} (hL : 2 ≤ L) (j : Fin L) :
    bondOp L j (nextSite j) pAKLT * bondOp L j (nextSite j) pAKLT = bondOp L j (nextSite j) pAKLT := by
  rw [bondOp_mul_same (nextSite_ne hL j), pAKLT_idem]

private lemma quadForm_sq_eq_norm_sq {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hA : Aᵀ = A) (ψ : α → ℂ) :
    (quadForm (A * A) ψ).re = ∑ x : α, ‖(A.map Complex.ofReal *ᵥ ψ) x‖ ^ 2 := by
  have h1 : quadForm (A * A) ψ = ∑ k : α, star ((A.map Complex.ofReal *ᵥ ψ) k) * ((A.map Complex.ofReal *ᵥ ψ) k) := by
    have hL : quadForm (A * A) ψ = ∑ i : α, ∑ j : α, ∑ k : α,
        star (ψ i) * ((A i k : ℝ) : ℂ) * ((A k j : ℝ) : ℂ) * ψ j := by
      dsimp [quadForm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by rw [Complex.ofReal_mul]; ring)
    have hR : ∑ k : α, star ((A.map Complex.ofReal *ᵥ ψ) k) * ((A.map Complex.ofReal *ᵥ ψ) k) =
        ∑ k : α, ∑ i : α, ∑ j : α, star (ψ i) * ((A i k : ℝ) : ℂ) * ((A k j : ℝ) : ℂ) * ψ j := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [Matrix.mulVec, dotProduct]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hsym : A k i = A i k := congrFun (congrFun hA i) k
      simp only [Matrix.map_apply, hsym, map_mul, Complex.conj_ofReal, Complex.star_def]; ring
    rw [hL, hR]
    trans (∑ i : α, ∑ k : α, ∑ j : α, star (ψ i) * ((A i k : ℝ) : ℂ) * ((A k j : ℝ) : ℂ) * ψ j)
    · exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    · exact Finset.sum_comm
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma quadForm_sq_nonneg {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hA : Aᵀ = A) (ψ : α → ℂ) : 0 ≤ (quadForm (A * A) ψ).re := by
  rw [quadForm_sq_eq_norm_sq hA ψ]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma bondOp_comm_nonadj {L : ℕ} (hL : 4 ≤ L) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
    {j k : Fin L} (hkj : k ≠ j) (h1 : k ≠ nextSite j) (h2 : j ≠ nextSite k) :
    bondOp L k (nextSite k) M * bondOp L j (nextSite j) M =
      bondOp L j (nextSite j) M * bondOp L k (nextSite k) M := by
  have hnext_inj : nextSite k ≠ nextSite j := by
    intro heq
    apply hkj
    have hv := congrArg Fin.val heq
    dsimp [nextSite] at hv
    have hk := k.2; have hj := j.2
    ext
    by_cases hk1 : k.1 + 1 < L <;> by_cases hj1 : j.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hj1] at hv; omega
    · rw [Nat.mod_eq_of_lt hk1, show j.1 + 1 = L by omega, Nat.mod_self] at hv; omega
    · rw [show k.1 + 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hv; omega
    · omega
  exact bondOp_comm_disjoint (nextSite_ne (by omega) k) (nextSite_ne (by omega) j)
    hkj h1 h2.symm hnext_inj M M

/-- **PERIODIC SPIN-1 AKLT GROUND-STATE UNIQUENESS (`dim ker H_L^AKLT = 1`, ALL `L ≥ 4`)**:
    Every zero-energy state `H_L^AKLT ψ = 0` is a scalar multiple `c • pauliVBS L`! -/
theorem aklt_periodic_ground_state_unique {L : ℕ} (hL : 4 ≤ L) (ψ : Config L → ℂ)
    (hψ : (akltHam L).map Complex.ofReal *ᵥ ψ = 0) :
    ∃ c : ℂ, ψ = fun x => c * pauliVBS L x := by
  -- Step 1: Since every `bondOp L j (nextSite j) pAKLT` is PSD (`pAKLT` is a real symmetric projection!),
  -- `⟨ψ, H_L ψ⟩ = 0` forces `bondOp L j (nextSite j) pAKLT *ᵥ ψ = 0` for EVERY bond `j : Fin L`!
  have hbond_zero : ∀ j : Fin L, (bondOp L j (nextSite j) pAKLT).map Complex.ofReal *ᵥ ψ = 0 := by
    have hquad0 : (quadForm (akltHam L) ψ).re = 0 := by
      have hq : quadForm (akltHam L) ψ = ∑ x : Config L, star (ψ x) * ((akltHam L).map Complex.ofReal *ᵥ ψ) x := by
        dsimp [quadForm, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by simp [mul_assoc])
      rw [hq, hψ]; simp
    have hsum_q : (quadForm (akltHam L) ψ).re =
        ∑ j : Fin L, (quadForm (bondOp L j (nextSite j) pAKLT) ψ).re := by
      dsimp [akltHam]; rw [quadForm_sum, Complex.re_sum]
    have hpsd : ∀ j : Fin L, 0 ≤ (quadForm (bondOp L j (nextSite j) pAKLT) ψ).re := by
      intro j
      have hsq : bondOp L j (nextSite j) pAKLT =
          bondOp L j (nextSite j) pAKLT * bondOp L j (nextSite j) pAKLT := by
        have hid := bondOp_pAKLT_idem (by omega : 2 ≤ L) j
        exact hid.symm
      have hsym := bondOp_symm L j (nextSite j) pAKLT_symm
      rw [hsq]
      exact quadForm_sq_nonneg hsym ψ
    have hall0 : ∀ j : Fin L, (quadForm (bondOp L j (nextSite j) pAKLT) ψ).re = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hpsd k)).mp (hsum_q.symm.trans hquad0) j (Finset.mem_univ j)
    intro j
    have hsq : bondOp L j (nextSite j) pAKLT =
        bondOp L j (nextSite j) pAKLT * bondOp L j (nextSite j) pAKLT :=
      (bondOp_pAKLT_idem (by omega : 2 ≤ L) j).symm
    have hsym := bondOp_symm L j (nextSite j) pAKLT_symm
    have hnorm0 : ∑ x : Config L, ‖((bondOp L j (nextSite j) pAKLT).map Complex.ofReal *ᵥ ψ) x‖ ^ 2 = 0 := by
      have h1 := quadForm_sq_eq_norm_sq hsym ψ
      rw [← hsq] at h1
      linarith [hall0 j]
    ext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)).mp hnorm0 x (Finset.mem_univ x)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  -- Step 2: Convert `bondOp L j (nextSite j) pAKLT *ᵥ ψ = 0` to local sum over `(c, d)`!
  have hlocal : ∀ (j : Fin L) (x : Config L),
      ∑ c : Fin 3, ∑ d : Fin 3,
        (pAKLT (x j, x (nextSite j)) (c, d) : ℂ) *
          ψ (fun r => if r = j then c else if r = nextSite j then d else x r) = 0 := by
    intro j x
    have hne : j ≠ nextSite j := nextSite_ne (by omega) j
    have hv := congrFun (hbond_zero j) x
    dsimp [Matrix.mulVec, dotProduct] at hv
    -- Split `y : Config L` into `y` matching `x` outside `{j, nextSite j}` vs not!
    let f : Fin 3 × Fin 3 → Config L := fun cd r => if r = j then cd.1 else if r = nextSite j then cd.2 else x r
    have hsum_eq : ∑ y : Config L, ((bondOp L j (nextSite j) pAKLT x y : ℝ) : ℂ) * ψ y =
        ∑ c : Fin 3, ∑ d : Fin 3, (pAKLT (x j, x (nextSite j)) (c, d) : ℂ) * ψ (f (c, d)) := by
      have hfinj : Function.Injective f := by
        intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        have ha : a1 = a2 := by simpa [f] using congrFun h j
        have hb : b1 = b2 := by simpa [f, hne.symm] using congrFun h (nextSite j)
        exact Prod.ext ha hb
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
      · rw [Finset.sum_image (fun p _ q _ h => hfinj h)]
        refine Finset.sum_congr rfl (fun ⟨c, d⟩ _ => ?_)
        have hrest : ∀ r : Fin L, r ≠ j → r ≠ nextSite j → x r = f (c, d) r := fun r h1 h2 => by
          dsimp [f]; rw [if_neg h1, if_neg h2]
        have hf0 : f (c, d) j = c := by simp [f]
        have hf1 : f (c, d) (nextSite j) = d := by simp [f, hne.symm]
        dsimp [bondOp, Matrix.of_apply]
        rw [if_pos hrest, hf0, hf1]
      · intro y _ hy
        dsimp [bondOp, Matrix.of_apply]
        by_cases hrest : ∀ r : Fin L, r ≠ j → r ≠ nextSite j → x r = y r
        · exfalso; apply hy; rw [Finset.mem_image]
          refine ⟨(y j, y (nextSite j)), Finset.mem_univ _, ?_⟩
          funext r; dsimp [f]; split_ifs with h1 h2
          · subst h1; rfl
          · subst h2; rfl
          · exact hrest r h1 h2
        · simp [hrest]
    simpa [f] using hsum_eq.symm.trans hv
  -- Step 3: Apply open-chain characterization to get `ψ x = Tr(N * pauliProd L x)`!
  obtain ⟨N, hN⟩ := aklt_open_ker_characterization L (by omega) ψ (fun j hj x => by
    have hnext_eq : nextSite j = ⟨j.1 + 1, hj⟩ := by
      ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt hj
    simpa [hnext_eq] using hlocal j x)
  -- Step 4: Impose the wrap-around bond `j = L - 1` (`nextSite (L - 1) = 0`)!
  let jlast : Fin L := ⟨L - 1, by omega⟩
  have hnext_last : nextSite jlast = ⟨0, by omega⟩ := by
    ext; dsimp [nextSite, jlast]; rw [show L - 1 + 1 = L by omega, Nat.mod_self]
  have hwrap_mat : ∀ a b : Fin 3,
      ∑ c : Fin 3, ∑ d : Fin 3, (pAKLT (a, b) (c, d) : ℂ) • (pauliMat c * N * pauliMat d) = 0 := by
    intro a b
    refine pauliProd_trace_inj (by omega : 2 ≤ L - 2) _ (fun y => ?_)
    let x : Config L := fun r =>
      if h0 : r.1 = 0 then b
      else if hlast : r.1 = L - 1 then a
      else y ⟨r.1 - 1, by omega⟩
    have hloc := hlocal jlast x
    rw [hnext_last] at hloc
    have hx_last : x jlast = a := by
      simp [x, jlast, (show L - 1 ≠ 0 by omega)]
    have hx_0 : x ⟨0, by omega⟩ = b := rfl
    rw [hx_last, hx_0] at hloc
    have hprod_y : ∀ c d : Fin 3,
        pauliProd L (fun r => if r = jlast then c else if r = ⟨0, by omega⟩ then d else x r) =
          pauliMat d * pauliProd (L - 2) y * pauliMat c := by
      intro c d
      dsimp [pauliProd]
      have hlist : List.ofFn (fun r : Fin L =>
            pauliMat (if r = jlast then c else if r = ⟨0, by omega⟩ then d else x r)) =
          pauliMat d :: (List.ofFn (fun i : Fin (L - 2) => pauliMat (y i)) ++ [pauliMat c]) := by
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 hk2
          simp only [List.getElem_ofFn]
          rcases k with _ | k
          · have hne : (⟨0, by omega⟩ : Fin L) ≠ jlast := by intro h; have := congrArg Fin.val h; dsimp [jlast] at this; omega
            simp [hne]
          · simp only [List.getElem_cons_succ, List.getElem_append, List.length_ofFn]
            by_cases hk : k < L - 2
            · rw [dif_pos hk]
              have hne1 : (⟨k + 1, by omega⟩ : Fin L) ≠ jlast := by intro h; have := congrArg Fin.val h; dsimp [jlast] at this; omega
              have hne2 : (⟨k + 1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
              simp [hne1, hne2, x, (show k + 1 ≠ L - 1 by omega)]
            · rw [dif_neg hk]
              have hkeq : k = L - 2 := by simp at hk1; omega
              have heq1 : (⟨k + 1, by omega⟩ : Fin L) = jlast := by ext; dsimp [jlast]; omega
              subst hkeq
              simp [heq1]
      rw [hlist, List.prod_cons, List.prod_append, List.prod_singleton, Matrix.mul_assoc]
    have hLHS :
        ((∑ c : Fin 3, ∑ d : Fin 3, (pAKLT (a, b) (c, d) : ℂ) • (pauliMat c * N * pauliMat d)) *
          pauliProd (L - 2) y).trace =
        ∑ c : Fin 3, ∑ d : Fin 3,
          (pAKLT (a, b) (c, d) : ℂ) *
            ψ (fun r => if r = jlast then c else if r = ⟨0, by omega⟩ then d else x r) := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hN, hprod_y c d]
      congr 1
      calc (pauliMat c * N * pauliMat d * pauliProd (L - 2) y).trace
          = (pauliMat c * (N * (pauliMat d * pauliProd (L - 2) y))).trace := by simp [Matrix.mul_assoc]
        _ = ((N * (pauliMat d * pauliProd (L - 2) y)) * pauliMat c).trace := Matrix.trace_mul_comm _ _
        _ = (N * (pauliMat d * pauliProd (L - 2) y * pauliMat c)).trace := by simp [Matrix.mul_assoc]
    rw [hLHS, hloc]
  -- Step 5: Diagonal wrap-around `a = b` forces `σ_0 N σ_0 = σ_1 N σ_1 = σ_2 N σ_2 ⇒ N = N 0 0 • 1`!
  have hdiag_w : ∀ a : Fin 3,
      pauliMat a * N * pauliMat a =
        (1 / 3 : ℂ) • (pauliMat 0 * N * pauliMat 0 + pauliMat 1 * N * pauliMat 1 + pauliMat 2 * N * pauliMat 2) := by
    intro a
    have hw := hwrap_mat a a
    fin_cases a <;>
      · ext i j
        have hij := congrFun (congrFun hw i) j
        fin_cases i <;> fin_cases j <;>
          (simp [pAKLT, Fin.sum_univ_three] at hij ⊢; linear_combination hij)
  have h01_eq : pauliMat 0 * N * pauliMat 0 = pauliMat 1 * N * pauliMat 1 :=
    (hdiag_w 0).trans (hdiag_w 1).symm
  have h02_eq : pauliMat 0 * N * pauliMat 0 = pauliMat 2 * N * pauliMat 2 :=
    (hdiag_w 0).trans (hdiag_w 2).symm
  have h00_11 : N 0 0 = N 1 1 := by
    have h := congrFun (congrFun h02_eq 0) 0
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h
    exact h.symm
  have h01_0 : N 0 1 = 0 := by
    have h := congrFun (congrFun h01_eq 1) 0
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h
    ring_nf at h; simp only [Complex.I_sq] at h
    linear_combination h / 2
  have h10_0 : N 1 0 = 0 := by
    have h := congrFun (congrFun h01_eq 0) 1
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h
    ring_nf at h; simp only [Complex.I_sq] at h
    linear_combination h / 2
  have hN_scalar : N = N 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00_11, h01_0, h10_0]
  refine ⟨N 0 0, funext fun x => ?_⟩
  conv_lhs => rw [hN x, hN_scalar, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
  rfl

/-! ## Part 2: End-to-End Unconditional Periodic AKLT Exponential Clustering (`L ≥ 4`) -/

/-- Matrix-to-CLM embedding on `Hilb α = EuclideanSpace ℂ α`. -/
noncomputable def realMatToOp {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) : Op α :=
  LinearMap.toContinuousLinearMap ((M.map Complex.ofReal).toEuclideanLin)

lemma realMatToOp_inner {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (u v : Hilb α) :
    inner ℂ u (realMatToOp M v) = ∑ x : α, ∑ y : α, star (u x) * ((M x y : ℝ) : ℂ) * v y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  dsimp [dotProduct, realMatToOp, Matrix.toEuclideanLin]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.trans_apply,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    WithLp.equiv_symm_apply, WithLp.equiv_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))

lemma realMatToOp_isSelfAdjoint {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : Mᵀ = M) : IsSelfAdjoint (realMatToOp M) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change inner ℂ (realMatToOp M u) v = inner ℂ u (realMatToOp M v)
  have h1 := realMatToOp_inner M u v
  have h2 := realMatToOp_inner M v u
  rw [← inner_conj_symm (realMatToOp M u) v, h1, h2, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hent : M y x = M x y := congrFun (congrFun hM x) y
  simp [hent, mul_comm, mul_left_comm]

lemma realMatToOp_mul {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℝ) :
    realMatToOp (A * B) = realMatToOp A * realMatToOp B := by
  apply ContinuousLinearMap.ext; intro v; ext x
  have hmap : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    ext r s; simp [Matrix.mul_apply, Matrix.map_apply]
  dsimp [realMatToOp, Matrix.toEuclideanLin]
  simp only [ContinuousLinearMap.mul_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, hmap, Matrix.mulVec_mulVec]

lemma realMatToOp_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (s : Finset β) (f : β → Matrix α α ℝ) :
    realMatToOp (∑ b ∈ s, f b) = ∑ b ∈ s, realMatToOp (f b) := by
  apply ContinuousLinearMap.ext; intro v; ext x
  dsimp [realMatToOp, Matrix.toEuclideanLin]
  simp only [ContinuousLinearMap.sum_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.trans_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.map_apply, Complex.ofReal_sum, Finset.sum_mul, WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ y, ∑ b ∈ s, ((f b x y : ℝ) : ℂ) * v.ofLp y = ∑ b ∈ s, ∑ y, ((f b x y : ℝ) : ℂ) * v.ofLp y
  exact Finset.sum_comm

lemma realMatToOp_proj_norm_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hSym : Pᵀ = P) (hIdem : P * P = P) :
    ‖realMatToOp P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [one_mul]
  have hsa := realMatToOp_isSelfAdjoint hSym
  have hid : realMatToOp P * realMatToOp P = realMatToOp P := by rw [← realMatToOp_mul, hIdem]
  have hsq : ‖realMatToOp P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h1 : (algebraMap ℝ ℂ (‖realMatToOp P v‖ ^ 2)) = inner ℂ v (realMatToOp P v) := by
      rw [map_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ v ((star (realMatToOp P) * realMatToOp P) v) = _
      rw [hsa.star_eq, hid]
    have hle : ‖realMatToOp P v‖ ^ 2 ≤ ‖v‖ * ‖realMatToOp P v‖ := by
      have hre : ‖realMatToOp P v‖ ^ 2 = (inner ℂ v (realMatToOp P v)).re := by
        have := congrArg Complex.re h1
        change ((‖realMatToOp P v‖ ^ 2 : ℝ) : ℂ).re = (inner ℂ v (realMatToOp P v)).re at this
        rwa [Complex.ofReal_re] at this
      rw [hre]
      exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
    nlinarith [norm_nonneg (realMatToOp P v), norm_nonneg v]
  nlinarith [norm_nonneg (realMatToOp P v), norm_nonneg v]

/-- **END-TO-END UNCONDITIONAL EXPONENTIAL CLUSTERING OF THE PERIODIC SPIN-1 AKLT CHAIN (`L ≥ 4`)**:
    For EVERY periodic ring length `L ≥ 4`, the normalized Pauli VBS ground state `Ω_L` of `H_L^AKLT`
    is strictly unique with uniform spectral gap `γ_L ≥ 1/6`, and EVERY pair of commuting observables
    `A, B : Op (Config L)` supported on bond-neighborhoods `S_A, S_B ⊆ Fin L` separated by ring-bond
    distance `R` (`DistAtLeast (akltNb L) S_B R j` for all `j ∈ S_A`) satisfies for ALL `μ > 0`:
    `‖⟨Ω_L, A B Ω_L⟩ - ⟨Ω_L, A Ω_L⟩ ⟨Ω_L, B Ω_L⟩‖ ≤
       ‖A‖ ‖B‖ * (1 + |S_A| / (2 π (R + 1)) + (48 e^μ + 1) / (π μ (R + 1))) *
       exp (-(μ / (48 e^μ + 1)) * (R + 1))`! -/
theorem aklt_exponential_clustering {L : ℕ} (hL : 4 ≤ L)
    (A B : Op (Config L)) (S_A S_B : Finset (Fin L))
    (hAB : commOp A B = 0)
    (hCommA : ∀ j : Fin L, j ∉ S_A → commOp (realMatToOp (bondOp L j (nextSite j) pAKLT)) A = 0)
    (hCommB : ∀ j : Fin L, j ∉ S_B → commOp (realMatToOp (bondOp L j (nextSite j) pAKLT)) B = 0)
    {R : ℕ}
    (hDist : ∀ j ∈ S_A, DistAtLeast (fun i : Fin L => Finset.univ.filter (fun k => k = nextSite i ∨ i = nextSite k)) S_B R j)
    {μ : ℝ} (hμ : 0 < μ) :
    let Ω : Hilb (Config L) := (‖(WithLp.toLp 2 (pauliVBS L) : Hilb (Config L))‖⁻¹ : ℂ) •
      (WithLp.toLp 2 (pauliVBS L) : Hilb (Config L))
    ‖Ω‖ = 1 ∧
    realMatToOp (akltHam L) Ω = 0 ∧
    (∀ v : Hilb (Config L), inner ℂ Ω v = 0 →
      (1 / 6 : ℝ) * ‖v‖ ^ 2 ≤ (inner ℂ v (realMatToOp (akltHam L) v)).re) ∧
    ‖inner ℂ Ω ((A * B) Ω) - inner ℂ Ω (A Ω) * inner ℂ Ω (B Ω)‖ ≤
      ‖A‖ * ‖B‖ *
        (1 + (S_A.card : ℝ) / (Real.pi * ((R + 1 : ℕ) : ℝ)) +
          (48 * Real.exp μ + 1) / (Real.pi * μ * ((R + 1 : ℕ) : ℝ))) *
        Real.exp (-(μ / (48 * Real.exp μ + 1)) * ((R + 1 : ℕ) : ℝ)) := by
  intro Ω
  let v0 : Hilb (Config L) := WithLp.toLp 2 (pauliVBS L)
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    apply pauliVBS_ne_zero (by omega : 2 ≤ L)
    funext x
    exact congrArg (fun v : Hilb (Config L) => v x) h0
  have hv0_norm_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
  have hΩ_norm : ‖Ω‖ = 1 := by
    dsimp [Ω]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv0_norm_pos,
        inv_mul_cancel₀ (ne_of_gt hv0_norm_pos)]
  have hΩ_eig0 : realMatToOp (akltHam L) Ω = 0 := by
    dsimp [Ω]
    rw [map_smul]
    have hv0_zero : realMatToOp (akltHam L) v0 = 0 := by
      ext x
      have := congrFun (akltHam_mulVec_pauliVBS_eq_zero (by omega : 2 ≤ L)) x
      simpa [realMatToOp, Matrix.toEuclideanLin, v0] using this
    rw [hv0_zero, smul_zero]
  -- Spectral gap `(1/6) ‖v‖^2 ≤ Re ⟨v, H v⟩` for all `v ⊥ Ω`!
  have hGap : ∀ v : Hilb (Config L), inner ℂ Ω v = 0 →
      (1 / 6 : ℝ) * ‖v‖ ^ 2 ≤ (inner ℂ v (realMatToOp (akltHam L) v)).re := by
    intro v hv_orth
    let H := realMatToOp (akltHam L)
    have hH_sa : IsSelfAdjoint H := realMatToOp_isSelfAdjoint (akltHam_symm L)
    have hH_sym : H.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH_sa
    let n := Module.finrank ℂ (Hilb (Config L))
    let b : OrthonormalBasis (Fin n) ℂ (Hilb (Config L)) := hH_sym.eigenvectorBasis rfl
    let E : Fin n → ℝ := hH_sym.eigenvalues rfl
    have hb_eig : ∀ k : Fin n, H (b k) = (E k : ℂ) • b k := fun k => by
      have h1 : H (b k) = (E k : ℝ) • b k := hH_sym.apply_eigenvectorBasis rfl k
      rw [h1, ← algebraMap_smul ℂ (E k) (b k)]
      rfl
    -- From Batch #4: `(1/6) ⟨u, H u⟩ ≤ ⟨u, H^2 u⟩` for all `u`, so every eigenvalue satisfies `E k = 0 ∨ 1/6 ≤ E k`!
    have hE_dichot : ∀ k : Fin n, E k = 0 ∨ (1 / 6 : ℝ) ≤ E k := by
      intro k
      have hgap4 := (aklt_periodic_uniform_spectral_gap hL).2.2 (fun x => b k x)
      have h1c : (RCLike.ofReal (1 : ℝ) : ℂ) = 1 := by simp
      have h1 : (inner ℂ (b k) (H (b k))).re = E k := by
        rw [hb_eig k, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 k,
            h1c, one_pow, mul_one, Complex.ofReal_re]
      have h2 : (inner ℂ (b k) ((H * H) (b k))).re = (E k) ^ 2 := by
        rw [ContinuousLinearMap.mul_apply, hb_eig k, map_smul, hb_eig k, smul_smul,
            inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 k,
            h1c, one_pow, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
      have hq1 : (inner ℂ (b k) (H (b k))).re = (quadForm (akltHam L) (fun x => b k x)).re := by
        dsimp only [H, quadForm]; rw [realMatToOp_inner]
      have hq2 : (inner ℂ (b k) ((H * H) (b k))).re = (quadForm (akltHam L * akltHam L) (fun x => b k x)).re := by
        dsimp only [H, quadForm]; rw [← realMatToOp_mul, realMatToOp_inner]
      rw [← hq1, ← hq2, h1, h2] at hgap4
      by_cases h0 : E k = 0
      · exact Or.inl h0
      · right
        have hnn : 0 ≤ E k := by
          have hpos4 := (aklt_periodic_uniform_spectral_gap hL).2.1 (fun x => b k x)
          rw [← hq1, h1] at hpos4; exact hpos4
        have hpos : 0 < E k := lt_of_le_of_ne hnn (Ne.symm h0)
        nlinarith
    -- Every eigenvector with `E k = 0` is parallel to `Ω` (by `aklt_periodic_ground_state_unique`), hence `⟪b k, v⟫ = 0`!
    have hcoeff0 : ∀ k : Fin n, E k = 0 → inner ℂ (b k) v = 0 := by
      intro k hEk0
      have hmul0 : (akltHam L).map Complex.ofReal *ᵥ (fun x => b k x) = 0 := by
        have hbk0 := hb_eig k
        rw [hEk0, Complex.ofReal_zero, zero_smul] at hbk0
        ext x
        have := congrArg (fun u : Hilb (Config L) => u x) hbk0
        simpa [H, realMatToOp, Matrix.toEuclideanLin] using this
      obtain ⟨c, hc⟩ := aklt_periodic_ground_state_unique hL (fun x => b k x) hmul0
      have hbk_eq : b k = (c * (‖v0‖ : ℂ)) • Ω := by
        ext x
        change b k x = (c * (‖v0‖ : ℂ)) * ((‖v0‖⁻¹ : ℂ) * pauliVBS L x)
        rw [congrFun hc x]
        have hne : (‖v0‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hv0_norm_pos
        field_simp [hne]
      rw [hbk_eq, inner_smul_left, hv_orth, mul_zero]
    -- Expand `⟨v, H v⟩` and `‖v‖^2` in eigenbasis `b`!
    have hHv : (inner ℂ v (H v)).re = ∑ k : Fin n, E k * ‖inner ℂ (b k) v‖ ^ 2 := by
      have hrep := b.sum_repr' v
      have hHv_exp : H v = ∑ k : Fin n, (inner ℂ (b k) v * (E k : ℂ)) • b k := by
        conv_lhs => rw [← hrep]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun k _ => by rw [map_smul, hb_eig k, smul_smul])
      rw [hHv_exp, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [inner_smul_right, ← inner_conj_symm v (b k)]
      have hsq : inner ℂ (b k) v * (starRingEnd ℂ) (inner ℂ (b k) v) = ((‖inner ℂ (b k) v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrew : inner ℂ (b k) v * (E k : ℂ) * (starRingEnd ℂ) (inner ℂ (b k) v) =
          (E k : ℂ) * (inner ℂ (b k) v * (starRingEnd ℂ) (inner ℂ (b k) v)) := by ring
      rw [hrew, hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnorm : ‖v‖ ^ 2 = ∑ k : Fin n, ‖inner ℂ (b k) v‖ ^ 2 := (b.sum_sq_norm_inner_right v).symm
    rw [hHv, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rcases hE_dichot k with h0 | hge
    · rw [hcoeff0 k h0, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
  -- Step 4: Plug into `hastings_exponential_clustering` with `h j = realMatToOp (bondOp L j (nextSite j) pAKLT)`,
  -- `W = 4`, `γ = 1/6`, `E₀ = 0`!
  refine ⟨hΩ_norm, hΩ_eig0, hGap, ?_⟩
  let h : Fin L → Op (Config L) := fun j => realMatToOp (bondOp L j (nextSite j) pAKLT)
  let N : Fin L → Finset (Fin L) := fun i => Finset.univ.filter (fun k => k = nextSite i ∨ i = nextSite k)
  have hH_eq : ∑ j : Fin L, h j = realMatToOp (akltHam L) := (realMatToOp_sum Finset.univ _).symm
  have hSym : ∀ j : Fin L, IsSelfAdjoint (h j) := fun j =>
    realMatToOp_isSelfAdjoint (bondOp_symm L j (nextSite j) pAKLT_symm)
  have hGraph : ∀ j k : Fin L, k ∉ N j → commOp (h k) (h j) = 0 := by
    intro j k hk
    dsimp [N] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
    by_cases hkj : k = j
    · subst hkj; dsimp [commOp]; exact sub_self _
    · dsimp [commOp, h]
      rw [← realMatToOp_mul, ← realMatToOp_mul]
      have hcomm := bondOp_comm_nonadj (by omega : 4 ≤ L) pAKLT hkj hk.1 hk.2
      rw [hcomm, sub_self]
  have hnorm_h : ∀ j : Fin L, ‖h j‖ ≤ 1 := fun j =>
    realMatToOp_proj_norm_le_one (bondOp_symm L j (nextSite j) pAKLT_symm) (bondOp_pAKLT_idem (by omega) j)
  have hW : ∀ j : Fin L, ∑ k ∈ N j, 2 * ‖h k‖ ≤ 4 := by
    intro j
    have hcard : (N j).card ≤ 2 := by
      have hsub : N j ⊆ {nextSite j, ⟨(j.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩} := by
        intro k hk
        dsimp [N] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hk with rfl | hjk
        · exact Or.inl rfl
        · right
          apply Fin.ext
          dsimp only
          have hval : j.1 = (k.1 + 1) % L := congrArg Fin.val hjk
          have hj := j.2; have hk2 := k.2
          by_cases hk1 : k.1 + 1 < L
          · rw [Nat.mod_eq_of_lt hk1] at hval
            have : j.1 + L - 1 = k.1 + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk2]
          · have hkeq : k.1 + 1 = L := by omega
            rw [hkeq, Nat.mod_self] at hval
            rw [hval, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : ({nextSite j, (⟨(j.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)} : Finset (Fin L)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      exact le_trans (Finset.card_le_card hsub) h2
    calc ∑ k ∈ N j, 2 * ‖h k‖ ≤ ∑ _k ∈ N j, (2 : ℝ) :=
          Finset.sum_le_sum (fun k _ => by linarith [hnorm_h k])
      _ = ((N j).card : ℝ) * 2 := by simp
      _ ≤ 2 * 2 := by
            have : ((N j).card : ℝ) ≤ 2 := by exact_mod_cast hcard
            linarith
      _ = 4 := by norm_num
  have hclust := hastings_exponential_clustering h hSym N hGraph Ω hΩ_norm 0 (1 / 6) (by norm_num)
    (by rw [hH_eq, hΩ_eig0, Complex.ofReal_zero, zero_smul])
    (by intro v hv; rw [hH_eq, zero_add]; exact hGap v hv)
    A B S_A S_B hAB hCommA hCommB (by norm_num : (0 : ℝ) < 4) hW hDist hμ
  -- Simplify `(∑ j ∈ S_A, 2 * ‖h j‖) ≤ 2 * S_A.card` and `2 * e^μ * 4 + 1/6 = (48 e^μ + 1) / 6`!
  have hWA_le : ∑ j ∈ S_A, 2 * ‖h j‖ ≤ 2 * (S_A.card : ℝ) := by
    calc ∑ j ∈ S_A, 2 * ‖h j‖ ≤ ∑ _j ∈ S_A, (2 : ℝ) :=
          Finset.sum_le_sum (fun j _ => by linarith [hnorm_h j])
      _ = 2 * (S_A.card : ℝ) := by simp [mul_comm]
  have hden_eq : (μ * (1 / 6) / (2 * Real.exp μ * 4 + 1 / 6)) = μ / (48 * Real.exp μ + 1) := by
    have h1 : 48 * Real.exp μ + 1 ≠ 0 := by positivity
    have h2 : 2 * Real.exp μ * 4 + 1 / 6 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hcoef2_eq : (2 * Real.exp μ * 4 + 1 / 6) / (Real.pi * μ * (1 / 6) * ((R + 1 : ℕ) : ℝ)) =
      (48 * Real.exp μ + 1) / (Real.pi * μ * ((R + 1 : ℕ) : ℝ)) := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hμne : μ ≠ 0 := ne_of_gt hμ
    have hr1 : ((R + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero R)
    field_simp [hpi, hμne, hr1]; ring
  have hcoef1_le : (2 * ∑ j ∈ S_A, 2 * ‖h j‖) / (Real.pi * 4 * ((R + 1 : ℕ) : ℝ)) ≤
      (S_A.card : ℝ) / (Real.pi * ((R + 1 : ℕ) : ℝ)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hr1 : 0 < ((R + 1 : ℕ) : ℝ) := by positivity
    calc (2 * ∑ j ∈ S_A, 2 * ‖h j‖) / (Real.pi * 4 * ((R + 1 : ℕ) : ℝ))
        ≤ (2 * (2 * (S_A.card : ℝ))) / (Real.pi * 4 * ((R + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (S_A.card : ℝ) / (Real.pi * ((R + 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hpi, ne_of_gt hr1]; ring
  dsimp only at hclust
  rw [hden_eq, hcoef2_eq] at hclust
  refine le_trans hclust ?_
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

end MassGapLocality.AKLTClustering
