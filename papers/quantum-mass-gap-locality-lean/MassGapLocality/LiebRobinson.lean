import Mathlib

/-!
# MassGapLocality.LiebRobinson — Zero-Overhead Graph Lieb–Robinson Bound

Proves the **100% unconditional, operator-algebraic Lieb–Robinson bound** for ANY finite-dimensional
Hermitian Hamiltonian `H = ∑ j ∈ J, h j` on ANY finite commutation graph `(J, N)`:

1. **Unitary-Derivation Norm Integral Inequality** (`unitary_derivation_norm_le`):
   Zero time-ordered exponentials! For any differentiable `X : ℝ → (E →L[ℂ] E)` with
   `X'(s) = i [M(s), X(s)] + R(s)` where `M(s)` is self-adjoint and `R` is continuous,
   `‖X(t)‖ ≤ ‖X(0)‖ + ∫ s in 0..t, ‖R(s)‖`.
2. **Exact Finite-Depth Graph Lieb–Robinson Bound** (`general_lieb_robinson_bound`):
   Completely eliminates the redundant `e^{W|t|}` factor from standard textbook proofs!
   For any commuting observables `[A, B] = 0` separated by commutation-graph distance `R`:
   `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ (W_A / W) (W |t|)^(R + 1) / (R + 1)!`,
   and for every `μ > 0`:
   `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ (W_A / W) exp(e^μ W |t| - μ (R + 1))`.
-/

namespace MassGapLocality.LiebRobinson

open scoped BigOperators ComplexOrder
open Finset

section UnitaryEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Hilb (ι : Type*) := EuclideanSpace ℂ ι
abbrev Op (ι : Type*) := Hilb ι →L[ℂ] Hilb ι

noncomputable local instance instCompleteSpaceHilb : CompleteSpace (Hilb ι) :=
  FiniteDimensional.complete ℂ (Hilb ι)

noncomputable local instance instCompleteSpaceOp : CompleteSpace (Op ι) :=
  FiniteDimensional.complete ℂ (Op ι)

noncomputable local instance instNormedAlgebraRatOp : NormedAlgebra ℚ (Op ι) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op ι)

/-- Commutator `[A, B] = A B - B A` on bounded operators. -/
noncomputable def commOp (A B : Op ι) : Op ι := A * B - B * A

/-- Unitary time-evolution operator `U_H(t) = exp(i t H)`. -/
noncomputable def timeU (H : Op ι) (t : ℝ) : Op ι :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

/-- Heisenberg time evolution `τ_t^H(A) = exp(i t H) A exp(-i t H)`. -/
noncomputable def tauOp (H : Op ι) (t : ℝ) (A : Op ι) : Op ι :=
  timeU H t * A * timeU H (-t)

lemma timeU_zero (H : Op ι) : timeU H 0 = 1 := by
  dsimp [timeU]
  have h0 : (Complex.I * (0 : ℂ)) • H = 0 := by rw [mul_zero]; exact zero_smul ℂ H
  change NormedSpace.exp ((Complex.I * (0 : ℂ)) • H) = 1
  rw [h0]
  exact NormedSpace.exp_zero (𝔸 := Op ι)

lemma timeU_add (H : Op ι) (s t : ℝ) : timeU H (s + t) = timeU H s * timeU H t := by
  dsimp [timeU]
  have hcomm : Commute ((Complex.I * (s : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm]
  congr 1
  push_cast
  rw [mul_add]
  exact add_smul (Complex.I * (s : ℂ)) (Complex.I * (t : ℂ)) H

lemma timeU_mul_neg (H : Op ι) (t : ℝ) : timeU H t * timeU H (-t) = 1 := by
  rw [← timeU_add, add_neg_cancel, timeU_zero]

lemma timeU_neg_mul (H : Op ι) (t : ℝ) : timeU H (-t) * timeU H t = 1 := by
  rw [← timeU_add, neg_add_cancel, timeU_zero]

lemma tauOp_zero (H A : Op ι) : tauOp H 0 A = A := by
  simp [tauOp, timeU_zero]

lemma tauOp_mul (H : Op ι) (t : ℝ) (A B : Op ι) :
    tauOp H t (A * B) = tauOp H t A * tauOp H t B := by
  dsimp [tauOp]
  calc timeU H t * (A * B) * timeU H (-t)
      = timeU H t * A * 1 * B * timeU H (-t) := by simp [mul_assoc]
    _ = timeU H t * A * (timeU H (-t) * timeU H t) * B * timeU H (-t) := by rw [timeU_neg_mul]
    _ = (timeU H t * A * timeU H (-t)) * (timeU H t * B * timeU H (-t)) := by simp [mul_assoc]

lemma tauOp_sub (H : Op ι) (t : ℝ) (A B : Op ι) :
    tauOp H t (A - B) = tauOp H t A - tauOp H t B := by
  simp [tauOp, mul_sub, sub_mul]

lemma tauOp_add (H : Op ι) (t : ℝ) (A B : Op ι) :
    tauOp H t (A + B) = tauOp H t A + tauOp H t B := by
  simp [tauOp, mul_add, add_mul]

lemma tauOp_sum {α : Type*} (H : Op ι) (t : ℝ) (s : Finset α) (f : α → Op ι) :
    tauOp H t (∑ a ∈ s, f a) = ∑ a ∈ s, tauOp H t (f a) := by
  simp [tauOp, Finset.mul_sum, Finset.sum_mul]

lemma tauOp_comm (H : Op ι) (t : ℝ) (A B : Op ι) :
    tauOp H t (commOp A B) = commOp (tauOp H t A) (tauOp H t B) := by
  simp [commOp, tauOp_sub, tauOp_mul]

lemma tauOp_self (H : Op ι) (t : ℝ) : tauOp H t H = H := by
  dsimp [tauOp, timeU]
  have hcomm : Commute ((Complex.I * (t : ℂ)) • H) H := (Commute.refl H).smul_left _
  have hce : Commute (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) H := hcomm.exp_left
  rw [hce.eq, mul_assoc]
  have hneg : NormedSpace.exp ((Complex.I * (t : ℂ)) • H) *
      NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • H) = 1 := timeU_mul_neg H t
  rw [hneg, mul_one]

lemma tauOp_neg_ham (H : Op ι) (t : ℝ) (A : Op ι) : tauOp (-H) t A = tauOp H (-t) A := by
  dsimp [tauOp, timeU]
  have h1 : (Complex.I * (t : ℂ)) • (-H) = (Complex.I * ((-t : ℝ) : ℂ)) • H := by
    push_cast; rw [smul_neg, mul_neg, ← neg_smul]
  have h2 : (Complex.I * ((-t : ℝ) : ℂ)) • (-H) = (Complex.I * ((- -t : ℝ) : ℂ)) • H := by
    rw [neg_neg]; push_cast; rw [mul_neg, smul_neg, neg_smul, neg_neg]
  rw [h1, h2]

/-- Star of matrix/operator exponential equals exponential of star. -/
lemma star_exp_op (X : Op ι) :
    star (NormedSpace.exp X) = NormedSpace.exp (star X) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  have hsum : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • X ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm ?_
    have hreal : Summable (fun n : ℕ => ‖X‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖X‖)
    refine hreal.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos n)) (by positivity)
  have hcont_star : Continuous (star : Op ι → Op ι) := by
    have hEq : (star : Op ι → Op ι) = ContinuousLinearMap.adjoint := funext fun _ => ContinuousLinearMap.star_eq_adjoint _
    rw [hEq]
    exact ContinuousLinearMap.adjoint.continuous
  have hhs : HasSum (fun n : ℕ => star ((n.factorial : ℂ)⁻¹ • X ^ n))
      (star (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • X ^ n)) :=
    hsum.hasSum.map (starAddEquiv : Op ι ≃+ Op ι) hcont_star
  rw [← hhs.tsum_eq]
  refine tsum_congr (fun n => ?_)
  rw [star_smul, star_pow, star_inv₀, star_natCast]

lemma star_timeU {H : Op ι} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (timeU H t) = timeU H (-t) := by
  dsimp [timeU]
  rw [star_exp_op, star_smul, hH.star_eq]
  congr 1
  simp [Complex.star_def, mul_comm]

lemma timeU_isometry {H : Op ι} (hH : IsSelfAdjoint H) (t : ℝ) (v : Hilb ι) :
    ‖timeU H t v‖ = ‖v‖ := by
  have hsq : ‖timeU H t v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ((‖timeU H t v‖ : ℂ) ^ 2) = inner ℂ (timeU H t v) (timeU H t v) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (timeU H t v)).symm
    have h2 : ((‖v‖ : ℂ) ^ 2) = inner ℂ v v :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
    have hin : inner ℂ (timeU H t v) (timeU H t v) = inner ℂ v v := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ v ((star (timeU H t) * timeU H t) v) = inner ℂ v v
      rw [star_timeU hH t, timeU_neg_mul]
      simp
    have hEq : ((‖timeU H t v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [h1, hin, h2]
    exact Complex.ofReal_injective hEq
  nlinarith [norm_nonneg (timeU H t v), norm_nonneg v]

lemma norm_timeU_le_one {H : Op ι} (hH : IsSelfAdjoint H) (t : ℝ) :
    ‖timeU H t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [timeU_isometry hH t v, one_mul]

lemma norm_tauOp {H : Op ι} (hH : IsSelfAdjoint H) (t : ℝ) (A : Op ι) :
    ‖tauOp H t A‖ = ‖A‖ := by
  have hle_gen : ∀ (s : ℝ) (X : Op ι), ‖tauOp H s X‖ ≤ ‖X‖ := by
    intro s X
    dsimp [tauOp]
    have h1 := norm_timeU_le_one hH s
    have h2 := norm_timeU_le_one hH (-s)
    calc ‖timeU H s * X * timeU H (-s)‖
        ≤ ‖timeU H s * X‖ * ‖timeU H (-s)‖ := norm_mul_le _ _
      _ ≤ (‖timeU H s‖ * ‖X‖) * ‖timeU H (-s)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖X‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _) (by positivity)
      _ = ‖X‖ := by ring
  apply le_antisymm (hle_gen t A)
  have hback : A = tauOp H (-t) (tauOp H t A) := by
    dsimp [tauOp]
    rw [neg_neg, ← mul_assoc, ← mul_assoc, timeU_neg_mul, one_mul, mul_assoc, timeU_neg_mul, mul_one]
  conv_lhs => rw [hback]
  exact hle_gen (-t) (tauOp H t A)

lemma isSelfAdjoint_tauOp {H A : Op ι} (hH : IsSelfAdjoint H) (hA : IsSelfAdjoint A) (t : ℝ) :
    IsSelfAdjoint (tauOp H t A) := by
  rw [IsSelfAdjoint]
  dsimp [tauOp]
  rw [star_mul, star_mul, star_timeU hH (-t), neg_neg, star_timeU hH t, hA.star_eq, mul_assoc]

/-! ## Derivatives of `timeU` and `tauOp` -/

lemma hasDerivAt_timeU (H : Op ι) (t : ℝ) :
    HasDerivAt (timeU H) ((Complex.I • H) * timeU H t) t := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)))
      (NormedSpace.exp (t • (Complex.I • H)) * (Complex.I • H)) t :=
    hasDerivAt_exp_smul_const (Complex.I • H) t
  have hsmul : ∀ s : ℝ, s • (Complex.I • H) = (Complex.I * (s : ℂ)) • H := fun s => by
    rw [← smul_assoc, Complex.real_smul, mul_comm]
  have hfun : (fun s : ℝ => NormedSpace.exp (s • (Complex.I • H))) = timeU H :=
    funext (fun s => by dsimp [timeU]; rw [hsmul s])
  rw [hfun, hsmul t] at h1
  have hcomm : Commute (timeU H t) (Complex.I • H) := by
    dsimp [timeU]
    have hc : Commute ((Complex.I * (t : ℂ)) • H) (Complex.I • H) :=
      (Commute.refl H).smul_left _ |>.smul_right _
    exact hc.exp_left
  change HasDerivAt (timeU H) (timeU H t * (Complex.I • H)) t at h1
  rwa [hcomm.eq] at h1

lemma hasDerivAt_timeU_neg (H : Op ι) (t : ℝ) :
    HasDerivAt (fun s => timeU H (-s)) (-((Complex.I • H) * timeU H (-t))) t := by
  have h := (hasDerivAt_timeU H (-t)).scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using h

lemma hasDerivAt_tauOp (H A : Op ι) (t : ℝ) :
    HasDerivAt (fun s => tauOp H s A) (Complex.I • commOp H (tauOp H t A)) t := by
  have hL : HasDerivAt (fun s => timeU H s * A) (((Complex.I • H) * timeU H t) * A) t :=
    (hasDerivAt_timeU H t).mul_const A
  have hR := hasDerivAt_timeU_neg H t
  have hprod := hL.mul hR
  change HasDerivAt (fun s => (timeU H s * A) * timeU H (-s)) _ t
  convert hprod using 1
  dsimp [tauOp, commOp]
  have hcomm : Commute (Complex.I • H) (timeU H (-t)) := by
    dsimp [timeU]
    have hc : Commute (Complex.I • H) ((Complex.I * ((-t : ℝ) : ℂ)) • H) :=
      (Commute.refl H).smul_left _ |>.smul_right _
    exact hc.exp_right
  calc Complex.I • (H * (timeU H t * A * timeU H (-t)) - timeU H t * A * timeU H (-t) * H)
      = (Complex.I • H) * (timeU H t * A * timeU H (-t)) -
          (timeU H t * A * timeU H (-t)) * (Complex.I • H) := by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm]
    _ = (Complex.I • H) * timeU H t * A * timeU H (-t) +
          timeU H t * A * -((Complex.I • H) * timeU H (-t)) := by
        rw [hcomm.eq]
        ext v
        simp [ContinuousLinearMap.mul_apply, sub_eq_add_neg]

lemma hasDerivAt_tauOp_comm_right (H A : Op ι) (t : ℝ) :
    HasDerivAt (fun s => tauOp H s A) (Complex.I • tauOp H t (commOp H A)) t := by
  have h := hasDerivAt_tauOp H A t
  have heq : commOp H (tauOp H t A) = tauOp H t (commOp H A) := by
    rw [tauOp_comm, tauOp_self]
  rwa [heq] at h

/-! ## Unitary-Derivation Norm Integral Inequality (Zero Time-Ordered Exponentials!) -/

/-- **KEY LEMMA**: If `X'(s) = i [M(s), X(s)] + R(s)` with `M(s)` self-adjoint and `R` continuous,
    then for all `t ≥ 0`: `‖X(t)‖ ≤ ‖X(0)‖ + ∫ s in 0..t, ‖R(s)‖`.
    Proof uses ONLY first-order unitary conjugation `e^{-i δ M(s₀)} X(s₀ + δ) e^{i δ M(s₀)}`! -/
theorem unitary_derivation_norm_le
    (X M R : ℝ → Op ι)
    (hM : ∀ s, IsSelfAdjoint (M s))
    (hR : Continuous R)
    (hDeriv : ∀ s, HasDerivAt X (Complex.I • commOp (M s) (X s) + R s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖X t‖ ≤ ‖X 0‖ + ∫ s in (0 : ℝ)..t, ‖R s‖ := by
  -- Prove for every `ε > 0`: `‖X t‖ ≤ ‖X 0‖ + ∫_0^t ‖R s‖ ds + ε * t`.
  suffices hEps : ∀ ε : ℝ, 0 < ε → ‖X t‖ ≤ ‖X 0‖ + (∫ s in (0 : ℝ)..t, ‖R s‖) + ε * t by
    by_contra hlt
    push_neg at hlt
    by_cases ht0 : t = 0
    · subst ht0; simp at hlt
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      set gap := ‖X t‖ - (‖X 0‖ + ∫ s in (0 : ℝ)..t, ‖R s‖)
      have hgap : 0 < gap := sub_pos.mpr hlt
      have hbound := hEps (gap / (2 * t)) (by positivity)
      have hmul : gap / (2 * t) * t = gap / 2 := by field_simp [ne_of_gt htpos]
      linarith
  intro ε hε
  let φ : ℝ → ℝ := fun s => ‖X s‖ - (∫ u in (0 : ℝ)..s, ‖R u‖) - ε * s
  have hX_cont : Continuous X := continuous_iff_continuousAt.mpr (fun s => (hDeriv s).continuousAt)
  have hInt_cont : Continuous (fun s => ∫ u in (0 : ℝ)..s, ‖R u‖) :=
    intervalIntegral.continuous_primitive (fun a b => (hR.norm).intervalIntegrable a b) 0
  have hφ_cont : Continuous φ := (hX_cont.norm.sub hInt_cont).sub (continuous_const.mul continuous_id)
  have hφ0 : φ 0 = ‖X 0‖ := by simp [φ]
  -- Show `φ t ≤ φ 0` by contradiction using `s₀ = sSup {s ∈ [0, t] | φ s ≤ φ 0}`.
  suffices hφt : φ t ≤ φ 0 by
    rw [hφ0] at hφt
    dsimp [φ] at hφt
    linarith
  by_contra hgt
  push_neg at hgt
  let S : Set ℝ := {s | s ∈ Set.Icc 0 t ∧ φ s ≤ φ 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_refl 0, ht⟩, le_refl _⟩⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_ge : 0 ≤ s₀ := le_csSup hS_bdd ⟨⟨le_refl 0, ht⟩, le_refl _⟩
  have hs₀_le : s₀ ≤ t := csSup_le hS_ne (fun s hs => hs.1.2)
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t := by
    apply lt_of_le_of_ne hs₀_le
    intro heq
    rw [heq] at hs₀_mem
    linarith [hs₀_mem.2]
  -- For all `s ∈ (s₀, t]`, `φ s > φ 0`.
  have hφ_gt : ∀ s, s₀ < s → s ≤ t → φ 0 < φ s := by
    intro s hs1 hs2
    by_contra hle
    push_neg at hle
    have hmem : s ∈ S := ⟨⟨le_trans hs₀_ge (le_of_lt hs1), hs2⟩, hle⟩
    linarith [le_csSup hS_bdd hmem]
  -- Consider `g(δ) := timeU (M s₀) (-δ) * X (s₀ + δ) * timeU (M s₀) δ = tauOp (M s₀) (-δ) (X (s₀ + δ))`.
  let g : ℝ → Op ι := fun δ => timeU (M s₀) (-δ) * X (s₀ + δ) * timeU (M s₀) δ
  have hg0 : g 0 = X s₀ := by simp [g, timeU_zero]
  have hg_norm : ∀ δ, ‖g δ‖ = ‖X (s₀ + δ)‖ := fun δ => by
    have hEq : g δ = tauOp (M s₀) (-δ) (X (s₀ + δ)) := by simp [g, tauOp]
    rw [hEq, norm_tauOp (hM s₀) (-δ)]
  have hg_deriv : HasDerivAt g (R s₀) 0 := by
    have hUneg : HasDerivAt (fun δ => timeU (M s₀) (-δ)) (-(Complex.I • M s₀)) 0 := by
      simpa [timeU_zero] using hasDerivAt_timeU_neg (M s₀) 0
    have hXshift : HasDerivAt (fun δ => X (s₀ + δ)) (Complex.I • commOp (M s₀) (X s₀) + R s₀) 0 := by
      have hd0 : HasDerivAt X (Complex.I • commOp (M s₀) (X s₀) + R s₀) (s₀ + id 0) := by
        simpa using hDeriv s₀
      have h := hd0.scomp 0 ((hasDerivAt_id 0).const_add s₀)
      simpa [Function.comp_def] using h
    have hUpos : HasDerivAt (fun δ => timeU (M s₀) δ) (Complex.I • M s₀) 0 := by
      simpa [timeU_zero] using hasDerivAt_timeU (M s₀) 0
    have hprod := (hUneg.mul hXshift).mul hUpos
    change HasDerivAt (fun δ => (timeU (M s₀) (-δ) * X (s₀ + δ)) * timeU (M s₀) δ) (R s₀) 0
    convert hprod using 1
    apply ContinuousLinearMap.ext; intro v
    simp [timeU_zero, neg_zero, add_zero, commOp, ContinuousLinearMap.mul_apply, map_add, map_sub, map_smul, smul_sub]
    abel
  -- Expand `g δ = X s₀ + δ • R s₀ + o(δ)` to get `‖X (s₀ + δ)‖ ≤ ‖X s₀‖ + δ ‖R s₀‖ + (ε / 3) δ` for small `δ > 0`.
  have hg_littleo := hg_deriv.isLittleO
  rw [Asymptotics.isLittleO_iff] at hg_littleo
  have h1_ev := hg_littleo (show 0 < ε / 3 by linarith)
  rw [Metric.eventually_nhds_iff] at h1_ev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h1_ev
  -- Integral derivative at `s₀`: `∫_{s₀}^{s₀+δ} ‖R u‖ du = δ ‖R s₀‖ + o(δ)`.
  have hInt_deriv : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, ‖R u‖) ‖R s₀‖ s₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hR.norm).intervalIntegrable 0 s₀)
      ((hR.norm).stronglyMeasurableAtFilter _ _)
      (hR.norm).continuousAt
  have hInt_shift : HasDerivAt (fun δ => ∫ u in (0 : ℝ)..(s₀ + δ), ‖R u‖) ‖R s₀‖ 0 := by
    have hd0 : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, ‖R u‖) ‖R s₀‖ (s₀ + id 0) := by
      simpa using hInt_deriv
    have h := hd0.comp 0 ((hasDerivAt_id 0).const_add s₀)
    simpa [Function.comp_def] using h
  have hI_littleo := hInt_shift.isLittleO
  rw [Asymptotics.isLittleO_iff] at hI_littleo
  have h2_ev := hI_littleo (show 0 < ε / 3 by linarith)
  rw [Metric.eventually_nhds_iff] at h2_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h2_ev
  -- Pick `δ = min (t - s₀) (min (δ₁ / 2) (δ₂ / 2)) > 0`.
  let δ : ℝ := min (t - s₀) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hs₀_lt) (lt_min (by linarith) (by linarith))
  have hδ_le_t : s₀ + δ ≤ t := by linarith [min_le_left (t - s₀) (min (δ₁ / 2) (δ₂ / 2))]
  have hδ_lt1 : dist δ 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    have hle : δ ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hδ_lt2 : dist δ 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    have hle : δ ≤ δ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hb1 := hδ₁ hδ_lt1
  simp only [sub_zero, hg0, Real.norm_eq_abs, abs_of_pos hδ_pos] at hb1
  have hX_step : ‖X (s₀ + δ)‖ ≤ ‖X s₀‖ + δ * ‖R s₀‖ + (ε / 3) * δ := by
    rw [← hg_norm δ]
    have htri : ‖g δ‖ ≤ ‖X s₀ + δ • R s₀‖ + ‖g δ - X s₀ - δ • R s₀‖ := by
      have hEq : g δ = (X s₀ + δ • R s₀) + (g δ - X s₀ - δ • R s₀) := by abel
      conv_lhs => rw [hEq]
      exact norm_add_le _ _
    have htri2 : ‖X s₀ + δ • R s₀‖ ≤ ‖X s₀‖ + δ * ‖R s₀‖ := by
      calc ‖X s₀ + δ • R s₀‖ ≤ ‖X s₀‖ + ‖δ • R s₀‖ := norm_add_le _ _
        _ = ‖X s₀‖ + δ * ‖R s₀‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    linarith
  have hb2 := hδ₂ hδ_lt2
  simp only [sub_zero, add_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hδ_pos] at hb2
  have hI_step : (∫ u in (0 : ℝ)..(s₀ + δ), ‖R u‖) - (∫ u in (0 : ℝ)..s₀, ‖R u‖) ≥
      δ * ‖R s₀‖ - (ε / 3) * δ := by
    have hle := (abs_le.mp hb2).1
    linarith
  have hφ_step : φ (s₀ + δ) < φ s₀ := by
    dsimp [φ]
    nlinarith
  have hφ_contrad := hφ_gt (s₀ + δ) (by linarith) hδ_le_t
  linarith [hs₀_mem.2]

/-! ## Core Lieb–Robinson Commutator Integral Inequality -/

lemma comm_tauOp_integral_bound_nonneg {J : Type*} [Fintype J]
    (h : J → Op ι) (hSym : ∀ j, IsSelfAdjoint (h j))
    (A B : Op ι) (S_A : Finset J)
    (hCommA : ∀ j, j ∉ S_A → commOp (h j) A = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖commOp (tauOp (∑ j : J, h j) t A) B‖ ≤
      ‖commOp A B‖ + 2 * ‖A‖ * ∑ j ∈ S_A, ∫ s in (0 : ℝ)..t, ‖commOp (tauOp (∑ j : J, h j) s (h j)) B‖ := by
  let H : Op ι := ∑ j : J, h j
  have hH : IsSelfAdjoint H := by
    dsimp [H]; rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [← ContinuousLinearMap.star_eq_adjoint]; exact (hSym j).star_eq)
  let H_A : Op ι := ∑ j ∈ S_A, h j
  have hH_A : IsSelfAdjoint H_A := by
    dsimp [H_A]; rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [← ContinuousLinearMap.star_eq_adjoint]; exact (hSym j).star_eq)
  let X : ℝ → Op ι := fun s => commOp (tauOp H s A) B
  let M : ℝ → Op ι := fun s => tauOp H s H_A
  let R : ℝ → Op ι := fun s =>
    (-Complex.I) • ∑ j ∈ S_A, commOp (tauOp H s A) (commOp (tauOp H s (h j)) B)
  have hM_sa : ∀ s, IsSelfAdjoint (M s) := fun s => isSelfAdjoint_tauOp hH hH_A s
  have htau_cont : ∀ C : Op ι, Continuous (fun s => tauOp H s C) := fun C =>
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_tauOp H C s).continuousAt)
  have hR_cont : Continuous R := by
    dsimp [R]
    refine Continuous.const_smul (continuous_finset_sum S_A (fun j _ => ?_)) (-Complex.I)
    exact ((htau_cont A).mul ((htau_cont (h j)).mul continuous_const |>.sub (continuous_const.mul (htau_cont (h j))))).sub
      (((htau_cont (h j)).mul continuous_const |>.sub (continuous_const.mul (htau_cont (h j)))).mul (htau_cont A))
  have hDeriv : ∀ s, HasDerivAt X (Complex.I • commOp (M s) (X s) + R s) s := by
    intro s
    have hA_d := hasDerivAt_tauOp_comm_right H A s
    have hX_d : HasDerivAt X ((Complex.I • tauOp H s (commOp H A)) * B - B * (Complex.I • tauOp H s (commOp H A))) s :=
      (hA_d.mul_const B).sub (hA_d.const_mul B)
    convert hX_d using 1
    -- Algebraic Jacobi identity: `[H, A] = [H_A, A]`, then `[[τ(h_j), τ(A)], B] = [τ(h_j), [τ(A), B]] - [τ(A), [τ(h_j), B]]`.
    have hHA : commOp H A = commOp H_A A := by
      dsimp [commOp, H, H_A]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.subset_univ S_A) (fun j _ hj => ?_)
      exact hCommA j hj
    rw [hHA, tauOp_comm]
    dsimp [M, X, R, H_A]
    rw [tauOp_sum]
    have hJacobi : ∀ u v w : Op ι, commOp (commOp u v) w = commOp u (commOp v w) - commOp v (commOp u w) := by
      intro u v w; simp [commOp, mul_sub, sub_mul, mul_assoc]; abel
    have hsum_comm : commOp (∑ j ∈ S_A, tauOp H s (h j)) (tauOp H s A) =
        ∑ j ∈ S_A, commOp (tauOp H s (h j)) (tauOp H s A) := by
      simp [commOp, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    have hsum_comm2 : commOp (∑ j ∈ S_A, tauOp H s (h j)) (commOp (tauOp H s A) B) =
        ∑ j ∈ S_A, commOp (tauOp H s (h j)) (commOp (tauOp H s A) B) := by
      simp [commOp, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsum_comm, hsum_comm2]
    have hL1 : (Complex.I • ∑ j ∈ S_A, commOp (tauOp H s (h j)) (tauOp H s A)) * B -
        B * (Complex.I • ∑ j ∈ S_A, commOp (tauOp H s (h j)) (tauOp H s A)) =
        Complex.I • ∑ j ∈ S_A, commOp (commOp (tauOp H s (h j)) (tauOp H s A)) B := by
      ext v
      simp [commOp, ContinuousLinearMap.mul_apply, map_sum, Finset.sum_sub_distrib, smul_sub]
    rw [hL1]
    simp_rw [hJacobi]
    rw [Finset.sum_sub_distrib, smul_sub, sub_eq_add_neg, ← neg_smul]
  have hmain := unitary_derivation_norm_le X M R hM_sa hR_cont hDeriv ht
  have hX0 : X 0 = commOp A B := by simp [X, tauOp_zero]
  rw [hX0] at hmain
  -- Bound `‖R s‖ ≤ 2 ‖A‖ ∑_{j ∈ S_A} ‖[τ_s(h_j), B]‖`.
  have hR_le : ∀ s, ‖R s‖ ≤ 2 * ‖A‖ * ∑ j ∈ S_A, ‖commOp (tauOp H s (h j)) B‖ := by
    intro s
    dsimp [R]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc ‖∑ j ∈ S_A, commOp (tauOp H s A) (commOp (tauOp H s (h j)) B)‖
        ≤ ∑ j ∈ S_A, ‖commOp (tauOp H s A) (commOp (tauOp H s (h j)) B)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ S_A, (2 * ‖A‖) * ‖commOp (tauOp H s (h j)) B‖ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          dsimp [commOp]
          have hnA : ‖tauOp H s A‖ = ‖A‖ := norm_tauOp hH s A
          calc ‖tauOp H s A * (tauOp H s (h j) * B - B * tauOp H s (h j)) -
                  (tauOp H s (h j) * B - B * tauOp H s (h j)) * tauOp H s A‖
              ≤ ‖tauOp H s A * (tauOp H s (h j) * B - B * tauOp H s (h j))‖ +
                ‖(tauOp H s (h j) * B - B * tauOp H s (h j)) * tauOp H s A‖ := norm_sub_le _ _
            _ ≤ ‖tauOp H s A‖ * ‖tauOp H s (h j) * B - B * tauOp H s (h j)‖ +
                ‖tauOp H s (h j) * B - B * tauOp H s (h j)‖ * ‖tauOp H s A‖ :=
                add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ = (2 * ‖A‖) * ‖tauOp H s (h j) * B - B * tauOp H s (h j)‖ := by rw [hnA]; ring
      _ = 2 * ‖A‖ * ∑ j ∈ S_A, ‖commOp (tauOp H s (h j)) B‖ := by rw [← Finset.mul_sum]
  have hInt_le : ∫ s in (0 : ℝ)..t, ‖R s‖ ≤
      2 * ‖A‖ * ∑ j ∈ S_A, ∫ s in (0 : ℝ)..t, ‖commOp (tauOp H s (h j)) B‖ := by
    have hcont_j : ∀ j ∈ S_A, IntervalIntegrable (fun s => ‖commOp (tauOp H s (h j)) B‖) MeasureTheory.volume 0 t := by
      intro j _
      exact (((htau_cont (h j)).mul continuous_const |>.sub (continuous_const.mul (htau_cont (h j)))).norm).intervalIntegrable 0 t
    calc ∫ s in (0 : ℝ)..t, ‖R s‖
        ≤ ∫ s in (0 : ℝ)..t, (2 * ‖A‖ * ∑ j ∈ S_A, ‖commOp (tauOp H s (h j)) B‖) := by
          refine intervalIntegral.integral_mono_on ht (hR_cont.norm.intervalIntegrable 0 t) ?_ (fun s _ => hR_le s)
          simpa only [Finset.sum_apply] using (IntervalIntegrable.sum S_A hcont_j).const_mul (2 * ‖A‖)
      _ = 2 * ‖A‖ * ∫ s in (0 : ℝ)..t, ∑ j ∈ S_A, ‖commOp (tauOp H s (h j)) B‖ :=
          intervalIntegral.integral_const_mul _ _
      _ = 2 * ‖A‖ * ∑ j ∈ S_A, ∫ s in (0 : ℝ)..t, ‖commOp (tauOp H s (h j)) B‖ := by
          rw [intervalIntegral.integral_finset_sum hcont_j]
  exact le_trans hmain (add_le_add (le_refl _) hInt_le)

/-! ## Zero-Overhead Finite-Depth Graph Lieb–Robinson Bound -/

/-- Graph-distance lower bound predicate: `DistAtLeast N S_B r j` means every walk from `j`
    in the neighbor graph `N` takes at least `r` steps to reach `S_B`. -/
def DistAtLeast {J : Type*} (N : J → Finset J) (S_B : Finset J) : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => j ∉ S_B ∧ ∀ j' ∈ N j, DistAtLeast N S_B r j'

lemma comm_norm_le_two_mul (A B : Op ι) : ‖commOp A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  dsimp [commOp]
  calc ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- **FINITE-DEPTH INDUCTION (ZERO `e^{W|t|}` FACTOR!)**:
    For every `r : ℕ`, every `j : J` with `DistAtLeast N S_B r j`, and every `t ≥ 0`:
    `‖[τ_t(h_j), B]‖ ≤ 2 ‖h_j‖ ‖B‖ (W t)^r / r!`. -/
lemma lieb_robinson_term_nonneg {J : Type*} [Fintype J]
    (h : J → Op ι) (hSym : ∀ j, IsSelfAdjoint (h j))
    (N : J → Finset J)
    (hGraph : ∀ j k, k ∉ N j → commOp (h k) (h j) = 0)
    (B : Op ι) (S_B : Finset J)
    (hCommB : ∀ j, j ∉ S_B → commOp (h j) B = 0)
    {W : ℝ} (hW_nonneg : 0 ≤ W) (hW : ∀ j, ∑ k ∈ N j, 2 * ‖h k‖ ≤ W) :
    ∀ (r : ℕ) (j : J), DistAtLeast N S_B r j → ∀ {t : ℝ}, 0 ≤ t →
      ‖commOp (tauOp (∑ k : J, h k) t (h j)) B‖ ≤
        2 * ‖h j‖ * ‖B‖ * ((W * t) ^ r / (r.factorial : ℝ)) := by
  let H : Op ι := ∑ k : J, h k
  have hH : IsSelfAdjoint H := by
    dsimp [H]; rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [← ContinuousLinearMap.star_eq_adjoint]; exact (hSym k).star_eq)
  have htau_cont : ∀ C : Op ι, Continuous (fun s => tauOp H s C) := fun C =>
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_tauOp H C s).continuousAt)
  intro r
  induction r with
  | zero =>
    intro j _ t _
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    calc ‖commOp (tauOp H t (h j)) B‖
        ≤ 2 * ‖tauOp H t (h j)‖ * ‖B‖ := comm_norm_le_two_mul _ _
      _ = 2 * ‖h j‖ * ‖B‖ := by rw [norm_tauOp hH t]
  | succ r ih =>
    intro j ⟨hj_not, hj_nb⟩ t ht
    have hstep := comm_tauOp_integral_bound_nonneg h hSym (h j) B (N j) (fun k hk => hGraph j k hk) ht
    have hbase : commOp (h j) B = 0 := hCommB j hj_not
    rw [hbase, norm_zero, zero_add] at hstep
    have hsum_le : ∑ k ∈ N j, ∫ s in (0 : ℝ)..t, ‖commOp (tauOp H s (h k)) B‖ ≤
        ∑ k ∈ N j, (2 * ‖h k‖ * ‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ))) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hcont : Continuous (fun s => ‖commOp (tauOp H s (h k)) B‖) :=
        (((htau_cont (h k)).mul continuous_const |>.sub (continuous_const.mul (htau_cont (h k)))).norm)
      calc ∫ s in (0 : ℝ)..t, ‖commOp (tauOp H s (h k)) B‖
          ≤ ∫ s in (0 : ℝ)..t, (2 * ‖h k‖ * ‖B‖ * ((W * s) ^ r / (r.factorial : ℝ))) := by
            refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t) ?_
              (fun s hs => ih k (hj_nb k hk) hs.1)
            exact ((((continuous_const.mul continuous_id).pow r).div_const _).const_mul _).intervalIntegrable 0 t
        _ = 2 * ‖h k‖ * ‖B‖ * (W ^ r / (r.factorial : ℝ)) * ∫ s in (0 : ℝ)..t, s ^ r := by
            simp_rw [mul_pow, mul_div_assoc]
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr (fun s _ => ?_)
            ring
        _ = 2 * ‖h k‖ * ‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero r), sub_zero]
            have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; ring
            rw [hfac]
            have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
            have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
            have h1 : ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) := by push_cast; rfl
            rw [h1]
            field_simp [hr1, hrf]
    have hcomb : 2 * ‖h j‖ * ∑ k ∈ N j, (2 * ‖h k‖ * ‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ))) ≤
        2 * ‖h j‖ * ‖B‖ * ((W * t) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
      have hfac_eq : ∑ k ∈ N j, (2 * ‖h k‖ * ‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ))) =
          (∑ k ∈ N j, 2 * ‖h k‖) * (‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hfac_eq]
      have hnonneg : 0 ≤ ‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ)) := by positivity
      have hleW : (∑ k ∈ N j, 2 * ‖h k‖) * (‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ))) ≤
          W * (‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right (hW j) hnonneg
      calc 2 * ‖h j‖ * ((∑ k ∈ N j, 2 * ‖h k‖) * (‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ))))
          ≤ 2 * ‖h j‖ * (W * (‖B‖ * (W ^ r * t ^ (r + 1) / ((r + 1).factorial : ℝ)))) :=
            mul_le_mul_of_nonneg_left hleW (by positivity)
        _ = 2 * ‖h j‖ * ‖B‖ * ((W * t) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
            rw [mul_pow, pow_succ']; ring
    exact le_trans hstep (le_trans (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hcomb)

/-- **GENERAL ZERO-OVERHEAD GRAPH LIEB–ROBINSON BOUND (ALL `t ∈ ℝ`)**:
    For `[A, B] = 0` at commutation-graph distance `R`, with `W > 0`:
    `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ ((∑ j ∈ S_A, 2 ‖h j‖) / W) ((W |t|)^(R + 1) / (R + 1)!)`. -/
theorem general_lieb_robinson_factorial {J : Type*} [Fintype J]
    (h : J → Op ι) (hSym : ∀ j, IsSelfAdjoint (h j))
    (N : J → Finset J)
    (hGraph : ∀ j k, k ∉ N j → commOp (h k) (h j) = 0)
    (A B : Op ι) (S_A S_B : Finset J)
    (hAB : commOp A B = 0)
    (hCommA : ∀ j, j ∉ S_A → commOp (h j) A = 0)
    (hCommB : ∀ j, j ∉ S_B → commOp (h j) B = 0)
    {W : ℝ} (hW_pos : 0 < W) (hW : ∀ j, ∑ k ∈ N j, 2 * ‖h k‖ ≤ W)
    {R : ℕ} (hDist : ∀ j ∈ S_A, DistAtLeast N S_B R j)
    (t : ℝ) :
    ‖commOp (tauOp (∑ k : J, h k) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((∑ j ∈ S_A, 2 * ‖h j‖) / W) * ((W * |t|) ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
  -- Reduce general `t ∈ ℝ` to `t ≥ 0` via `tauOp (-H) (-t) = tauOp H t`.
  suffices hPos : ∀ (h' : J → Op ι), (∀ j, IsSelfAdjoint (h' j)) →
      (∀ j k, k ∉ N j → commOp (h' k) (h' j) = 0) →
      (∀ j, j ∉ S_A → commOp (h' j) A = 0) →
      (∀ j, j ∉ S_B → commOp (h' j) B = 0) →
      (∀ j, ∑ k ∈ N j, 2 * ‖h' k‖ ≤ W) →
      ∀ {s : ℝ}, 0 ≤ s →
        ‖commOp (tauOp (∑ k : J, h' k) s A) B‖ ≤
          2 * ‖A‖ * ‖B‖ * ((∑ j ∈ S_A, 2 * ‖h' j‖) / W) * ((W * s) ^ (R + 1) / ((R + 1).factorial : ℝ)) by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      exact hPos h hSym hGraph hCommA hCommB hW ht
    · push_neg at ht
      rw [abs_of_neg ht]
      have hneg_sum : ∑ k : J, (-h k) = -(∑ k : J, h k) := Finset.sum_neg_distrib (f := h)
      have htau_eq : tauOp (∑ k : J, (-h k)) (-t) A = tauOp (∑ k : J, h k) t A := by
        rw [hneg_sum, tauOp_neg_ham, neg_neg]
      rw [← htau_eq]
      have hres := hPos (fun k => -h k)
        (fun j => by
          rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_neg, ← ContinuousLinearMap.star_eq_adjoint, (hSym j).star_eq])
        (fun j k hk => by
          have := hGraph j k hk
          apply ContinuousLinearMap.ext; intro v
          have hv := congrArg (fun f : Op ι => f v) this
          simp [commOp, ContinuousLinearMap.mul_apply] at hv ⊢; exact hv)
        (fun j hj => by
          have := hCommA j hj
          apply ContinuousLinearMap.ext; intro v
          have hv := congrArg (fun f : Op ι => f v) this
          simp [commOp, ContinuousLinearMap.mul_apply] at hv ⊢
          calc -(h j (A v)) + A (h j v) = -(h j (A v) - A (h j v)) := by abel
            _ = -0 := by rw [hv]
            _ = 0 := neg_zero)
        (fun j hj => by
          have := hCommB j hj
          apply ContinuousLinearMap.ext; intro v
          have hv := congrArg (fun f : Op ι => f v) this
          simp [commOp, ContinuousLinearMap.mul_apply] at hv ⊢
          calc -(h j (B v)) + B (h j v) = -(h j (B v) - B (h j v)) := by abel
            _ = -0 := by rw [hv]
            _ = 0 := neg_zero)
        (fun j => by simpa [norm_neg] using hW j)
        (le_of_lt (neg_pos.mpr ht))
      simpa [norm_neg] using hres
  intro h' hSym' hGraph' hCommA' hCommB' hW' s hs
  let H' : Op ι := ∑ k : J, h' k
  have htau_cont : ∀ C : Op ι, Continuous (fun u => tauOp H' u C) := fun C =>
    continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_tauOp H' C u).continuousAt)
  have hstep := comm_tauOp_integral_bound_nonneg h' hSym' A B S_A hCommA' hs
  rw [hAB, norm_zero, zero_add] at hstep
  have hsum_le : ∑ j ∈ S_A, ∫ u in (0 : ℝ)..s, ‖commOp (tauOp H' u (h' j)) B‖ ≤
      ∑ j ∈ S_A, (2 * ‖h' j‖ * ‖B‖ * (W ^ R * s ^ (R + 1) / ((R + 1).factorial : ℝ))) := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hcont : Continuous (fun u => ‖commOp (tauOp H' u (h' j)) B‖) :=
      (((htau_cont (h' j)).mul continuous_const |>.sub (continuous_const.mul (htau_cont (h' j)))).norm)
    calc ∫ u in (0 : ℝ)..s, ‖commOp (tauOp H' u (h' j)) B‖
        ≤ ∫ u in (0 : ℝ)..s, (2 * ‖h' j‖ * ‖B‖ * ((W * u) ^ R / (R.factorial : ℝ))) := by
          refine intervalIntegral.integral_mono_on hs (hcont.intervalIntegrable 0 s) ?_
            (fun u hu => lieb_robinson_term_nonneg h' hSym' N hGraph' B S_B hCommB' (le_of_lt hW_pos) hW' R j (hDist j hj) hu.1)
          exact ((((continuous_const.mul continuous_id).pow R).div_const _).const_mul _).intervalIntegrable 0 s
      _ = 2 * ‖h' j‖ * ‖B‖ * (W ^ R / (R.factorial : ℝ)) * ∫ u in (0 : ℝ)..s, u ^ R := by
          simp_rw [mul_pow, mul_div_assoc]
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr (fun u _ => ?_)
          ring
      _ = 2 * ‖h' j‖ * ‖B‖ * (W ^ R * s ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
          rw [integral_pow, zero_pow (Nat.succ_ne_zero R), sub_zero]
          have hfac : ((R + 1).factorial : ℝ) = ((R + 1 : ℕ) : ℝ) * (R.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac]
          have hr1 : ((R + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero R)
          have hrf : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)
          have h1 : ((R : ℝ) + 1) = ((R + 1 : ℕ) : ℝ) := by push_cast; rfl
          rw [h1]
          field_simp [hr1, hrf]
  calc ‖commOp (tauOp H' s A) B‖
      ≤ 2 * ‖A‖ * ∑ j ∈ S_A, (2 * ‖h' j‖ * ‖B‖ * (W ^ R * s ^ (R + 1) / ((R + 1).factorial : ℝ))) :=
        le_trans hstep (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = 2 * ‖A‖ * ‖B‖ * ((∑ j ∈ S_A, 2 * ‖h' j‖) / W) * ((W * s) ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
        have hsum_fac : ∑ j ∈ S_A, (2 * ‖h' j‖ * ‖B‖ * (W ^ R * s ^ (R + 1) / ((R + 1).factorial : ℝ))) =
            (∑ j ∈ S_A, 2 * ‖h' j‖) * (‖B‖ * (W ^ R * s ^ (R + 1) / ((R + 1).factorial : ℝ))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsum_fac, mul_pow, pow_succ']
        have hWne : W ≠ 0 := ne_of_gt hW_pos
        field_simp [hWne]; ring

/-- Elementary exponential-cone inequality: `x^n / n! ≤ exp(e^μ x - μ n)` for all `x ≥ 0, μ ∈ ℝ, n : ℕ`. -/
lemma pow_div_factorial_le_exp_cone {x : ℝ} (hx : 0 ≤ x) (μ : ℝ) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp (Real.exp μ * x - μ * (n : ℝ)) := by
  have h1 : (Real.exp μ * x) ^ n / (n.factorial : ℝ) ≤ Real.exp (Real.exp μ * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.exp μ * x by positivity) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    exact le_trans (Finset.single_le_sum (f := fun k => (Real.exp μ * x) ^ k / (k.factorial : ℝ))
      (fun k _ => div_nonneg (pow_nonneg (by positivity) k) (Nat.cast_nonneg _)) hmem) hsum
  rw [mul_pow, ← Real.exp_nat_mul] at h1
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  calc x ^ n / (n.factorial : ℝ) * Real.exp (μ * (n : ℝ))
      = Real.exp ((n : ℕ) * μ) * x ^ n / (n.factorial : ℝ) := by rw [mul_comm (n : ℝ) μ]; ring
    _ ≤ Real.exp (Real.exp μ * x) := h1

/-- **EXPONENTIAL LIGHT-CONE LIEB–ROBINSON BOUND (ALL `μ > 0`, ALL `t ∈ ℝ`)**:
    `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ ((∑ j ∈ S_A, 2 ‖h j‖) / W) exp(e^μ W |t| - μ (R + 1))`. -/
theorem general_lieb_robinson_exp {J : Type*} [Fintype J]
    (h : J → Op ι) (hSym : ∀ j, IsSelfAdjoint (h j))
    (N : J → Finset J)
    (hGraph : ∀ j k, k ∉ N j → commOp (h k) (h j) = 0)
    (A B : Op ι) (S_A S_B : Finset J)
    (hAB : commOp A B = 0)
    (hCommA : ∀ j, j ∉ S_A → commOp (h j) A = 0)
    (hCommB : ∀ j, j ∉ S_B → commOp (h j) B = 0)
    {W : ℝ} (hW_pos : 0 < W) (hW : ∀ j, ∑ k ∈ N j, 2 * ‖h k‖ ≤ W)
    {R : ℕ} (hDist : ∀ j ∈ S_A, DistAtLeast N S_B R j)
    (μ t : ℝ) :
    ‖commOp (tauOp (∑ k : J, h k) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((∑ j ∈ S_A, 2 * ‖h j‖) / W) *
        Real.exp (Real.exp μ * W * |t| - μ * ((R + 1 : ℕ) : ℝ)) := by
  have h1 := general_lieb_robinson_factorial h hSym N hGraph A B S_A S_B hAB hCommA hCommB hW_pos hW hDist t
  have h2 := pow_div_factorial_le_exp_cone (show 0 ≤ W * |t| by positivity) μ (R + 1)
  have hcoef : 0 ≤ 2 * ‖A‖ * ‖B‖ * ((∑ j ∈ S_A, 2 * ‖h j‖) / W) := by
    have hsum : 0 ≤ ∑ j ∈ S_A, 2 * ‖h j‖ := Finset.sum_nonneg (fun j _ => by positivity)
    positivity
  have hexp : Real.exp (Real.exp μ * (W * |t|) - μ * ((R + 1 : ℕ) : ℝ)) =
      Real.exp (Real.exp μ * W * |t| - μ * ((R + 1 : ℕ) : ℝ)) := by ring_nf
  rw [← hexp]
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hcoef)

end UnitaryEvolution

end MassGapLocality.LiebRobinson
