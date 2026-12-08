import Mathlib
import MassGapLocality.LiebRobinson
import MassGapLocality.HastingsClustering
import MassGapLocality.LSM
import MassGapLocality.AKLTClustering

/-!
# MassGapLocality.Main — Five 100% Unconditional Pure-Mathlib Quantum Mass-Gap & Locality Theorems

Exports five self-contained, 100% unconditional, pure-Mathlib headline theorems (zero custom definitions
in any theorem statement, zero external hypotheses, zero `sorry`, zero `native_decide`, standard Lean
axioms `{propext, Classical.choice, Quot.sound}` only):

1. `general_lieb_robinson_bound_pure`: Zero-overhead finite-depth graph Lieb–Robinson bound (factorial +
   exponential light cone, no redundant `e^{W|t|}` factor) for ANY local Hermitian Hamiltonian on ANY finite graph.
2. `hastings_exponential_clustering_pure`: Contour-free real-Gaussian Hastings Exponential Clustering Theorem
   (`Spectral Gap γ > 0 ⇒ Exponential Decay of Ground-State Correlations`) with explicit closed-form constants.
3. `lieb_schultz_mattis_spin_half_xxz_pure`: Quantitative Lieb–Schultz–Mattis (1961) spin-1/2 XXZ / Heisenberg
   gaplessness theorem (`E₁(L) - E₀(L) ≤ (L/2)(1 - cos(2π/L)) ≤ π²/L` for ALL even `L ≥ 2` and ALL `Δ : ℝ`).
4. `affleck_lieb_half_integer_spin_gapless_pure`: Quantitative Affleck–Lieb (1986) theorem for ALL half-integer
   spins `S = m + 1/2` (`E₁(L) - E₀(L) ≤ L (S(S+1) - 1/4)(1 - cos(2π/L)) ≤ 2π²(S(S+1) - 1/4)/L`).
5. `aklt_periodic_unique_ground_state_and_exponential_clustering_pure`: End-to-end unconditional uniqueness
   (`dim ker H_L^AKLT = 1`), uniform gap (`γ_L ≥ 1/6`), and exponential decay of ALL connected ground-state
   correlations for the periodic spin-1 AKLT chain for EVERY `L ≥ 4`!
-/

namespace MassGapLocality.Main

open scoped BigOperators Matrix ComplexOrder
open Finset Matrix
open MassGapLocality.SpinAlgebra
open MassGapLocality.KnabeAKLT
open MassGapLocality.LiebRobinson
open MassGapLocality.HastingsClustering
open MassGapLocality.LSM
open MassGapLocality.AKLTClustering

private lemma distAtLeast_of_potential {J : Type*} (N : J → Finset J) (S_B : Finset J)
    (dist : J → ℕ)
    (hB0 : ∀ j ∈ S_B, dist j = 0)
    (hLip : ∀ j k, k ∈ N j → dist j ≤ dist k + 1) :
    ∀ (r : ℕ) (j : J), r ≤ dist j → DistAtLeast N S_B r j := by
  intro r
  induction r with
  | zero => intro _ _; trivial
  | succ r ih =>
    intro j hj
    refine ⟨?_, ?_⟩
    · intro hmem
      have h0 := hB0 j hmem
      omega
    · intro k hk
      have hle := hLip j k hk
      exact ih k (by omega)

/-! ## Pure-Mathlib Headline Theorem 1: Zero-Overhead Graph Lieb–Robinson Bound -/

theorem general_lieb_robinson_bound_pure
    {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (h : J → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
    (hSym : ∀ j, IsSelfAdjoint (h j))
    (N : J → Finset J)
    (hGraph : ∀ j k, k ∉ N j → h k * h j = h j * h k)
    (A B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (S_A S_B : Finset J)
    (hAB : A * B = B * A)
    (hCommA : ∀ j, j ∉ S_A → h j * A = A * h j)
    (hCommB : ∀ j, j ∉ S_B → h j * B = B * h j)
    {W : ℝ} (hW_pos : 0 < W) (hW : ∀ j, ∑ k ∈ N j, 2 * ‖h k‖ ≤ W)
    (dist : J → ℕ) (hB0 : ∀ j ∈ S_B, dist j = 0) (hLip : ∀ j k, k ∈ N j → dist j ≤ dist k + 1)
    {R : ℕ} (hDist : ∀ j ∈ S_A, R ≤ dist j)
    (t : ℝ) :
    let H := ∑ k : J, h k
    let U : ℝ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun s =>
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H)
    let At := U t * A * U (-t)
    ‖At * B - B * At‖ ≤
      2 * ‖A‖ * ‖B‖ * ((∑ j ∈ S_A, 2 * ‖h j‖) / W) * ((W * |t|) ^ (R + 1) / ((R + 1).factorial : ℝ)) ∧
    ∀ μ : ℝ,
      ‖At * B - B * At‖ ≤
        2 * ‖A‖ * ‖B‖ * ((∑ j ∈ S_A, 2 * ‖h j‖) / W) *
          Real.exp (Real.exp μ * W * |t| - μ * ((R + 1 : ℕ) : ℝ)) := by
  have hDist' : ∀ j ∈ S_A, DistAtLeast N S_B R j :=
    fun j hj => distAtLeast_of_potential N S_B dist hB0 hLip R j (hDist j hj)
  refine ⟨?_, fun μ => ?_⟩
  · exact general_lieb_robinson_factorial h hSym N
      (fun j k hk => sub_eq_zero.mpr (hGraph j k hk))
      A B S_A S_B (sub_eq_zero.mpr hAB)
      (fun j hj => sub_eq_zero.mpr (hCommA j hj))
      (fun j hj => sub_eq_zero.mpr (hCommB j hj))
      hW_pos hW hDist' t
  · exact general_lieb_robinson_exp h hSym N
      (fun j k hk => sub_eq_zero.mpr (hGraph j k hk))
      A B S_A S_B (sub_eq_zero.mpr hAB)
      (fun j hj => sub_eq_zero.mpr (hCommA j hj))
      (fun j hj => sub_eq_zero.mpr (hCommB j hj))
      hW_pos hW hDist' μ t

/-! ## Pure-Mathlib Headline Theorem 2: Contour-Free Hastings Exponential Clustering Theorem -/

theorem hastings_exponential_clustering_pure
    {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (h : J → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
    (hSym : ∀ j, IsSelfAdjoint (h j))
    (N : J → Finset J)
    (hGraph : ∀ j k, k ∉ N j → h k * h j = h j * h k)
    (Ω : EuclideanSpace ℂ ι) (hΩ_norm : ‖Ω‖ = 1) (E₀ γ : ℝ) (hγ : 0 < γ)
    (hΩ_eig : (∑ j : J, h j) Ω = (E₀ : ℂ) • Ω)
    (hGap : ∀ v : EuclideanSpace ℂ ι, inner ℂ Ω v = 0 →
      (E₀ + γ) * ‖v‖ ^ 2 ≤ (inner ℂ v ((∑ j : J, h j) v)).re)
    (A B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (S_A S_B : Finset J)
    (hAB : A * B = B * A)
    (hCommA : ∀ j, j ∉ S_A → h j * A = A * h j)
    (hCommB : ∀ j, j ∉ S_B → h j * B = B * h j)
    {W : ℝ} (hW_pos : 0 < W) (hW : ∀ j, ∑ k ∈ N j, 2 * ‖h k‖ ≤ W)
    (dist : J → ℕ) (hB0 : ∀ j ∈ S_B, dist j = 0) (hLip : ∀ j k, k ∈ N j → dist j ≤ dist k + 1)
    {R : ℕ} (hDist : ∀ j ∈ S_A, R ≤ dist j)
    {μ : ℝ} (hμ : 0 < μ) :
    let W_A : ℝ := ∑ j ∈ S_A, 2 * ‖h j‖
    ‖inner ℂ Ω ((A * B) Ω) - inner ℂ Ω (A Ω) * inner ℂ Ω (B Ω)‖ ≤
      ‖A‖ * ‖B‖ *
        (1 + (2 * W_A) / (Real.pi * W * ((R + 1 : ℕ) : ℝ)) +
          (2 * Real.exp μ * W + γ) / (Real.pi * μ * γ * ((R + 1 : ℕ) : ℝ))) *
        Real.exp (-(μ * γ / (2 * Real.exp μ * W + γ)) * ((R + 1 : ℕ) : ℝ)) :=
  hastings_exponential_clustering h hSym N
    (fun j k hk => sub_eq_zero.mpr (hGraph j k hk))
    Ω hΩ_norm E₀ γ hγ hΩ_eig hGap A B S_A S_B
    (sub_eq_zero.mpr hAB)
    (fun j hj => sub_eq_zero.mpr (hCommA j hj))
    (fun j hj => sub_eq_zero.mpr (hCommB j hj))
    hW_pos hW
    (fun j hj => distAtLeast_of_potential N S_B dist hB0 hLip R j (hDist j hj))
    hμ

private lemma eigenvalues_congr {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues = hB.eigenvalues := by
  subst hAB; rfl

/-! ## Pure-Mathlib Headline Theorem 3: Quantitative Lieb–Schultz–Mattis (1961) Spin-1/2 XXZ Theorem -/

theorem lieb_schultz_mattis_spin_half_xxz_pure {L : ℕ} (hL : 2 ≤ L) (hLe : Even L) (Δ : ℝ) :
    let next : Fin L → Fin L := fun j => ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    let h2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun p r =>
        (if p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1 then (1 / 2 : ℝ) else 0) +
        (if r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1 then (1 / 2 : ℝ) else 0) +
        Δ * (if p = r then ((p.1.1 : ℝ) - 1 / 2) * ((p.2.1 : ℝ) - 1 / 2) else 0)
    let H : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℝ :=
      ∑ j : Fin L, Matrix.of fun x y =>
        if ∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r then h2 (x j, x (next j)) (y j, y (next j)) else 0
    have hH : H.IsHermitian := by
      have hnext : next = nextRing := funext (fun j => Fin.ext rfl)
      have hEq : H = xxzHam 2 L Δ := by
        dsimp [H, xxzHam]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ext x y; dsimp [ringBondOp, Matrix.of_apply]
        rw [hnext]
        split_ifs with hc
        · dsimp [h2, hXXZMat, hXYMat, hZZMat, ladderCoeff, magVal, spinVal, Matrix.add_apply,
            Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          generalize x j = a; generalize x (nextRing j) = b; generalize y j = c; generalize y (nextRing j) = d
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num
        · rfl
      rw [hEq]; exact xxzHam_isHermitian 2 L Δ
    ∃ k₀ k₁ : Fin L → Fin 2,
      k₁ ≠ k₀ ∧
      (∀ k : Fin L → Fin 2, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      hH.eigenvalues k₁ - hH.eigenvalues k₀ ≤ ((L : ℝ) / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ∧
      ((L : ℝ) / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ≤ Real.pi ^ 2 / (L : ℝ) := by
  intro next h2 H hH
  have hnext : next = nextRing := funext (fun j => Fin.ext rfl)
  have hEq : H = xxzHam 2 L Δ := by
    dsimp [H, xxzHam]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ext x y; dsimp [ringBondOp, Matrix.of_apply]
    rw [hnext]
    split_ifs with hc
    · dsimp [h2, hXXZMat, hXYMat, hZZMat, ladderCoeff, magVal, spinVal, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      generalize x j = a; generalize x (nextRing j) = b; generalize y j = c; generalize y (nextRing j) = d
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num
    · rfl
  rw [eigenvalues_congr hEq hH (xxzHam_isHermitian 2 L Δ)]
  exact lieb_schultz_mattis_spin_half_xxz hL hLe Δ

/-! ## Pure-Mathlib Headline Theorem 4: Affleck–Lieb (1986) All Half-Integer Spins `S = m + 1/2` -/

theorem affleck_lieb_half_integer_spin_gapless_pure (m : ℕ) {L : ℕ} (hL : 2 ≤ L) (hLe : Even L) (Δ : ℝ) :
    let q : ℕ := 2 * m + 2
    let S : ℝ := ((q : ℝ) - 1) / 2
    let c : ℕ → ℝ := fun a => Real.sqrt (((a + 1 : ℕ) : ℝ) * ((q - 1 - a : ℕ) : ℝ))
    let next : Fin L → Fin L := fun j => ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    let h2 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
      Matrix.of fun p r =>
        (if p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1 then (1 / 2 : ℝ) * c r.1.1 * c p.2.1 else 0) +
        (if r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1 then (1 / 2 : ℝ) * c p.1.1 * c r.2.1 else 0) +
        Δ * (if p = r then ((p.1.1 : ℝ) - S) * ((p.2.1 : ℝ) - S) else 0)
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℝ :=
      ∑ j : Fin L, Matrix.of fun x y =>
        if ∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r then h2 (x j, x (next j)) (y j, y (next j)) else 0
    have hH : H.IsHermitian := by
      have hnext : next = nextRing := funext (fun j => Fin.ext rfl)
      have hEq : H = xxzHam q L Δ := by
        dsimp [H, xxzHam]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ext x y; dsimp [ringBondOp, Matrix.of_apply]
        rw [hnext]
        split_ifs with hc
        · dsimp [h2, hXXZMat, hXYMat, hZZMat, ladderCoeff, magVal, spinVal, Matrix.add_apply,
            Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, S, c]
        · rfl
      rw [hEq]; exact xxzHam_isHermitian q L Δ
    ∃ k₀ k₁ : Fin L → Fin q,
      k₁ ≠ k₀ ∧
      (∀ k : Fin L → Fin q, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      hH.eigenvalues k₁ - hH.eigenvalues k₀ ≤
        (L : ℝ) * (S * (S + 1) - 1 / 4) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ∧
      (L : ℝ) * (S * (S + 1) - 1 / 4) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ≤
        2 * Real.pi ^ 2 * (S * (S + 1) - 1 / 4) / (L : ℝ) := by
  intro q S c next h2 H hH
  have hnext : next = nextRing := funext (fun j => Fin.ext rfl)
  have hEq : H = xxzHam q L Δ := by
    dsimp [H, xxzHam]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ext x y; dsimp [ringBondOp, Matrix.of_apply]
    rw [hnext]
    split_ifs with hc
    · dsimp [h2, hXXZMat, hXYMat, hZZMat, ladderCoeff, magVal, spinVal, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, S, c]
    · rfl
  rw [eigenvalues_congr hEq hH (xxzHam_isHermitian q L Δ)]
  exact affleck_lieb_half_integer_xxz m hL hLe Δ

/-! ## Pure-Mathlib Headline Theorem 5: Unconditional Periodic AKLT Unique Ground State & Exponential Clustering -/

theorem aklt_periodic_unique_ground_state_and_exponential_clustering_pure
    {L : ℕ} (hL : 4 ≤ L)
    (A B : EuclideanSpace ℂ (Fin L → Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin L → Fin 3))
    (S_A S_B : Finset (Fin L))
    (hAB : A * B = B * A)
    (hCommA : ∀ j : Fin L, j ∉ S_A →
      let next : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      let p2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
        Matrix.of fun p q =>
          (if p.1 = q.1 ∧ p.2 = q.2 then (1 / 2 : ℝ) else 0) +
          (if p.1 = q.2 ∧ p.2 = q.1 then (1 / 2 : ℝ) else 0) -
          (if p.1 = p.2 ∧ q.1 = q.2 then (1 / 3 : ℝ) else 0)
      let Pj : Matrix (Fin L → Fin 3) (Fin L → Fin 3) ℝ :=
        Matrix.of fun x y =>
          if ∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r then p2 (x j, x (next j)) (y j, y (next j)) else 0
      LinearMap.toContinuousLinearMap ((Pj.map Complex.ofReal).toEuclideanLin) * A =
        A * LinearMap.toContinuousLinearMap ((Pj.map Complex.ofReal).toEuclideanLin))
    (hCommB : ∀ j : Fin L, j ∉ S_B →
      let next : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      let p2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
        Matrix.of fun p q =>
          (if p.1 = q.1 ∧ p.2 = q.2 then (1 / 2 : ℝ) else 0) +
          (if p.1 = q.2 ∧ p.2 = q.1 then (1 / 2 : ℝ) else 0) -
          (if p.1 = p.2 ∧ q.1 = q.2 then (1 / 3 : ℝ) else 0)
      let Pj : Matrix (Fin L → Fin 3) (Fin L → Fin 3) ℝ :=
        Matrix.of fun x y =>
          if ∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r then p2 (x j, x (next j)) (y j, y (next j)) else 0
      LinearMap.toContinuousLinearMap ((Pj.map Complex.ofReal).toEuclideanLin) * B =
        B * LinearMap.toContinuousLinearMap ((Pj.map Complex.ofReal).toEuclideanLin))
    (dist : Fin L → ℕ)
    (hB0 : ∀ j ∈ S_B, dist j = 0)
    (hLip : ∀ j k : Fin L,
      let next : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      (k = next j ∨ j = next k) → dist j ≤ dist k + 1)
    {R : ℕ} (hDist : ∀ j ∈ S_A, R ≤ dist j)
    {μ : ℝ} (hμ : 0 < μ) :
    let next : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    let p2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
      Matrix.of fun p q =>
        (if p.1 = q.1 ∧ p.2 = q.2 then (1 / 2 : ℝ) else 0) +
        (if p.1 = q.2 ∧ p.2 = q.1 then (1 / 2 : ℝ) else 0) -
        (if p.1 = p.2 ∧ q.1 = q.2 then (1 / 3 : ℝ) else 0)
    let Hmat : Matrix (Fin L → Fin 3) (Fin L → Fin 3) ℝ :=
      ∑ j : Fin L, Matrix.of fun x y =>
        if ∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r then p2 (x j, x (next j)) (y j, y (next j)) else 0
    let H := LinearMap.toContinuousLinearMap ((Hmat.map Complex.ofReal).toEuclideanLin)
    ∃ Ω : EuclideanSpace ℂ (Fin L → Fin 3),
      ‖Ω‖ = 1 ∧
      H Ω = 0 ∧
      (∀ v : EuclideanSpace ℂ (Fin L → Fin 3), H v = 0 → ∃ c : ℂ, v = c • Ω) ∧
      (∀ v : EuclideanSpace ℂ (Fin L → Fin 3), inner ℂ Ω v = 0 →
        (1 / 6 : ℝ) * ‖v‖ ^ 2 ≤ (inner ℂ v (H v)).re) ∧
      ‖inner ℂ Ω ((A * B) Ω) - inner ℂ Ω (A Ω) * inner ℂ Ω (B Ω)‖ ≤
        ‖A‖ * ‖B‖ *
          (1 + (S_A.card : ℝ) / (Real.pi * ((R + 1 : ℕ) : ℝ)) +
            (48 * Real.exp μ + 1) / (Real.pi * μ * ((R + 1 : ℕ) : ℝ))) *
          Real.exp (-(μ / (48 * Real.exp μ + 1)) * ((R + 1 : ℕ) : ℝ)) := by
  intro next p2 Hmat H
  have hDist' : ∀ j ∈ S_A,
      DistAtLeast (fun i : Fin L => Finset.univ.filter (fun k => k = nextSite i ∨ i = nextSite k)) S_B R j :=
    fun j hj => distAtLeast_of_potential _ S_B dist hB0 (fun a b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hLip a b hb) R j (hDist j hj)
  have hres := aklt_exponential_clustering hL A B S_A S_B
    (sub_eq_zero.mpr hAB)
    (fun j hj => sub_eq_zero.mpr (hCommA j hj))
    (fun j hj => sub_eq_zero.mpr (hCommB j hj))
    hDist' hμ
  let v0 : Hilb (Config L) := WithLp.toLp 2 (pauliVBS L)
  let Ω : Hilb (Config L) := (‖v0‖⁻¹ : ℂ) • v0
  have hv0_ne : v0 ≠ 0 := by
    intro h0; apply pauliVBS_ne_zero (by omega : 2 ≤ L); funext x
    exact congrArg (fun v : Hilb (Config L) => v x) h0
  have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
  refine ⟨Ω, hres.1, hres.2.1, ?_, hres.2.2.1, hres.2.2.2⟩
  intro v hv
  have hmul : (akltHam L).map Complex.ofReal *ᵥ (fun x => v x) = 0 := by
    ext x
    have := congrArg (fun u : Hilb (Config L) => u x) hv
    simpa [H, Hmat, akltHam, bondOp, pAKLT, nextSite, next, p2, realMatToOp, Matrix.toEuclideanLin] using this
  obtain ⟨c, hc⟩ := aklt_periodic_ground_state_unique hL (fun x => v x) hmul
  refine ⟨c * (‖v0‖ : ℂ), ?_⟩
  ext x
  change v x = (c * (‖v0‖ : ℂ)) * ((‖v0‖⁻¹ : ℂ) * pauliVBS L x)
  rw [congrFun hc x]
  have hne : (‖v0‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hv0_pos
  field_simp [hne]

end MassGapLocality.Main
