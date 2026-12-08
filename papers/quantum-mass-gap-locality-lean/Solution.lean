import Mathlib
import MassGapLocality.Main

/-!
# Solution — Zero-Sorry Proofs of All Five 100% Unconditional Quantum Mass-Gap & Locality Theorems
-/

open scoped BigOperators Matrix ComplexOrder
open Finset Matrix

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
          Real.exp (Real.exp μ * W * |t| - μ * ((R + 1 : ℕ) : ℝ)) :=
  MassGapLocality.Main.general_lieb_robinson_bound_pure h hSym N hGraph A B S_A S_B hAB hCommA hCommB
    hW_pos hW dist hB0 hLip hDist t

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
  MassGapLocality.Main.hastings_exponential_clustering_pure h hSym N hGraph Ω hΩ_norm E₀ γ hγ
    hΩ_eig hGap A B S_A S_B hAB hCommA hCommB hW_pos hW dist hB0 hLip hDist hμ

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
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp only [H]; rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ext x y; dsimp only [Matrix.transpose_apply, Matrix.of_apply]
      have hiff : (∀ r : Fin L, r ≠ j → r ≠ next j → y r = x r) ↔
          (∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r) :=
        ⟨fun h r a b => (h r a b).symm, fun h r a b => (h r a b).symm⟩
      by_cases hc : ∀ r : Fin L, r ≠ j → r ≠ next j → y r = x r
      · rw [if_pos hc, if_pos (hiff.mp hc)]
        dsimp only [h2, Matrix.of_apply]
        congr 1
        · rw [add_comm]
        · congr 1
          by_cases hxy : (y j, y (next j)) = (x j, x (next j))
          · obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
            rw [if_pos hxy, if_pos hxy.symm, h1, h2]
          · rw [if_neg hxy, if_neg (Ne.symm hxy)]
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
    ∃ k₀ k₁ : Fin L → Fin 2,
      k₁ ≠ k₀ ∧
      (∀ k : Fin L → Fin 2, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      hH.eigenvalues k₁ - hH.eigenvalues k₀ ≤ ((L : ℝ) / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ∧
      ((L : ℝ) / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ≤ Real.pi ^ 2 / (L : ℝ) :=
  MassGapLocality.Main.lieb_schultz_mattis_spin_half_xxz_pure hL hLe Δ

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
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp only [H]; rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ext x y; dsimp only [Matrix.transpose_apply, Matrix.of_apply]
      have hiff : (∀ r : Fin L, r ≠ j → r ≠ next j → y r = x r) ↔
          (∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r) :=
        ⟨fun h r a b => (h r a b).symm, fun h r a b => (h r a b).symm⟩
      by_cases hc : ∀ r : Fin L, r ≠ j → r ≠ next j → y r = x r
      · rw [if_pos hc, if_pos (hiff.mp hc)]
        dsimp only [h2, Matrix.of_apply]
        congr 1
        · rw [add_comm]
        · congr 1
          by_cases hxy : (y j, y (next j)) = (x j, x (next j))
          · obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
            rw [if_pos hxy, if_pos hxy.symm, h1, h2]
          · rw [if_neg hxy, if_neg (Ne.symm hxy)]
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
    ∃ k₀ k₁ : Fin L → Fin q,
      k₁ ≠ k₀ ∧
      (∀ k : Fin L → Fin q, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      hH.eigenvalues k₁ - hH.eigenvalues k₀ ≤
        (L : ℝ) * (S * (S + 1) - 1 / 4) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ∧
      (L : ℝ) * (S * (S + 1) - 1 / 4) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ≤
        2 * Real.pi ^ 2 * (S * (S + 1) - 1 / 4) / (L : ℝ) :=
  MassGapLocality.Main.affleck_lieb_half_integer_spin_gapless_pure m hL hLe Δ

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
          Real.exp (-(μ / (48 * Real.exp μ + 1)) * ((R + 1 : ℕ) : ℝ)) :=
  MassGapLocality.Main.aklt_periodic_unique_ground_state_and_exponential_clustering_pure hL A B S_A S_B
    hAB hCommA hCommB dist hB0 hLip hDist hμ
