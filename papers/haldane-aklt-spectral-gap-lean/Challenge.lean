import Mathlib

/-!
# Challenge — Pure-Mathlib Specification of Five Periodic Spin-1 Spectral-Gap Theorems

Imports ONLY `Mathlib` (zero custom definitions, zero custom axioms). Used as the
trusted specification by `comparator` + `lean4export` + `nanoda_bin` dual-kernel verification.
-/

open scoped BigOperators Matrix
open Finset Matrix

/-- 1. **100% Unconditional Periodic Spin-1 AKLT Uniform Spectral Gap (`γ_L ≥ 1/6` for ALL `L ≥ 4`)**
    and exact nonzero zero-energy VBS ground state (`E₀ = 0`). -/
theorem aklt_periodic_uniform_spectral_gap_pure {L : ℕ} (hL : 4 ≤ L) :
    let next : Fin L → Fin L := fun j => ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    let p2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
      Matrix.of fun p q =>
        (if p.1 = q.1 ∧ p.2 = q.2 then (1 / 2 : ℝ) else 0) +
        (if p.1 = q.2 ∧ p.2 = q.1 then (1 / 2 : ℝ) else 0) -
        (if p.1 = p.2 ∧ q.1 = q.2 then (1 / 3 : ℝ) else 0)
    let H : Matrix (Fin L → Fin 3) (Fin L → Fin 3) ℝ :=
      ∑ j : Fin L, Matrix.of fun x y =>
        if ∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r then p2 (x j, x (next j)) (y j, y (next j)) else 0
    (∃ ψ₀ : (Fin L → Fin 3) → ℂ, ψ₀ ≠ 0 ∧ H.map Complex.ofReal *ᵥ ψ₀ = 0) ∧
    (∀ ψ : (Fin L → Fin 3) → ℂ,
      0 ≤ (∑ x : Fin L → Fin 3, ∑ y : Fin L → Fin 3, star (ψ x) * (H x y : ℂ) * ψ y).re) ∧
    (∀ ψ : (Fin L → Fin 3) → ℂ,
      (1 / 6 : ℝ) * (∑ x : Fin L → Fin 3, ∑ y : Fin L → Fin 3, star (ψ x) * (H x y : ℂ) * ψ y).re ≤
      (∑ x : Fin L → Fin 3, ∑ y : Fin L → Fin 3, star (ψ x) * ((H * H) x y : ℂ) * ψ y).re) := by
  sorry

/-- 2. **General Knabe (1988) `m = 3` Periodic Projection Operator Gap Theorem (`L ≥ 4`)**. -/
theorem knabe_m3_periodic_spectral_gap_pure {ι : Type*} [Fintype ι] {L : ℕ} (hL : 4 ≤ L)
    (P : Fin L → Matrix ι ι ℝ)
    (hSym : ∀ j, (P j)ᵀ = P j)
    (hIdem : ∀ j, P j * P j = P j)
    (hComm : ∀ j k : Fin L,
      let next : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      k ≠ j → k ≠ next j → j ≠ next k → P j * P k = P k * P j)
    {γ₃ : ℝ}
    (hLocal : ∀ (j : Fin L) (ψ : ι → ℂ),
      let next : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      let B := P j + P (next j) + P (next (next j))
      γ₃ * (∑ x : ι, ∑ y : ι, star (ψ x) * (B x y : ℂ) * ψ y).re ≤
        (∑ x : ι, ∑ y : ι, star (ψ x) * ((B * B) x y : ℂ) * ψ y).re)
    (ψ : ι → ℂ) :
    ((3 * γ₃ - 1) / 2) *
        (∑ x : ι, ∑ y : ι, star (ψ x) * ((∑ j : Fin L, P j) x y : ℂ) * ψ y).re ≤
      (∑ x : ι, ∑ y : ι, star (ψ x) * (((∑ j : Fin L, P j) * (∑ j : Fin L, P j)) x y : ℂ) * ψ y).re := by
  sorry

/-- 3. **Finite-Dimensional Trotter Spatial Transfer for ALL Real-Factorizable Spin Chains**
    (`-h = ∑_{α : Fin d} A_α ⊗ A_α`, all 4 spatial-moment purity & Hölder interpolation laws). -/
theorem real_factorizable_trotter_spatial_transfer_pure
    (q d : ℕ) (hq : 1 ≤ q) (A : Fin d → Matrix (Fin q) (Fin q) ℝ)
    (hSym : (Matrix.of fun (p r : Fin q × Fin q) => - ∑ α : Fin d, A α p.1 r.1 * A α p.2 r.2)ᵀ =
            Matrix.of fun (p r : Fin q × Fin q) => - ∑ α : Fin d, A α p.1 r.1 * A α p.2 r.2)
    (shift : ℝ) :
    let h2 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
      Matrix.of fun p r => - ∑ α : Fin d, A α p.1 r.1 * A α p.2 r.2
    let H : ∀ L : ℕ, Matrix (Fin L → Fin q) (Fin L → Fin q) ℝ := fun L =>
      ∑ j : Fin L, Matrix.of fun x y =>
        let nj : Fin L := ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩
        if ∀ r : Fin L, r ≠ j → r ≠ nj → x r = y r then h2 (x j, x nj) (y j, y nj) else 0
    have hH : ∀ L : ℕ, (H L).IsHermitian := fun L => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp [H]; rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ext x y; dsimp [Matrix.transpose_apply]
      have hiff : (∀ r : Fin L, r ≠ j → r ≠ ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩ → y r = x r) ↔
          (∀ r : Fin L, r ≠ j → r ≠ ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩ → x r = y r) :=
        ⟨fun h r a b => (h r a b).symm, fun h r a b => (h r a b).symm⟩
      by_cases hc : ∀ r : Fin L, r ≠ j → r ≠ ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩ → y r = x r
      · rw [if_pos hc, if_pos (hiff.mp hc)]; exact congrFun (congrFun hSym _) _
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
    let Z : ℕ → ℝ → ℝ := fun L b =>
      ∑ k : Fin L → Fin q, Real.exp (-b * ((hH L).eigenvalues k + shift * (L : ℝ)))
    let S : ℕ → ℝ → ℝ := fun n b => Z (2 * n) b / (Z n b) ^ 2
    (∀ n b, 4 ≤ n → Even n → 0 < b → 0 < S n b ∧ S n b ≤ 1) ∧
    (∀ n b, 4 ≤ n → Even n → 0 < b → 1 - S (2 * n) b ≤ (1 - S n b) ^ 2 / (2 * (S n b) ^ 2)) ∧
    (∀ n L b, 4 ≤ n → Even n → Even L → n ≤ L → L ≤ 2 * n → 0 < b →
      Z L b ≤ (Z n b) ^ ((L : ℝ) / (n : ℝ))) ∧
    (∀ n L b, 4 ≤ n → Even n → Even L → n ≤ L → L ≤ 2 * n → 0 < b →
      (Z (2 * n) (2 * b)) ^ ((L : ℝ) / ((2 * n : ℕ) : ℝ)) ≤ Z L (2 * b)) := by
  sorry

/-- 4. **Uniform Periodic Spin-1 Heisenberg Energy Bounds (`-(3L/2) I ≤ H_L ≤ L I`, `L ≥ 4`)**. -/
theorem heisenberg_spin1_energy_bounds_pure {L : ℕ} (hL : 4 ≤ L) :
    let next : Fin L → Fin L := fun j => ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    let h2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
      Matrix.of fun p q =>
        (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℝ) else 0) -
        (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0)
    let H : Matrix (Fin L → Fin 3) (Fin L → Fin 3) ℝ :=
      ∑ j : Fin L, Matrix.of fun x y =>
        if ∀ r : Fin L, r ≠ j → r ≠ next j → x r = y r then h2 (x j, x (next j)) (y j, y (next j)) else 0
    ∀ ψ : (Fin L → Fin 3) → ℂ,
      -(3 * (L : ℝ) / 2) * (∑ x : Fin L → Fin 3, ‖ψ x‖ ^ 2) ≤
        (∑ x : Fin L → Fin 3, ∑ y : Fin L → Fin 3, star (ψ x) * (H x y : ℂ) * ψ y).re ∧
      (∑ x : Fin L → Fin 3, ∑ y : Fin L → Fin 3, star (ψ x) * (H x y : ℂ) * ψ y).re ≤
        (L : ℝ) * (∑ x : Fin L → Fin 3, ‖ψ x‖ ^ 2) := by
  sorry

/-- 5. **11.9× Sharper Pure Spin-1 Heisenberg Haldane Gap (`γ_L > 57 / 10000 = 0.0057`, `2 ∣ L ≥ 60`)**
    from the single first initialization `S(60, 105/4) ≥ 7/8, T(120, 105/4) ≥ 7/8` (no Appendix B!). -/
theorem pure_spin1_heisenberg_haldane_gap_sharpened_pure (shift : ℝ) :
    let h2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
      Matrix.of fun p q =>
        (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℝ) else 0) -
        (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0)
    let H : ∀ L : ℕ, Matrix (Fin L → Fin 3) (Fin L → Fin 3) ℝ := fun L =>
      ∑ j : Fin L, Matrix.of fun x y =>
        let nj : Fin L := ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩
        if ∀ r : Fin L, r ≠ j → r ≠ nj → x r = y r then h2 (x j, x nj) (y j, y nj) else 0
    have hH : ∀ L : ℕ, (H L).IsHermitian := fun L => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp [H]; rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ext x y; dsimp [Matrix.transpose_apply]
      have hiff : (∀ r : Fin L, r ≠ j → r ≠ ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩ → y r = x r) ↔
          (∀ r : Fin L, r ≠ j → r ≠ ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩ → x r = y r) :=
        ⟨fun h r a b => (h r a b).symm, fun h r a b => (h r a b).symm⟩
      by_cases hc : ∀ r : Fin L, r ≠ j → r ≠ ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩ → y r = x r
      · rw [if_pos hc, if_pos (hiff.mp hc)]
        dsimp only [h2, Matrix.of_apply]
        congr 1
        · exact if_congr ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩ rfl rfl
        · exact if_congr and_comm rfl rfl
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
    let Z : ℕ → ℝ → ℝ := fun L b =>
      ∑ k : Fin L → Fin 3, Real.exp (-b * ((hH L).eigenvalues k + shift * (L : ℝ)))
    1 - Z 120 (105 / 4) / (Z 60 (105 / 4)) ^ 2 ≤ 1 / 8 →
    1 - Z 120 (105 / 2) / (Z 120 (105 / 4)) ^ 2 ≤ 1 / 8 →
    ∀ L : ℕ, 60 ≤ L → Even L →
      ∃ k₀ : Fin L → Fin 3,
        (∀ k : Fin L → Fin 3, k ≠ k₀ → (hH L).eigenvalues k₀ < (hH L).eigenvalues k) ∧
        ∀ k : Fin L → Fin 3, k ≠ k₀ → (57 / 10000 : ℝ) < (hH L).eigenvalues k - (hH L).eigenvalues k₀ := by
  sorry
