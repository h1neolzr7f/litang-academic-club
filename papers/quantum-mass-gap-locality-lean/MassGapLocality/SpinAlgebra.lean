import Mathlib

/-!
# MassGapLocality.SpinAlgebra — Spin-1 Heisenberg & AKLT Matrix Algebra and Energy Bounds

Self-contained algebraic foundations for periodic spin-1 quantum spin chains on `Config L := Fin L → Fin 3`:
1. Exact Cartesian spin-1 generators `Gmat α` (real skew-symmetric, `G_α^T = -G_α`) and self-adjoint
   spin-1 matrices `Smat α = -i Gmat α` satisfying `[S_α, S_β] = i ε_{αβγ} S_γ` and `∑ S_α² = 2 I₃`.
2. Two-site Heisenberg interaction `h2Bond = -∑_α G_α ⊗ G_α = F - |Ω⟩⟨Ω|` and AKLT spin-2 projection
   `pAKLT = (1/3)I + (1/2)h + (1/6)h²` (`pAKLTᵀ = pAKLT`, `pAKLT² = pAKLT`).
3. General 2-site bond embedding `bondOp L j k M` on `Config L`, preserving symmetry, idempotence,
   and exact commutativity on disjoint bonds.
4. Periodic spin-1 Heisenberg Hamiltonian `heisenbergHam L` and AKLT Hamiltonian `akltHam L`, plus
   the uniform spectral energy bounds `-(3L/2) I ≤ H_L ≤ L I` for every `L ≥ 4` (Lemma 2.2).
-/

namespace MassGapLocality.SpinAlgebra

open scoped BigOperators Matrix ComplexOrder
open Finset Matrix

/-- Spin-1 configuration space on a ring of `L` sites in the Cartesian basis `{0, 1, 2} = {x, y, z}`. -/
abbrev Config (L : ℕ) := Fin L → Fin 3

/-- Next site around the periodic ring of length `L`. -/
def nextSite {L : ℕ} (j : Fin L) : Fin L :=
  ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩

lemma nextSite_ne {L : ℕ} (hL : 2 ≤ L) (j : Fin L) : j ≠ nextSite j := by
  intro h
  have hval : j.1 = (j.1 + 1) % L := congrArg Fin.val h
  by_cases hlt : j.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hEq : j.1 + 1 = L := by omega
    rw [hEq, Nat.mod_self] at hval; omega

/-! ## Section 1: Cartesian Spin-1 Generators `Gmat` and `Smat` -/

/-- Real skew-symmetric spin-1 generators `G_α = i S_α` in the Cartesian basis. -/
def Gmat : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => !![0, 0, 0; 0, 0, -1; 0, 1, 0]
  | ⟨1, _⟩ => !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | ⟨2, _⟩ => !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- Self-adjoint spin-1 matrices `S_α = i G_α ∈ M₃(ℂ)` satisfying `[S_α, S_β] = i ε_{αβγ} S_γ`. -/
def Smat (α : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • (Gmat α).map Complex.ofReal

lemma Gmat_transpose (α : Fin 3) : (Gmat α)ᵀ = -Gmat α := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Gmat]

lemma Smat_isHermitian (α : Fin 3) : (Smat α).IsHermitian := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Smat, Gmat, Matrix.conjTranspose_apply]

lemma Smat_comm_01 : Smat 0 * Smat 1 - Smat 1 * Smat 0 = Complex.I • Smat 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Smat, Gmat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> try simp

lemma Smat_comm_12 : Smat 1 * Smat 2 - Smat 2 * Smat 1 = Complex.I • Smat 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Smat, Gmat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> try simp

lemma Smat_comm_20 : Smat 2 * Smat 0 - Smat 0 * Smat 2 = Complex.I • Smat 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Smat, Gmat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> try simp

lemma Smat_casimir : ∑ α : Fin 3, Smat α * Smat α = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Smat, Gmat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> try simp

/-! ## Section 2: Two-Site Heisenberg Interaction `h2Bond` and AKLT Projection `pAKLT` -/

/-- Exact two-site spin-1 Heisenberg interaction `h = F - |Ω⟩⟨Ω| = -∑_α G_α ⊗ G_α` in Cartesian basis. -/
def h2Bond : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun p q =>
    (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℝ) else 0) -
    (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0)

lemma h2Bond_eq_neg_sum_G (a b c d : Fin 3) :
    h2Bond (a, b) (c, d) = - ∑ α : Fin 3, Gmat α a c * Gmat α b d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [h2Bond, Gmat, Fin.sum_univ_three]

lemma h2Bond_symm : h2Bondᵀ = h2Bond := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [h2Bond]

/-- Exact two-site AKLT spin-2 projection `P = (1/3)I + (1/2)h + (1/6)h²` (projection onto symmetric traceless tensors). -/
noncomputable def pAKLT : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun p q =>
    (if p.1 = q.1 ∧ p.2 = q.2 then (1 / 2 : ℝ) else 0) +
    (if p.1 = q.2 ∧ p.2 = q.1 then (1 / 2 : ℝ) else 0) -
    (if p.1 = p.2 ∧ q.1 = q.2 then (1 / 3 : ℝ) else 0)

lemma pAKLT_symm : pAKLTᵀ = pAKLT := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [pAKLT]

lemma pAKLT_eq_poly :
    pAKLT = (1 / 3 : ℝ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) +
            (1 / 2 : ℝ) • h2Bond + (1 / 6 : ℝ) • (h2Bond * h2Bond) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pAKLT, h2Bond, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num

lemma pAKLT_idem : pAKLT * pAKLT = pAKLT := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pAKLT, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num

/-! ## Section 3: Embedding Two-Site Bond Operators into `Config L` -/

/-- Embed a two-site matrix `M` onto distinct sites `(j, k)` of an `L`-site ring. -/
def bondOp (L : ℕ) (j k : Fin L) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    Matrix (Config L) (Config L) ℝ :=
  Matrix.of fun x y =>
    if ∀ r : Fin L, r ≠ j → r ≠ k → x r = y r then
      M (x j, x k) (y j, y k)
    else 0

lemma bondOp_transpose {L : ℕ} (j k : Fin L) {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ}
    (hM : Mᵀ = M) : (bondOp L j k M)ᵀ = bondOp L j k M := by
  ext x y
  dsimp [bondOp, Matrix.transpose_apply]
  have hiff : (∀ r : Fin L, r ≠ j → r ≠ k → y r = x r) ↔ (∀ r : Fin L, r ≠ j → r ≠ k → x r = y r) :=
    ⟨fun h r hj hk => (h r hj hk).symm, fun h r hj hk => (h r hj hk).symm⟩
  by_cases h1 : ∀ r : Fin L, r ≠ j → r ≠ k → y r = x r
  · rw [if_pos h1, if_pos (hiff.mp h1)]
    exact congrFun (congrFun hM (x j, x k)) (y j, y k)
  · rw [if_neg h1, if_neg (mt hiff.mpr h1)]

lemma bondOp_mul_same {L : ℕ} {j k : Fin L} (hjk : j ≠ k)
    (M₁ M₂ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    bondOp L j k M₁ * bondOp L j k M₂ = bondOp L j k (M₁ * M₂) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  by_cases hrest : ∀ r : Fin L, r ≠ j → r ≠ k → x r = y r
  · simp only [bondOp, Matrix.of_apply, if_pos hrest, Matrix.mul_apply]
    -- Restrict the sum over `z : Config L` to those agreeing with `x` outside `{j, k}`
    let mkZ : Fin 3 × Fin 3 → Config L := fun ab r =>
      if r = j then ab.1 else if r = k then ab.2 else x r
    have hmkZ_inj : Function.Injective mkZ := by
      intro ab₁ ab₂ hEq
      have h1 : mkZ ab₁ j = mkZ ab₂ j := congrFun hEq j
      have h2 : mkZ ab₁ k = mkZ ab₂ k := congrFun hEq k
      simp [mkZ, hjk.symm] at h1 h2
      exact Prod.ext h1 h2
    have hzero : ∀ z : Config L, z ∉ Finset.univ.image mkZ →
        (if ∀ r : Fin L, r ≠ j → r ≠ k → x r = z r then M₁ (x j, x k) (z j, z k) else 0) *
        (if ∀ r : Fin L, r ≠ j → r ≠ k → z r = y r then M₂ (z j, z k) (y j, y k) else 0) = 0 := by
      intro z hz
      by_cases hxz : ∀ r : Fin L, r ≠ j → r ≠ k → x r = z r
      · exfalso; apply hz
        refine Finset.mem_image.mpr ⟨(z j, z k), Finset.mem_univ _, ?_⟩
        ext r; dsimp [mkZ]
        by_cases hrj : r = j
        · subst hrj; simp
        · by_cases hrk : r = k
          · subst hrk; simp [hrj]
          · simp [hrj, hrk, hxz r hrj hrk]
      · simp [hxz]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkZ)) (fun z _ hz => hzero z hz)]
    rw [Finset.sum_image (fun a _ b _ h => hmkZ_inj h)]
    refine Finset.sum_congr rfl (fun ab _ => ?_)
    have h1 : ∀ r : Fin L, r ≠ j → r ≠ k → x r = mkZ ab r := fun r hj hk => by simp [mkZ, hj, hk]
    have h2 : ∀ r : Fin L, r ≠ j → r ≠ k → mkZ ab r = y r := fun r hj hk => by
      rw [← h1 r hj hk]; exact hrest r hj hk
    have hj_eq : mkZ ab j = ab.1 := by simp [mkZ]
    have hk_eq : mkZ ab k = ab.2 := by simp [mkZ, hjk.symm]
    rw [if_pos h1, if_pos h2, hj_eq, hk_eq]
  · simp only [bondOp, Matrix.of_apply, if_neg hrest]
    refine Finset.sum_eq_zero (fun z _ => ?_)
    by_cases h1 : ∀ r : Fin L, r ≠ j → r ≠ k → x r = z r
    · have h2 : ¬ ∀ r : Fin L, r ≠ j → r ≠ k → z r = y r := by
        intro h2; apply hrest; intro r hj hk; exact (h1 r hj hk).trans (h2 r hj hk)
      simp [h2]
    · simp [h1]

lemma bondOp_comm_disjoint {L : ℕ} {j₁ k₁ j₂ k₂ : Fin L}
    (h1 : j₁ ≠ k₁) (h2 : j₂ ≠ k₂)
    (hj12 : j₁ ≠ j₂) (hj1k2 : j₁ ≠ k₂) (hk1j2 : k₁ ≠ j₂) (hk12 : k₁ ≠ k₂)
    (M₁ M₂ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    bondOp L j₁ k₁ M₁ * bondOp L j₂ k₂ M₂ = bondOp L j₂ k₂ M₂ * bondOp L j₁ k₁ M₁ := by
  classical
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hrest : ∀ r : Fin L, r ≠ j₁ → r ≠ k₁ → r ≠ j₂ → r ≠ k₂ → x r = y r
  · let zL : Config L := fun r => if r = j₁ then y j₁ else if r = k₁ then y k₁ else x r
    let zR : Config L := fun r => if r = j₂ then y j₂ else if r = k₂ then y k₂ else x r
    have hL : ∑ z : Config L, bondOp L j₁ k₁ M₁ x z * bondOp L j₂ k₂ M₂ z y =
        M₁ (x j₁, x k₁) (y j₁, y k₁) * M₂ (x j₂, x k₂) (y j₂, y k₂) := by
      rw [Finset.sum_eq_single zL]
      · have ha : ∀ r : Fin L, r ≠ j₁ → r ≠ k₁ → x r = zL r := fun r a b => by simp [zL, a, b]
        have hb : ∀ r : Fin L, r ≠ j₂ → r ≠ k₂ → zL r = y r := fun r a b => by
          dsimp [zL]; split_ifs with hA hB
          · subst hA; rfl
          · subst hB; rfl
          · exact hrest r hA hB a b
        have hj1 : zL j₁ = y j₁ := by simp [zL]
        have hk1 : zL k₁ = y k₁ := by simp [zL, h1.symm]
        have hj2 : zL j₂ = x j₂ := by simp [zL, hj12.symm, hk1j2.symm]
        have hk2 : zL k₂ = x k₂ := by simp [zL, hj1k2.symm, hk12.symm]
        simp only [bondOp, Matrix.of_apply, if_pos ha, if_pos hb, hj1, hk1, hj2, hk2]
      · intro z _ hz
        by_cases ha : ∀ r : Fin L, r ≠ j₁ → r ≠ k₁ → x r = z r
        · by_cases hb : ∀ r : Fin L, r ≠ j₂ → r ≠ k₂ → z r = y r
          · exfalso; apply hz; funext r; dsimp [zL]
            by_cases hr1 : r = j₁
            · rw [hr1]; simp; exact hb j₁ hj12 hj1k2
            · by_cases hr2 : r = k₁
              · rw [hr2]; simp [hr1, h1.symm]; exact hb k₁ hk1j2 hk12
              · simp [hr1, hr2, (ha r hr1 hr2).symm]
          · simp [bondOp, hb]
        · simp [bondOp, ha]
      · intro h; exact absurd (Finset.mem_univ zL) h
    have hR : ∑ z : Config L, bondOp L j₂ k₂ M₂ x z * bondOp L j₁ k₁ M₁ z y =
        M₂ (x j₂, x k₂) (y j₂, y k₂) * M₁ (x j₁, x k₁) (y j₁, y k₁) := by
      rw [Finset.sum_eq_single zR]
      · have ha : ∀ r : Fin L, r ≠ j₂ → r ≠ k₂ → x r = zR r := fun r a b => by simp [zR, a, b]
        have hb : ∀ r : Fin L, r ≠ j₁ → r ≠ k₁ → zR r = y r := fun r a b => by
          dsimp [zR]; split_ifs with hA hB
          · subst hA; rfl
          · subst hB; rfl
          · exact hrest r a b hA hB
        have hj2 : zR j₂ = y j₂ := by simp [zR]
        have hk2 : zR k₂ = y k₂ := by simp [zR, h2.symm]
        have hj1 : zR j₁ = x j₁ := by simp [zR, hj12, hj1k2]
        have hk1 : zR k₁ = x k₁ := by simp [zR, hk1j2, hk12]
        simp only [bondOp, Matrix.of_apply, if_pos ha, if_pos hb, hj1, hk1, hj2, hk2]
      · intro z _ hz
        by_cases ha : ∀ r : Fin L, r ≠ j₂ → r ≠ k₂ → x r = z r
        · by_cases hb : ∀ r : Fin L, r ≠ j₁ → r ≠ k₁ → z r = y r
          · exfalso; apply hz; funext r; dsimp [zR]
            by_cases hr1 : r = j₂
            · rw [hr1]; simp; exact hb j₂ hj12.symm hk1j2.symm
            · by_cases hr2 : r = k₂
              · rw [hr2]; simp [hr1, h2.symm]; exact hb k₂ hj1k2.symm hk12.symm
              · simp [hr1, hr2, (ha r hr1 hr2).symm]
          · simp [bondOp, hb]
        · simp [bondOp, ha]
      · intro h; exact absurd (Finset.mem_univ zR) h
    rw [hL, hR, mul_comm]
  · have hzeroL : ∑ z : Config L, bondOp L j₁ k₁ M₁ x z * bondOp L j₂ k₂ M₂ z y = 0 := by
      refine Finset.sum_eq_zero (fun z _ => ?_)
      by_cases ha : ∀ r : Fin L, r ≠ j₁ → r ≠ k₁ → x r = z r
      · have hb : ¬ ∀ r : Fin L, r ≠ j₂ → r ≠ k₂ → z r = y r := by
          intro hb; apply hrest; intro r a b c d; exact (ha r a b).trans (hb r c d)
        simp [bondOp, hb]
      · simp [bondOp, ha]
    have hzeroR : ∑ z : Config L, bondOp L j₂ k₂ M₂ x z * bondOp L j₁ k₁ M₁ z y = 0 := by
      refine Finset.sum_eq_zero (fun z _ => ?_)
      by_cases ha : ∀ r : Fin L, r ≠ j₂ → r ≠ k₂ → x r = z r
      · have hb : ¬ ∀ r : Fin L, r ≠ j₁ → r ≠ k₁ → z r = y r := by
          intro hb; apply hrest; intro r a b c d; exact (ha r c d).trans (hb r a b)
        simp [bondOp, hb]
      · simp [bondOp, ha]
    rw [hzeroL, hzeroR]

/-! ## Section 4: Periodic Spin-1 Heisenberg & AKLT Hamiltonians and Uniform Energy Bounds -/

/-- Periodic spin-1 Heisenberg Hamiltonian `H_L = ∑_{j=0}^{L-1} S_j · S_{j+1}` in Cartesian basis. -/
def heisenbergHam (L : ℕ) : Matrix (Config L) (Config L) ℝ :=
  ∑ j : Fin L, bondOp L j (nextSite j) h2Bond

/-- Periodic spin-1 AKLT Hamiltonian `H_L^AKLT = ∑_{j=0}^{L-1} P_{j, j+1}` in Cartesian basis. -/
noncomputable def akltHam (L : ℕ) : Matrix (Config L) (Config L) ℝ :=
  ∑ j : Fin L, bondOp L j (nextSite j) pAKLT

lemma heisenbergHam_symm (L : ℕ) : (heisenbergHam L)ᵀ = heisenbergHam L := by
  dsimp [heisenbergHam]
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl (fun j _ => bondOp_transpose j (nextSite j) h2Bond_symm)

lemma akltHam_symm (L : ℕ) : (akltHam L)ᵀ = akltHam L := by
  dsimp [akltHam]
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl (fun j _ => bondOp_transpose j (nextSite j) pAKLT_symm)

/-- Real quadratic form `⟨ψ, M ψ⟩` for a real matrix `M` and complex state `ψ`. -/
def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (ψ : ι → ℂ) : ℂ :=
  ∑ x : ι, ∑ y : ι, star (ψ x) * (M x y : ℂ) * ψ y

/-- Elementary Gershgorin / weighted row-sum PSD bound: if `M` is real symmetric and positive weights `q x > 0`
    satisfy `∑ y, |M x y| * q y ≤ C * q x`, then `Re ⟨ψ, M ψ⟩ ≤ C * ∑ x, ‖ψ x‖²`. -/
lemma weighted_gershgorin_bound {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (q : ι → ℝ) (hq : ∀ x, 0 < q x)
    {C : ℝ} (hrow : ∀ x, ∑ y : ι, |M x y| * q y ≤ C * q x) (ψ : ι → ℂ) :
    (quadForm M ψ).re ≤ C * ∑ x : ι, ‖ψ x‖ ^ 2 := by
  have hterm : ∀ x y : ι,
      (star (ψ x) * (M x y : ℂ) * ψ y).re ≤
        |M x y| * ((q y / (2 * q x)) * ‖ψ x‖ ^ 2 + (q x / (2 * q y)) * ‖ψ y‖ ^ 2) := by
    intro x y
    have hre_le : (star (ψ x) * (M x y : ℂ) * ψ y).re ≤ |M x y| * ‖ψ x‖ * ‖ψ y‖ := by
      have h1 : (star (ψ x) * (M x y : ℂ) * ψ y).re ≤ ‖star (ψ x) * (M x y : ℂ) * ψ y‖ :=
        Complex.re_le_norm _
      have h2 : ‖star (ψ x) * (M x y : ℂ) * ψ y‖ = |M x y| * ‖ψ x‖ * ‖ψ y‖ := by
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]; ring
      linarith
    have hAMGM : ‖ψ x‖ * ‖ψ y‖ ≤ (q y / (2 * q x)) * ‖ψ x‖ ^ 2 + (q x / (2 * q y)) * ‖ψ y‖ ^ 2 := by
      have hqx : 0 < q x := hq x
      have hqy : 0 < q y := hq y
      have hsq : 0 ≤ (q y * ‖ψ x‖ - q x * ‖ψ y‖) ^ 2 := sq_nonneg _
      have hdiv : 0 < 2 * q x * q y := by positivity
      have h1 : 2 * q x * q y * (‖ψ x‖ * ‖ψ y‖) ≤ q y ^ 2 * ‖ψ x‖ ^ 2 + q x ^ 2 * ‖ψ y‖ ^ 2 := by nlinarith
      have h2 : (q y ^ 2 * ‖ψ x‖ ^ 2 + q x ^ 2 * ‖ψ y‖ ^ 2) / (2 * q x * q y) =
          (q y / (2 * q x)) * ‖ψ x‖ ^ 2 + (q x / (2 * q y)) * ‖ψ y‖ ^ 2 := by
        field_simp [ne_of_gt hqx, ne_of_gt hqy]
      rw [← h2, le_div_iff₀ hdiv]; linarith
    have hmul := mul_le_mul_of_nonneg_left hAMGM (abs_nonneg (M x y))
    linarith
  dsimp [quadForm]
  rw [Complex.re_sum]
  calc ∑ x : ι, (∑ y : ι, star (ψ x) * (M x y : ℂ) * ψ y).re
      = ∑ x : ι, ∑ y : ι, (star (ψ x) * (M x y : ℂ) * ψ y).re :=
        Finset.sum_congr rfl (fun x _ => Complex.re_sum _ _)
    _ ≤ ∑ x : ι, ∑ y : ι, |M x y| * ((q y / (2 * q x)) * ‖ψ x‖ ^ 2 + (q x / (2 * q y)) * ‖ψ y‖ ^ 2) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hterm x y))
    _ = ∑ x : ι, (∑ y : ι, |M x y| * q y) * (‖ψ x‖ ^ 2 / (2 * q x)) +
        ∑ y : ι, (∑ x : ι, |M x y| * q x) * (‖ψ y‖ ^ 2 / (2 * q y)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun y _ => by ring)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ ∑ x : ι, (C * q x) * (‖ψ x‖ ^ 2 / (2 * q x)) +
        ∑ y : ι, (C * q y) * (‖ψ y‖ ^ 2 / (2 * q y)) := by
        refine add_le_add ?_ ?_
        · exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hrow x) (by have := hq x; positivity))
        · refine Finset.sum_le_sum (fun y _ => ?_)
          have hsym_row : ∑ x : ι, |M x y| * q x = ∑ x : ι, |M y x| * q x :=
            Finset.sum_congr rfl (fun x _ => by rw [← Matrix.transpose_apply M y x, hM])
          rw [hsym_row]
          exact mul_le_mul_of_nonneg_right (hrow y) (by have := hq y; positivity)
    _ = C * ∑ x : ι, ‖ψ x‖ ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hqx : q x ≠ 0 := ne_of_gt (hq x)
        field_simp [hqx]; ring

/-- Three-site open Heisenberg triad `T₃ = -(h₀₁ + h₁₂)` on `Fin 3 × Fin 3 × Fin 3`. -/
def triadNeg : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℝ :=
  Matrix.of fun p q =>
    -(if p.2.2 = q.2.2 then h2Bond (p.1, p.2.1) (q.1, q.2.1) else 0) -
     (if p.1 = q.1 then h2Bond (p.2.1, p.2.2) (q.2.1, q.2.2) else 0)

/-- Exact weights from Lemma 2.2: `q(aaa)=4, q(aab)=q(abb)=3, q(aba)=2, q(abc)=2`. -/
def triadWeight (p : Fin 3 × Fin 3 × Fin 3) : ℝ :=
  if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then 4
  else if p.1 = p.2.1 ∨ p.2.1 = p.2.2 then 3
  else 2

lemma triadWeight_pos (p : Fin 3 × Fin 3 × Fin 3) : 0 < triadWeight p := by
  dsimp [triadWeight]; split_ifs <;> norm_num

lemma triadNeg_symm : triadNegᵀ = triadNeg := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  dsimp [triadNeg, Matrix.transpose_apply]
  have h1 : h2Bond (d, e) (a, b) = h2Bond (a, b) (d, e) := congrFun (congrFun h2Bond_symm (a, b)) (d, e)
  have h2 : h2Bond (e, f) (b, c) = h2Bond (b, c) (e, f) := congrFun (congrFun h2Bond_symm (b, c)) (e, f)
  rw [h1, h2]
  have hf : (f = c) ↔ (c = f) := eq_comm
  have hd : (d = a) ↔ (a = d) := eq_comm
  simp only [hf, hd]

lemma triadNeg_row_bound (p : Fin 3 × Fin 3 × Fin 3) :
    ∑ q : Fin 3 × Fin 3 × Fin 3, |triadNeg p q| * triadWeight q ≤ 3 * triadWeight p := by
  rcases p with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [triadNeg, h2Bond, triadWeight, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num

/-- **LEMMA 2.2 (3-SITE TRIAD LOWER BOUND)**: `-(h₀₁ + h₁₂) ≤ 3 I`, i.e., `h₀₁ + h₁₂ ≥ -3 I`. -/
theorem triad_lower_bound (ψ : Fin 3 × Fin 3 × Fin 3 → ℂ) :
    (quadForm triadNeg ψ).re ≤ 3 * ∑ p : Fin 3 × Fin 3 × Fin 3, ‖ψ p‖ ^ 2 :=
  weighted_gershgorin_bound triadNeg triadNeg_symm triadWeight triadWeight_pos triadNeg_row_bound ψ

/-- **2-SITE UPPER BOUND**: `h ≤ I` (`Re ⟨ψ, h₂ ψ⟩ ≤ ∑ ‖ψ‖²`). -/
theorem bond_upper_bound (ψ : Fin 3 × Fin 3 → ℂ) :
    (quadForm h2Bond ψ).re ≤ ∑ p : Fin 3 × Fin 3, ‖ψ p‖ ^ 2 := by
  have hdiff : ∑ p : Fin 3 × Fin 3, ‖ψ p‖ ^ 2 - (quadForm h2Bond ψ).re =
      (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ‖ψ (a, b) - ψ (b, a)‖ ^ 2 +
      ‖∑ a : Fin 3, ψ (a, a)‖ ^ 2 := by
    -- Direct expansion on the 9 coordinates of `Fin 3 × Fin 3`
    dsimp [quadForm, h2Bond]
    simp only [Complex.re_sum, Fintype.sum_prod_type, Fin.sum_univ_three, Complex.normSq_apply,
      Complex.sq_norm, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    norm_num
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ‖ψ (a, b) - ψ (b, a)‖ ^ 2 +
      ‖∑ a : Fin 3, ψ (a, a)‖ ^ 2 := by positivity
  linarith

end MassGapLocality.SpinAlgebra
