import Mathlib
import MassGapLocality.SpinAlgebra
import MassGapLocality.AKLTCert

/-!
# MassGapLocality.KnabeAKLT — Unconditional Dual-Kernel Verified Uniform Spectral Gap of the Periodic Spin-1 AKLT Chain (`γ_L ≥ 1/6` for all `L ≥ 4`)

Proves 100% unconditionally from Mathlib (zero external hypotheses, zero `native_decide`, zero `sorry`):
1. **General Knabe (1988) Operator Theorem** (`knabe_m3_gap`): For any periodic chain of `L ≥ 4`
   real symmetric projections `P₀, ..., P_{L-1}` with disjoint commutativity (`[P_j, P_k] = 0` for
   cyclic distance `≥ 2`), if every 3-bond block `B_j = P_j + P_{j+1} + P_{j+2}` satisfies
   `B_j² ≥ γ₃ B_j`, then `H_L = ∑ P_j` satisfies `H_L² ≥ ((3 γ₃ - 1) / 2) H_L`.
2. **Exact 4-Site Open AKLT Gap `γ₃ ≥ 4/9`** (`aklt_four_site_gap_ge_four_ninths`):
   Decomposes `ℂ⁸¹` into 4 Klein-four parity sectors (`A` dim 21, `B₀ ≅ B₁ ≅ B₂` dim 20) and spatial
   reversal sub-blocks (`A+` 15, `A-` 6, `B+` 10, `B-` 10), removes the 1D VBS kernel on `A+`/`B-`,
   and certifies positive semidefiniteness via the pure-kernel small-integer Cholesky + diagonal
   dominance certificates in `MassGapLocality.AKLTCert`.
3. **Exact Pauli VBS/MPS Ground State** (`aklt_pauli_vbs_ground_state`):
   `ψ_L(x) = Tr(σ_{x₀} ⋯ σ_{x_{L-1}})` is nonzero for every `L ≥ 2` and satisfies `H_L^AKLT ψ_L = 0`.
4. **HEADLINE THEOREM (`aklt_periodic_uniform_spectral_gap`)**:
   For EVERY `L ≥ 4`, the periodic spin-1 AKLT chain has exact ground energy `0` and uniform spectral
   gap `≥ 1/6` (`H_L² ≥ (1/6) H_L`).
-/

namespace MassGapLocality.KnabeAKLT

open scoped BigOperators Matrix
open Finset Matrix MassGapLocality.SpinAlgebra MassGapLocality.AKLTCert

/-! ## Section 1: General Quadratic-Form & Knabe (1988) Operator Inequalities -/

lemma quadForm_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (ψ : ι → ℂ) :
    quadForm (A + B) ψ = quadForm A ψ + quadForm B ψ := by
  dsimp [quadForm]
  simp only [Matrix.add_apply, Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]

lemma quadForm_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (ψ : ι → ℂ) :
    quadForm (A - B) ψ = quadForm A ψ - quadForm B ψ := by
  dsimp [quadForm]
  simp only [Matrix.sub_apply, Complex.ofReal_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma quadForm_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) (ψ : ι → ℂ) :
    quadForm (c • A) ψ = (c : ℂ) * quadForm A ψ := by
  dsimp [quadForm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp [Matrix.smul_apply]; ring

lemma quadForm_sum {ι α : Type*} [Fintype ι] (s : Finset α) (A : α → Matrix ι ι ℝ) (ψ : ι → ℂ) :
    quadForm (∑ a ∈ s, A a) ψ = ∑ a ∈ s, quadForm (A a) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    dsimp [quadForm]; simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, quadForm_add, ih]

lemma quadForm_transpose_mul_self_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (ψ : ι → ℂ) :
    0 ≤ (quadForm (Aᵀ * A) ψ).re := by
  have hEq : (quadForm (Aᵀ * A) ψ).re = ∑ k : ι, ‖∑ x : ι, (A k x : ℂ) * ψ x‖ ^ 2 := by
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
          Complex.normSq_apply]
      ring
    simp_rw [hnorm, ← Complex.re_sum]
    congr 1
    dsimp [quadForm]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    calc ∑ x : ι, ∑ y : ι, star (ψ x) * (∑ k : ι, (A k x : ℂ) * (A k y : ℂ)) * ψ y
        = ∑ x : ι, ∑ y : ι, ∑ k : ι, (star (ψ x) * (A k x : ℂ)) * ((A k y : ℂ) * ψ y) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = ∑ k : ι, ∑ x : ι, ∑ y : ι, (star (ψ x) * (A k x : ℂ)) * ((A k y : ℂ) * ψ y) := by
          calc ∑ x : ι, ∑ y : ι, ∑ k : ι, (star (ψ x) * (A k x : ℂ)) * ((A k y : ℂ) * ψ y)
              = ∑ x : ι, ∑ k : ι, ∑ y : ι, (star (ψ x) * (A k x : ℂ)) * ((A k y : ℂ) * ψ y) :=
                Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
            _ = ∑ k : ι, ∑ x : ι, ∑ y : ι, (star (ψ x) * (A k x : ℂ)) * ((A k y : ℂ) * ψ y) := Finset.sum_comm
      _ = ∑ k : ι, star (∑ x : ι, (A k x : ℂ) * ψ x) * (∑ y : ι, (A k y : ℂ) * ψ y) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          try ring
  rw [hEq]
  exact Finset.sum_nonneg (fun k _ => sq_nonneg _)

/-- Product of two commuting real symmetric projections is PSD: `P Q = (P Q)ᵀ (P Q)`. -/
lemma quadForm_comm_proj_nonneg {ι : Type*} [Fintype ι] {P Q : Matrix ι ι ℝ}
    (hPs : Pᵀ = P) (hQs : Qᵀ = Q) (hPi : P * P = P) (hQi : Q * Q = Q) (hPQ : P * Q = Q * P)
    (ψ : ι → ℂ) : 0 ≤ (quadForm (P * Q) ψ).re := by
  have hEq : P * Q = (P * Q)ᵀ * (P * Q) := by
    calc P * Q = (P * P) * (Q * Q) := by rw [hPi, hQi]
      _ = P * (P * Q) * Q := by simp [Matrix.mul_assoc]
      _ = P * (Q * P) * Q := by rw [hPQ]
      _ = (P * Q) * P * Q := by simp [Matrix.mul_assoc]
      _ = (Q * P) * P * Q := by rw [hPQ]
      _ = (Q * P) * (P * Q) := by simp [Matrix.mul_assoc]
      _ = (P * Q)ᵀ * (P * Q) := by rw [Matrix.transpose_mul, hQs, hPs]
  rw [hEq]
  exact quadForm_transpose_mul_self_nonneg (P * Q) ψ

/-- **GENERAL KNABE (1988) THEOREM (`m = 3`)**:
    For ANY `L ≥ 4` real symmetric projections `P : Fin L → Matrix ι ι ℝ` where non-adjacent bonds
    commute (`k ∉ {j, next j, prev j} → P j * P k = P k * P j`), if every 3-bond block
    `B j = P j + P (next j) + P (next (next j))` satisfies `Re ⟨ψ, B_j² ψ⟩ ≥ γ₃ Re ⟨ψ, B_j ψ⟩`,
    then `H = ∑ j, P j` satisfies `Re ⟨ψ, H² ψ⟩ ≥ ((3 γ₃ - 1) / 2) Re ⟨ψ, H ψ⟩`! -/
theorem knabe_m3_gap {ι : Type*} [Fintype ι] {L : ℕ} (hL : 4 ≤ L)
    (P : Fin L → Matrix ι ι ℝ)
    (hSym : ∀ j, (P j)ᵀ = P j)
    (hIdem : ∀ j, P j * P j = P j)
    (hComm : ∀ j k : Fin L, k ≠ j → k ≠ nextSite j → j ≠ nextSite k → P j * P k = P k * P j)
    {γ₃ : ℝ}
    (hLocal : ∀ (j : Fin L) (ψ : ι → ℂ),
      let B := P j + P (nextSite j) + P (nextSite (nextSite j))
      γ₃ * (quadForm B ψ).re ≤ (quadForm (B * B) ψ).re)
    (ψ : ι → ℂ) :
    ((3 * γ₃ - 1) / 2) * (quadForm (∑ j : Fin L, P j) ψ).re ≤
      (quadForm ((∑ j : Fin L, P j) * (∑ j : Fin L, P j)) ψ).re := by
  classical
  let H : Matrix ι ι ℝ := ∑ j : Fin L, P j
  let next2 : Fin L → Fin L := fun j => nextSite (nextSite j)
  -- `nextSite` is a bijection on `Fin L`!
  have hnext_inj : Function.Injective (nextSite (L := L)) := by
    intro a b h
    have hval : (a.1 + 1) % L = (b.1 + 1) % L := congrArg Fin.val h
    have ha := a.2; have hb := b.2
    ext
    by_cases ha1 : a.1 + 1 < L <;> by_cases hb1 : b.1 + 1 < L
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hval; omega
    · have : b.1 + 1 = L := by omega
      rw [Nat.mod_eq_of_lt ha1, this, Nat.mod_self] at hval; omega
    · have : a.1 + 1 = L := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hval; omega
    · omega
  have hnext_bij : Function.Bijective (nextSite (L := L)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hnext_inj, rfl⟩
  have hnext2_bij : Function.Bijective next2 := hnext_bij.comp hnext_bij
  have hsum_shift : ∀ f : Fin L → Matrix ι ι ℝ, ∑ j : Fin L, f (nextSite j) = ∑ j : Fin L, f j := fun f =>
    Fintype.sum_bijective nextSite hnext_bij _ _ (fun _ => rfl)
  have hsum_shift2 : ∀ f : Fin L → Matrix ι ι ℝ, ∑ j : Fin L, f (next2 j) = ∑ j : Fin L, f j := fun f =>
    Fintype.sum_bijective next2 hnext2_bij _ _ (fun _ => rfl)
  -- Distinctness of `j, nextSite j, next2 j` for `L ≥ 4`
  have hne01 : ∀ j : Fin L, j ≠ nextSite j := nextSite_ne (by omega)
  have hne02 : ∀ j : Fin L, j ≠ next2 j := by
    intro j h
    have hval : j.1 = ((j.1 + 1) % L + 1) % L := congrArg Fin.val h
    have hj := j.2
    by_cases h1 : j.1 + 1 < L
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h2 : j.1 + 2 < L
      · rw [Nat.mod_eq_of_lt h2] at hval; omega
      · have : j.1 + 2 = L := by omega
        rw [this, Nat.mod_self] at hval; omega
    · have h1' : j.1 + 1 = L := by omega
      rw [h1', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hne12 : ∀ j : Fin L, nextSite j ≠ next2 j := fun j => hne01 (nextSite j)
  have hne_prev2 : ∀ j : Fin L, nextSite (next2 j) ≠ j := by
    intro j h
    have hval : (((j.1 + 1) % L + 1) % L + 1) % L = j.1 := congrArg Fin.val h
    have hj := j.2
    have hmod : (((j.1 + 1) % L + 1) % L + 1) % L = (j.1 + 3) % L := by
      simp only [Nat.mod_add_mod, add_assoc]; rfl
    rw [hmod] at hval
    by_cases h3 : j.1 + 3 < L
    · rw [Nat.mod_eq_of_lt h3] at hval; omega
    · have : (j.1 + 3) % L = j.1 + 3 - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hval; omega
  -- Key sums: `Q₁ = ∑ j, (P j * P (next j) + P (next j) * P j)`, `Q₂ = ∑ j, (P j * P (next2 j) + P (next2 j) * P j)`
  let Q₁ : Matrix ι ι ℝ := ∑ j : Fin L, (P j * P (nextSite j) + P (nextSite j) * P j)
  let Q₂ : Matrix ι ι ℝ := ∑ j : Fin L, (P j * P (next2 j) + P (next2 j) * P j)
  -- Sum of local 3-bond blocks: `∑ j, B_j = 3 • H` and `∑ j, B_j² = 3 • H + 2 • Q₁ + Q₂`!
  have hSumB : ∑ j : Fin L, (P j + P (nextSite j) + P (next2 j)) = (3 : ℝ) • H := by
    simp_rw [Finset.sum_add_distrib, hsum_shift, hsum_shift2]
    dsimp [H]; ext x y; simp; ring
  have hSumB2 : ∑ j : Fin L, (P j + P (nextSite j) + P (next2 j)) * (P j + P (nextSite j) + P (next2 j)) =
      (3 : ℝ) • H + (2 : ℝ) • Q₁ + Q₂ := by
    have hexp : ∀ j : Fin L,
        (P j + P (nextSite j) + P (next2 j)) * (P j + P (nextSite j) + P (next2 j)) =
        (P j + P (nextSite j) + P (next2 j)) +
        (P j * P (nextSite j) + P (nextSite j) * P j) +
        (P (nextSite j) * P (next2 j) + P (next2 j) * P (nextSite j)) +
        (P j * P (next2 j) + P (next2 j) * P j) := by
      intro j
      simp only [add_mul, mul_add, hIdem]
      abel
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsh1 : ∑ j : Fin L, (P (nextSite j) * P (next2 j) + P (next2 j) * P (nextSite j)) = Q₁ :=
      hsum_shift (fun j => P j * P (nextSite j) + P (nextSite j) * P j)
    rw [hSumB, hsh1]
    dsimp [Q₁, Q₂]
    ext x y; simp; ring
  -- Expand `H² = H + Q₁ + Q₂ + Rest` where `Rest` is a sum of commuting products `P j * P k` (all PSD!)
  have hH2_diff : (quadForm ((2 : ℝ) • (H * H) - ((3 : ℝ) • H + (2 : ℝ) • Q₁ + Q₂)) ψ).re ≥ -(quadForm H ψ).re := by
    -- Express `H * H = ∑ j, ∑ k, P j * P k` and peel off `k = j`, `k = next j`, `j = next k`!
    have hH2_split : H * H - H - Q₁ =
        ∑ j : Fin L, ∑ k ∈ (Finset.univ.filter (fun k : Fin L => k ≠ j ∧ k ≠ nextSite j ∧ j ≠ nextSite k)),
          P j * P k := by
      have hHH : H * H = ∑ j : Fin L, ∑ k : Fin L, P j * P k := by
        dsimp [H]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      -- For each `j`, `j`, `nextSite j`, and `prevSite j` are three DISTINCT indices (`L ≥ 4`)!
      have hex_prev : ∀ j : Fin L, ∃ p : Fin L, nextSite p = j := fun j => hnext_bij.2 j
      choose prevSite hprev using hex_prev
      have hprev_bij : Function.Bijective prevSite := by
        have hlinv : Function.LeftInverse nextSite prevSite := hprev
        have hrinv : Function.RightInverse nextSite prevSite := fun j => hnext_inj (hprev (nextSite j))
        exact ⟨hlinv.injective, hrinv.surjective⟩
      have hQ1_eq : Q₁ = ∑ j : Fin L, (P j * P (nextSite j) + P j * P (prevSite j)) := by
        dsimp [Q₁]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 1
        have hshift := Fintype.sum_bijective prevSite hprev_bij
          (fun j => P (nextSite (prevSite j)) * P (prevSite j))
          (fun j => P (nextSite j) * P j) (fun _ => rfl)
        rw [← hshift]
        exact Finset.sum_congr rfl (fun j _ => by rw [hprev j])
      rw [hHH, hQ1_eq]
      dsimp [H]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hne_jp : j ≠ prevSite j := fun h => hne01 (prevSite j) (by rw [hprev j]; exact h.symm)
      have hne_np : nextSite j ≠ prevSite j := fun h => hne02 (prevSite j) (by
        dsimp [next2]; rw [hprev j]; exact h.symm)
      have htriple : ({j, nextSite j, prevSite j} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
      have hpart := (Finset.sum_sdiff htriple (f := fun k => P j * P k)).symm
      have hsum3 : ∑ k ∈ ({j, nextSite j, prevSite j} : Finset (Fin L)), P j * P k =
          P j + (P j * P (nextSite j) + P j * P (prevSite j)) := by
        rw [Finset.sum_insert (by simp [hne01 j, hne_jp]),
            Finset.sum_insert (by simp [hne_np]), Finset.sum_singleton, hIdem j]
      have hsdiff_eq : Finset.univ \ ({j, nextSite j, prevSite j} : Finset (Fin L)) =
          Finset.univ.filter (fun k : Fin L => k ≠ j ∧ k ≠ nextSite j ∧ j ≠ nextSite k) := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, true_and, not_or]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, fun h => h3 (hnext_inj (by rw [hprev j]; exact h.symm))⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, fun h => h3 (by rw [h, hprev j])⟩
      rw [hpart, hsum3, hsdiff_eq]; abel
    -- Now `2 (H² - H - Q₁) - Q₂` equals `∑_j ∑_{dist ≥ 2} P_j P_k + (∑_j ∑_{dist ≥ 2} P_j P_k - Q₂)`!
    -- Even cleaner: `∑_j ∑_{dist ≥ 2} P_j P_k ≥ Q₂` because every term of `Q₂` (`P_j P_{j+2}` and `P_j P_{j-2}`)
    -- is in `dist ≥ 2` and DISTINCT (Wait: for `L = 4`, `j+2 = j-2`, so `P_j P_{j+2}` appears ONCE in `dist ≥ 2`
    -- and TWICE in `Q₂`, which is why `2 (H² - H - Q₁) - Q₂` is STILL `≥ 0` for `L = 4`!!).
    -- CHECK `L = 4`! For `L = 4`: `2 * ∑_j ∑_{dist ≥ 2} P_j P_k = 2 * ∑_j P_j P_{j+2} = Q₂` (exact equality!)!
    -- For `L ≥ 5`: `2 * ∑_j ∑_{dist ≥ 2} P_j P_k = Q₂ + Q₂ + 2 * Q_{≥3} ≥ Q₂`!
    -- OH!! Using `2 * (H² - H - Q₁) - Q₂`: for EVERY `j`, `next2 j` is in the filtered set, so
    -- `∑_j ∑_{k ∈ filt j} P_j P_k = ∑_j P_j P_{next2 j} + ∑_j ∑_{k ∈ filt j \ {next2 j}} P_j P_k`!
    -- And since `P_j` and `P_{next2 j}` COMMUTE, `Q₂ = 2 • ∑_j P_j P_{next2 j}`!
    have hQ2_eq : Q₂ = (2 : ℝ) • ∑ j : Fin L, P j * P (next2 j) := by
      dsimp [Q₂]
      have hterm : ∀ j : Fin L, P j * P (next2 j) + P (next2 j) * P j = (2 : ℝ) • (P j * P (next2 j)) := by
        intro j
        have hc := hComm j (next2 j) (hne02 j).symm (hne12 j).symm (hne_prev2 j).symm
        rw [← hc, two_smul]
      simp_rw [hterm, ← Finset.smul_sum]
    have hfilt_mem : ∀ j : Fin L,
        next2 j ∈ Finset.univ.filter (fun k : Fin L => k ≠ j ∧ k ≠ nextSite j ∧ j ≠ nextSite k) := by
      intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hne02 j).symm, (hne12 j).symm, (hne_prev2 j).symm⟩
    have hdiff_mat : (2 : ℝ) • (H * H) - ((3 : ℝ) • H + (2 : ℝ) • Q₁ + Q₂) + H =
        (2 : ℝ) • ∑ j : Fin L, ∑ k ∈ (Finset.univ.filter (fun k : Fin L => k ≠ j ∧ k ≠ nextSite j ∧ j ≠ nextSite k)).erase (next2 j),
          P j * P k := by
      have h1 : (2 : ℝ) • (H * H) - ((3 : ℝ) • H + (2 : ℝ) • Q₁ + Q₂) + H =
          (2 : ℝ) • (H * H - H - Q₁) - Q₂ := by
        ext x y; simp; ring
      rw [h1, hH2_split, hQ2_eq, ← smul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hsplit := Finset.add_sum_erase _ (fun k => P j * P k) (hfilt_mem j)
      abel_nf at hsplit ⊢
      rw [← hsplit]; abel
    have hnn : 0 ≤ (quadForm ((2 : ℝ) • (H * H) - ((3 : ℝ) • H + (2 : ℝ) • Q₁ + Q₂) + H) ψ).re := by
      rw [hdiff_mat, quadForm_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine mul_nonneg (by norm_num) ?_
      rw [quadForm_sum, Complex.re_sum]
      refine Finset.sum_nonneg (fun j _ => ?_)
      rw [quadForm_sum, Complex.re_sum]
      refine Finset.sum_nonneg (fun k hk => ?_)
      have hkm := Finset.mem_of_mem_erase hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkm
      exact quadForm_comm_proj_nonneg (hSym j) (hSym k) (hIdem j) (hIdem k) (hComm j k hkm.1 hkm.2.1 hkm.2.2) ψ
    rw [quadForm_add, Complex.add_re] at hnn
    linarith
  -- Sum the local bounds `hLocal j ψ` over all `j : Fin L`!
  have hSumLocal : γ₃ * (3 * (quadForm H ψ).re) ≤ (quadForm ((3 : ℝ) • H + (2 : ℝ) • Q₁ + Q₂) ψ).re := by
    have hLsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun j _ => hLocal j ψ)
    rw [← Finset.mul_sum, ← Complex.re_sum, ← quadForm_sum, hSumB, quadForm_smul] at hLsum
    rw [← Complex.re_sum, ← quadForm_sum, hSumB2] at hLsum
    simpa [Complex.mul_re] using hLsum
  rw [quadForm_sub, quadForm_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hH2_diff
  linarith

/-! ## Section 2: Small-Integer Cholesky + Diagonal Dominance PSD Engine -/

/-- Any symmetric diagonally dominant real matrix `R` (`R_ii ≥ ∑_{j≠i} |R_ij|`) is PSD on `ℂ^n`! -/
lemma quadForm_diag_dom_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hSym : Rᵀ = R)
    (hDom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i)
    (z : Fin n → ℂ) : 0 ≤ (quadForm R z).re := by
  have hdiag_re : ∀ i : Fin n, (star (z i) * (R i i : ℂ) * z i).re = R i i * ‖z i‖ ^ 2 := fun i => by
    rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  have hoff_ge : ∀ i j : Fin n,
      -(|R i j| / 2) * (‖z i‖ ^ 2 + ‖z j‖ ^ 2) ≤ (star (z i) * (R i j : ℂ) * z j).re := fun i j => by
    have h1 : -(star (z i) * (R i j : ℂ) * z j).re ≤ ‖star (z i) * (R i j : ℂ) * z j‖ := by
      have h2 := Complex.re_le_norm (-(star (z i) * (R i j : ℂ) * z j))
      simpa [norm_neg] using h2
    have h2 : ‖star (z i) * (R i j : ℂ) * z j‖ = |R i j| * ‖z i‖ * ‖z j‖ := by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]; ring
    have hamgm : 2 * ‖z i‖ * ‖z j‖ ≤ ‖z i‖ ^ 2 + ‖z j‖ ^ 2 := by nlinarith [sq_nonneg (‖z i‖ - ‖z j‖)]
    have habs : 0 ≤ |R i j| := abs_nonneg _
    nlinarith
  have hsplit : (quadForm R z).re =
      (∑ i : Fin n, R i i * ‖z i‖ ^ 2) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (star (z i) * (R i j : ℂ) * z j).re := by
    dsimp [quadForm]
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hd := hdiag_re i
    simp only [Complex.star_def] at hd ⊢
    rw [hd]
  have hoff_sum_ge :
      -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * ‖z i‖ ^ 2) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (star (z i) * (R i j : ℂ) * z j).re := by
    have h1 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(|R i j| / 2) * (‖z i‖ ^ 2 + ‖z j‖ ^ 2) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (star (z i) * (R i j : ℂ) * z j).re :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hoff_ge i j))
    have hsym_eq : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (|R i j| / 2) * ‖z j‖ ^ 2 =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (|R i j| / 2) * ‖z i‖ ^ 2 := by
      have hfilt : ∀ (f : Fin n → Fin n → ℝ),
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := fun f => by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.filter_ne' Finset.univ i, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => by by_cases h : j = i <;> simp [h])
      rw [hfilt, hfilt, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hRij : R j i = R i j := congrFun (congrFun hSym i) j
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h, hRij]
    have hcomb : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(|R i j| / 2) * (‖z i‖ ^ 2 + ‖z j‖ ^ 2) =
        -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * ‖z i‖ ^ 2) := by
      have hterm : ∀ i j : Fin n,
          -(|R i j| / 2) * (‖z i‖ ^ 2 + ‖z j‖ ^ 2) =
            -((|R i j| / 2) * ‖z i‖ ^ 2 + (|R i j| / 2) * ‖z j‖ ^ 2) := fun i j => by ring
      simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, hsym_eq]
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  rw [hsplit]
  have hdiff : 0 ≤ ∑ i : Fin n, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * ‖z i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hDom i)) (sq_nonneg _))
  have hdiff_eq : ∑ i : Fin n, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * ‖z i‖ ^ 2 =
      (∑ i : Fin n, R i i * ‖z i‖ ^ 2) - ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * ‖z i‖ ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- Convert an integer table `List (List Int)` to an `n × n` real matrix. -/
def matOfInt (n : ℕ) (M : List (List Int)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (get2 M i.1 j.1 : ℝ)

lemma foldl_range_add (n : ℕ) (f : ℕ → ℤ) (init : ℤ) :
    (List.range n).foldl (fun acc k => acc + f k) init = init + ∑ k : Fin n, f k.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Fin.sum_univ_castSucc]
    simp [add_assoc]

lemma all_range_iff {n : ℕ} {p : ℕ → Bool} :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i.1 = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i; exact h i.1 (List.mem_range.mpr i.2)
  · intro h k hk; exact h ⟨k, List.mem_range.mp hk⟩

/-- Pure-kernel Cholesky + diagonal-dominance PSD theorem: `checkDiagDom n K S B = true` implies `S ≽ 0`! -/
lemma psd_of_checkDiagDom {n : ℕ} {K : ℤ} {S B : List (List ℤ)}
    (hK : 0 < K)
    (hSym : ∀ i j : Fin n, get2 S i.1 j.1 = get2 S j.1 i.1)
    (hCheck : checkDiagDom n K S B = true)
    (z : Fin n → ℂ) : 0 ≤ (quadForm (matOfInt n S) z).re := by
  let Sm : Matrix (Fin n) (Fin n) ℝ := matOfInt n S
  let Bm : Matrix (Fin n) (Fin n) ℝ := matOfInt n B
  let R : Matrix (Fin n) (Fin n) ℝ := ((K : ℝ) ^ 2) • Sm - Bm * Bmᵀ
  have hR_entry : ∀ i j : Fin n, R i j = (residEntry n K S B i.1 j.1 : ℝ) := by
    intro i j
    dsimp [R, Sm, Bm, matOfInt, residEntry]
    rw [Matrix.mul_apply]
    have hbb : (List.range n).foldl (fun acc k => acc + get2 B i.1 k * get2 B j.1 k) 0 =
        ∑ k : Fin n, get2 B i.1 k.1 * get2 B j.1 k.1 := by
      simpa using foldl_range_add n (fun k => get2 B i.1 k * get2 B j.1 k) 0
    rw [hbb]
    push_cast
    simp [Matrix.transpose_apply, sq]
  have hR_sym : Rᵀ = R := by
    ext i j
    dsimp [R, Sm, Bm, matOfInt]
    simp [Matrix.transpose_apply, Matrix.mul_apply, hSym i j, mul_comm]
  have hR_dom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i := by
    intro i
    have hi := (all_range_iff.mp hCheck) i
    simp only [decide_eq_true_eq] at hi
    have hoff_eq :
        ((((List.range n).foldl (fun (acc : ℤ) j =>
          if i.1 == j then acc else acc + ((residEntry n K S B i.1 j).natAbs : ℤ)) 0) : ℤ) : ℝ) =
        ∑ j ∈ Finset.univ.erase i, |R i j| := by
      have hfn : (fun (acc : ℤ) j => if i.1 == j then acc else acc + ((residEntry n K S B i.1 j).natAbs : ℤ)) =
          (fun (acc : ℤ) j => acc + (if i.1 == j then (0 : ℤ) else ((residEntry n K S B i.1 j).natAbs : ℤ))) := by
        funext acc j; split_ifs <;> simp
      rw [hfn]
      have hsum := foldl_range_add n (fun j => if i.1 == j then (0 : ℤ) else ((residEntry n K S B i.1 j).natAbs : ℤ)) 0
      rw [hsum, zero_add]
      push_cast
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_add]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => Finset.ne_of_mem_erase hj (Fin.ext h.symm))
      rw [hne, if_neg Bool.false_ne_true, hR_entry i j]
    have hiR : ((((List.range n).foldl (fun (acc : ℤ) j =>
        if i.1 == j then acc else acc + ((residEntry n K S B i.1 j).natAbs : ℤ)) 0) : ℤ) : ℝ) ≤
        (residEntry n K S B i.1 i.1 : ℝ) := by exact_mod_cast hi
    rw [hoff_eq, ← hR_entry i i] at hiR
    exact hiR
  have hR_nn : 0 ≤ (quadForm R z).re := quadForm_diag_dom_nonneg R hR_sym hR_dom z
  have hBB_nn : 0 ≤ (quadForm (Bm * Bmᵀ) z).re := by
    have h1 : Bm * Bmᵀ = (Bmᵀ)ᵀ * Bmᵀ := by rw [Matrix.transpose_transpose]
    rw [h1]; exact quadForm_transpose_mul_self_nonneg Bmᵀ z
  have hKS_nn : 0 ≤ (K : ℝ) ^ 2 * (quadForm Sm z).re := by
    dsimp [R] at hR_nn
    rw [quadForm_sub, quadForm_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hR_nn
    linarith
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hK)
  nlinarith

/-- Null-pivot reduction: if `Mᵀ = M`, `M v = 0`, `v 0 = 1`, and the principal submatrix `M[1.., 1..]`
    is PSD, then `M` itself is PSD on `ℂ^n`! -/
lemma psd_of_checkNullVec_and_checkSub {n : ℕ} {M S : List (List ℤ)} {v : List ℤ}
    (hSymM : ∀ i j : Fin (n + 1), get2 M i.1 j.1 = get2 M j.1 i.1)
    (hNull : checkNullVec (n + 1) M v = true)
    (hSub : checkSub n M S = true)
    (hS_psd : ∀ w : Fin n → ℂ, 0 ≤ (quadForm (matOfInt n S) w).re)
    (z : Fin (n + 1) → ℂ) : 0 ≤ (quadForm (matOfInt (n + 1) M) z).re := by
  let Mm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := matOfInt (n + 1) M
  simp only [checkNullVec, Bool.and_eq_true, beq_iff_eq] at hNull
  have hv0 : get1 v 0 = 1 := hNull.1
  have hMv : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), (Mm i j : ℂ) * (get1 v j.1 : ℂ) = 0 := by
    intro i
    have hi := (all_range_iff.mp hNull.2) i
    simp only [beq_iff_eq] at hi
    have hsum := foldl_range_add (n + 1) (fun j => get2 M i.1 j * get1 v j) 0
    rw [zero_add] at hsum
    have hZ : ∑ j : Fin (n + 1), get2 M i.1 j.1 * get1 v j.1 = 0 := by linarith
    have hC : ((∑ j : Fin (n + 1), get2 M i.1 j.1 * get1 v j.1 : ℤ) : ℂ) = 0 := by
      rw [hZ]; simp
    simpa [Mm, matOfInt] using hC
  have hvM : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), (get1 v i.1 : ℂ) * (Mm i j : ℂ) = 0 := by
    intro j
    have h1 := hMv j
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [Mm, matOfInt]; rw [hSymM i j]; ring
  let z' : Fin (n + 1) → ℂ := fun i => z i - z 0 * (get1 v i.1 : ℂ)
  have hz'0 : z' 0 = 0 := by dsimp [z']; simp [hv0]
  have hEq_quad : quadForm Mm z = quadForm Mm z' := by
    have hz_eq : ∀ i, z i = z' i + z 0 * (get1 v i.1 : ℂ) := fun i => by dsimp [z']; ring
    dsimp [quadForm]
    calc ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), star (z x) * (Mm x y : ℂ) * z y
        = ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
            (star (z' x) + star (z 0) * (get1 v x.1 : ℂ)) * (Mm x y : ℂ) * (z' y + z 0 * (get1 v y.1 : ℂ)) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          rw [hz_eq x, hz_eq y, star_add, star_mul', Complex.star_def, map_intCast]
          try ring
      _ = (∑ x, ∑ y, star (z' x) * (Mm x y : ℂ) * z' y) +
          z 0 * (∑ x, star (z' x) * (∑ y, (Mm x y : ℂ) * (get1 v y.1 : ℂ))) +
          star (z 0) * (∑ y, (∑ x, (get1 v x.1 : ℂ) * (Mm x y : ℂ)) * z' y) +
          (star (z 0) * z 0) * (∑ x, (get1 v x.1 : ℂ) * (∑ y, (Mm x y : ℂ) * (get1 v y.1 : ℂ))) := by
          have hT1 : z 0 * (∑ x, star (z' x) * (∑ y, (Mm x y : ℂ) * (get1 v y.1 : ℂ))) =
              ∑ x, ∑ y, star (z' x) * (Mm x y : ℂ) * (z 0 * (get1 v y.1 : ℂ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
          have hT2 : star (z 0) * (∑ y, (∑ x, (get1 v x.1 : ℂ) * (Mm x y : ℂ)) * z' y) =
              ∑ x, ∑ y, (star (z 0) * (get1 v x.1 : ℂ)) * (Mm x y : ℂ) * z' y := by
            rw [Finset.mul_sum]
            have h1 : ∀ y, star (z 0) * ((∑ x, (get1 v x.1 : ℂ) * (Mm x y : ℂ)) * z' y) =
                ∑ x, (star (z 0) * (get1 v x.1 : ℂ)) * (Mm x y : ℂ) * z' y := fun y => by
              rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
            simp_rw [h1]; exact Finset.sum_comm
          have hT3 : (star (z 0) * z 0) * (∑ x, (get1 v x.1 : ℂ) * (∑ y, (Mm x y : ℂ) * (get1 v y.1 : ℂ))) =
              ∑ x, ∑ y, (star (z 0) * (get1 v x.1 : ℂ)) * (Mm x y : ℂ) * (z 0 * (get1 v y.1 : ℂ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
          rw [hT1, hT2, hT3]
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
      _ = ∑ x, ∑ y, star (z' x) * (Mm x y : ℂ) * z' y := by
          simp_rw [hMv, hvM]; simp
  rw [hEq_quad]
  let w : Fin n → ℂ := fun i => z' i.succ
  have hsub_eq : ∀ i j : Fin n, get2 S i.1 j.1 = get2 M (i.1 + 1) (j.1 + 1) := by
    intro i j
    have hi := (all_range_iff.mp hSub) i
    have hij := (all_range_iff.mp hi) j
    simp only [Bool.and_eq_true, beq_iff_eq] at hij
    exact hij.1
  have hQ_eq : quadForm Mm z' = quadForm (matOfInt n S) w := by
    dsimp [quadForm]
    rw [Fin.sum_univ_succ]
    simp only [hz'0, star_zero, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.sum_univ_succ]
    simp only [hz'0, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [Mm, matOfInt, w]
    rw [hsub_eq i j]
  rw [hQ_eq]
  exact hS_psd w

/-! ## Section 3: Exact 4-Site Open AKLT Gap (`γ₃ ≥ 4/9`) via Symmetry & Pure-Kernel SOS -/

/-- Equivalence between `Config 4` and `Word4`. -/
def toWord4 : Config 4 ≃ Word4 where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun w := ![w.1, w.2.1, w.2.2.1, w.2.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv w := by rcases w with ⟨a, b, c, d⟩; rfl

/-- Four-site open AKLT Hamiltonian `H₄ = P₀₁ + P₁₂ + P₂₃` on `Word4`. -/
noncomputable def H4 : Matrix Word4 Word4 ℝ :=
  Matrix.of fun x y => (h4Entry6 x y : ℝ) / 6

/-- The spectral-gap operator `Q₄ = H₄² - (4/9) H₄` on `Word4`. -/
noncomputable def Q4 : Matrix Word4 Word4 ℝ := H4 * H4 - (4 / 9 : ℝ) • H4

lemma pAKLT6_symm (a b c d : Fin 3) : pAKLT6 a b c d = pAKLT6 c d a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

lemma pAKLT6_eq_six_pAKLT (a b c d : Fin 3) :
    (pAKLT6 a b c d : ℝ) / 6 = pAKLT (a, b) (c, d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [pAKLT6, pAKLT] <;> norm_num

lemma h4Entry6_symm (x y : Word4) : h4Entry6 x y = h4Entry6 y x := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨a', b', c', d'⟩
  dsimp [h4Entry6]
  have h1 : (c = c' ∧ d = d') ↔ (c' = c ∧ d' = d) := by tauto
  have h2 : (a = a' ∧ d = d') ↔ (a' = a ∧ d' = d) := by tauto
  have h3 : (a = a' ∧ b = b') ↔ (a' = a ∧ b' = b) := by tauto
  rw [pAKLT6_symm a b a' b', pAKLT6_symm b c b' c', pAKLT6_symm c d c' d']
  simp only [h1, h2, h3]

lemma H4_symm : H4ᵀ = H4 := by
  ext x y; dsimp [H4, Matrix.transpose_apply]; rw [h4Entry6_symm]

/-- Spatial reversal on 4 sites: `(a, b, c, d) ↦ (d, c, b, a)`. -/
def revWord (w : Word4) : Word4 := (w.2.2.2, w.2.2.1, w.2.1, w.1)

/-- Cyclic axis rotation `0 ↦ 1 ↦ 2 ↦ 0`. -/
def rot3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

/-- Simultaneous cyclic axis rotation on all 4 sites. -/
def rotWord (w : Word4) : Word4 := (rot3 w.1, rot3 w.2.1, rot3 w.2.2.1, rot3 w.2.2.2)

/-- Count occurrences of a spin label `v : Fin 3` in a 4-site word. -/
def countVal (v : Fin 3) (w : Word4) : ℕ :=
  (if w.1 == v then 1 else 0) + (if w.2.1 == v then 1 else 0) +
  (if w.2.2.1 == v then 1 else 0) + (if w.2.2.2 == v then 1 else 0)

/-- Klein-four parity sector (`0 = A`, `1 = B₀`, `2 = B₁`, `3 = B₂`). -/
def parityWord (w : Word4) : Fin 4 :=
  if countVal 0 w % 2 == 0 then
    if countVal 1 w % 2 == 0 then 0 else 1
  else
    if countVal 1 w % 2 == 0 then 2 else 3

lemma revWord_invol (w : Word4) : revWord (revWord w) = w := by
  rcases w with ⟨a, b, c, d⟩; rfl

lemma rot3_bij : Function.Bijective rot3 := by
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [rot3]
  · fin_cases b
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

lemma rotWord_bij : Function.Bijective rotWord := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · rcases x with ⟨a, b, c, d⟩; rcases y with ⟨a', b', c', d'⟩
    dsimp [rotWord] at h
    have h1 := rot3_bij.1 (congrArg Prod.fst h)
    have h2 := rot3_bij.1 (congrArg (fun t => t.2.1) h)
    have h3 := rot3_bij.1 (congrArg (fun t => t.2.2.1) h)
    have h4 := rot3_bij.1 (congrArg (fun t => t.2.2.2) h)
    subst h1; subst h2; subst h3; subst h4; rfl
  · rcases y with ⟨a, b, c, d⟩
    obtain ⟨a', ha⟩ := rot3_bij.2 a
    obtain ⟨b', hb⟩ := rot3_bij.2 b
    obtain ⟨c', hc⟩ := rot3_bij.2 c
    obtain ⟨d', hd⟩ := rot3_bij.2 d
    exact ⟨(a', b', c', d'), by dsimp [rotWord]; rw [ha, hb, hc, hd]⟩

lemma pAKLT6_rev (a b c d : Fin 3) : pAKLT6 b a d c = pAKLT6 a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

lemma pAKLT6_rot (a b c d : Fin 3) : pAKLT6 (rot3 a) (rot3 b) (rot3 c) (rot3 d) = pAKLT6 a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

lemma h4Entry6_rev (x y : Word4) : h4Entry6 (revWord x) (revWord y) = h4Entry6 x y := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨a', b', c', d'⟩
  dsimp [h4Entry6, revWord]
  rw [pAKLT6_rev c d c' d', pAKLT6_rev b c b' c', pAKLT6_rev a b a' b']
  have h1 : (b = b' ∧ a = a') ↔ (a = a' ∧ b = b') := and_comm
  have h2 : (d = d' ∧ a = a') ↔ (a = a' ∧ d = d') := and_comm
  have h3 : (d = d' ∧ c = c') ↔ (c = c' ∧ d = d') := and_comm
  simp only [h1, h2, h3]; ring

lemma h4Entry6_rot (x y : Word4) : h4Entry6 (rotWord x) (rotWord y) = h4Entry6 x y := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨a', b', c', d'⟩
  dsimp [h4Entry6, rotWord]
  rw [pAKLT6_rot, pAKLT6_rot, pAKLT6_rot]
  have hinj : ∀ u v : Fin 3, (rot3 u = rot3 v) ↔ (u = v) := fun u v => rot3_bij.1.eq_iff
  simp only [hinj]

lemma pAKLT6_parity_pair (a b c d : Fin 3) (h : pAKLT6 a b c d ≠ 0) (v : Fin 3) :
    ((if a == v then 1 else 0) + (if b == v then 1 else 0)) % 2 =
    ((if c == v then 1 else 0) + (if d == v then 1 else 0)) % 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases v <;>
    simp_all [pAKLT6]

lemma h4Entry6_parity_eq (x y : Word4) (h : h4Entry6 x y ≠ 0) : parityWord x = parityWord y := by
  have hcnt : ∀ v : Fin 3, countVal v x % 2 = countVal v y % 2 := by
    intro v
    rcases x with ⟨a, b, c, d⟩; rcases y with ⟨a', b', c', d'⟩
    dsimp [h4Entry6] at h
    by_cases h1 : (c = c' ∧ d = d') ∧ pAKLT6 a b a' b' ≠ 0
    · have hp := pAKLT6_parity_pair a b a' b' h1.2 v
      rcases h1.1 with ⟨rfl, rfl⟩
      dsimp [countVal]; omega
    · by_cases h2 : (a = a' ∧ d = d') ∧ pAKLT6 b c b' c' ≠ 0
      · have hp := pAKLT6_parity_pair b c b' c' h2.2 v
        rcases h2.1 with ⟨rfl, rfl⟩
        dsimp [countVal]; omega
      · by_cases h3 : (a = a' ∧ b = b') ∧ pAKLT6 c d c' d' ≠ 0
        · have hp := pAKLT6_parity_pair c d c' d' h3.2 v
          rcases h3.1 with ⟨rfl, rfl⟩
          dsimp [countVal]; omega
        · exfalso; apply h
          have ht1 : (if c = c' ∧ d = d' then pAKLT6 a b a' b' else 0) = 0 := by
            by_cases hc : c = c' ∧ d = d'
            · rw [if_pos hc]; by_contra hne; exact h1 ⟨hc, hne⟩
            · rw [if_neg hc]
          have ht2 : (if a = a' ∧ d = d' then pAKLT6 b c b' c' else 0) = 0 := by
            by_cases hc : a = a' ∧ d = d'
            · rw [if_pos hc]; by_contra hne; exact h2 ⟨hc, hne⟩
            · rw [if_neg hc]
          have ht3 : (if a = a' ∧ b = b' then pAKLT6 c d c' d' else 0) = 0 := by
            by_cases hc : a = a' ∧ b = b'
            · rw [if_pos hc]; by_contra hne; exact h3 ⟨hc, hne⟩
            · rw [if_neg hc]
          omega
  dsimp [parityWord]
  rw [hcnt 0, hcnt 1]

lemma Q4_parity_zero {x y : Word4} (h : parityWord x ≠ parityWord y) : Q4 x y = 0 := by
  dsimp [Q4]
  rw [Matrix.mul_apply]
  have hH : H4 x y = 0 := by
    dsimp [H4]
    have : h4Entry6 x y = 0 := by
      by_contra hne; exact h (h4Entry6_parity_eq x y hne)
    simp [this]
  have hH2 : ∑ z : Word4, H4 x z * H4 z y = 0 := by
    refine Finset.sum_eq_zero (fun z _ => ?_)
    by_cases hxz : parityWord x = parityWord z
    · have hzy : parityWord z ≠ parityWord y := hxz ▸ h
      have : h4Entry6 z y = 0 := by by_contra hne; exact hzy (h4Entry6_parity_eq z y hne)
      simp [H4, this]
    · have : h4Entry6 x z = 0 := by by_contra hne; exact hxz (h4Entry6_parity_eq x z hne)
      simp [H4, this]
  rw [hH, hH2]; simp

lemma Q4_rev (x y : Word4) : Q4 (revWord x) (revWord y) = Q4 x y := by
  dsimp [Q4]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hbij : Function.Bijective revWord :=
    Function.Involutive.bijective revWord_invol
  have hsum : ∑ z : Word4, H4 (revWord x) z * H4 z (revWord y) =
      ∑ z : Word4, H4 (revWord x) (revWord z) * H4 (revWord z) (revWord y) :=
    (Fintype.sum_bijective revWord hbij _ _ (fun _ => rfl)).symm
  rw [hsum]
  simp only [H4, Matrix.of_apply, h4Entry6_rev]

lemma Q4_rot (x y : Word4) : Q4 (rotWord x) (rotWord y) = Q4 x y := by
  dsimp [Q4]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsum : ∑ z : Word4, H4 (rotWord x) z * H4 z (rotWord y) =
      ∑ z : Word4, H4 (rotWord x) (rotWord z) * H4 (rotWord z) (rotWord y) :=
    (Fintype.sum_bijective rotWord rotWord_bij _ _ (fun _ => rfl)).symm
  rw [hsum]
  simp only [H4, Matrix.of_apply, h4Entry6_rot]

lemma quadForm_Q4_rot (ψ : Word4 → ℂ) : quadForm Q4 (ψ ∘ rotWord) = quadForm Q4 ψ := by
  dsimp [quadForm, Function.comp_apply]
  have h1 : ∀ x : Word4, ∑ y : Word4, star (ψ (rotWord x)) * (Q4 x y : ℂ) * ψ (rotWord y) =
      ∑ y : Word4, star (ψ (rotWord x)) * (Q4 (rotWord x) (rotWord y) : ℂ) * ψ (rotWord y) := fun x =>
    Finset.sum_congr rfl (fun y _ => by rw [Q4_rot])
  refine Eq.trans (Finset.sum_congr rfl (fun x _ => h1 x)) ?_
  have h2 := Fintype.sum_bijective rotWord rotWord_bij
    (fun x => ∑ y : Word4, star (ψ (rotWord x)) * (Q4 (rotWord x) (rotWord y) : ℂ) * ψ (rotWord y))
    (fun x => ∑ y : Word4, star (ψ x) * (Q4 x y : ℂ) * ψ y)
    (fun x => Fintype.sum_bijective rotWord rotWord_bij
      (fun y => star (ψ (rotWord x)) * (Q4 (rotWord x) (rotWord y) : ℂ) * ψ (rotWord y))
      (fun y => star (ψ (rotWord x)) * (Q4 (rotWord x) y : ℂ) * ψ y) (fun _ => rfl))
  exact h2

lemma parityWord_rev (w : Word4) : parityWord (revWord w) = parityWord w := by
  have hc : ∀ v : Fin 3, countVal v (revWord w) = countVal v w := fun v => by
    rcases w with ⟨a, b, c, d⟩; dsimp [countVal, revWord]; omega
  dsimp [parityWord]; rw [hc 0, hc 1]

lemma parityWord_rot_step (w : Word4) :
    (parityWord w = 2 → parityWord (rotWord (rotWord w)) = 1) ∧
    (parityWord w = 3 → parityWord (rotWord w) = 1) := by
  rcases w with ⟨a, b, c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- Basis vector associated to a descriptor `(w, rw, sgn)`. -/
def basisVec (d : Word4 × Word4 × ℤ) (z : Word4) : ℝ :=
  if d.1 = d.2.1 then (if z = d.1 then 1 else 0)
  else (if z = d.1 then 1 else 0) + (d.2.2 : ℝ) * (if z = d.2.1 then 1 else 0)

lemma sumWord4_eq_sum (f : Word4 → ℤ) :
    (sumWord4 f : ℝ) = ∑ z : Word4, (f z : ℝ) := by
  dsimp [sumWord4, sum3]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  push_cast; ring

lemma six_H4_mul_basisVec (d : Word4 × Word4 × ℤ) (z : Word4) :
    ∑ y : Word4, (6 * H4 z y) * basisVec d y = (apply6H4Basis d z : ℝ) := by
  have h6 : ∀ y, 6 * H4 z y = (h4Entry6 z y : ℝ) := fun y => by dsimp [H4]; ring
  simp_rw [h6]
  dsimp [basisVec, apply6H4Basis]
  by_cases heq : d.1 = d.2.1
  · have hb : (d.1 == d.2.1) = true := beq_iff_eq.mpr heq
    simp only [heq, hb, ↓reduceIte]
    simp [Finset.sum_ite_eq']
  · have hb : (d.1 == d.2.1) = false := beq_false_of_ne heq
    simp only [heq, hb, ↓reduceIte, Bool.false_eq_true]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    simp [Finset.sum_ite_eq', mul_comm]

/-- Exact identity linking the integer Gram matrix `gram108 di dj` to `108 * ⟨e_i, Q₄ e_j⟩`! -/
lemma gram108_eq_108_Q4 (di dj : Word4 × Word4 × ℤ) :
    (gram108 di dj : ℝ) = 108 * ∑ x : Word4, ∑ y : Word4, basisVec di x * Q4 x y * basisVec dj y := by
  have hQ : ∀ x y, Q4 x y = (∑ z : Word4, H4 x z * H4 z y) - (4 / 9 : ℝ) * H4 x y := fun x y => by
    dsimp [Q4]; rw [Matrix.mul_apply]
  have hRHS1 : ∑ x : Word4, ∑ y : Word4, basisVec di x * (∑ z : Word4, H4 x z * H4 z y) * basisVec dj y =
      (1 / 36 : ℝ) * ∑ z : Word4, (apply6H4Basis di z : ℝ) * (apply6H4Basis dj z : ℝ) := by
    have hstep : ∀ z : Word4,
        (∑ x : Word4, basisVec di x * (6 * H4 z x)) * (∑ y : Word4, (6 * H4 z y) * basisVec dj y) =
          (apply6H4Basis di z : ℝ) * (apply6H4Basis dj z : ℝ) := fun z => by
      have hL : ∑ x : Word4, basisVec di x * (6 * H4 z x) = (apply6H4Basis di z : ℝ) := by
        rw [← six_H4_mul_basisVec di z]
        exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
      rw [hL, six_H4_mul_basisVec dj z]
    simp_rw [← hstep]
    have hswap : ∑ x : Word4, ∑ y : Word4, basisVec di x * (∑ z : Word4, H4 x z * H4 z y) * basisVec dj y =
        ∑ z : Word4, (∑ x : Word4, basisVec di x * H4 z x) * (∑ y : Word4, H4 z y * basisVec dj y) := by
      have h1 : ∀ x y : Word4, basisVec di x * (∑ z : Word4, H4 x z * H4 z y) * basisVec dj y =
          ∑ z : Word4, (basisVec di x * H4 z x) * (H4 z y * basisVec dj y) := fun x y => by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hsym : H4 x z = H4 z x := congrFun (congrFun H4_symm z) x
        rw [hsym]; ring
      simp_rw [h1]
      calc ∑ x : Word4, ∑ y : Word4, ∑ z : Word4, (basisVec di x * H4 z x) * (H4 z y * basisVec dj y)
          = ∑ x : Word4, ∑ z : Word4, ∑ y : Word4, (basisVec di x * H4 z x) * (H4 z y * basisVec dj y) :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ z : Word4, ∑ x : Word4, ∑ y : Word4, (basisVec di x * H4 z x) * (H4 z y * basisVec dj y) :=
            Finset.sum_comm
        _ = ∑ z : Word4, (∑ x : Word4, basisVec di x * H4 z x) * (∑ y : Word4, H4 z y * basisVec dj y) := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hL : ∑ x : Word4, basisVec di x * (6 * H4 z x) = 6 * ∑ x : Word4, basisVec di x * H4 z x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    have hR : ∑ y : Word4, (6 * H4 z y) * basisVec dj y = 6 * ∑ y : Word4, H4 z y * basisVec dj y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [hL, hR]; ring
  have hRHS2 : ∑ x : Word4, ∑ y : Word4, basisVec di x * H4 x y * basisVec dj y =
      (1 / 6 : ℝ) * ((if di.1 == di.2.1 then apply6H4Basis dj di.1
        else apply6H4Basis dj di.1 + di.2.2 * apply6H4Basis dj di.2.1 : ℤ) : ℝ) := by
    have hinner : ∀ x : Word4, ∑ y : Word4, basisVec di x * H4 x y * basisVec dj y =
        (1 / 6 : ℝ) * (basisVec di x * (apply6H4Basis dj x : ℝ)) := fun x => by
      rw [← six_H4_mul_basisVec dj x, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    dsimp [basisVec]
    by_cases heq : di.1 = di.2.1
    · have hb : (di.1 == di.2.1) = true := beq_iff_eq.mpr heq
      simp only [heq, hb, ↓reduceIte]
      simp [Finset.sum_ite_eq']
    · have hb : (di.1 == di.2.1) = false := beq_false_of_ne heq
      simp only [heq, hb, ↓reduceIte, Bool.false_eq_true]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc]
      simp [Finset.sum_ite_eq']
  have hSplit : ∑ x : Word4, ∑ y : Word4, basisVec di x * Q4 x y * basisVec dj y =
      (∑ x : Word4, ∑ y : Word4, basisVec di x * (∑ z : Word4, H4 x z * H4 z y) * basisVec dj y) -
      (4 / 9 : ℝ) * (∑ x : Word4, ∑ y : Word4, basisVec di x * H4 x y * basisVec dj y) := by
    simp_rw [hQ, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
  rw [hSplit, hRHS1, hRHS2]
  dsimp [gram108]
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, sumWord4_eq_sum]
  have hcond : ∀ z : Word4,
      ((if apply6H4Basis di z == 0 then (0 : ℤ) else apply6H4Basis di z * apply6H4Basis dj z : ℤ) : ℝ) =
      (apply6H4Basis di z : ℝ) * (apply6H4Basis dj z : ℝ) := fun z => by
    by_cases h0 : apply6H4Basis di z = 0
    · simp [h0]
    · have hb : (apply6H4Basis di z == 0) = false := beq_false_of_ne h0
      rw [hb, if_neg Bool.false_ne_true]; push_cast; rfl
  simp_rw [hcond]
  push_cast; ring

/-- Check that a list of basis descriptors covers every word in sector `sec` with reversal sign `sgn` cleanly. -/
def allWords4Bool (p : Word4 → Bool) : Bool :=
  ([0, 1, 2] : List (Fin 3)).all fun a =>
  ([0, 1, 2] : List (Fin 3)).all fun b =>
  ([0, 1, 2] : List (Fin 3)).all fun c =>
  ([0, 1, 2] : List (Fin 3)).all fun d => p (a, b, c, d)

def checkBasisCovers (sec : Fin 4) (sgn : ℤ) (n : ℕ) (basis : List (Word4 × Word4 × ℤ)) : Bool :=
  let d0 : Word4 × Word4 × ℤ := ((0, 0, 0, 0), (0, 0, 0, 0), 1)
  allWords4Bool fun z =>
    let hits := (List.range n).filter fun i =>
      let d := basis.getD i d0
      (d.1 == z) || (d.2.1 == z)
    if (parityWord z != sec) || ((sgn == -1) && (revWord z == z)) then
      hits.isEmpty
    else
      (hits.length == 1) &&
      (let d := basis.getD (hits.headD 0) d0
       (d.2.1 == revWord d.1) && (d.2.2 == sgn) &&
       ((d.1 == z) || ((d.1 != d.2.1) && (d.2.1 == z))))

theorem coverAp_ok : checkBasisCovers 0 1 15 basisAp = true := by decide
theorem coverAm_ok : checkBasisCovers 0 (-1) 6 basisAm = true := by decide
theorem coverBp_ok : checkBasisCovers 1 1 10 basisBp = true := by decide
theorem coverBm_ok : checkBasisCovers 1 (-1) 10 basisBm = true := by decide

lemma allWords4Bool_iff (p : Word4 → Bool) :
    allWords4Bool p = true ↔ ∀ z : Word4, p z = true := by
  constructor
  · intro h ⟨a, b, c, d⟩
    dsimp [allWords4Bool] at h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  · intro h
    dsimp [allWords4Bool]
    simp [h]

/-- Universal sector-block PSD lemma: if `basis` covers `(sec, sgn)`, `checkGram n basis M = true`,
    and `matOfInt n M` is PSD, then `Re ⟨φ, Q₄ φ⟩ ≥ 0` for EVERY `(sec, sgn)`-symmetric `φ`! -/
lemma quadForm_Q4_sector_nonneg {sec : Fin 4} {sgn : ℤ} {n : ℕ}
    {basis : List (Word4 × Word4 × ℤ)} {M : List (List ℤ)}
    (hCover : checkBasisCovers sec sgn n basis = true)
    (hGram : checkGram n basis M = true)
    (hPsd : ∀ c : Fin n → ℂ, 0 ≤ (quadForm (matOfInt n M) c).re)
    (φ : Word4 → ℂ)
    (hSupp : ∀ z : Word4, parityWord z ≠ sec → φ z = 0)
    (hRev : ∀ z : Word4, φ (revWord z) = (sgn : ℂ) * φ z) :
    0 ≤ (quadForm Q4 φ).re := by
  let d0 : Word4 × Word4 × ℤ := ((0, 0, 0, 0), (0, 0, 0, 0), 1)
  let c : Fin n → ℂ := fun i => φ (basis.getD i.1 d0).1
  have hExpand : ∀ z : Word4, φ z = ∑ i : Fin n, c i * (basisVec (basis.getD i.1 d0) z : ℂ) := by
    intro z
    unfold checkBasisCovers at hCover
    have hz := (allWords4Bool_iff _).mp hCover z
    dsimp only at hz
    let hits := (List.range n).filter (fun i =>
      let d := basis.getD i d0; (d.1 == z) || (d.2.1 == z))
    have hzero_if_not_mem : ∀ i : Fin n, i.1 ∉ hits → basisVec (basis.getD i.1 d0) z = 0 := by
      intro i hi
      have hnot : ¬ ((basis.getD i.1 d0).1 = z ∨ (basis.getD i.1 d0).2.1 = z) := by
        intro hmem; apply hi
        simp only [hits, List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq]
        exact ⟨i.2, hmem⟩
      push_neg at hnot
      dsimp [basisVec]
      by_cases heq : (basis.getD i.1 d0).1 = (basis.getD i.1 d0).2.1
      · rw [if_pos heq, if_neg (Ne.symm hnot.1)]
      · rw [if_neg heq, if_neg (Ne.symm hnot.1), if_neg (Ne.symm hnot.2)]; ring
    by_cases hcond : (parityWord z != sec) || ((sgn == -1) && (revWord z == z))
    · rw [if_pos hcond] at hz
      have hempty : hits = [] := List.isEmpty_iff.mp hz
      have hRHS : ∑ i : Fin n, c i * (basisVec (basis.getD i.1 d0) z : ℂ) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hzero_if_not_mem i (by simp [hempty])]; simp)
      rw [hRHS]
      simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with hp | ⟨hsgn, hpal⟩
      · exact hSupp z hp
      · have h1 := hRev z; rw [hpal, hsgn] at h1
        have h2 : φ z = -φ z := by simpa using h1
        have h3 : (2 : ℂ) * φ z = 0 := by linear_combination h2
        exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    · rw [if_neg hcond] at hz
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hz
      obtain ⟨hlen, ⟨hrev_d, hsgn_d⟩, hmatch⟩ := hz
      have hhits_ex : ∃ i0, hits = [i0] := List.length_eq_one_iff.mp hlen
      rcases hhits_ex with ⟨i0, hhits⟩
      have hi0_mem : i0 ∈ hits := by rw [hhits]; exact List.mem_cons_self
      have hi0_lt : i0 < n := (List.mem_range.mp (List.mem_filter.mp hi0_mem).1)
      let idx : Fin n := ⟨i0, hi0_lt⟩
      have hsum_single : ∑ i : Fin n, c i * (basisVec (basis.getD i.1 d0) z : ℂ) =
          c idx * (basisVec (basis.getD idx.1 d0) z : ℂ) := by
        refine Finset.sum_eq_single idx ?_ (fun h => absurd (Finset.mem_univ idx) h)
        intro i _ hne
        have hnot : i.1 ∉ hits := by
          rw [hhits, List.mem_singleton]
          exact fun h => hne (Fin.ext h)
        rw [hzero_if_not_mem i hnot]; simp
      rw [hsum_single]
      have hhead : hits.headD 0 = i0 := by rw [hhits]; rfl
      dsimp only [hits] at hhead
      rw [hhead] at hrev_d hsgn_d hmatch
      dsimp [c, idx, basisVec]
      rcases hmatch with heq1 | ⟨hne12, heq2⟩
      · by_cases heq12 : (basis.getD i0 d0).1 = (basis.getD i0 d0).2.1
        · rw [if_pos heq12, if_pos heq1.symm, heq1]; simp
        · have hz_ne2 : z ≠ (basis.getD i0 d0).2.1 := by rw [← heq1]; exact heq12
          rw [if_neg heq12, if_pos heq1.symm, if_neg hz_ne2, heq1]; simp
      · have hz_ne1 : z ≠ (basis.getD i0 d0).1 := by rw [← heq2]; exact Ne.symm hne12
        rw [if_neg hne12, if_neg hz_ne1, if_pos heq2.symm, hsgn_d]
        have hrevz : φ z = (sgn : ℂ) * φ (basis.getD i0 d0).1 := by
          rw [← heq2, hrev_d]; exact hRev (basis.getD i0 d0).1
        rw [hrevz]; simp [mul_comm]
  -- Now relate `108 * quadForm Q4 φ` to `quadForm (matOfInt n M) c`!
  have h108 : (108 : ℂ) * quadForm Q4 φ = quadForm (matOfInt n M) c := by
    have hGram_ij : ∀ i j : Fin n,
        (get2 M i.1 j.1 : ℝ) =
          108 * ∑ x : Word4, ∑ y : Word4,
            basisVec (basis.getD i.1 d0) x * Q4 x y * basisVec (basis.getD j.1 d0) y := by
      intro i j
      have hi := (all_range_iff.mp hGram) i
      have hij := (all_range_iff.mp hi) j
      simp only [Bool.and_eq_true, beq_iff_eq] at hij
      rw [hij.1]
      exact gram108_eq_108_Q4 (basis.getD i.1 d0) (basis.getD j.1 d0)
    have hExpStar : ∀ x : Word4, star (φ x) =
        ∑ i : Fin n, (basisVec (basis.getD i.1 d0) x : ℂ) * star (c i) := fun x => by
      rw [hExpand x, star_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    change (108 : ℂ) * ∑ x : Word4, ∑ y : Word4, star (φ x) * (Q4 x y : ℂ) * φ y =
      ∑ i : Fin n, ∑ j : Fin n, star (c i) * (matOfInt n M i j : ℂ) * c j
    have hRew : ∑ x : Word4, ∑ y : Word4, star (φ x) * (Q4 x y : ℂ) * φ y =
        ∑ x : Word4, ∑ y : Word4,
          (∑ i : Fin n, (basisVec (basis.getD i.1 d0) x : ℂ) * star (c i)) * (Q4 x y : ℂ) *
          (∑ j : Fin n, c j * (basisVec (basis.getD j.1 d0) y : ℂ)) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by rw [hExpStar x, hExpand y]))
    rw [hRew]
    calc (108 : ℂ) * ∑ x : Word4, ∑ y : Word4,
          (∑ i : Fin n, (basisVec (basis.getD i.1 d0) x : ℂ) * star (c i)) * (Q4 x y : ℂ) *
          (∑ j : Fin n, c j * (basisVec (basis.getD j.1 d0) y : ℂ))
        = ∑ i : Fin n, ∑ j : Fin n,
            star (c i) * ((108 : ℂ) * ∑ x : Word4, ∑ y : Word4,
              (basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) * (basisVec (basis.getD j.1 d0) y : ℂ)) * c j := by
          have hterm : ∀ x y : Word4,
              (∑ i : Fin n, (basisVec (basis.getD i.1 d0) x : ℂ) * star (c i)) * (Q4 x y : ℂ) *
              (∑ j : Fin n, c j * (basisVec (basis.getD j.1 d0) y : ℂ)) =
              ∑ i : Fin n, ∑ j : Fin n,
                star (c i) * ((basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) *
                  (basisVec (basis.getD j.1 d0) y : ℂ)) * c j := fun x y => by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          refine Eq.trans (congrArg ((108 : ℂ) * ·) (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y)) ?_
          have hpush : (108 : ℂ) * ∑ x : Word4, ∑ y : Word4, ∑ i : Fin n, ∑ j : Fin n,
                star (c i) * ((basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) *
                  (basisVec (basis.getD j.1 d0) y : ℂ)) * c j =
              ∑ x : Word4, ∑ y : Word4, ∑ i : Fin n, ∑ j : Fin n,
                (108 : ℂ) * (star (c i) * ((basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) *
                  (basisVec (basis.getD j.1 d0) y : ℂ)) * c j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
          rw [hpush]
          -- Swap `(x, y)` with `(i, j)`
          calc ∑ x : Word4, ∑ y : Word4, ∑ i : Fin n, ∑ j : Fin n,
                (108 : ℂ) * (star (c i) * ((basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) *
                  (basisVec (basis.getD j.1 d0) y : ℂ)) * c j)
              = ∑ x : Word4, ∑ i : Fin n, ∑ y : Word4, ∑ j : Fin n,
                (108 : ℂ) * (star (c i) * ((basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) *
                  (basisVec (basis.getD j.1 d0) y : ℂ)) * c j) :=
                Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
            _ = ∑ i : Fin n, ∑ x : Word4, ∑ y : Word4, ∑ j : Fin n,
                (108 : ℂ) * (star (c i) * ((basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) *
                  (basisVec (basis.getD j.1 d0) y : ℂ)) * c j) := Finset.sum_comm
            _ = ∑ i : Fin n, ∑ x : Word4, ∑ j : Fin n, ∑ y : Word4,
                (108 : ℂ) * (star (c i) * ((basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) *
                  (basisVec (basis.getD j.1 d0) y : ℂ)) * c j) :=
                Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
            _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Word4, ∑ y : Word4,
                (108 : ℂ) * (star (c i) * ((basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) *
                  (basisVec (basis.getD j.1 d0) y : ℂ)) * c j) :=
                Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
            _ = ∑ i : Fin n, ∑ j : Fin n,
                star (c i) * ((108 : ℂ) * ∑ x : Word4, ∑ y : Word4,
                  (basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) * (basisVec (basis.getD j.1 d0) y : ℂ)) * c j := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
                conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl (fun y _ => by ring)
      _ = ∑ i : Fin n, ∑ j : Fin n, star (c i) * (matOfInt n M i j : ℂ) * c j := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          have hC := congrArg Complex.ofReal (hGram_ij i j)
          push_cast at hC
          change star (c i) * ((108 : ℂ) * ∑ x : Word4, ∑ y : Word4,
            (basisVec (basis.getD i.1 d0) x : ℂ) * (Q4 x y : ℂ) * (basisVec (basis.getD j.1 d0) y : ℂ)) * c j =
            star (c i) * (get2 M i.1 j.1 : ℂ) * c j
          rw [hC]
  have hre : 108 * (quadForm Q4 φ).re = (quadForm (matOfInt n M) c).re := by
    have h := congrArg Complex.re h108
    simpa [Complex.mul_re] using h
  linarith [hPsd c]

lemma symm_of_checkGram {n : ℕ} {basis : List (Word4 × Word4 × ℤ)} {M : List (List ℤ)}
    (h : checkGram n basis M = true) : ∀ i j : Fin n, get2 M i.1 j.1 = get2 M j.1 i.1 := by
  intro i j
  have hi := (all_range_iff.mp h) i
  have hij := (all_range_iff.mp hi) j
  simp only [Bool.and_eq_true, beq_iff_eq] at hij
  exact hij.2

lemma symm_of_checkSub {n : ℕ} {M S : List (List ℤ)}
    (h : checkSub n M S = true) : ∀ i j : Fin n, get2 S i.1 j.1 = get2 S j.1 i.1 := by
  intro i j
  have hi := (all_range_iff.mp h) i
  have hij := (all_range_iff.mp hi) j
  simp only [Bool.and_eq_true, beq_iff_eq] at hij
  exact hij.2

/-- **EXACT 4-SITE OPEN AKLT SPECTRAL GAP `γ₃ ≥ 4/9`** (100% pure-kernel verified, zero `native_decide`!). -/
theorem aklt_four_site_gap_ge_four_ninths (ψ : Word4 → ℂ) :
    0 ≤ (quadForm Q4 ψ).re := by
  -- Step 1: Decompose `ψ` into the 4 Klein-four parity sectors (`A = 0, B₀ = 1, B₁ = 2, B₂ = 3`).
  let proj : Fin 4 → Word4 → ℂ := fun s w => if parityWord w = s then ψ w else 0
  have hQ4_split : quadForm Q4 ψ = ∑ s : Fin 4, quadForm Q4 (proj s) := by
    change ∑ x : Word4, ∑ y : Word4, star (ψ x) * (Q4 x y : ℂ) * ψ y =
      ∑ s : Fin 4, ∑ x : Word4, ∑ y : Word4, star (proj s x) * (Q4 x y : ℂ) * proj s y
    have hinner : ∀ x : Word4,
        ∑ y : Word4, star (ψ x) * (Q4 x y : ℂ) * ψ y =
        ∑ s : Fin 4, ∑ y : Word4, star (proj s x) * (Q4 x y : ℂ) * proj s y := fun x => by
      rw [Finset.sum_eq_single (parityWord x)]
      · refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hxy : parityWord x = parityWord y
        · simp [proj, hxy]
        · rw [Q4_parity_zero hxy]; simp
      · intro s _ hne
        refine Finset.sum_eq_zero (fun y _ => ?_)
        simp [proj, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine Eq.trans (Finset.sum_congr rfl (fun x _ => hinner x)) ?_
    exact Finset.sum_comm
  -- Step 2: Reversal splitting `φ = φ₊ + φ₋` inside any parity sector `sec ∈ {0, 1}`!
  have hSectorRev : ∀ (sec : Fin 4) (φ : Word4 → ℂ),
      (∀ z, parityWord z ≠ sec → φ z = 0) →
      (∀ φp : Word4 → ℂ, (∀ z, parityWord z ≠ sec → φp z = 0) → (∀ z, φp (revWord z) = φp z) → 0 ≤ (quadForm Q4 φp).re) →
      (∀ φm : Word4 → ℂ, (∀ z, parityWord z ≠ sec → φm z = 0) → (∀ z, φm (revWord z) = -φm z) → 0 ≤ (quadForm Q4 φm).re) →
      0 ≤ (quadForm Q4 φ).re := by
    intro sec φ hSupp hP hM
    let φp : Word4 → ℂ := fun w => (φ w + φ (revWord w)) / 2
    let φm : Word4 → ℂ := fun w => (φ w - φ (revWord w)) / 2
    have hSuppP : ∀ z, parityWord z ≠ sec → φp z = 0 := fun z hz => by
      dsimp [φp]; rw [hSupp z hz, hSupp (revWord z) (by rw [parityWord_rev]; exact hz)]; simp
    have hSuppM : ∀ z, parityWord z ≠ sec → φm z = 0 := fun z hz => by
      dsimp [φm]; rw [hSupp z hz, hSupp (revWord z) (by rw [parityWord_rev]; exact hz)]; simp
    have hRevP : ∀ z, φp (revWord z) = φp z := fun z => by dsimp [φp]; rw [revWord_invol]; ring
    have hRevM : ∀ z, φm (revWord z) = -φm z := fun z => by dsimp [φm]; rw [revWord_invol]; ring
    have hCross : ∀ (u v : Word4 → ℂ), (∀ z, u (revWord z) = u z) → (∀ z, v (revWord z) = -v z) →
        ∑ x : Word4, ∑ y : Word4, star (u x) * (Q4 x y : ℂ) * v y = 0 := by
      intro u v hu hv
      have hbij := Function.Involutive.bijective revWord_invol
      have hneg : ∑ x : Word4, ∑ y : Word4, star (u x) * (Q4 x y : ℂ) * v y =
          -(∑ x : Word4, ∑ y : Word4, star (u x) * (Q4 x y : ℂ) * v y) := by
        have h1 := (Fintype.sum_bijective revWord hbij
          (fun x => ∑ y : Word4, star (u (revWord x)) * (Q4 (revWord x) (revWord y) : ℂ) * v (revWord y))
          (fun x => ∑ y : Word4, star (u x) * (Q4 x y : ℂ) * v y)
          (fun x => Fintype.sum_bijective revWord hbij
            (fun y => star (u (revWord x)) * (Q4 (revWord x) (revWord y) : ℂ) * v (revWord y))
            (fun y => star (u (revWord x)) * (Q4 (revWord x) y : ℂ) * v y) (fun _ => rfl))).symm
        conv_lhs => rw [h1]
        simp only [hu, hv, Q4_rev, mul_neg, Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) * (∑ x : Word4, ∑ y : Word4, star (u x) * (Q4 x y : ℂ) * v y) = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hCross2 : ∑ x : Word4, ∑ y : Word4, star (φm x) * (Q4 x y : ℂ) * φp y = 0 := by
      have hbij := Function.Involutive.bijective revWord_invol
      have hneg : ∑ x : Word4, ∑ y : Word4, star (φm x) * (Q4 x y : ℂ) * φp y =
          -(∑ x : Word4, ∑ y : Word4, star (φm x) * (Q4 x y : ℂ) * φp y) := by
        have h1 := (Fintype.sum_bijective revWord hbij
          (fun x => ∑ y : Word4, star (φm (revWord x)) * (Q4 (revWord x) (revWord y) : ℂ) * φp (revWord y))
          (fun x => ∑ y : Word4, star (φm x) * (Q4 x y : ℂ) * φp y)
          (fun x => Fintype.sum_bijective revWord hbij
            (fun y => star (φm (revWord x)) * (Q4 (revWord x) (revWord y) : ℂ) * φp (revWord y))
            (fun y => star (φm (revWord x)) * (Q4 (revWord x) y : ℂ) * φp y) (fun _ => rfl))).symm
        conv_lhs => rw [h1]
        simp only [hRevM, hRevP, Q4_rev, star_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) * (∑ x : Word4, ∑ y : Word4, star (φm x) * (Q4 x y : ℂ) * φp y) = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hSplit : quadForm Q4 φ = quadForm Q4 φp + quadForm Q4 φm := by
      have hφ : ∀ w, φ w = φp w + φm w := fun w => by dsimp [φp, φm]; ring
      dsimp [quadForm]
      calc ∑ x : Word4, ∑ y : Word4, star (φ x) * (Q4 x y : ℂ) * φ y
          = ∑ x : Word4, ∑ y : Word4, (star (φp x) + star (φm x)) * (Q4 x y : ℂ) * (φp y + φm y) := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            rw [hφ x, hφ y, star_add]
        _ = (∑ x, ∑ y, star (φp x) * (Q4 x y : ℂ) * φp y) +
            (∑ x, ∑ y, star (φp x) * (Q4 x y : ℂ) * φm y) +
            (∑ x, ∑ y, star (φm x) * (Q4 x y : ℂ) * φp y) +
            (∑ x, ∑ y, star (φm x) * (Q4 x y : ℂ) * φm y) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
        _ = (∑ x, ∑ y, star (φp x) * (Q4 x y : ℂ) * φp y) +
            (∑ x, ∑ y, star (φm x) * (Q4 x y : ℂ) * φm y) := by
            rw [hCross φp φm hRevP hRevM, hCross2]; ring
    rw [hSplit, Complex.add_re]
    linarith [hP φp hSuppP hRevP, hM φm hSuppM hRevM]
  -- Step 3: Sector `A` (`sec = 0`) and Sector `B₀` (`sec = 1`) via pure-kernel SOS certificates!
  have hSecA : ∀ φ : Word4 → ℂ, (∀ z, parityWord z ≠ 0 → φ z = 0) → 0 ≤ (quadForm Q4 φ).re := fun φ hSupp =>
    hSectorRev 0 φ hSupp
      (fun φp hSp hRp => quadForm_Q4_sector_nonneg coverAp_ok gramAp_ok
        (psd_of_checkNullVec_and_checkSub (symm_of_checkGram gramAp_ok) nullAp_ok subAp_ok
          (psd_of_checkDiagDom (by decide : (0 : ℤ) < scaleAp) (symm_of_checkSub subAp_ok) certAp_ok))
        φp hSp (fun z => by simpa using hRp z))
      (fun φm hSm hRm => quadForm_Q4_sector_nonneg coverAm_ok gramAm_ok
        (psd_of_checkDiagDom (by decide : (0 : ℤ) < scaleAm) (symm_of_checkGram gramAm_ok) certAm_ok)
        φm hSm (fun z => by simpa using hRm z))
  have hSecB0 : ∀ φ : Word4 → ℂ, (∀ z, parityWord z ≠ 1 → φ z = 0) → 0 ≤ (quadForm Q4 φ).re := fun φ hSupp =>
    hSectorRev 1 φ hSupp
      (fun φp hSp hRp => quadForm_Q4_sector_nonneg coverBp_ok gramBp_ok
        (psd_of_checkDiagDom (by decide : (0 : ℤ) < scaleBp) (symm_of_checkGram gramBp_ok) certBp_ok)
        φp hSp (fun z => by simpa using hRp z))
      (fun φm hSm hRm => quadForm_Q4_sector_nonneg coverBm_ok gramBm_ok
        (psd_of_checkNullVec_and_checkSub (symm_of_checkGram gramBm_ok) nullBm_ok subBm_ok
          (psd_of_checkDiagDom (by decide : (0 : ℤ) < scaleBm) (symm_of_checkSub subBm_ok) certBm_ok))
        φm hSm (fun z => by simpa using hRm z))
  -- Step 4: Combine all 4 sectors using cyclic axis symmetry (`B₁, B₂ ≅ B₀`)!
  rw [hQ4_split, Complex.re_sum]
  refine Finset.sum_nonneg (fun s _ => ?_)
  fin_cases s
  · exact hSecA (proj 0) (fun z hz => if_neg hz)
  · exact hSecB0 (proj 1) (fun z hz => if_neg hz)
  · -- Sector `2` (`B₁`): rotate by `rotWord` once!
    change 0 ≤ (quadForm Q4 (proj 2)).re
    rw [← quadForm_Q4_rot (proj 2)]
    refine hSecB0 (proj 2 ∘ rotWord) (fun z hz => ?_)
    dsimp [proj, Function.comp_apply]
    refine if_neg (fun h2 => hz ?_)
    have hstep := (parityWord_rot_step (rotWord z)).1 h2
    have h3 : rotWord (rotWord (rotWord z)) = z := by
      rcases z with ⟨a, b, c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl
    rw [h3] at hstep; exact hstep
  · -- Sector `3` (`B₂`): rotate by `rotWord` twice!
    change 0 ≤ (quadForm Q4 (proj 3)).re
    rw [← quadForm_Q4_rot (proj 3), ← quadForm_Q4_rot (proj 3 ∘ rotWord)]
    refine hSecB0 ((proj 3 ∘ rotWord) ∘ rotWord) (fun z hz => ?_)
    dsimp [proj, Function.comp_apply]
    refine if_neg (fun h3 => hz ?_)
    have hstep := (parityWord_rot_step (rotWord (rotWord z))).2 h3
    have h3r : rotWord (rotWord (rotWord z)) = z := by
      rcases z with ⟨a, b, c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl
    rw [h3r] at hstep; exact hstep

/-! ## Section 4: Embedding into Periodic `L ≥ 4` Ring, Knabe Gap `γ_L ≥ 1/6`, and Pauli VBS Ground State -/

lemma aklt_block3_gap {L : ℕ} (hL : 4 ≤ L) (j : Fin L) (ψ : Config L → ℂ) :
    let P : Fin L → Matrix (Config L) (Config L) ℝ := fun k => bondOp L k (nextSite k) pAKLT
    let B := P j + P (nextSite j) + P (nextSite (nextSite j))
    (4 / 9 : ℝ) * (quadForm B ψ).re ≤ (quadForm (B * B) ψ).re := by
  classical
  intro P B
  let s0 : Fin L := j
  let s1 : Fin L := nextSite s0
  let s2 : Fin L := nextSite s1
  let s3 : Fin L := nextSite s2
  -- Pairwise distinctness of the 4 consecutive sites `(s0, s1, s2, s3)` for `L ≥ 4`!
  have hmod_step : ∀ (a : Fin L) (k : ℕ), k < 4 → k ≠ 0 →
      (a.1 + k) % L ≠ a.1 := fun a k hk hk0 => by
    have ha := a.2
    by_cases hlt : a.1 + k < L
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : (a.1 + k) % L = a.1 + k - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
  have hs1_val : s1.1 = (s0.1 + 1) % L := rfl
  have hs2_val : s2.1 = (s0.1 + 2) % L := by
    dsimp [s2, s1, nextSite]; simp only [Nat.mod_add_mod, add_assoc]
  have hs3_val : s3.1 = (s0.1 + 3) % L := by
    dsimp [s3, s2, s1, nextSite]; simp only [Nat.mod_add_mod, add_assoc]; rfl
  have hne01 : s0 ≠ s1 := nextSite_ne (by omega) s0
  have hne12 : s1 ≠ s2 := nextSite_ne (by omega) s1
  have hne23 : s2 ≠ s3 := nextSite_ne (by omega) s2
  have hne02 : s0 ≠ s2 := fun h => hmod_step s0 2 (by omega) (by omega) (by rw [← hs2_val, ← h])
  have hne03 : s0 ≠ s3 := fun h => hmod_step s0 3 (by omega) (by omega) (by rw [← hs3_val, ← h])
  have hne13 : s1 ≠ s3 := fun h => by
    have hval : s3.1 = (s1.1 + 2) % L := by
      dsimp [s3, s2, nextSite]; simp only [Nat.mod_add_mod, add_assoc]
    exact hmod_step s1 2 (by omega) (by omega) (by rw [← hval, ← h])
  -- Split `Config L ≃ Word4 × (Rest → Fin 3)` so `B` acts fiberwise as `H4`!
  let Rest := {r : Fin L // r ≠ s0 ∧ r ≠ s1 ∧ r ≠ s2 ∧ r ≠ s3}
  let splitCfg : Config L ≃ Word4 × (Rest → Fin 3) :=
    { toFun := fun x => ((x s0, x s1, x s2, x s3), fun r => x r.1)
      invFun := fun p r =>
        if h0 : r = s0 then p.1.1
        else if h1 : r = s1 then p.1.2.1
        else if h2 : r = s2 then p.1.2.2.1
        else if h3 : r = s3 then p.1.2.2.2
        else p.2 ⟨r, h0, h1, h2, h3⟩
      left_inv := fun x => by
        ext r; dsimp; split_ifs with h0 h1 h2 h3
        · subst h0; rfl
        · subst h1; rfl
        · subst h2; rfl
        · subst h3; rfl
        · rfl
      right_inv := fun ⟨⟨a, b, c, d⟩, u⟩ => by
        ext
        · simp
        · simp [hne01.symm]
        · simp [hne02.symm, hne12.symm]
        · simp [hne03.symm, hne13.symm, hne23.symm]
        · rename_i r
          rcases r with ⟨r, h0, h1, h2, h3⟩
          simp [h0, h1, h2, h3] }
  have hB_fiber : ∀ (w w' : Word4) (u u' : Rest → Fin 3),
      B (splitCfg.symm (w, u)) (splitCfg.symm (w', u')) =
        if u = u' then H4 w w' else 0 := by
    intro w w' u u'
    let x := splitCfg.symm (w, u)
    let y := splitCfg.symm (w', u')
    have hx0 : x s0 = w.1 := by simp [x, splitCfg]
    have hx1 : x s1 = w.2.1 := by simp [x, splitCfg, hne01.symm]
    have hx2 : x s2 = w.2.2.1 := by simp [x, splitCfg, hne02.symm, hne12.symm]
    have hx3 : x s3 = w.2.2.2 := by simp [x, splitCfg, hne03.symm, hne13.symm, hne23.symm]
    have hy0 : y s0 = w'.1 := by simp [y, splitCfg]
    have hy1 : y s1 = w'.2.1 := by simp [y, splitCfg, hne01.symm]
    have hy2 : y s2 = w'.2.2.1 := by simp [y, splitCfg, hne02.symm, hne12.symm]
    have hy3 : y s3 = w'.2.2.2 := by simp [y, splitCfg, hne03.symm, hne13.symm, hne23.symm]
    have hrest_iff : (∀ r : Rest, x r.1 = y r.1) ↔ u = u' := by
      constructor
      · intro h; funext ⟨r, h0, h1, h2, h3⟩
        have hr := h ⟨r, h0, h1, h2, h3⟩
        simpa [x, y, splitCfg, h0, h1, h2, h3] using hr
      · rintro rfl ⟨r, h0, h1, h2, h3⟩
        simp [x, y, splitCfg, h0, h1, h2, h3]
    have hcond01 : (∀ r : Fin L, r ≠ s0 → r ≠ s1 → x r = y r) ↔ (u = u' ∧ w.2.2.1 = w'.2.2.1 ∧ w.2.2.2 = w'.2.2.2) := by
      rw [← hrest_iff]
      constructor
      · intro h
        exact ⟨fun ⟨r, h0, h1, _, _⟩ => h r h0 h1,
               by rw [← hx2, ← hy2]; exact h s2 hne02.symm hne12.symm,
               by rw [← hx3, ← hy3]; exact h s3 hne03.symm hne13.symm⟩
      · rintro ⟨hr, h2, h3⟩ r h0 h1
        by_cases hr2 : r = s2
        · subst hr2; rw [hx2, hy2, h2]
        · by_cases hr3 : r = s3
          · subst hr3; rw [hx3, hy3, h3]
          · exact hr ⟨r, h0, h1, hr2, hr3⟩
    have hcond12 : (∀ r : Fin L, r ≠ s1 → r ≠ s2 → x r = y r) ↔ (u = u' ∧ w.1 = w'.1 ∧ w.2.2.2 = w'.2.2.2) := by
      rw [← hrest_iff]
      constructor
      · intro h
        exact ⟨fun ⟨r, _, h1, h2, _⟩ => h r h1 h2,
               by rw [← hx0, ← hy0]; exact h s0 hne01 hne02,
               by rw [← hx3, ← hy3]; exact h s3 hne13.symm hne23.symm⟩
      · rintro ⟨hr, h0, h3⟩ r h1 h2
        by_cases hr0 : r = s0
        · subst hr0; rw [hx0, hy0, h0]
        · by_cases hr3 : r = s3
          · subst hr3; rw [hx3, hy3, h3]
          · exact hr ⟨r, hr0, h1, h2, hr3⟩
    have hcond23 : (∀ r : Fin L, r ≠ s2 → r ≠ s3 → x r = y r) ↔ (u = u' ∧ w.1 = w'.1 ∧ w.2.1 = w'.2.1) := by
      rw [← hrest_iff]
      constructor
      · intro h
        exact ⟨fun ⟨r, _, _, h2, h3⟩ => h r h2 h3,
               by rw [← hx0, ← hy0]; exact h s0 hne02 hne03,
               by rw [← hx1, ← hy1]; exact h s1 hne12 hne13⟩
      · rintro ⟨hr, h0, h1⟩ r h2 h3
        by_cases hr0 : r = s0
        · subst hr0; rw [hx0, hy0, h0]
        · by_cases hr1 : r = s1
          · subst hr1; rw [hx1, hy1, h1]
          · exact hr ⟨r, hr0, hr1, h2, h3⟩
    dsimp [B, P, bondOp, H4, h4Entry6]
    change (if ∀ r : Fin L, r ≠ s0 → r ≠ s1 → x r = y r then pAKLT (x s0, x s1) (y s0, y s1) else 0) +
           (if ∀ r : Fin L, r ≠ s1 → r ≠ s2 → x r = y r then pAKLT (x s1, x s2) (y s1, y s2) else 0) +
           (if ∀ r : Fin L, r ≠ s2 → r ≠ s3 → x r = y r then pAKLT (x s2, x s3) (y s2, y s3) else 0) = _
    simp only [hcond01, hcond12, hcond23, hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
    by_cases hu : u = u'
    · subst hu
      simp only [true_and, ↓reduceIte, ← pAKLT6_eq_six_pAKLT]
      split_ifs <;> push_cast <;> ring
    · simp [hu]
  have hB2_fiber : ∀ (w w' : Word4) (u u' : Rest → Fin 3),
      (B * B) (splitCfg.symm (w, u)) (splitCfg.symm (w', u')) =
        if u = u' then (H4 * H4) w w' else 0 := by
    intro w w' u u'
    rw [Matrix.mul_apply, ← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
    simp_rw [hB_fiber]
    by_cases hu : u = u'
    · subst hu
      rw [if_pos rfl, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu; simp [hbu]
      · intro h; exact absurd (Finset.mem_univ u) h
    · rw [if_neg hu]
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      by_cases h1 : u = b
      · subst h1; simp [hu]
      · simp [h1]
  have hQ_sum : quadForm (B * B - (4 / 9 : ℝ) • B) ψ =
      ∑ u : Rest → Fin 3, quadForm Q4 (fun w => ψ (splitCfg.symm (w, u))) := by
    dsimp [quadForm]
    rw [← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
    have hInnerSplit : ∀ (w : Word4) (u : Rest → Fin 3),
        (∑ y : Config L, star (ψ (splitCfg.symm (w, u))) * (((B * B - (4 / 9 : ℝ) • B) (splitCfg.symm (w, u)) y : ℝ) : ℂ) * ψ y) =
        ∑ w' : Word4, ∑ u' : Rest → Fin 3,
          star (ψ (splitCfg.symm (w, u))) * ((if u = u' then Q4 w w' else 0 : ℝ) : ℂ) * ψ (splitCfg.symm (w', u')) := by
      intro w u
      rw [← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun w' _ => Finset.sum_congr rfl (fun u' _ => ?_))
      have hE : (B * B - (4 / 9 : ℝ) • B) (splitCfg.symm (w, u)) (splitCfg.symm (w', u')) =
          if u = u' then Q4 w w' else 0 := by
        rw [Matrix.sub_apply, Matrix.smul_apply, hB2_fiber, hB_fiber]
        dsimp [Q4]; split_ifs <;> simp
      rw [hE]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => hInnerSplit w u) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => ?_))
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'; refine Finset.sum_eq_zero (fun w' _ => ?_); simp [Ne.symm hu']
    · intro h; exact absurd (Finset.mem_univ u) h
  have hnn : 0 ≤ (quadForm (B * B - (4 / 9 : ℝ) • B) ψ).re := by
    rw [hQ_sum, Complex.re_sum]
    exact Finset.sum_nonneg (fun u _ => aklt_four_site_gap_ge_four_ninths _)
  rw [quadForm_sub, quadForm_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hnn
  linarith

/-- **EXACT CARTESIAN PAULI MATRICES** `σ_x, σ_y, σ_z` for the AKLT VBS/MPS ground state! -/
def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

lemma pauli_annihilates_pAKLT (a b : Fin 3) :
    ∑ c : Fin 3, ∑ d : Fin 3, (pAKLT (a, b) (c, d) : ℂ) • (pauliMat c * pauliMat d) = 0 := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pAKLT, pauliMat, Fin.sum_univ_three, Matrix.mul_apply] <;> ring_nf <;> simp

/-- Ordered matrix product `σ_{x₀} σ_{x₁} ⋯ σ_{x_{L-1}}`. -/
def pauliProd (L : ℕ) (x : Config L) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun i : Fin L => pauliMat (x i)).prod

/-- Exact AKLT VBS/MPS ground state on a periodic ring of `L` spin-1 sites:
    `ψ_L(x) = Tr(σ_{x₀} σ_{x₁} ⋯ σ_{x_{L-1}})`. -/
def pauliVBS (L : ℕ) (x : Config L) : ℂ :=
  Matrix.trace (pauliProd L x)

lemma pauliProd_shift_trace {L : ℕ} (x : Config L) :
    pauliVBS L (fun i => x (nextSite i)) = pauliVBS L x := by
  cases L with
  | zero => rfl
  | succ n =>
    dsimp [pauliVBS, pauliProd]
    have hL : List.ofFn (fun i : Fin (n + 1) => pauliMat (x i)) =
        pauliMat (x 0) :: List.ofFn (fun i : Fin n => pauliMat (x i.succ)) :=
      List.ofFn_succ
    have hR : List.ofFn (fun i : Fin (n + 1) => pauliMat (x (nextSite i))) =
        List.ofFn (fun i : Fin n => pauliMat (x i.succ)) ++ [pauliMat (x 0)] := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        by_cases hkn : k < n
        · rw [dif_pos hkn]
          congr 2; ext
          dsimp [nextSite]
          exact Nat.mod_eq_of_lt (by omega)
        · rw [dif_neg hkn]
          have hkeq : k = n := by simp at hk1; omega
          have hkn0 : k - n = 0 := by omega
          simp only [hkn0, List.getElem_cons_zero]
          congr 2; ext
          dsimp [nextSite]; rw [hkeq, Nat.mod_self]
    rw [hL, hR, List.prod_cons, List.prod_append, List.prod_singleton]
    exact Matrix.trace_mul_comm _ _

/-- Cyclic shift of a configuration by `s` steps around the ring. -/
def shiftCfg {L : ℕ} (s : ℕ) (x : Config L) : Config L :=
  fun i => x ⟨(i.1 + s) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

lemma pauliVBS_shiftCfg {L : ℕ} (s : ℕ) (x : Config L) :
    pauliVBS L (shiftCfg s x) = pauliVBS L x := by
  induction s with
  | zero =>
    congr 1; funext i; dsimp [shiftCfg]; congr 1; ext; exact Nat.mod_eq_of_lt i.2
  | succ s ih =>
    have hstep : shiftCfg (s + 1) x = fun i => shiftCfg s x (nextSite i) := by
      funext i; dsimp [shiftCfg, nextSite]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      congr 1; omega
    rw [hstep, pauliProd_shift_trace, ih]

lemma pauliVBS_ne_zero {L : ℕ} (hL : 2 ≤ L) : pauliVBS L ≠ 0 := by
  have hsq0 : pauliMat 0 * pauliMat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply]
  have hpow0_even : ∀ k : ℕ, (List.replicate (2 * k) (pauliMat 0)).prod = 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hrep : List.replicate (2 * (k + 1)) (pauliMat 0) =
          pauliMat 0 :: pauliMat 0 :: List.replicate (2 * k) (pauliMat 0) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; rfl
      rw [hrep, List.prod_cons, List.prod_cons, ih, mul_one, hsq0]
  rcases Nat.even_or_odd L with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even `L = 2k`: `x = (0, 0, ..., 0)` gives `Tr(I₂) = 2 ≠ 0`!
    intro h0
    have hval := congrFun h0 (fun _ => 0)
    have hofFn : List.ofFn (fun _ : Fin L => pauliMat 0) = List.replicate (2 * k) (pauliMat 0) := by
      rw [List.ofFn_const, show L = 2 * k by omega]
    dsimp [pauliVBS, pauliProd] at hval
    rw [hofFn, hpow0_even k] at hval
    have htr : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [htr] at hval
    norm_num at hval
  · -- Odd `L = 2k + 1 ≥ 3`: `x = (0, 1, 2, 0, ..., 0)` gives `Tr(i I₂) = 2 i ≠ 0`!
    have hk1 : 1 ≤ k := by omega
    let x1 : Config L := fun i =>
      if i.1 = 0 then 0 else if i.1 = 1 then 1 else if i.1 = 2 then 2 else 0
    intro h0
    have hval := congrFun h0 x1
    have h012 : pauliMat 0 * pauliMat 1 * pauliMat 2 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply]
    have hofFn : List.ofFn (fun i : Fin L => pauliMat (x1 i)) =
        pauliMat 0 :: pauliMat 1 :: pauliMat 2 :: List.replicate (2 * (k - 1)) (pauliMat 0) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        rw [List.getElem_ofFn]
        match idx with
        | 0 => simp [x1]
        | 1 => simp [x1]
        | 2 => simp [x1]
        | m + 3 =>
          simp [x1]
    dsimp [pauliVBS, pauliProd] at hval
    rw [hofFn, List.prod_cons, List.prod_cons, List.prod_cons, hpow0_even (k - 1), mul_one,
        ← Matrix.mul_assoc, h012] at hval
    have htr : Matrix.trace (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 * Complex.I := by
      simp [Matrix.trace, Fin.sum_univ_two]
      try ring
    rw [htr] at hval
    have : Complex.I = 0 := by
      have := mul_eq_zero.mp hval; exact this.resolve_left (by norm_num)
    exact Complex.I_ne_zero this

lemma bondOp_pAKLT_mulVec_pauliVBS {L : ℕ} (hL : 2 ≤ L) (j : Fin L) :
    (bondOp L j (nextSite j) pAKLT).map Complex.ofReal *ᵥ pauliVBS L = 0 := by
  classical
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
  have hne : j ≠ nextSite j := nextSite_ne hL j
  let mkY : Fin 3 × Fin 3 → Config L := fun cd r =>
    if r = j then cd.1 else if r = nextSite j then cd.2 else x r
  have hmkY_inj : Function.Injective mkY := by
    intro cd₁ cd₂ hEq
    have h1 := congrFun hEq j
    have h2 := congrFun hEq (nextSite j)
    simp [mkY, hne.symm] at h1 h2
    exact Prod.ext h1 h2
  have hzero : ∀ y : Config L, y ∉ Finset.univ.image mkY →
      (bondOp L j (nextSite j) pAKLT x y : ℂ) * pauliVBS L y = 0 := by
    intro y hy
    by_cases hrest : ∀ r : Fin L, r ≠ j → r ≠ nextSite j → x r = y r
    · exfalso; apply hy
      refine Finset.mem_image.mpr ⟨(y j, y (nextSite j)), Finset.mem_univ _, ?_⟩
      funext r; dsimp [mkY]
      split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; rfl
      · exact hrest r h1 h2
    · simp [bondOp, hrest]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkY)) (fun y _ hy => hzero y hy)]
  rw [Finset.sum_image (fun a _ b _ h => hmkY_inj h)]
  -- Express `pauliVBS L (mkY (c, d))` via `shiftCfg j.1` so sites `0, 1` are `j, nextSite j`!
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  let tailMat : Matrix (Fin 2) (Fin 2) ℂ :=
    (List.ofFn fun k : Fin m =>
      pauliMat (x ⟨(k.1 + 2 + j.1) % (m + 2), Nat.mod_lt _ (by omega)⟩)).prod
  have hVBS_mkY : ∀ cd : Fin 3 × Fin 3,
      pauliVBS (m + 2) (mkY cd) = Matrix.trace (pauliMat cd.1 * pauliMat cd.2 * tailMat) := by
    intro cd
    rw [← pauliVBS_shiftCfg j.1 (mkY cd)]
    dsimp [pauliVBS, pauliProd]
    have hlist : List.ofFn (fun i : Fin (m + 2) => pauliMat (shiftCfg j.1 (mkY cd) i)) =
        pauliMat cd.1 :: pauliMat cd.2 ::
          List.ofFn (fun k : Fin m =>
            pauliMat (x ⟨(k.1 + 2 + j.1) % (m + 2), Nat.mod_lt _ (by omega)⟩)) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        rw [List.getElem_ofFn]
        match idx with
        | 0 =>
          simp only [List.getElem_cons_zero, shiftCfg, mkY]
          have h0 : (⟨(0 + j.1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = j := by
            ext; simp [Nat.mod_eq_of_lt j.2]
          rw [h0]; simp
        | 1 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, shiftCfg, mkY]
          have h1e : (⟨(1 + j.1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = nextSite j := by
            ext; dsimp [nextSite]; simp [add_comm]
          rw [h1e]; simp [hne.symm]
        | k + 2 =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, shiftCfg, mkY]
          have hlt : k < m := by simp at h1; omega
          let idxFin : Fin (m + 2) := ⟨(k + 2 + j.1) % (m + 2), Nat.mod_lt _ (by omega)⟩
          have hne_j : idxFin ≠ j := by
            intro h
            have hval : (k + 2 + j.1) % (m + 2) = j.1 := congrArg Fin.val h
            have hj := j.2
            by_cases hlt1 : k + 2 + j.1 < m + 2
            · rw [Nat.mod_eq_of_lt hlt1] at hval; omega
            · have : (k + 2 + j.1) % (m + 2) = k + 2 + j.1 - (m + 2) := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [this] at hval; omega
          have hne_nj : idxFin ≠ nextSite j := by
            intro h
            have hval : (k + 2 + j.1) % (m + 2) = (j.1 + 1) % (m + 2) := congrArg Fin.val h
            have hj := j.2
            have hsub : (k + 1 + (j.1 + 1) % (m + 2)) % (m + 2) = (j.1 + 1) % (m + 2) := by
              have : (k + 1 + (j.1 + 1) % (m + 2)) % (m + 2) = (k + 2 + j.1) % (m + 2) := by
                rw [Nat.add_mod_mod]; congr 1; omega
              rw [this, hval]
            set q := (j.1 + 1) % (m + 2)
            have hq : q < m + 2 := Nat.mod_lt _ (by omega)
            by_cases hlt1 : k + 1 + q < m + 2
            · rw [Nat.mod_eq_of_lt hlt1] at hsub; omega
            · have : (k + 1 + q) % (m + 2) = k + 1 + q - (m + 2) := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [this] at hsub; omega
          simp [idxFin, hne_j, hne_nj]
    rw [hlist, List.prod_cons, List.prod_cons, Matrix.mul_assoc]
  have hbond_mkY : ∀ cd : Fin 3 × Fin 3,
      bondOp (m + 2) j (nextSite j) pAKLT x (mkY cd) = pAKLT (x j, x (nextSite j)) cd := fun cd => by
    have hrest : ∀ r : Fin (m + 2), r ≠ j → r ≠ nextSite j → x r = mkY cd r := fun r h1 h2 => by
      simp [mkY, h1, h2]
    have hj : mkY cd j = cd.1 := by simp [mkY]
    have hnj : mkY cd (nextSite j) = cd.2 := by simp [mkY, hne.symm]
    simp only [bondOp, Matrix.of_apply, if_pos hrest, hj, hnj]
  simp_rw [hbond_mkY, hVBS_mkY, Fintype.sum_prod_type]
  have htr : ∑ c : Fin 3, ∑ d : Fin 3,
      (pAKLT (x j, x (nextSite j)) (c, d) : ℂ) * Matrix.trace (pauliMat c * pauliMat d * tailMat) =
      Matrix.trace ((∑ c : Fin 3, ∑ d : Fin 3,
        (pAKLT (x j, x (nextSite j)) (c, d) : ℂ) • (pauliMat c * pauliMat d)) * tailMat) := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htr, pauli_annihilates_pAKLT, zero_mul, Matrix.trace_zero]

lemma akltHam_mulVec_pauliVBS_eq_zero {L : ℕ} (hL : 2 ≤ L) :
    (akltHam L).map Complex.ofReal *ᵥ pauliVBS L = 0 := by
  have hmap : (akltHam L).map Complex.ofReal =
      ∑ j : Fin L, (bondOp L j (nextSite j) pAKLT).map Complex.ofReal := by
    ext x y; dsimp [akltHam]; simp [Matrix.sum_apply]
  rw [hmap, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero (fun j _ => bondOp_pAKLT_mulVec_pauliVBS hL j)

/-- **HEADLINE THEOREM (UNCONDITIONAL DUAL-KERNEL VERIFIED UNIFORM SPECTRAL GAP OF THE PERIODIC SPIN-1 AKLT CHAIN)**:
    For EVERY ring length `L ≥ 4` (zero external hypotheses, zero `native_decide`, zero `sorry`):
    1. `H_L^AKLT` is positive semidefinite: `0 ≤ Re ⟨ψ, H_L^AKLT ψ⟩` for all `ψ`.
    2. `H_L^AKLT` has an exact nonzero zero-energy VBS ground state `ψ₀ = pauliVBS L` (`H_L^AKLT ψ₀ = 0`).
    3. Uniform spectral gap `≥ 1/6`: `(1/6) Re ⟨ψ, H_L^AKLT ψ⟩ ≤ Re ⟨ψ, (H_L^AKLT)² ψ⟩` for ALL `ψ`! -/
theorem aklt_periodic_uniform_spectral_gap {L : ℕ} (hL : 4 ≤ L) :
    (∃ ψ₀ : Config L → ℂ, ψ₀ ≠ 0 ∧ (akltHam L).map Complex.ofReal *ᵥ ψ₀ = 0) ∧
    (∀ ψ : Config L → ℂ, 0 ≤ (quadForm (akltHam L) ψ).re) ∧
    (∀ ψ : Config L → ℂ, (1 / 6 : ℝ) * (quadForm (akltHam L) ψ).re ≤
      (quadForm (akltHam L * akltHam L) ψ).re) := by
  let P : Fin L → Matrix (Config L) (Config L) ℝ := fun j => bondOp L j (nextSite j) pAKLT
  have hSym : ∀ j : Fin L, (P j)ᵀ = P j := fun j => bondOp_transpose j (nextSite j) pAKLT_symm
  have hIdem : ∀ j : Fin L, P j * P j = P j := fun j => by
    dsimp [P]; rw [bondOp_mul_same (nextSite_ne (by omega) j), pAKLT_idem]
  have hComm : ∀ j k : Fin L, k ≠ j → k ≠ nextSite j → j ≠ nextSite k → P j * P k = P k * P j := by
    intro j k hkj hknj hjnk
    have hnjnk : nextSite j ≠ nextSite k := by
      intro h
      have hval : (j.1 + 1) % L = (k.1 + 1) % L := congrArg Fin.val h
      have hj := j.2; have hk := k.2
      apply hkj; ext
      by_cases hj1 : j.1 + 1 < L <;> by_cases hk1 : k.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hk1] at hval; omega
      · have : k.1 + 1 = L := by omega
        rw [Nat.mod_eq_of_lt hj1, this, Nat.mod_self] at hval; omega
      · have : j.1 + 1 = L := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt hk1] at hval; omega
      · omega
    exact bondOp_comm_disjoint (nextSite_ne (by omega) j) (nextSite_ne (by omega) k)
      hkj.symm hjnk hknj.symm hnjnk pAKLT pAKLT
  refine ⟨⟨pauliVBS L, pauliVBS_ne_zero (by omega), akltHam_mulVec_pauliVBS_eq_zero (by omega)⟩, ?_, ?_⟩
  · intro ψ
    dsimp [akltHam]
    rw [quadForm_sum, Complex.re_sum]
    refine Finset.sum_nonneg (fun j _ => ?_)
    have hsq : P j = (P j)ᵀ * P j := by rw [hSym j, hIdem j]
    change 0 ≤ (quadForm (P j) ψ).re
    rw [hsq]
    exact quadForm_transpose_mul_self_nonneg (P j) ψ
  · intro ψ
    have hK := knabe_m3_gap hL P hSym hIdem hComm (γ₃ := 4 / 9) (fun j φ => aklt_block3_gap hL j φ) ψ
    have hcoeff : (3 * (4 / 9 : ℝ) - 1) / 2 = 1 / 6 := by norm_num
    rw [hcoeff] at hK
    exact hK

end MassGapLocality.KnabeAKLT
