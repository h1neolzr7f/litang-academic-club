import OMAStatements.S_mo_124897

open Polynomial OMA.S_mo_124897

namespace MO124897Proof

private noncomputable def derivDer : Derivation ℂ ℂ[X] ℂ[X] where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' a b := by
    simp only [smul_eq_mul, Polynomial.derivative_mul]
    ring

private lemma pow_apply_eq_iterate (D : Derivation ℂ ℂ[X] ℂ[X]) :
    ∀ (k : ℕ) (f : ℂ[X]), ((D : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ k) f = (⇑D)^[k] f
  | 0, _ => rfl
  | k + 1, f => by
    rw [pow_succ', Module.End.mul_apply, pow_apply_eq_iterate D k, Function.iterate_succ_apply']
    rfl

private lemma derivDer_iter_natDegree_zero :
    ∀ (k : ℕ) (f : ℂ[X]), f.natDegree < k → (⇑derivDer)^[k] f = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, f, h => by
    rw [Function.iterate_succ_apply]
    change (⇑derivDer)^[k] (Polynomial.derivative f) = 0
    by_cases h0 : f.natDegree = 0
    · have hconst : Polynomial.derivative f = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      rw [hconst]
      clear h0 hconst h
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply]
        change (⇑derivDer)^[m] (Polynomial.derivative (0 : ℂ[X])) = 0
        rw [Polynomial.derivative_zero]
        exact ih
    · apply derivDer_iter_natDegree_zero k
      have hle : (Polynomial.derivative f).natDegree ≤ f.natDegree - 1 :=
        Polynomial.natDegree_derivative_le f
      omega

private lemma isLocallyNilpotent_derivDer : IsLocallyNilpotentDer derivDer :=
  fun f => ⟨f.natDegree + 1, derivDer_iter_natDegree_zero _ f (Nat.lt_succ_self _)⟩

private lemma deriv_pow_mul_zero :
    ∀ (k : ℕ) (i j : ℕ) (a b : ℂ[X]),
      i + j < k →
      ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ (i + 1)) a = 0 →
      ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ (j + 1)) b = 0 →
      ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ k) (a * b) = 0
  | 0, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, i, j, a, b, hk, ha, hb => by
    rw [pow_succ, Module.End.mul_apply]
    change ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ k) (derivDer (a * b)) = 0
    rw [derivDer.leibniz a b, smul_eq_mul, smul_eq_mul, map_add]
    have h1 : ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ k) (a * derivDer b) = 0 := by
      cases j with
      | zero =>
        have hb0 : derivDer b = 0 := by simpa using hb
        rw [hb0, mul_zero, map_zero]
      | succ j' =>
        apply deriv_pow_mul_zero k i j' a (derivDer b) (by omega) ha
        have : ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ (j' + 1)) (derivDer b) =
            ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ (j' + 1 + 1)) b := by
          rw [pow_succ, Module.End.mul_apply]; rfl
        rw [this]
        exact hb
    have h2 : ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ k) (b * derivDer a) = 0 := by
      cases i with
      | zero =>
        have ha0 : derivDer a = 0 := by simpa using ha
        rw [ha0, mul_zero, map_zero]
      | succ i' =>
        apply deriv_pow_mul_zero k j i' b (derivDer a) (by omega) hb
        have : ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ (i' + 1)) (derivDer a) =
            ((derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ (i' + 1 + 1)) a := by
          rw [pow_succ, Module.End.mul_apply]; rfl
        rw [this]
        exact ha
    rw [h1, h2, add_zero]

private lemma filt_mul_mem {i j : ℕ} {a b : ℂ[X]}
    (ha : a ∈ filt derivDer i) (hb : b ∈ filt derivDer j) :
    a * b ∈ filt derivDer (i + j) := by
  rw [filt, LinearMap.mem_ker] at ha hb ⊢
  exact deriv_pow_mul_zero (i + j + 1) i j a b (by omega) ha hb

private lemma filtPrev_le_filt (i : ℕ) : filtPrev derivDer i ≤ filt derivDer i := by
  cases i with
  | zero => exact bot_le
  | succ i' =>
    intro x hx
    rw [filtPrev, filt, LinearMap.mem_ker] at hx
    rw [filt, LinearMap.mem_ker, pow_succ', Module.End.mul_apply, hx, map_zero]

private noncomputable def evenSub : ℕ → Submodule ℂ ℂ[X] :=
  fun i => if Even i then filt derivDer i else filtPrev derivDer i

private lemma isGradedSubalgebra_evenSub : IsGradedSubalgebra derivDer evenSub := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold evenSub
    split_ifs
    · exact ⟨filtPrev_le_filt i, le_rfl⟩
    · exact ⟨le_rfl, filtPrev_le_filt i⟩
  · unfold evenSub
    rw [if_pos Even.zero, filt, LinearMap.mem_ker]
    change Polynomial.derivative (1 : ℂ[X]) = 0
    exact Polynomial.derivative_one
  · intro i j a b ha hb
    unfold evenSub at ha hb ⊢
    by_cases hi : Even i
    · by_cases hj : Even j
      · rw [if_pos hi] at ha
        rw [if_pos hj] at hb
        rw [if_pos (hi.add hj)]
        exact filt_mul_mem ha hb
      · rw [if_pos hi] at ha
        rw [if_neg hj] at hb
        have hnot : ¬ Even (i + j) := by
          intro hsum
          rcases hi with ⟨m, rfl⟩
          rcases hsum with ⟨n, hn⟩
          exact hj ⟨n - m, by omega⟩
        rw [if_neg hnot]
        cases j with
        | zero => exact absurd Even.zero hj
        | succ j' =>
          have hmem : a * b ∈ filt derivDer (i + j') := filt_mul_mem ha hb
          have hidx : i + (j' + 1) = (i + j') + 1 := by omega
          rw [hidx]
          exact hmem
    · rw [if_neg hi] at ha
      have hbm : b ∈ filt derivDer j := by
        split_ifs at hb with hj
        · exact hb
        · exact filtPrev_le_filt j hb
      cases i with
      | zero => exact absurd Even.zero hi
      | succ i' =>
        have hmem : a * b ∈ filt derivDer (i' + j) := filt_mul_mem ha hbm
        have hidx : i' + 1 + j = (i' + j) + 1 := by omega
        rw [hidx]
        have hle : filtPrev derivDer (i' + j + 1) ≤
            if Even (i' + j + 1) then filt derivDer (i' + j + 1) else filtPrev derivDer (i' + j + 1) := by
          split_ifs
          · exact filtPrev_le_filt _
          · exact le_rfl
        exact hle hmem

end MO124897Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := by
  intro hmain
  rcases hmain ℂ[X] MO124897Proof.derivDer MO124897Proof.isLocallyNilpotent_derivDer
      MO124897Proof.evenSub MO124897Proof.isGradedSubalgebra_evenSub with
    ⟨B, hBinv, hgr⟩
  have hX2_mem : (X ^ 2 : ℂ[X]) ∈ filt MO124897Proof.derivDer 2 := by
    rw [filt, LinearMap.mem_ker, MO124897Proof.pow_apply_eq_iterate]
    exact MO124897Proof.derivDer_iter_natDegree_zero 3 (X ^ 2) (by simp)
  have hX2_gr : (X ^ 2 : ℂ[X]) ∈ grOf MO124897Proof.derivDer B 2 := by
    rw [hgr 2]
    unfold MO124897Proof.evenSub
    rw [if_pos (by decide : Even 2)]
    exact hX2_mem
  rw [grOf, Submodule.mem_sup] at hX2_gr
  rcases hX2_gr with ⟨b, ⟨hbB, hbF2⟩, r, hrF1, hbr⟩
  have hDb_B : MO124897Proof.derivDer b ∈ B := hBinv b hbB
  have hDb_F1 : MO124897Proof.derivDer b ∈ filt MO124897Proof.derivDer 1 := by
    change b ∈ filt MO124897Proof.derivDer 2 at hbF2
    rw [filt, LinearMap.mem_ker] at hbF2 ⊢
    have hEq : ((MO124897Proof.derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ 2) (MO124897Proof.derivDer b) =
        ((MO124897Proof.derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ 3) b := by
      rw [pow_succ, Module.End.mul_apply]; rfl
    rw [hEq]
    exact hbF2
  have hDb_S1 : MO124897Proof.derivDer b ∈ MO124897Proof.evenSub 1 := by
    rw [← hgr 1, grOf]
    exact Submodule.mem_sup_left ⟨hDb_B, hDb_F1⟩
  have hD2b_zero : ((MO124897Proof.derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ 2) b = 0 := by
    unfold MO124897Proof.evenSub at hDb_S1
    rw [if_neg (by decide : ¬ Even 1), filtPrev, filt, LinearMap.mem_ker] at hDb_S1
    have hEq : ((MO124897Proof.derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ 2) b =
        ((MO124897Proof.derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ 1) (MO124897Proof.derivDer b) := by
      rw [pow_succ, Module.End.mul_apply]; rfl
    rw [hEq]
    exact hDb_S1
  have hD2r_zero : ((MO124897Proof.derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ 2) r = 0 := by
    rw [filtPrev, filt, LinearMap.mem_ker] at hrF1
    exact hrF1
  have hD2X2_zero : ((MO124897Proof.derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ 2) (X ^ 2 : ℂ[X]) = 0 := by
    rw [← hbr, map_add, hD2b_zero, hD2r_zero, add_zero]
  have hD2X2_two : ((MO124897Proof.derivDer : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ 2) (X ^ 2 : ℂ[X]) = 2 := by
    rw [pow_two, Module.End.mul_apply]
    change Polynomial.derivative (Polynomial.derivative ((X : ℂ[X]) ^ 2)) = 2
    simp [Polynomial.derivative_pow, Polynomial.derivative_mul]
    exact map_ofNat C 2
  rw [hD2X2_two] at hD2X2_zero
  exact two_ne_zero hD2X2_zero
