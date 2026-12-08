import OMAStatements.S_mo_26365

-- Problem: Convergence of Projected Gauss-Seidel
-- Upstream: formal-conjectures statements/mo-26365.lean:0 (declaration OMA.S_mo_26365.main)
-- Credit: @h1neolzr7f (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Disproof_mo_26365

open Filter Topology OMA.S_mo_26365

private def A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -2, 2; -1, 1, -2; 1, 2, 1]

private def b : Fin 3 → ℝ := ![1, 1, 0]

private def yStar : Fin 3 → ℝ := ![11, -2, -7]

private lemma A_diag_ne_zero : ∀ i : Fin 3, A i i ≠ 0 := by
  intro i
  fin_cases i <;> simp [A]

private lemma jacobi_eval (x : Fin 3 → ℝ) :
    jacobi A b x 0 = 1 + 2 * x 1 - 2 * x 2 ∧
    jacobi A b x 1 = 1 + x 0 + 2 * x 2 ∧
    jacobi A b x 2 = -x 0 - 2 * x 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [jacobi, A, b, Fin.sum_univ_three] <;> ring

private lemma jacobi_three (x : Fin 3 → ℝ) :
    (jacobi A b)^[3] x = yStar := by
  rcases jacobi_eval x with ⟨h10, h11, h12⟩
  rcases jacobi_eval (jacobi A b x) with ⟨h20, h21, h22⟩
  rcases jacobi_eval (jacobi A b (jacobi A b x)) with ⟨h30, h31, h32⟩
  funext i
  fin_cases i <;> simp [yStar] <;> linarith

private lemma jacobi_fixed : jacobi A b yStar = yStar := by
  rcases jacobi_eval yStar with ⟨h0, h1, h2⟩
  simp [yStar] at h0 h1 h2
  funext i
  fin_cases i <;> simp [yStar] <;> linarith

private lemma jacobi_iter_ge_three (x : Fin 3 → ℝ) :
    ∀ k ≥ 3, (jacobi A b)^[k] x = yStar := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => exact jacobi_three x
  | succ m ih =>
    rw [show 3 + (m + 1) = (3 + m) + 1 by omega, Function.iterate_succ_apply', ih, jacobi_fixed]

private lemma jacobi_converges (x : Fin 3 → ℝ) : convergesFrom (jacobi A b) x := by
  refine ⟨yStar, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  exact (jacobi_iter_ge_three x k hk).symm

private lemma proj_iter_bounds (k : ℕ) :
    (k : ℝ) ≤ ((projection ∘ jacobi A b)^[k] 0) 0 ∧
    (k : ℝ) ≤ ((projection ∘ jacobi A b)^[k] 0) 1 ∧
    ((projection ∘ jacobi A b)^[k] 0) 2 = 0 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2⟩
    set v := (projection ∘ jacobi A b)^[k] 0
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hj := jacobi_eval v
    have hv0 : 0 ≤ v 0 := le_trans hk h0
    have hv1 : 0 ≤ v 1 := le_trans hk h1
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.comp_apply, projection]
      push_cast
      have : (k : ℝ) + 1 ≤ jacobi A b v 0 := by linarith [hj.1]
      exact le_trans this (le_max_left _ _)
    · rw [Function.iterate_succ_apply', Function.comp_apply, projection]
      push_cast
      have : (k : ℝ) + 1 ≤ jacobi A b v 1 := by linarith [hj.2.1]
      exact le_trans this (le_max_left _ _)
    · rw [Function.iterate_succ_apply', Function.comp_apply, projection]
      have : jacobi A b v 2 ≤ 0 := by linarith [hj.2.2]
      exact max_eq_right this

private lemma not_proj_converges :
    ¬ convergesFrom (projection ∘ jacobi A b) (0 : Fin 3 → ℝ) := by
  rintro ⟨y, hy⟩
  have hy0 : Tendsto (fun k : ℕ => ((projection ∘ jacobi A b)^[k] 0) 0) atTop (𝓝 (y 0)) :=
    (tendsto_pi_nhds.mp hy) 0
  have hev : ∀ᶠ k : ℕ in atTop, ((projection ∘ jacobi A b)^[k] 0) 0 < y 0 + 1 :=
    hy0.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨M, hM⟩ := exists_nat_gt (y 0 + 1)
  have hlt := hN (max N M) (le_max_left N M)
  have hge := (proj_iter_bounds (max N M)).1
  have hle : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right N M)
  linarith

end OMA.Disproof_mo_26365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  have hconv := h 3 OMA.Disproof_mo_26365.A OMA.Disproof_mo_26365.b
    OMA.Disproof_mo_26365.A_diag_ne_zero
    OMA.Disproof_mo_26365.jacobi_converges
    0 (fun _ => le_rfl)
  exact OMA.Disproof_mo_26365.not_proj_converges hconv
