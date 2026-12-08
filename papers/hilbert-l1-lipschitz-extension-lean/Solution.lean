import Mathlib
import L1Extension.Main

/-!
# Palomar Dual-Kernel Solution (`Solution.lean`)

Discharges all five pure-Mathlib theorem obligations in `Challenge.lean`
directly from `L1Extension.Main` (zero `sorry`, zero custom axioms).
-/

open scoped BigOperators

theorem ball_extension_hilbert_to_l1_real {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℝ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s') :
    ∃ F : H → lp (fun _ : ι => ℝ) 1,
      (∀ s ∈ S, F s = f s) ∧
      ∀ z z' : H, dist (F z) (F z') ≤ 9 * Real.sqrt 2 * L * dist z z' :=
  L1Extension.Main.ball_extension_hilbert_to_l1_real S f hL hf

theorem ball_extension_hilbert_to_l1_complex {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℂ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s') :
    ∃ F : H → lp (fun _ : ι => ℂ) 1,
      (∀ s ∈ S, F s = f s) ∧
      ∀ z z' : H, dist (F z) (F z') ≤ 18 * L * dist z z' :=
  L1Extension.Main.ball_extension_hilbert_to_l1_complex S f hL hf

theorem ball_extension_hilbert_to_Lp1_real_finite {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {k m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → H) (v : Fin k → H) (f : Fin m → MeasureTheory.Lp ℝ 1 μ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (u a) (u b))
    {η : ℝ} (hη : 0 < η) :
    ∃ y : Fin k → MeasureTheory.Lp ℝ 1 μ,
      (∀ r a, dist (y r) (f a) ^ 2 ≤ 162 * L ^ 2 * dist (v r) (u a) ^ 2 + η) ∧
      (∀ r s, dist (y r) (y s) ^ 2 ≤ 81 * L ^ 2 * dist (v r) (v s) ^ 2 + η) :=
  L1Extension.Main.ball_extension_hilbert_to_Lp1_real_finite μ hm u v f hL hf hη

theorem Lp1_real_markov_cotype_two {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hπ_stat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → MeasureTheory.Lp ℝ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℝ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      1944 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  L1Extension.Main.main_Lp1_real_markov_cotype_two μ hn ht ⟨hA_nn, hA_row⟩ ⟨hπ_nn, hπ_sum, hπ_stat⟩ x

theorem Lp1_complex_markov_cotype_two {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hπ_stat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      3888 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  L1Extension.Main.main_Lp1_complex_markov_cotype_two μ hn ht ⟨hA_nn, hA_row⟩ ⟨hπ_nn, hπ_sum, hπ_stat⟩ x
