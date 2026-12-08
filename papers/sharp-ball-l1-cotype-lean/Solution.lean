import Mathlib
import SharpBallCotype.Main

/-!
# Verified Solution Module (`Solution.lean`)

Thin delegation of all eight pure-Mathlib flagship theorems in `Challenge.lean` to
`SharpBallCotype.Main`. Zero `sorry`, zero `native_decide`, standard axioms only.
-/

open scoped BigOperators

theorem variational_flat_potential_optimal_lower_bound
    (φ : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (K : ℝ)
    (hK : ∀ (u u' z : Fin 2 → ℝ),
      (∀ B, 0 ≤ u B ∧ u B ≤ 1) →
      (∀ B, 0 ≤ u' B ∧ u' B ≤ 1) →
      (∀ B, z B = 0 ∨ z B = 1) →
      (∑ B : Fin 2, |φ (u' B) - φ (u B)|) ^ 2 ≤
        K * ((∑ B : Fin 2, (u' B - z B) ^ 2) ^ 2 -
             (∑ B : Fin 2, (u B - z B) ^ 2) ^ 2 -
             4 * (∑ B : Fin 2, (u B - z B) ^ 2) *
               (∑ B : Fin 2, (u B - z B) * (u' B - u B)))) :
    8 ≤ K :=
  SharpBallCotype.Main.variational_flat_potential_optimal_lower_bound φ h0 h1 K hK

theorem variational_flat_potential_unique_extremizer
    (φ : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (h8 : ∀ (u u' z : Fin 2 → ℝ),
      (∀ B, 0 ≤ u B ∧ u B ≤ 1) →
      (∀ B, 0 ≤ u' B ∧ u' B ≤ 1) →
      (∀ B, z B = 0 ∨ z B = 1) →
      (∑ B : Fin 2, |φ (u' B) - φ (u B)|) ^ 2 ≤
        8 * ((∑ B : Fin 2, (u' B - z B) ^ 2) ^ 2 -
             (∑ B : Fin 2, (u B - z B) ^ 2) ^ 2 -
             4 * (∑ B : Fin 2, (u B - z B) ^ 2) *
               (∑ B : Fin 2, (u B - z B) * (u' B - u B)))) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → φ x = if x ≤ 1 / 2 then 2 * x ^ 2 else 1 - 2 * (1 - x) ^ 2 :=
  SharpBallCotype.Main.variational_flat_potential_unique_extremizer φ h0 h1 h8

theorem ball_extension_hilbert_to_l1_real_sharp {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℝ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s') :
    ∃ F : H → lp (fun _ : ι => ℝ) 1,
      (∀ s ∈ S, F s = f s) ∧
      ∀ z z' : H, dist (F z) (F z') ≤ 2 * Real.sqrt 2 * L * dist z z' :=
  SharpBallCotype.Main.ball_extension_hilbert_to_l1_real_sharp S f hL hf

theorem ball_extension_hilbert_to_l1_real_one_point {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℝ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s')
    (z : H) :
    ∃ y : lp (fun _ : ι => ℝ) 1,
      ∀ s ∈ S, dist y (f s) ≤ (4 / Real.sqrt 3) * L * dist z s :=
  SharpBallCotype.Main.ball_extension_hilbert_to_l1_real_one_point S f hL hf z

theorem ball_extension_hilbert_to_l1_complex_grunbaum {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℂ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s') :
    ∃ F : H → lp (fun _ : ι => ℂ) 1,
      (∀ s ∈ S, F s = f s) ∧
      ∀ z z' : H, dist (F z) (F z') ≤ (8 * Real.sqrt 2 / Real.pi) * L * dist z z' :=
  SharpBallCotype.Main.ball_extension_hilbert_to_l1_complex_grunbaum S f hL hf

theorem ball_extension_hilbert_to_Lp1_real_finite_sharp {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {k m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → H) (v : Fin k → H) (f : Fin m → MeasureTheory.Lp ℝ 1 μ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (u a) (u b))
    {η : ℝ} (hη : 0 < η) :
    ∃ y : Fin k → MeasureTheory.Lp ℝ 1 μ,
      (∀ r a, dist (y r) (f a) ^ 2 ≤ (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2 + η) ∧
      (∀ r s, dist (y r) (y s) ^ 2 ≤ 8 * L ^ 2 * dist (v r) (v s) ^ 2 + η) :=
  SharpBallCotype.Main.ball_extension_hilbert_to_Lp1_real_finite_sharp μ hm u v f hL hf hη

theorem Lp1_real_markov_cotype_two_sharp {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hπ_stat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → MeasureTheory.Lp ℝ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℝ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      32 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  SharpBallCotype.Main.Lp1_real_markov_cotype_two_sharp μ hn ht hA_nn hA_row hπ_nn hπ_sum hπ_stat x

theorem Lp1_complex_markov_cotype_two_grunbaum {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hπ_stat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      (512 / Real.pi ^ 2 + ε) * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  SharpBallCotype.Main.Lp1_complex_markov_cotype_two_grunbaum_main μ hn ht hA_nn hA_row hπ_nn hπ_sum hπ_stat x hε

theorem Lp1_complex_markov_cotype_two_52 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hπ_stat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      52 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  SharpBallCotype.Main.Lp1_complex_markov_cotype_two_52_main μ hn ht hA_nn hA_row hπ_nn hπ_sum hπ_stat x
