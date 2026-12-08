import Mathlib
import MarkovCotype.Main

/-!
# Palomar Solution: Metric Markov Cotype Two of `ℓ₁` (`openai/math` Family 332 + Sharpened Constants)

Thin Alpöge-style delegation from the pure-Mathlib `Challenge.lean` interface to the compiled,
zero-`sorry`, standard-axiom library `MarkovCotype.{FlatPotential,Comparison,Cuts,Main}`.
-/

open scoped BigOperators

namespace Solution

theorem theorem_1_2_l1_real
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hRev : ∀ i j, π i * A i j = π j * A j i)
    (x : Fin n → ↥(lp (fun _ : ℕ => ℝ) 1)) :
    ∃ y : Fin n → ↥(lp (fun _ : ℕ => ℝ) 1),
      (∑ i : Fin n, π i * dist (x i) (y i) ^ 2) +
        (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2) ≤
        (12 * Real.sqrt 21) ^ 2 *
          ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t,
            ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2) :=
  MarkovCotype.Main.theorem_1_2_l1_real hn ht ⟨hA_nn, hA_row⟩ hπ_nn hπ_sum hRev x

theorem corollary_5_1_l1_complex
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hRev : ∀ i j, π i * A i j = π j * A j i)
    (x : Fin n → ↥(lp (fun _ : ℕ => ℂ) 1)) :
    ∃ y : Fin n → ↥(lp (fun _ : ℕ => ℂ) 1),
      (∑ i : Fin n, π i * dist (x i) (y i) ^ 2) +
        (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2) ≤
        (12 * Real.sqrt 42) ^ 2 *
          ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t,
            ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2) :=
  MarkovCotype.Main.corollary_5_1_l1_complex hn ht ⟨hA_nn, hA_row⟩ hπ_nn hπ_sum hRev x

theorem metric_markov_cotype_two_l1_real_sharp
    {ι : Type*} {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hStat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → ↥(lp (fun _ : ι => ℝ) 1)) :
    ∃ y : Fin n → ↥(lp (fun _ : ι => ℝ) 1),
      (∀ (i : Fin n) (k : ι),
        let G : Fin n → ℝ := fun j =>
          ∑' s : ℕ, (1 / ((t : ℝ) + 1)) * (1 - 1 / ((t : ℝ) + 1)) ^ s * (A ^ s) i j
        y i k = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          G j₁ * G j₂ * G j₃ *
            max (min (x j₁ k) (x j₂ k)) (min (max (x j₁ k) (x j₂ k)) (x j₃ k))) ∧
      (∑ i : Fin n, π i * dist (x i) (y i) ^ 2) +
        (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2) ≤
        1944 *
          ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t,
            ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2) :=
  MarkovCotype.Main.metric_markov_cotype_two_lp1_real_sharp hn ht ⟨hA_nn, hA_row⟩ ⟨hπ_nn, hπ_sum, hStat⟩ x

theorem metric_markov_cotype_two_l1_complex_sharp
    {ι : Type*} {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hStat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → ↥(lp (fun _ : ι => ℂ) 1)) :
    ∃ y : Fin n → ↥(lp (fun _ : ι => ℂ) 1),
      (∑ i : Fin n, π i * dist (x i) (y i) ^ 2) +
        (t : ℝ) * (∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2) ≤
        3888 *
          ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t,
            ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2) :=
  MarkovCotype.Main.metric_markov_cotype_two_lp1_complex_sharp hn ht ⟨hA_nn, hA_row⟩ ⟨hπ_nn, hπ_sum, hStat⟩ x

end Solution
