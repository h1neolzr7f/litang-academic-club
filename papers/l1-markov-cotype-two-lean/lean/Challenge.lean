import Mathlib

/-!
# Palomar Challenge: Metric Markov Cotype Two of `ℓ₁` (`openai/math` Family 332 + Sharpened Constants)

This challenge file imports **ONLY `Mathlib`** — zero custom definitions are placed in the
Trusted Computing Base. Every statement below uses standard Mathlib types (`Matrix`, `Fin n`,
`lp (fun _ : ι => ℝ) 1`, `lp (fun _ : ι => ℂ) 1`, `dist`, `Finset.Icc`, `tsum`, `Real.sqrt`).

1. `theorem_1_2_l1_real`: Verbatim statement of OpenAI's Theorem 1.2 (`C = 12√21`, `C² = 3024`,
   reversible finite Markov chains on real `ℓ₁(ℕ)`).
2. `corollary_5_1_l1_complex`: Verbatim statement of OpenAI's Corollary 5.1 (`C = 12√42`, `C² = 6048`,
   reversible finite Markov chains on complex `ℓ₁(ℕ)`).
3. `metric_markov_cotype_two_l1_real_sharp`: Our strict sharpening & generalization —
   arbitrary index type `ι`, arbitrary stationary (not necessarily reversible) finite Markov chain,
   sharpened universal constant **`C² = 1944` (`C = 18√6`)** (35.7% smaller `C²`), AND the explicit
   expected coordinatewise 3-sample median formula (`eq:median`) for the witnesses `y_i`.
4. `metric_markov_cotype_two_l1_complex_sharp`: Our strict sharpening & generalization for complex
   `ℓ₁(ι, ℂ)` over arbitrary index type `ι` and stationary chains with **`C² = 3888` (`C = 36√3`)**.
-/

open scoped BigOperators

namespace Solution

/-- **OpenAI Theorem 1.2 (Verbatim)**: Real `ℓ₁(ℕ)` has metric Markov cotype 2 with constant
    `12√21` (`C² = 3024`) for every finite reversible Markov chain `(Fin n, π, A)` and `t ≥ 1`. -/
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
            ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2) := by
  sorry

/-- **OpenAI Corollary 5.1 (Verbatim)**: Complex `ℓ₁(ℕ)` has metric Markov cotype 2 with constant
    `12√42` (`C² = 6048`) for every finite reversible Markov chain `(Fin n, π, A)` and `t ≥ 1`. -/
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
            ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2) := by
  sorry

/-- **Sharp & Generalized Real Theorem (`C² = 1944`, Arbitrary `ι`, Stationary Chains, Expected Median)**:
    Strictly strengthens Theorem 1.2 to arbitrary index sets `ι`, non-reversible stationary chains
    `π A = π`, sharpened constant `C² = 1944` (`C = 18√6`), and explicit expected 3-sample median formula. -/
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
            ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2) := by
  sorry

/-- **Sharp & Generalized Complex Theorem (`C² = 3888`, Arbitrary `ι`, Stationary Chains)**:
    Strictly strengthens Corollary 5.1 to arbitrary index sets `ι`, stationary chains `π A = π`,
    and sharpened constant `C² = 3888` (`C = 36√3`). -/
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
            ∑ i : Fin n, ∑ j : Fin n, π i * (A ^ s) i j * dist (x i) (x j) ^ 2) := by
  sorry

end Solution
