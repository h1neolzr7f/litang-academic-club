import Mathlib
import LangPlaut.Main

namespace Solution

theorem lang_plaut_l2_verbatim :
    ∃ S : Set (lp (fun _ : ℕ => ℝ) 2),
      (∀ z0 ∈ S, ∀ t : ℝ, 0 < t →
        ∃ C : Finset (lp (fun _ : ℕ => ℝ) 2), C.card ≤ 76800 ∧ (∀ c ∈ C, c ∈ S) ∧
          ∀ z ∈ S, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2) ∧
      (∀ (k : ℕ) (f : lp (fun _ : ℕ => ℝ) 2 → EuclideanSpace ℝ (Fin k)) (a D : ℝ),
         0 < a → 1 ≤ D →
         ¬ (∀ z ∈ S, ∀ z' ∈ S, a * dist z z' ≤ dist (f z) (f z') ∧
              dist (f z) (f z') ≤ D * a * dist z z')) :=
  LangPlaut.Main.lang_plaut_l2_verbatim

theorem lang_plaut_l2_sharp :
    ∃ S : Set (lp (fun _ : ℕ => ℝ) 2),
      (∀ z0 ∈ S, ∀ t : ℝ, 0 < t →
        ∃ C : Finset (lp (fun _ : ℕ => ℝ) 2), C.card ≤ 2484 ∧ (∀ c ∈ C, c ∈ S) ∧
          ∀ z ∈ S, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2) ∧
      (∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
         (f : lp (fun _ : ℕ => ℝ) 2 → Y) (a D : ℝ), 0 < a → 1 ≤ D →
         ¬ (∀ z ∈ S, ∀ z' ∈ S, a * dist z z' ≤ dist (f z) (f z') ∧
              dist (f z) (f z') ≤ D * a * dist z z')) :=
  LangPlaut.Main.lang_plaut_l2_sharp

theorem lang_plaut_compact_hilbert :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
      ¬ FiniteDimensional ℝ H →
      ∃ K : Set H, IsCompact K ∧
        (∀ z0 ∈ K, ∀ t : ℝ, 0 < t →
          ∃ C : Finset H, C.card ≤ 6170256 ∧ (∀ c ∈ C, c ∈ K) ∧
            ∀ z ∈ K, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2) ∧
        (∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
           (f : H → Y) (a D : ℝ), 0 < a → 1 ≤ D →
           ¬ (∀ z ∈ K, ∀ z' ∈ K, a * dist z z' ≤ dist (f z) (f z') ∧
                dist (f z) (f z') ≤ D * a * dist z z')) :=
  fun _ _ _ _ hInf => LangPlaut.Main.lang_plaut_compact_hilbert hInf

end Solution
