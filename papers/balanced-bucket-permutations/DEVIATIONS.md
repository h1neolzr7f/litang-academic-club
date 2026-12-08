# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-110769`
- **Original Source**: [https://mathoverflow.net/questions/110769](https://mathoverflow.net/questions/110769) (MathOverflow unanswered for 14 years (0 answers; posed 2012))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_110769.lean`](lean/OMAStatements/S_mo_110769.lean)
- **Statement Author**: `@strickvl` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_110769.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_110769.main` (`proof`)
- **Proof SHA-256**: `bb02318e5b62248d0f7c61909278681918a219b81848bb1bece836fc61a6bb92`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_110769.lean`)

```lean
theorem main :
    (∃ build : (n m g : ℕ) → Option (Fin m → Equiv.Perm (Fin n)), ∀ n m g,
      ((build n m g).isSome ↔ ∃ r : Fin m → Equiv.Perm (Fin n),
        balanced (fun i a => (r i a).val) g) ∧
      ∀ r, build n m g = some r → balanced (fun i a => (r i a).val) g) ∧
    (∀ r : Fin 1024 → Fin 32 ≃ Fin 32, violation r 1 2 ∧ violation r 29 1) ∧
    (∀ b t m : ℕ, 0 < m → 2*m ≤ b.choose t →
      ∀ (r : Fin m → Option (Fin b × Bool) ≃ Fin (2*b+1)) (g : ℝ),
      balanced (fun i a => (r i a).val) g → c t * Real.sqrt m / (4*4^t) ≤ g) ∧
    (∀ r : Fin 840 → Option (Fin 31) ≃ Fin 32,
      ∃ S : Finset (Option (Fin 31)), none ∈ S ∧ 4 ≤ S.card ∧ S.card ≤ 7 ∧
        ∃ a ∈ S, ∃ d ∈ S, 1 < |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S d|) ∧
    (∀ n : ℕ, balanced (@opposite n) 1) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Matches the 5-part formalized benchmark specification OMA.S_mo_110769.main capturing finite-bucket (n=32, m=840/1024) and asymptotic discrepancy obstructions for permutation-based consistent hashing.
- **Proof Technique Summary**: Combines biased Boolean Fourier analysis, Gram-matrix positive-semidefinite obstructions, and modular arithmetic (840-item obstruction) in 2,843 lines of Lean 4.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-110769.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_110769.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
