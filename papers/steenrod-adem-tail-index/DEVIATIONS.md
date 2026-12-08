# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-497814`
- **Original Source**: [https://mathoverflow.net/questions/497814](https://mathoverflow.net/questions/497814) (MathOverflow unanswered (0 answers, 5 upvotes; comment attempts stalled on circular induction))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_497814.lean`](lean/OMAStatements/S_mo_497814.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_497814.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_497814.main` (`proof`)
- **Proof SHA-256**: `8b0cd29020efcf88835b0c6c9ff9d17a441377bc411724fc2c160ecd80658bb8`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_497814.lean`)

```lean
theorem main : ∀ (n : ℕ) (I : List ℕ) (support : Finset (List ℕ)),
    I ≠ [] → Admissible I → (∀ J ∈ support, Admissible J) →
    Sq n * sqWord I - (∑ J ∈ support, sqWord J) ∈ ademIdeal →
    ∀ J ∈ support, J.length = I.length →
      I.getLast?.getD 0 ≤ J.getLast?.getD 0 := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #497814 for all n >= 0 and nonempty admissible sequences I in the mod-2 Steenrod algebra.
- **Proof Technique Summary**: Formalizes mod-2 Adem relations, Bullett-Macdonald generating-function identities, and Serre-Cartan admissible basis linear independence from scratch in Lean 4.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-497814.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_497814.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
