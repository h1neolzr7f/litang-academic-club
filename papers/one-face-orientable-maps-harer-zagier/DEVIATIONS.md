# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `oeis-a035319`
- **Original Source**: [https://oeis.org/A035319](https://oeis.org/A035319) (Classical Harer-Zagier formula (OEIS A035319); first complete Lean 4 purely bijective mechanization)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_oeis_a035319.lean`](lean/OMAStatements/S_oeis_a035319.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_oeis_a035319.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_oeis_a035319.main` (`proof`)
- **Proof SHA-256**: `8c71ed463a4ab4699ecd68d0bad6dbd2854b480137044f2368f889bfcb0c17e9`

## Frozen Main Theorem (`lean/OMAStatements/S_oeis_a035319.lean`)

```lean
theorem main :
    ∀ n : ℕ,
      mapCount n = (4 * n).factorial / (2 ^ (2 * n) * (2 * n + 1).factorial) ∧
        mapCount n = oddDoubleFact (4 * n - 1) / (2 * n + 1) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OEIS A035319 for all genus n >= 0.
- **Proof Technique Summary**: Purely combinatorial mechanization of the iterated Chapuy 3-cycle slicing/gluing bijection with well-founded loops and explicit two-sided inverses (3,344 lines, 116 lemmas).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/oeis-a035319.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_oeis_a035319.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
