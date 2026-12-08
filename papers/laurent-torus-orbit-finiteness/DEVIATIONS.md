# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-484164`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/484164](https://mathoverflow.net/questions/484164) (MathOverflow unanswered elementary algebra question; formal Lean 4 proof)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_484164.lean`](lean/OMAStatements/S_mo_484164.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_484164.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_484164.main` (`proof`)
- **Proof SHA-256**: `530bd0b9c35e2712c5d45d8108d18c3d130f823c65a037c9852fb71723bbe9dc`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_484164.lean`)

```lean
theorem main : (∀ (K : Type) [Field K] [IsAlgClosed K] (u v : Kˣ × Kˣ),
    fullOrbit u = fullOrbit v) ∧ ¬ FiniteFixedOrbits := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_484164.main for bivariate Laurent polynomials.
- **Proof Technique Summary**: Proves full-torus orbit transitivity and exhibits infinite cyclic orbit under (2,3)-scaling in two variables (250 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-484164.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_484164.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
