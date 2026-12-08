# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-499696`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/499696](https://mathoverflow.net/questions/499696) (Textbook exercise erratum (Gortz-Wedhorn Exercise 10.28(a)); answered on MO)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_499696.lean`](lean/OMAStatements/S_mo_499696.lean)
- **Statement Author**: `@thomasfredrickson` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_499696.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main)` (`disproof`)
- **Proof SHA-256**: `5df5bac1f6d997694db1f96ce1d116ffffff55c2a239acd45fd082064c073c0d`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_499696.lean`)

```lean
theorem main :
    ∀ (X : Type) [TopologicalSpace X], CompactSpace X →
      ∀ C : Set X, Constructible C ↔ GloballyConstructible C := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Refutes OMA.S_mo_499696.main using (0,1] inside compact [0,1] (missing Noetherian/spectral hypothesis).
- **Proof Technique Summary**: Elementary counterexample (0,1] in [0,1] (124 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-499696.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_499696.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
