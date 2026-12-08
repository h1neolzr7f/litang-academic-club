# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-368779`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/368779](https://mathoverflow.net/questions/368779) (Algorithm correctness verification for finite directed-graph search)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_368779.lean`](lean/OMAStatements/S_mo_368779.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_368779.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_368779.main` (`proof`)
- **Proof SHA-256**: `94629289fb8c0a367d47b318902e3a073e97d4ede9be24ff108a3cf8de63b272`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_368779.lean`)

```lean
theorem main : ∀ (n N : ℕ) (A B : Finset (Fin n)), A.Nonempty → B.Nonempty →
    A.card = B.card → n ≤ N →
    ((best A B N = none ↔ ¬ ∃ E, Feasible A B N E) ∧
      ∀ E ∈ best A B N, Feasible A B N E ∧
        ∀ F, Feasible A B N F → interactions F ≤ interactions E) := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Verifies soundness and optimality of the finite search procedure in OMA.S_mo_368779.main.
- **Proof Technique Summary**: Knaster-Tarski closure and finite search optimality proof (82 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-368779.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_368779.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
