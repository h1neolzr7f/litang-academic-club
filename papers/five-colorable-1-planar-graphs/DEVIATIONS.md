# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-474314`
- **Original Source**: [https://mathoverflow.net/questions/474314](https://mathoverflow.net/questions/474314) (MathOverflow unanswered (0 answers at submission; asks about 7-connected or min-degree 7))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_474314.lean`](lean/OMAStatements/S_mo_474314.lean)
- **Statement Author**: `@saphitv` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_474314.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_474314.main)` (`disproof`)
- **Proof SHA-256**: `200f9948dd6b99b6307afc837646c98e3a31466bf5a9e64baab42bbc606765a4`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_474314.lean`)

```lean
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsOnePlanar G → (SevenConnected G ∨ G.minDegree = 7) → G.Colorable 5 := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Refutes the formalized disjunction (SevenConnected G \/ G.minDegree = 7 -> G.Colorable 5) via the minDegree = 7 branch using a 48-vertex, 177-edge straight-line 1-planar graph with chi(G) = 6 and kappa(G) = 3; the stronger 7-vertex-connected question remains open.
- **Proof Technique Summary**: Bridges two nested copies of the 24-vertex 7-regular augmented rhombicuboctahedron with a K_6 clique on exact integer coordinates, verified 1-planar and non-5-colorable inside Lean 4.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-474314.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_474314.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
