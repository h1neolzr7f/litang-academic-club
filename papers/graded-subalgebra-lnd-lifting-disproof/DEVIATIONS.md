# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-124897`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/124897](https://mathoverflow.net/questions/124897) (Literal title counterexample using (C[X], d/dX) and C[X^2])
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_124897.lean`](lean/OMAStatements/S_mo_124897.lean)
- **Statement Author**: `@thomasfredrickson` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_124897.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main)` (`disproof`)
- **Proof SHA-256**: `e198585b0a6526b97496aac4210f64350e96b0d4bac5dd59d1aff00c05ce3b51`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_124897.lean`)

```lean
theorem main : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsReduced A]
    (D : Derivation ℂ A A), IsLocallyNilpotentDer D →
    ∀ S : ℕ → Submodule ℂ A, IsGradedSubalgebra D S →
      ∃ B : Subalgebra ℂ A, (∀ b ∈ B, D b ∈ B) ∧ ∀ i, grOf D B i = S i := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Refutes the literal universal lifting statement in OMA.S_mo_124897.main via C[X^2] in C[X].
- **Proof Technique Summary**: Elementary degree-2 to degree-1 derivation obstruction D^2(X^2) = 2 != 0 (201 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-124897.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_124897.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
