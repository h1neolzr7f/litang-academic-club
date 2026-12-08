# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-297137`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/297137](https://mathoverflow.net/questions/297137) (Classical discrete geometry result (MO #297137 Q1; 2D case well-known))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_297137.lean`](lean/OMAStatements/S_mo_297137.lean)
- **Statement Author**: `@max-otc` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_297137.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_297137.main` (`proof`)
- **Proof SHA-256**: `7bb5279aac7636c8e23fa67582d5984581606058878858ce060a8bb09801715a`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_297137.lean`)

```lean
theorem main : ∀ n : ℕ, 3 ≤ n →
    IsGreatest
      {θ : ℝ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧ θ = smallestAngle S}
      (Real.pi / n) ∧
    ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n →
      smallestAngle S = Real.pi / n → IsRegularPolygon n S := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to Q1 (planar n-point sets) of MathOverflow #297137; higher-dimensional Q2 is outside scope.
- **Proof Technique Summary**: Complex polar-angle calculus, Jarvis-march convex hull, wedge pigeonhole inequality, and sine-law rigidity (1,621 lines, zero decide).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-297137.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_297137.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
