# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-26365`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/26365](https://mathoverflow.net/questions/26365) (Benchmark statement formalizes Projected Jacobi without PD hypothesis (MO asked Projected Gauss-Seidel))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_26365.lean`](lean/OMAStatements/S_mo_26365.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_26365.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main)` (`disproof`)
- **Proof SHA-256**: `9d68fef42300d6e94f8fbce4f9a83b89317e7c7e03c5630a12eed0348e6ac712`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_26365.lean`)

```lean
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    (∀ i, A i i ≠ 0) →
    (∀ x, convergesFrom (jacobi A b) x) →
    ∀ x, (∀ i, 0 ≤ x i) → convergesFrom (projection ∘ jacobi A b) x := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: SCOPE CAVEAT: Refutes OMA.S_mo_26365.main (Projected Jacobi without symmetry/PD assumptions) via a 3x3 nilpotent matrix; differs from the original MO Projected Gauss-Seidel context.
- **Proof Technique Summary**: 3x3 nilpotent Jacobi matrix converging in 3 steps unconstrained but diverging exponentially under orthant projection (110 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-26365.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_26365.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
