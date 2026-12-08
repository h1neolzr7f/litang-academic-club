# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-467022`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/467022](https://mathoverflow.net/questions/467022) (MathOverflow answered (Carbery-Wright / spherical Remez literature))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_467022.lean`](lean/OMAStatements/S_mo_467022.lean)
- **Statement Author**: `Sudharsan Rajendiran` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_467022.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_467022.main` (`proof`)
- **Proof SHA-256**: `c1709812a7987943b62610bf4845f7222f53604de3709eeafc18560e6bab0554`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_467022.lean`)

```lean
theorem main :
    ∀ n d : ℕ, 2 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ,
      ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree = d →
        variance (evalS P) (unifSphere n) = 1 →
        ∀ ε : ℝ, 0 ≤ ε →
          ((unifSphere n) {x | |evalS P x| ≤ ε}).toReal ≤ c' * ε ^ c := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #467022 with explicit dimension-free exponent c = 1/(10 max(d,1)).
- **Proof Technique Summary**: Householder cones, great-circle slicing, and univariate Remez-type bounds formalized in 1,200 lines.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-467022.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_467022.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
