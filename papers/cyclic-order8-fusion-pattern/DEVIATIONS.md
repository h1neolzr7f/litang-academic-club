# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-156682`
- **Original Source**: [https://mathoverflow.net/questions/156682](https://mathoverflow.net/questions/156682) (MathOverflow unanswered for 12 years (0 answers, 7 upvotes; posed by Jack Schmidt in 2014))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_156682.lean`](lean/OMAStatements/S_mo_156682.lean)
- **Statement Author**: `@huddster2000` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_156682.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_156682.main` (`proof`)
- **Proof SHA-256**: `845638894df0bc02d8e72cee22c092a53a6ba8f127717ef60c81e2b85cc137b0`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_156682.lean`)

```lean
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), IsSimpleGroup G ∧
      ∃ x : G, orderOf x = 8 ∧ IsConj (x ^ 2) (x ^ 2)⁻¹ ∧
        ¬ IsConj x (x ^ 3) ∧ ¬ IsConj x (x ^ 5) ∧ ¬ IsConj x (x ^ 7) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #156682 for finite simple groups.
- **Proof Technique Summary**: Proves simplicity of SL_5(F_17) = PSL_5(F_17) from scratch and exhibits diagonal order-8 element diag(2,2,8,9,16) realizing the asymmetric 7-class fusion pattern.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-156682.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_156682.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
