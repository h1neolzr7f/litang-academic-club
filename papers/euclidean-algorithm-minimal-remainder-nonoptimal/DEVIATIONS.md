# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-143065`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/143065](https://mathoverflow.net/questions/143065) (Known algebraic number theory phenomenon in Z[(1+sqrt(-11))/2]; formal Lean 4 verification)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_143065.lean`](lean/OMAStatements/S_mo_143065.lean)
- **Statement Author**: `formalized by @fabiengrilleau` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_143065.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_143065.main` (`proof`)
- **Proof SHA-256**: `bf836ac00360c00efbc9da4842c161ebb573ab28c98939b44aeaac84cfeb7ab0`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_143065.lean`)

```lean
theorem main :
    IsDomain O ∧
    (∀ z : O, 0 ≤ N z ∧ (N z = 0 ↔ z = 0)) ∧
    (∀ a b : O, b ≠ 0 → ∃ q r : O, a = q * b + r ∧ N r < N b) ∧
    Chain false A B 5 ∧ (∀ k, Chain false A B k → 5 ≤ k) ∧
    Chain true A B 6 ∧ (∀ k, Chain true A B k → k = 6) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_143065.main (fixed witness pair A = -3+4w, B = -5+2w); broader Motzkin question noted in Scope.
- **Proof Technique Summary**: Proves optimal Euclidean chain length 5 while every minimal-remainder chain (including ties) has length 6 (361 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-143065.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_143065.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
