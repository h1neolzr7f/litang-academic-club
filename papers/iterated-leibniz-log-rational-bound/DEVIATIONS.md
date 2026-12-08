# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-331407`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/331407](https://mathoverflow.net/questions/331407) (Calculus derivative bound formalized in Lean 4)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_331407.lean`](lean/OMAStatements/S_mo_331407.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_331407.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_331407.main` (`proof`)
- **Proof SHA-256**: `69693aa232a5042d9f0bd287970e82e4f5ce0623f4316b31ed50615568ed15da`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_331407.lean`)

```lean
theorem main : ∀ (n : ℕ) (t u : ℝ),
    2 ≤ n → 0 < t → t < 1 → 0 < u → u < 1 →
    |iteratedDeriv n (f n t) u| ≤ bound n t u := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_331407.main (explicit Leibniz-rule upper bound).
- **Proof Technique Summary**: Two-stage iterated Leibniz rule and triangle inequality (192 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-331407.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_331407.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
