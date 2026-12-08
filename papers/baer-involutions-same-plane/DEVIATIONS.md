# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-433260`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/433260](https://mathoverflow.net/questions/433260) (Known finite projective geometry construction (Hall plane of order 9); explicit Lean 4 mechanization)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_433260.lean`](lean/OMAStatements/S_mo_433260.lean)
- **Statement Author**: `@Aryan-Poonacha` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_433260.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_433260.main` (`proof`)
- **Proof SHA-256**: `7e5985771d41e5fde6f7661ff033b0d32e2726a81953d59f4d8bf47495a93e3b`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_433260.lean`)

```lean
theorem main :
    ∃ q : ℕ, 2 ≤ q ∧
      ∃ (big : Inc (size (q^2))) (small : Inc (size q))
        (points lines : Fin (size q) → Fin (size (q^2)))
        (σ α : Equiv.Perm (Fin (size (q^2)))),
        isPlane big ∧ isPlane small ∧ Function.Injective points ∧ Function.Injective lines ∧
        (∀ l p, small l p = big (lines l) (points p)) ∧
        σ ≠ α ∧ fixes big points σ ∧ fixes big points α := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #433260.
- **Proof Technique Summary**: Explicit 91-point Hall plane of order 9 with two distinct Baer involutions fixing the same 13-point PG(2,3) subplane (664 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-433260.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_433260.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
