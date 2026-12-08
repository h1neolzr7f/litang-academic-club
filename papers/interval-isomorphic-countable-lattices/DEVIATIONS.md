# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-339700`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/339700](https://mathoverflow.net/questions/339700) (MathOverflow answered; complete Zorn-free Lean 4 mechanization)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_339700.lean`](lean/OMAStatements/S_mo_339700.lean)
- **Statement Author**: `Sudharsan Rajendiran` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_339700.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_339700.main` (`proof`)
- **Proof SHA-256**: `4f76657b00e4291bc65c69910fb7d48e6f396a27c97df3ae5aeb96c0597e0186`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_339700.lean`)

```lean
theorem main :
    ∃ F : Set ℕ → Lattice ℕ,
      (∀ s, @IntervalIsomorphic ℕ (F s)) ∧
      ∀ s t, s ≠ t →
        IsEmpty (@OrderIso ℕ ℕ (F s).toLE (F t).toLE) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #339700, proving the stronger bounded distributive lattice version.
- **Proof Technique Summary**: Diamond-spectrum encoding with Cantor-paired infinite-multiplicity products and elementary prime-filter Priestley duality (1,532 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-339700.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_339700.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
