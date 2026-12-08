# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `oeis-a205532`
- **Original Source**: [https://oeis.org/A205532](https://oeis.org/A205532) (OEIS A205532 open conjecture (posed by M. F. Hasler in 2012))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_oeis_a205532.lean`](lean/OMAStatements/S_oeis_a205532.lean)
- **Statement Author**: `@rantech-za` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_oeis_a205532.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_oeis_a205532.main` (`proof`)
- **Proof SHA-256**: `9d47ab0fab86b1cd52095c6586121c401e5b8102fcd064f6230d66e547475d44`

## Frozen Main Theorem (`lean/OMAStatements/S_oeis_a205532.lean`)

```lean
theorem main : ∀ k : ℕ, 4 ≤ k → Nat.nth IsRecord k = Nat.nth IsA102295 (k + 1) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to Hasler's shift conjecture A205532(n) = A102295(n+1) for all n > 4 (0-indexed k >= 4).
- **Proof Technique Summary**: Proves Frobenius collapse in quadratic quotient rings F_p[x]/(x^2 +- yx + 1) and classifies least quadratic nonresidues via Jacobi symbols, with finite verification up to p = 1009.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/oeis-a205532.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_oeis_a205532.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
