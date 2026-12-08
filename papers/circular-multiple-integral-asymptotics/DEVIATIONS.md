# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-173212`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/173212](https://mathoverflow.net/questions/173212) (MathOverflow comment sketch (fedja); fully rigorous Lean 4 proof)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_173212.lean`](lean/OMAStatements/S_mo_173212.lean)
- **Statement Author**: `Sudharsan Rajendiran` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_173212.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_173212.main` (`proof`)
- **Proof SHA-256**: `6a60d7748659fb23c1c68097dff741054b649632be20166c9f207e27754a958a`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_173212.lean`)

```lean
theorem main :
    ∀ m : ℕ, 4 ≤ m → Even m → ∀ t : Fin m → ℝ, (∀ i, 0 < t i) →
      Tendsto (fun p : ℝ × ℝ => (p.2 + 1) ^ (m / 2) * f m p.1 p.2 t)
        (𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))) (𝓝 (C t)) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #173212 for even m >= 4 as (a,b) -> (0,-1).
- **Proof Technique Summary**: Controlled pairing measures and uniform non-asymptotic remainder bounds (1,109 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-173212.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_173212.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
