# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-261580`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/261580](https://mathoverflow.net/questions/261580) (MathOverflow answered; formal counterexample via two couplings)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_261580.lean`](lean/OMAStatements/S_mo_261580.lean)
- **Statement Author**: `@AndrewG179` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_261580.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main)` (`disproof`)
- **Proof SHA-256**: `53097be0c5a20b5a2f785e5900d8b4a6037232cd84d5861cb95c27a1af395843`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_261580.lean`)

```lean
theorem main : ∀ (a b : List ℝ), 0 < b.length → b.length < a.length →
    (∀ r ∈ a, 0 < r) → (∀ r ∈ b, 0 < r) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y X' Y' : Ω → ℝ),
    Measurable X → Measurable Y → Measurable X' → Measurable Y' →
    μ.map X = hypoexp a → μ.map Y = hypoexp b →
    μ.map X' = hypoexp a → μ.map Y' = hypoexp b →
    (∀ ω, Y ω < X ω) → (∀ ω, Y' ω < X' ω) →
    μ.map (fun ω => X ω - Y ω) = μ.map (fun ω => X' ω - Y' ω) := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_261580.main; refutes uniqueness of difference law from marginals and Y < X.
- **Proof Technique Summary**: Compares independent-increment and comonotonic quantile couplings (304 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-261580.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_261580.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
