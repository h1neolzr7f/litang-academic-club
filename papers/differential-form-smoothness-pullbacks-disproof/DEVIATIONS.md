# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-182129`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/182129](https://mathoverflow.net/questions/182129) (Classical arc-analytic counterexample g(x,y) = x^3/(x^2+y^2) dx)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_182129.lean`](lean/OMAStatements/S_mo_182129.lean)
- **Statement Author**: `@romechenko` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_182129.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_182129.main)` (`disproof`)
- **Proof SHA-256**: `fb78d72e299c19389b47188708e9b95a7921cd5ff40d4f5dabd0a40a1ddf8336`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_182129.lean`)

```lean
theorem main :
    ∀ (n k : ℕ), 1 ≤ k →
      ∀ (V : Set (Coord n)), IsOpen V →
        ∀ (ω : Coord n → Form n k),
          (∀ (m : ℕ), m ≤ k →
            ∀ (U : Set (Coord m)), IsOpen U →
              ∀ (f : Coord m → Coord n), ContDiffOn ℝ ⊤ f U → Set.MapsTo f U V →
                ContDiffOn ℝ ⊤
                  (fun p => (ω (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) U) →
          ContDiffOn ℝ ⊤ ω V := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_182129.main.
- **Proof Technique Summary**: Formalizes classical arc-analytic 1-form pullback smoothness vs failure of C^infty smoothness at origin (279 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-182129.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_182129.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
