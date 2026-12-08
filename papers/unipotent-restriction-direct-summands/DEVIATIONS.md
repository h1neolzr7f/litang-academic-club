# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-443843`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/443843](https://mathoverflow.net/questions/443843) (MathOverflow negative answer noted in comments (Qixian Zhao); complete formal disproof)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_443843.lean`](lean/OMAStatements/S_mo_443843.lean)
- **Statement Author**: `@Aryan-Poonacha` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_443843.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main)` (`disproof`)
- **Proof SHA-256**: `1311ae6999cb606e22326a145b8df259da1d4868016e076a9ab07eac19993123`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_443843.lean`)

```lean
theorem main : ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g],
    LieAlgebra.radical ℂ g = ⊥ → ∀ n : LieSubalgebra ℂ g, Maximal Unipotent n →
    ∀ (N : Type) [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
      (ρ : n →ₗ⁅ℂ⁆ Module.End ℂ N), (∀ x, IsNilpotent (ρ x)) →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : FiniteDimensional ℂ M)
      (σ : g →ₗ⁅ℂ⁆ Module.End ℂ M) (j : N →ₗ[ℂ] M) (p : M →ₗ[ℂ] N),
      p.comp j = LinearMap.id ∧ ∀ x : n,
        (σ (x : g)).comp j = j.comp (ρ x) ∧ p.comp (σ (x : g)) = (ρ x).comp p := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #443843.
- **Proof Technique Summary**: Constructs 3D module N = C[x,y]/(x,y)^2 over maximal unipotent subalgebra of sl_2(C) x sl_2(C) and proves non-retractability (996 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-443843.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_443843.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
