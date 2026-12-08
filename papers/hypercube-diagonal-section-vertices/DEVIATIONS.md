# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-415983`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/415983](https://mathoverflow.net/questions/415983) (Combinatorial polytope upper bound formalized in Lean 4)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_415983.lean`](lean/OMAStatements/S_mo_415983.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_415983.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_415983.main` (`proof`)
- **Proof SHA-256**: `9da8997963c0fe2b20276a759e72064b12317b7d0bd2b64a51b90c963d819188`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_415983.lean`)

```lean
theorem main : ∀ (n m : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ V = m → (1 : Fin n → ℝ) ∈ V →
    (Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))).encard ≤
      ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_415983.main.
- **Proof Technique Summary**: Face-lattice support counting yielding extreme-point upper bound 2 + C(n,m)(2^m - 2) (325 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-415983.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_415983.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
