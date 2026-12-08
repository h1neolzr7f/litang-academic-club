# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-480706`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/480706](https://mathoverflow.net/questions/480706) (Algorithmic counting equivalence (does not resolve closed form or asymptotic constant))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_480706.lean`](lean/OMAStatements/S_mo_480706.lean)
- **Statement Author**: `Marcus Buffett` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_480706.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_480706.main` (`proof`)
- **Proof SHA-256**: `6ceb2d82d88a97d3061584d0b745f6fe9af13189385e149498ac71702dcc76cc`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_480706.lean`)

```lean
theorem main : ∀ n : ℕ, Odd (n + 1) →
    letI : DecidableRel (@latticeAdj (n + 1)) := fun u v => inferInstanceAs (Decidable (_ = 1))
    Nat.card (CornerPaths n) =
      continuations latticeAdj (Fin.last n, Fin.last n) ((n + 1) ^ 2 - 1)
        (0, 0) (univ.erase (0, 0)) := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: SCOPE CAVEAT: Proves equivalence between corner-to-corner grid Hamiltonian paths and the recursive continuation count; closed-form/asymptotic constant remains open.
- **Proof Technique Summary**: Explicit Sigma-type bijection between path sets and recursive continuations (126 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-480706.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_480706.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
