# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-514640`
- **Original Source**: [MathOverflow Question 514640](https://mathoverflow.net/questions/514640) (0 answers at submission)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_514640.lean`](lean/OMAStatements/S_mo_514640.lean)
- **Statement Author**: `@joce` (third-party frozen benchmark statement in `lefttosolve2/open-math-agents`, PR #124876)
- **Target Declaration**: `OMA.S_mo_514640.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_514640.main` (`proof`)

## Formal Theorem Statement

```lean
namespace OMA.S_mo_514640

abbrev Word := Fin 4 → Fin 6

def Resolves (S : Finset Word) : Prop :=
  Function.Injective (fun x : Word => fun s : S => hammingDist x s.val)

theorem main : IsLeast {k : ℕ | ∃ S : Finset Word, S.card = k ∧ Resolves S} 10 := by
  sorry

end OMA.S_mo_514640
```

## Deviations from the Original Problem

- **Deviations**: **None — exact match.**
  - `Word := Fin 4 → Fin 6` models the $6^4 = 1{,}296$ vertices of the Hamming graph $H(4,6) = K_6^{\square 4}$.
  - `hammingDist` in Mathlib is the exact graph shortest-path distance on $H(4,6)$.
  - `IsLeast {k : ℕ | ∃ S : Finset Word, S.card = k ∧ Resolves S} 10` simultaneously establishes both the upper bound $\dim(H(4,6)) \le 10$ and the lower bound $\dim(H(4,6)) \ge 10$.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-514640.lean`) is checked independently inside the Lean 4.33.1 kernel against the frozen third-party statement `OMA.S_mo_514640.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
