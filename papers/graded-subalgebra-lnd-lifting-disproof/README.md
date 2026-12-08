# Formally Verified Non-Liftability of Graded Subalgebras of $\operatorname{gr}_D(A)$ for Locally Nilpotent Derivations

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/graded-subalgebra-lnd-lifting-disproof/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/graded-subalgebra-lnd-lifting-disproof/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24773488.svg)](https://doi.org/10.5281/zenodo.24773488)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 124897](https://mathoverflow.net/questions/124897) (posed by Isac Hedén on 2013-03-18; formalized in Lean 4 by `@thomasfredrickson` as `OMA.S_mo_124897.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_124897.lean`](lean/OMAStatements/S_mo_124897.lean) (third-party frozen statement by `@thomasfredrickson`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsReduced A]
    (D : Derivation ℂ A A), IsLocallyNilpotentDer D →
    ∀ S : ℕ → Submodule ℂ A, IsGradedSubalgebra D S →
      ∃ B : Subalgebra ℂ A, (∀ b ∈ B, D b ∈ B) ∧ ∀ i, grOf D B i = S i := by
  sorry
```

## Main Result (`OMA.disproof`)

We formally **disprove** `OMA.S_mo_124897.main` (`OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main)`) in Lean 4, demonstrating that not every graded subalgebra $C \subseteq \operatorname{gr}_D(A)$ of the associated graded algebra of a locally nilpotent derivation $D$ on a finitely generated reduced $\mathbb{C}$-algebra $A$ is equal to $\operatorname{gr}_D(B)$ for a $D$-invariant subalgebra $B \subseteq A$:

- **Counterexample Triple:**
  - Affine reduced $\mathbb{C}$-algebra: $A = \mathbb{C}[X]$.
  - Locally nilpotent derivation: $D = \frac{d}{dX} : \mathbb{C}[X] \to \mathbb{C}[X]$ (`derivDer`, with filtration $A_i = \ker D^{i+1} = \{f \in \mathbb{C}[X] \mid \deg f \le i\}$).
  - Graded subalgebra: the even-degree subalgebra $C = \mathbb{C}[X^2] \subseteq \operatorname{gr}_D(\mathbb{C}[X]) \cong \mathbb{C}[X]$, encoded via preimage subspaces `evenSub` ($S_i = A_i$ for even $i$, $S_i = A_{i-1}$ for odd $i$).
- **Non-Liftability Obstruction:** If $B \subseteq \mathbb{C}[X]$ were a $D$-invariant subalgebra with $\operatorname{gr}_D(B) = C$, then $X^2 \in A_2 = S_2 = (B \cap A_2) + A_1$ yields $X^2 = b + r$ with $b \in B \cap A_2$ and $r \in A_1$. By $D$-invariance and $b \in \ker D^3$, we get $D(b) \in B \cap A_1 \subseteq S_1 = A_0 = \ker D$, forcing $D^2(b) = 0$. Since $r \in A_1 = \ker D^2$ also satisfies $D^2(r) = 0$, linearity gives $2 = D^2(X^2) = D^2(b) + D^2(r) = 0$ in $\mathbb{C}[X]$, contradicting $2 \neq 0$.
- **Structural Sharpness & Scope Honesty:** This realizes Paul Levy's $\operatorname{gr}(D)$-invariance obstruction at the strictly minimal degree transition $2 \to 1$. Among all $37$ distinct additive-submonoid graded subalgebras $C_M \subseteq \operatorname{gr}_D(\mathbb{C}[X])$ generated in $\{1,\dots,8\}$, only $\{0\}$ and $\mathbb{N}$ lift while $35$ fail. We explicitly distinguish this literal formalization (`OMA.S_mo_124897.main`) from Hedén's Edit 2 refined lifting question for $\operatorname{gr}(D)$-stable ideal chains (e.g., on $\mathcal{O}(\mathrm{SL}_2)$) and also verify Hedén's Edit 3 non-uniqueness remark ($B_1 = \mathbb{C}[y]$ vs. $B_2 = \mathbb{C}[y+x]$ under $\partial/\partial y$ on $\mathbb{C}[x,y]$).
- **Kernel Hygiene:** `lean/mo-124897.lean` (`201` lines, `8,533` bytes, `8` theorems/lemmas, `2` definitions, `0` instances; SHA-256 `e198585b0a6526b97496aac4210f64350e96b0d4bac5dd59d1aff00c05ce3b51`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, Leibniz rule (6,561 pairs), filtration closure
#    (2,025 pairs), evenSub closure (3,481 pairs), obstruction grid (121 perturbations),
#    37-submonoid landscape, and Heden Edit 2/Edit 3 algebraic examples (< 1s)
python3 scripts/01_verify_artifact.py lean/mo-124897.lean lean/OMAStatements/S_mo_124897.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_124897
lake env lean mo-124897.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: Refutes the literal universal lifting statement in OMA.S_mo_124897.main via C[X^2] in C[X].
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_124897.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-124897.lean`, `lean/OMAStatements/S_mo_124897.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only exact-arithmetic Python verifier (< 1s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / MathOverflow / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
