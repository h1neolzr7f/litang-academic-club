# Formally Verified Orbit Transitivity and Non-Finiteness for Laurent Polynomial Zeros Under Torus Scaling

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/laurent-torus-orbit-finiteness/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/laurent-torus-orbit-finiteness/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24773607.svg)](https://doi.org/10.5281/zenodo.24773607)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 484164](https://mathoverflow.net/questions/484164) (posed by A. Gupta on 2024-12-15; formalized in Lean 4 as `OMA.S_mo_484164.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_484164.lean`](lean/OMAStatements/S_mo_484164.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : (∀ (K : Type) [Field K] [IsAlgClosed K] (u v : Kˣ × Kˣ),
    fullOrbit u = fullOrbit v) ∧ ¬ FiniteFixedOrbits := by sorry
```

## Main Result

We formally prove `OMA.S_mo_484164.main` (`OMA.solution`) in Lean 4, resolving both natural torus-scaling orbit interpretations on the maximal ideals $\mathfrak{m}_u = \ker(\operatorname{ev}_u)$ of the bivariate Laurent polynomial ring $L(K) = K[X^{\pm 1}, Y^{\pm 1}] = \mathtt{AddMonoidAlgebra}\;K\;(\mathbb{Z} \times \mathbb{Z})$:

- **Clause I — Full Torus Transitivity (`fullOrbit_eq`):** For every algebraically closed field $K$ and all $u, v \in (K^\times)^2$, $\mathtt{fullOrbit}\;u = \mathtt{fullOrbit}\;v$ (explicit group transition witness $b = a u v^{-1}$).
- **Clause II — Refutation of Cyclic Orbit Finiteness (`not_finiteFixedOrbits`):** The finiteness claim `FiniteFixedOrbits` is **false** already in $n = 2$ variables. Instantiating $K = \mathbb{C}$, $a = (2, 3)$ (multiplicatively independent over $\mathbb{Z}$ via `two_three_indep`), $f = X - 1$, and $g = Y - 1$, the $\mathbb{Z}$-indexed basepoints $u_k = (1, 3^k)$ ($k \in \mathbb{Z}$) generate pairwise distinct maximal-ideal orbits $O_k = \operatorname{orbit}_a(u_k)$ containing $\mathfrak{m}_{u_k} \ni f$ at $m = 0$ and $\mathfrak{m}_{a^{-k}u_k} \ni g$ at $m = -k$, injecting $\mathbb{Z}$ into the set of occurring orbits.
- **Exact Classification & Generalizations:** We prove that $\{O_k : k \in \mathbb{Z}\}$ is in exact bijection with all occurring orbits for $(X - 1, Y - 1)$, establish the sharp dimension threshold ($n = 1$ finiteness vs. $n \ge 2$ failure), and construct explicit infinite rational orbit families even for irreducible non-coordinate curves ($f = g = X + Y - 1$ and $f = X + Y - 1, g = X + 2Y - 1$).
- **Kernel Hygiene:** `lean/mo-484164.lean` ($250$ lines, $10{,}200$ bytes, $11$ theorems/lemmas, $0$ auxiliary definitions, $0$ instances; SHA-256 `530bd0b9c35e2712c5d45d8108d18c3d130f823c65a037c9852fb71723bbe9dc`), standard axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 4 seconds)

```bash
# 1. Independently verify Lean hygiene, full-torus transitivity, multiplicative
#    independence (2,601 pairs), all 101 witness basepoints (5,050 orbit pairs),
#    irreducible curve generalizations (40 + 50 orbits), and n = 1 contrast
python3 scripts/01_verify_artifact.py lean/mo-484164.lean lean/OMAStatements/S_mo_484164.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_484164
lake env lean mo-484164.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to OMA.S_mo_484164.main for bivariate Laurent polynomials.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_484164.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade 11-page A4 preprint PDF & LaTeX/BibTeX source |
| `lean/mo-484164.lean`, `lean/OMAStatements/S_mo_484164.lean` | Self-contained Lean 4.33.1 proof & verbatim upstream statement |
| `scripts/01_verify_artifact.py` | Independent pure-stdlib exact-arithmetic Python verifier |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo 100-point Readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
