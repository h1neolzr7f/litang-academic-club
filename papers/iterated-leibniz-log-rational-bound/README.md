# Formally Verified Explicit Two-Stage Leibniz-Rule Bound for Higher Derivatives of $(1-u)^n \ln(1-u)/(1-ut)^{n+1}$

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/iterated-leibniz-log-rational-bound/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/iterated-leibniz-log-rational-bound/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24773498.svg)](https://doi.org/10.5281/zenodo.24773498)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 331407](https://mathoverflow.net/questions/331407) (posed by `mamiladi` on 2019-05-13; formalized in Lean 4 as `OMA.S_mo_331407.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_331407.lean`](lean/OMAStatements/S_mo_331407.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (n : ℕ) (t u : ℝ),
    2 ≤ n → 0 < t → t < 1 → 0 < u → u < 1 →
    |iteratedDeriv n (f n t) u| ≤ bound n t u := by sorry
```

## Main Result

We formally prove `OMA.S_mo_331407.main` (`OMA.solution`) in Lean 4, establishing an explicit closed-form upper bound on the $n$-th derivative of
$$f(n, t, u) = \frac{(1 - u)^n \ln(1 - u)}{(1 - u t)^{n+1}}$$
for all integers $n \ge 2$ and real parameters $t, u \in (0, 1)$:
$$\bigl|\operatorname{iteratedDeriv}\;n\;(f\;n\;t)\;u\bigr| \le \sum_{i=0}^{n} \sum_{j=0}^{i} \left|\binom{n}{i}\left(\binom{i}{j}\,\operatorname{pTerm}(n,j,u)\,\operatorname{logTerm}(i-j,u)\right)\operatorname{denTerm}(n,n-i,t,u)\right|.$$

- **Proof Architecture:** Decomposes $f(n, t, \cdot)$ locally on the open neighborhood $\{v \in \mathbb{R} \mid vt < 1\}$ into $p(v) = (1-v)^n$, $g(v) = \ln(1-v)$, and $h(v) = (1-vt)^{-(n+1)}$; establishes exact inductive $k$-th derivative formulas (`iteratedDeriv_pTerm`, `iteratedDeriv_logTerm`, `iteratedDeriv_denTerm`) via `HasDerivAt` and filter-local congruence; proves `ContDiffAt ℝ n` regularity for all three factors; applies `iteratedDeriv_mul` twice to yield the exact double Leibniz sum; and concludes via two applications of `Finset.abs_sum_le_sum_abs`.
- **Analytical Insights & Bound Comparison:** We prove the exact alternating sign law $\operatorname{sgn}(T_n(i,j;t,u)) = (-1)^{j+1}$, collapse the inner $j$-sum analytically via harmonic numbers to $(p\cdot g)^{(i)}(u) = (-1)^i (n)_i (1-u)^{n-i}(\ln(1-u) + H_n - H_{n-i})$, and compare Lean's two-stage Leibniz bound against both the harmonic-collapsed single-stage bound and an optimized Cauchy integral circle bound on $|z - u| = r < 1 - u$. Across all $539$ tested grid points ($n \in \{2,\dots,12\}$, $22{,}099$ Leibniz summands), Lean's two-stage Leibniz bound strictly outperforms the optimized Cauchy circle bound on **$539/539$ points** ($3.87\times$ to $11.71\times$ median advantage).
- **Kernel Hygiene:** `lean/mo-331407.lean` ($192$ lines, $8{,}712$ bytes, $7$ theorems/lemmas, $0$ definitions, $0$ instances; SHA-256 `69693aa232a5042d9f0bd287970e82e4f5ce0623f4316b31ed50615568ed15da`), zero `sorry`, zero `axiom`, zero `native_decide`; standard axioms `{propext, Classical.choice, Quot.sound}` only.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, 60-digit Taylor-series jet derivatives,
#    Leibniz identity (max rel err 8.26e-52), harmonic inner-sum identity,
#    sign law, and 4-way bound comparison across 539 grid points (~0.94s)
python3 scripts/01_verify_artifact.py lean/mo-331407.lean lean/OMAStatements/S_mo_331407.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_331407
lake env lean mo-331407.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: Exact match to OMA.S_mo_331407.main (explicit Leibniz-rule upper bound).
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_331407.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-331407.lean`, `lean/OMAStatements/S_mo_331407.lean` | Self-contained Lean 4.33.1 proof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only 60-digit Taylor-jet Python verifier (~0.94s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
