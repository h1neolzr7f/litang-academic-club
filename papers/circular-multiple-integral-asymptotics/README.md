# Joint Asymptotics of an Alternating Circular Multiple Integral: A Formally Verified Lean 4 Proof

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/circular-multiple-integral-asymptotics/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/circular-multiple-integral-asymptotics/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24771324.svg)](https://doi.org/10.5281/zenodo.24771324)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 173212](https://mathoverflow.net/questions/173212) (posed by Sudharsan Rajendiran; statement formalized in Lean 4 by `@AndrewG179` as `OMA.S_mo_173212.main`; proof PR #185711)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_173212.lean`](lean/OMAStatements/S_mo_173212.lean) (third-party frozen statement by `Sudharsan Rajendiran`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ m : ℕ, 4 ≤ m → Even m → ∀ t : Fin m → ℝ, (∀ i, 0 < t i) →
      Tendsto (fun p : ℝ × ℝ => (p.2 + 1) ^ (m / 2) * f m p.1 p.2 t)
        (𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))) (𝓝 (C t)) := by
  sorry
```

## Main Result

For every even integer $m = 2r \ge 4$ and positive integration limits $t = (t_0, \dots, t_{m-1}) \in (0, \infty)^m$, define the alternating circular multiple integral

$$f_m(a, b; t) = \int_0^{t_0} \cdots \int_0^{t_{m-1}} \prod_{j=0}^{m-1} \bigl|x_j - x_{(j-1)\bmod m}\bigr|^{e_j}\,dx, \qquad e_j = \begin{cases} a & (j\text{ even}), \\ b & (j\text{ odd}). \end{cases}$$

We prove formally in Lean 4 (`OMA.solution`) that as $(a, b) \to (0, -1)$ jointly within the half-plane $b > -1$:

$$\lim_{\substack{(a, b) \to (0, -1) \\ b > -1}} (b + 1)^{m/2} f_m(a, b; t) = C(t) := \prod_{k=0}^{r-1} \bigl(t_{2k+1} + t_{2k} - |t_{2k+1} - t_{2k}|\bigr) = 2^r \prod_{k=0}^{r-1} \min(t_{2k}, t_{2k+1}).$$

- **Pair-Measure Absorption (`Mo173212Proof.pairMeasEquiv`, `pairMeasure_univ`):** Setting $\varepsilon = b + 1 > 0$, the rescaled singular $b$-factors form a product of $r$ finite pair measures $\mu_k$ on $[0, t_{2k}] \times [0, t_{2k+1}]$ with exact total mass $\mathrm{pairMass}(A, B, \varepsilon) = (A^{\varepsilon+1} + B^{\varepsilon+1} - |B - A|^{\varepsilon+1})/(\varepsilon + 1) \to 2\min(A, B)$.
- **$\varepsilon$-Uniform Marginal Domination (`pairMeasure_fst_le`, `pairMeasure_snd_le`):** Exact 1D slice integration bounds every slice by $2L$ uniformly for $\varepsilon \in (0, 1]$ ($L = \max(1, \max_i t_i)$), dominating both 1D marginals of $\mu_k$ by $2L \cdot \mathrm{Leb}$.
- **Product-Deviation Decoupling & Uniform Quantitative Bound (`abs_prod_sub_one_le`, `main_two_mul`):** The elementary inequality $|\prod_{k=0}^{r-1} u_k - 1| \le \sum_{k=0}^{r-1} |u_k^r - 1|$ together with $k \neq (k-1)\bmod r$ ($r \ge 2$) yields the explicit $\varepsilon$-uniform non-asymptotic bound $|(b+1)^r f_{2r}(a,b;t) - \prod_k \mathrm{pairMass}(t_{2k}, t_{2k+1}, b+1)| \le r \cdot 2^{r+1} L^{2r-1}\,\mathrm{err}_1(L, ra)$ for all $-1 < b \le 0$ and $|ra| \le 1/2$, establishing integrability and closing the joint limit by a 2D filter squeeze.
- **Kernel Hygiene:** 1,109 lines (65,273 bytes), 30 lemmas/theorems, 7 definitions, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `decide` (`reports/verification_report.json`).

## Independent Reproduction (< 1 second)

```bash
# 1. Run static Lean hygiene audit + independent Python Galerkin operator-trace verification (~0.6s)
python3 scripts/01_verify_artifact.py lean/mo-173212.lean reports/verification_report.json

# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex

```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_173212
lake env lean mo-173212.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to MathOverflow #173212 for even m >= 4 as (a,b) -> (0,-1).
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_173212.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-173212.lean`, `lean/OMAStatements/S_mo_173212.lean` | Self-contained Lean 4.33.1 proof & statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only Python Galerkin & hygiene verifier |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `reports/` | Machine-stamped independent verification, prior-art, & review reports |
