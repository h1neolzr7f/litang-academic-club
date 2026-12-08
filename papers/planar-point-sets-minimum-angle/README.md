# Extremal Minimum Angles in Planar Point Sets and Regular Polygon Uniqueness: A Formally Verified Lean 4 Proof

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/planar-point-sets-minimum-angle/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/planar-point-sets-minimum-angle/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24978497.svg)](https://doi.org/10.5281/zenodo.24978497)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** Known planar theorem proved by [Jaudon & Parlier (2008)](https://archive-ouverte.unige.ch/unige:10690) (*Geombinatorics* 17(4), 157–165) and posed in [MathOverflow Question 297137](https://mathoverflow.net/questions/297137) by Joseph O'Rourke; benchmark statement formalized in Lean 4 by `@max-otc` as `OMA.S_mo_297137.main` (our formalization PR #185752). Positioned strictly as a self-contained Lean 4 formalization of a known theorem.

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_297137.lean`](lean/OMAStatements/S_mo_297137.lean) (third-party frozen statement by `@max-otc`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ n : ℕ, 3 ≤ n →
    IsGreatest
      {θ : ℝ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧ θ = smallestAngle S}
      (Real.pi / n) ∧
    ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n →
      smallestAngle S = Real.pi / n → IsRegularPolygon n S := by
  sorry
```

## Main Result

For every integer $n \ge 3$ and every finite point set $S \subset \mathbb{R}^2$ with $|S| = n$, let $\theta_{\min}(S)$ denote the smallest Euclidean angle $\angle(a,b,c)$ formed by three pairwise distinct points $a,b,c \in S$. We prove formally in Lean 4 (`OMA.solution`):

$$\max_{|S| = n} \theta_{\min}(S) = \frac{\pi}{n},$$

and $\theta_{\min}(S) = \pi/n$ holds **if and only if** $S$ is the vertex set of a regular $n$-gon.

- **Sharpness (`MO297137.exists_reg_smallestAngle`):** Sum-to-product chord factorization of unit-circle vertices gives $|\cos\angle(p_a,p_b,p_c)| = |\cos(\pi d/n)| \le \cos(\pi/n)$ for $1 \le d \le n-1$, with equality at $\angle(p_1,p_0,p_2) = \pi/n$.
- **Unified Upper Bound & Convex Position (`MO297137.vertex_wedge_bound`, `MO297137.upper_and_equality`):** A complex-plane Jarvis march constructs the counterclockwise hull cycle of length $m \in [3,n]$; sorting all $n-1$ rays at each hull vertex yields $(n-2)\theta_{\min}(S) \le \angle(v_{k-1},v_k,v_{k+1})$, and summing over all $m$ vertices gives $m(n-2)\theta_{\min}(S) \le (m-2)\pi$. This simultaneously proves $\theta_{\min}(S) \le \pi/n$ and forces $m = n$ (zero interior points) plus equiangularity $\angle = (n-2)\pi/n$ at equality.
- **Regular Polygon Rigidity (`MO297137.regular_polygon_of_hull_eq`):** Uniform $\pi/n$ wedge splitting forces $\triangle v_k v_{k+1} v_{k+2}$ to have equal base angles $\pi/n$, hence equal side lengths $\|e_{k+1}\| = \|e_k\|$ via the cross-product sine identity and constant turning angle $2\pi/n$, reconstructing the circumcenter, circumradius, and phase in closed form.
- **Kernel Hygiene:** 1,621 lines (89,381 bytes), 48 lemmas/theorems, 9 definitions, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `decide` (`reports/verification_report.json`).

## Independent Reproduction (< 1 second)

```bash
# 1. Run static Lean hygiene audit + independent Python geometric verification for n = 3..12 (~0.06s)
python3 scripts/01_verify_independent.py lean/mo-297137.lean reports/verification_report.json

# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex

```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_297137
lake env lean mo-297137.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to Q1 (planar n-point sets) of MathOverflow #297137; higher-dimensional Q2 is outside scope.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_297137.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-297137.lean`, `lean/OMAStatements/S_mo_297137.lean` | Self-contained Lean 4.33.1 proof & statement |
| `scripts/01_verify_independent.py` | Independent stdlib-only Python geometric & hygiene verifier |
| `scripts/02_audit_prior_art.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Machine-stamped independent verification, prior-art, & review reports |
