# An Elementary, Formally Verified Anti-Concentration Inequality for Polynomials on the Unit Sphere

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/sphere-polynomial-anticoncentration/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/sphere-polynomial-anticoncentration/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770660.svg)](https://doi.org/10.5281/zenodo.24770660)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 467022](https://mathoverflow.net/questions/467022) (posed by Sudharsan Rajendiran; formalized in Lean 4 as `OMA.S_mo_467022.main` in `lefttosolve2/open-math-agents`, proof PR #185706)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_467022.lean`](lean/OMAStatements/S_mo_467022.lean) (third-party frozen statement by `Sudharsan Rajendiran`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ n d : ℕ, 2 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ,
      ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree = d →
        variance (evalS P) (unifSphere n) = 1 →
        ∀ ε : ℝ, 0 ≤ ε →
          ((unifSphere n) {x | |evalS P x| ≤ ε}).toReal ≤ c' * ε ^ c := by
  sorry
```

## Main Result

For every $n, d \in \mathbb{N}$ with $n \ge 2$, every polynomial $P \in \mathbb{R}[x_1,\dots,x_n]$ of total degree $d$ with $\operatorname{Var}_{X \sim \sigma_{n-1}}(P(X)) = 1$ under the uniform probability measure $\sigma_{n-1}$ on the unit sphere $S^{n-1} \subset \mathbb{R}^n$, and every $\varepsilon \ge 0$, we prove:

$$\sigma_{n-1}\bigl(\{x \in S^{n-1} : |P(x)| \le \varepsilon\}\bigr) \le c'(n,d)\,\varepsilon^{c(n,d)},$$

with explicit dimension-free exponent $c(n,d) = \dfrac{1}{10\max(d,1)}$ and explicit prefactor

$$c'(n,d) = \max\!\left(1,\, \frac{2^n + 2^{n-1} \cdot 60(2d+1)(4d+1)}{\omega_n}\right), \qquad \omega_n = \operatorname{vol}\bigl(B_n(0,1)\bigr).$$

### Elementary Proof Architecture
- **Unit-Variance Peak Extraction (`exists_sphere_abs_ge_one`):** Compactness of $S^{n-1}$ and $\mathbb{E}[P^2] \ge \operatorname{Var}(P) = 1$ yield $u_0 \in S^{n-1}$ with $|P(u_0)| \ge 1$.
- **Householder Cone Alignment (`exists_involutive_isometry`, `involutive_isometry_measurePreserving`):** An involutive reflection $U(e_0) = u_0$ transfers $\sigma_{n-1}(A) = \operatorname{vol}(K_0)/\omega_n$ to the rotated cone $K \subset B_n(0,1)$.
- **Fubini Stereographic Great-Circle Slicing (`circlePoly`, `stereographic_identities`, `slice_image_measure_le`, `core_bound`):** Splitting $K$ into a polar cylinder $\{r \le \delta\}$ ($\operatorname{vol} \le 2^n \delta$) and off-axis vertical slices $y_0 = \frac{r(1-t^2)}{2t}$ pulls $P$ back to a degree-$\le 2d$ polynomial $Q(t)$ with $|Q(0)| \ge 1$, balancing $\delta \asymp \varepsilon^{1/(2d)}/\delta^4$ at $\delta = \varepsilon^{1/(10d)}$.
- **1D IVT-Separated Lagrange Interpolation (`poly_sublevel_measure_le`):** Self-contained univariate sublevel bound requiring no Chebyshev extremals or log-concavity machinery.
- **Lean 4 Hygiene:** 1,200 lines, 63,854 bytes, 13 lemmas/theorems, 1 definition, SHA-256 `c1709812a7987943b62610bf4845f7222f53604de3709eeafc18560e6bab0554`, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.

## Independent Reproduction

```bash
# 1. Run independent stdlib-only Python verifier (hygiene + exact integrals + zonal harmonics + seeded MC, ~1.6s)
python3 scripts/01_verify_independent.py lean/mo-467022.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_467022
lake env lean mo-467022.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to MathOverflow #467022 with explicit dimension-free exponent c = 1/(10 max(d,1)).
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_467022.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-467022.lean`, `lean/OMAStatements/S_mo_467022.lean` | Self-contained Lean 4.33.1 proof & upstream statement |
| `scripts/01_verify_independent.py` | Independent stdlib-only Python verifier & numerical stress-test suite |
| `scripts/02_audit_prior_art.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build, log QA, and PNG preview generator |
| `reports/` | Machine-generated verification, prior-art, and review harness reports |
