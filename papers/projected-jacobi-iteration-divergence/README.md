# Globally Convergent Jacobi Iteration Can Diverge Under Orthant Projection: A Formally Verified Disproof

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/projected-jacobi-iteration-divergence/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/projected-jacobi-iteration-divergence/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774645.svg)](https://doi.org/10.5281/zenodo.24774645)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 26365](https://mathoverflow.net/questions/26365) (posed by `user6358` on 2010-05-29; formalized in Lean 4 as `OMA.S_mo_26365.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_26365.lean`](lean/OMAStatements/S_mo_26365.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    (∀ i, A i i ≠ 0) →
    (∀ x, convergesFrom (jacobi A b) x) →
    ∀ x, (∀ i, 0 ≤ x i) → convergesFrom (projection ∘ jacobi A b) x := by sorry
```

## Main Result

We formally disprove `OMA.S_mo_26365.main` (`OMA.disproof`) in Lean 4, demonstrating that global convergence of ordinary Jacobi iteration does **not** always transfer to coordinatewise orthant-projected Jacobi iteration:

- **Nilpotent $3 \times 3$ Counterexample:** For $A = \begin{pmatrix} 1 & -2 & 2 \\ -1 & 1 & -2 \\ 1 & 2 & 1 \end{pmatrix}$ ($\det A = 1$, $A_{ii} = 1 \neq 0$) and $b = (1, 1, 0)^{\mathsf{T}}$, the Jacobi iteration matrix $J = I - A = \begin{pmatrix} 0 & 2 & -2 \\ 1 & 0 & 2 \\ -1 & -2 & 0 \end{pmatrix}$ satisfies $J^3 = 0$ ($\rho(J) = 0$). Unconstrained Jacobi iteration hits the unique solution $y^* = A^{-1}b = (11, -2, -7)^{\mathsf{T}}$ in **at most 3 steps** from *every* starting point $x \in \mathbb{R}^3$ (`jacobi_three`, `jacobi_iter_ge_three`, `jacobi_converges`).
- **Orthant-Projected Exponential Divergence:** Under coordinatewise projection $P(z)_i = \max(z_i, 0)$ starting from $x^{(0)} = (0, 0, 0)^{\mathsf{T}}$, the third coordinate is permanently clamped to $0$ (`proj_iter_bounds`: $k \le x_0^{(k)}$, $k \le x_1^{(k)}$, $x_2^{(k)} = 0$), severing the stabilizing negative feedback channel and exposing the unstable $2 \times 2$ principal subblock $J_{\{0,1\}} = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$ ($\rho(J_{\{0,1\}}) = \sqrt{2} > 1$). The iterates diverge exponentially ($x^{(2m)} = (3(2^m - 1), 2^{m+1}-2, 0)^{\mathsf{T}}$, $x^{(2m+1)} = (2^{m+2}-3, 3\cdot 2^m - 2, 0)^{\mathsf{T}}$; `not_proj_converges`).
- **Global Divergence & Sharp Dimension Minimality ($n = 3$):** Because $(Ax - b)_0 + (Ax - b)_1 = -x_1 - 2 \le -2 < 0$ for all $x \ge 0$, $\mathrm{LCP}(-b, A)$ is strictly infeasible and $F = P \circ T$ diverges exponentially from *every* $x^{(0)} \in \mathbb{R}^3$. Conversely, for $n \in \{1, 2\}$, $\rho(J) < 1$ always implies global convergence of $F$ via the two-step contraction $\|F^2(x) - F^2(y)\|_\infty \le \rho(J)^2 \|x - y\|_\infty$.
- **Kernel Hygiene:** `lean/mo-26365.lean` ($110$ lines, $4{,}199$ bytes, $9$ theorems/lemmas, $3$ definitions; SHA-256 `9d68fef42300d6e94f8fbce4f9a83b89317e7c7e03c5630a12eed0348e6ac712`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (~1 second)

```bash
# 1. Independently verify Lean hygiene, nilpotent matrix algebra (J^3 = 0, rho(|J|) = 1 + sqrt(5)),
#    1,000 unconstrained rational orbits, 40 exact projected iterates, 1,000 nonnegative LCP/divergence
#    starts, and 500 mixed-sign 2x2 contraction trials (~1.05s)
python3 scripts/01_verify_artifact.py lean/mo-26365.lean lean/OMAStatements/S_mo_26365.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_26365
lake env lean mo-26365.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: SCOPE CAVEAT: Refutes OMA.S_mo_26365.main (Projected Jacobi without symmetry/PD assumptions) via a 3x3 nilpotent matrix; differs from the original MO Projected Gauss-Seidel context.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_26365.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade 11-page preprint PDF & LaTeX/BibTeX source |
| `lean/mo-26365.lean`, `lean/OMAStatements/S_mo_26365.lean` | Self-contained Lean 4.33.1 disproof & verbatim upstream statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only exact-arithmetic Python verifier (`fractions.Fraction`) |
| `scripts/02_prior_art_audit.py` | Primary-source Left-to-Solve / MathOverflow / Zenodo / arXiv / OpenAlex / Crossref auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo 100-point readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
