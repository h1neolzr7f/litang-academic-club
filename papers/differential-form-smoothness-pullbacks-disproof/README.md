# Formally Verified Counterexample to Detecting Real-Analyticity of Differential Forms by Low-Dimensional Pullbacks

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/differential-form-smoothness-pullbacks-disproof/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/differential-form-smoothness-pullbacks-disproof/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24773567.svg)](https://doi.org/10.5281/zenodo.24773567)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)
[![Verdict](https://img.shields.io/badge/OMA-Disproof-crimson.svg)](lean/mo-182129.lean)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 182129](https://mathoverflow.net/questions/182129) (posed by Ulrich Bunke on 2014-09-30; formalized in Lean 4 by `@romechenko` as `OMA.S_mo_182129.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_182129.lean`](lean/OMAStatements/S_mo_182129.lean) (third-party frozen statement by `@romechenko`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ (n k : ℕ), 1 ≤ k →
      ∀ (V : Set (Coord n)), IsOpen V →
        ∀ (ω : Coord n → Form n k),
          (∀ (m : ℕ), m ≤ k →
            ∀ (U : Set (Coord m)), IsOpen U →
              ∀ (f : Coord m → Coord n), ContDiffOn ℝ ⊤ f U → Set.MapsTo f U V →
                ContDiffOn ℝ ⊤
                  (fun p => (ω (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) U) →
          ContDiffOn ℝ ⊤ ω V := by
  sorry
```

## Main Result (`OMA.disproof`)

We formally **disprove** `OMA.S_mo_182129.main` (`OMA.disproof : ¬ (type_of% @OMA.S_mo_182129.main)`) in Lean 4, proving that real-analyticity of a differential $k$-form on an open subset of $\mathbb{R}^n$ is **not** detected by the real-analyticity of its pullbacks along real-analytic maps from coordinate spaces of dimension $m \le k$:

- **Counterexample $1$-Form on $\mathbb{R}^2$ ($n = 2, k = 1$):** Let $g(x, y) = \frac{x^3}{x^2 + y^2}$ (with $g(0, 0) = 0$) and $\omega(x, y) = g(x, y)\,dx$ (`omegaForm`). Although $g$ is continuous and globally Lipschitz on $\mathbb{R}^2$ with exact optimal constant $L = \frac{3\sqrt{3}}{4}$ ($L^2 = \frac{27}{16}$), it is **not Fréchet differentiable at $(0, 0)$**.
- **Real-Analytic Pullbacks for All $m \le 1$ (`pullback_analytic`):**
  - For $m = 0$, every alternating $1$-form on $\mathbb{R}^0$ vanishes identically, hence $f^*\omega \equiv 0$ is trivially real-analytic.
  - For $m = 1$, every real-analytic curve $\gamma(t) = (x(t), y(t))$ into $\mathbb{R}^2$ yields a real-analytic composition $g \circ \gamma$ (`analyticAt_g_comp`), certified by local valuation factorization $x(t) = (t - t_0)^a u(t)$, $y(t) = (t - t_0)^b v(t)$ with $c = \min(a, b) \ge 1$, canceling $(t - t_0)^{2c}$ to leave $(t - t_0)^{3a - 2c} u(t)^3 / w(t)$ with $w(t_0) > 0$. Consequently, $f^*\omega = (g \circ f) \cdot (\mathrm{pullbackDx} \circ D_U f)$ is `ContDiffOn ℝ ⊤` on every open $U \subset \mathbb{R}^1$.
- **Failure of Fréchet Differentiability (`not_contDiffOn_omegaForm`):** Applying the continuous linear evaluation functional `evalE0` ($\alpha \mapsto \alpha(e_0)$) to $\omega$ recovers $g$. Its directional derivatives along $e_0 = (1, 0)$, $e_1 = (0, 1)$, and $e_0 + e_1 = (1, 1)$ equal $1$, $0$, and $1/2$ respectively, contradicting linearity ($1/2 \neq 1 + 0$) of `fderiv ℝ g 0`.
- **Mathlib Formalization Diagnostic (`⊤ = ω` vs. `∞ = C^∞`):** In Mathlib 4's smoothness order `WithTop ℕ∞`, the top element `⊤` represents real-analyticity ($C^\omega$), whereas smooth ($C^\infty$) is `∞`. We explicitly exhibit a $C^\infty$ bump-train curve $\gamma_\infty$ on which $(\gamma_\infty^*\omega)''(2^{-n}) = 2^{n^2 - 1} \to +\infty$, contrasting Boman's $C^\infty$ curve-testing theorem with Kriegl--Michor's theorem for real-analytic maps.
- **Kernel Hygiene:** `lean/mo-182129.lean` (`279` lines, `12,109` bytes, `5` theorems/lemmas, `6` definitions, `2` abbreviations, `0` instances; SHA-256 `fb78d72e299c19389b47188708e9b95a7921cd5ff40d4f5dabd0a40a1ddf8336`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, scalar/form geometry (2,541 rational homogeneity
#    checks, L^2 = 27/16), 26 real-analytic pullback power series modulo t^13
#    (error <= 2.21e-16), and the C^infty bump-train blowup (~0.22s)
python3 scripts/01_verify_artifact.py lean/mo-182129.lean lean/OMAStatements/S_mo_182129.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_182129
lake env lean mo-182129.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: Exact match to OMA.S_mo_182129.main.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_182129.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-182129.lean`, `lean/OMAStatements/S_mo_182129.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only exact-arithmetic & power-series Python verifier |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
