# Marginals and Strict Ordering Do Not Determine the Difference Law of Hypoexponential Variables: A Formally Verified Lean 4 Disproof

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/hypoexponential-difference-law-disproof/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/hypoexponential-difference-law-disproof/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24773559.svg)](https://doi.org/10.5281/zenodo.24773559)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 261580](https://mathoverflow.net/questions/261580) (posed by Muriel on 2017-02-07, with coupling remarks by Mateusz Kwaśnicki; formalized in Lean 4 by `@AndrewG179` as `OMA.S_mo_261580.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_261580.lean`](lean/OMAStatements/S_mo_261580.lean) (third-party frozen statement by `@AndrewG179`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (a b : List ℝ), 0 < b.length → b.length < a.length →
    (∀ r ∈ a, 0 < r) → (∀ r ∈ b, 0 < r) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y X' Y' : Ω → ℝ),
    Measurable X → Measurable Y → Measurable X' → Measurable Y' →
    μ.map X = hypoexp a → μ.map Y = hypoexp b →
    μ.map X' = hypoexp a → μ.map Y' = hypoexp b →
    (∀ ω, Y ω < X ω) → (∀ ω, Y' ω < X' ω) →
    μ.map (fun ω => X ω - Y ω) = μ.map (fun ω => X' ω - Y' ω) := by sorry
```

## Main Result (`OMA.disproof`)

We formally **disprove** `OMA.S_mo_261580.main` (`OMA.disproof`) in Lean 4, proving that fixed hypoexponential marginals together with an everywhere-strict pointwise ordering $Y(\omega) < X(\omega)$ do **not** uniquely determine the law of the difference $X - Y$:

- **Minimal Parameter Instantiation:** Rate lists $a = [1, 1]$ ($\operatorname{Erlang}(2, 1)$) and $b = [1]$ ($\operatorname{Exp}(1)$) on the product probability space $(\mathbb{R} \times \mathbb{R},\; \operatorname{Exp}(1) \otimes \operatorname{Exp}(1))$, with the strictly positive almost-everywhere identity clamp $\operatorname{pos}(x) = x$ if $x > 0$ else $1$ ensuring strict ordering at **every** point $(p_1, p_2) \in \mathbb{R}^2$.
- **Coupling 1 (Independent-Increment Coupling):** $X(p_1, p_2) = \operatorname{pos}(p_1) + \operatorname{pos}(p_2)$, $Y(p_1, p_2) = \operatorname{pos}(p_1)$, yielding $D_1 = X - Y \sim \operatorname{Exp}(1)$ with $F_{D_1}(1) = 1 - e^{-1} \approx 0.632121$ and $\operatorname{Var}(D_1) = 1$.
- **Coupling 2 (Comonotonic Quantile Coupling):** $X' = X$, $Y' = f(X')$ via the exact survival-matching transport $f(x) = x - \ln(1 + x)$ (`map_f_hypoexp_two`), yielding $D_2 = X' - Y' = \ln(1 + X')$ with closed-form CDF $F_{D_2}(t) = 1 - e^{t + 1 - e^t}$, $F_{D_2}(1) = 1 - e^{2-e} \approx 0.512411$, golden-ratio mode $2\ln\varphi \approx 0.962424$, unique CDF crossing $t_c \approx 1.256431$ ($e^{t_c} = 2t_c + 1$), Kolmogorov–Smirnov distance $d_{\mathrm{KS}} \approx 0.255962$, strict convex-order domination $D_2 \preceq_{\mathrm{cx}} D_1$, and $\operatorname{Var}(D_2) \approx 0.192695$ (a **5.19× variance reduction** despite equal mean $\mathbb{E}[D_1] = \mathbb{E}[D_2] = 1$).
- **Exact Separation & Continuum:** Evaluating both laws on $(-\infty, 1]$ reduces equality to $e^{-1} = e^{2-e} \implies e = 3$, contradicting Mathlib's `Real.exp_one_lt_d9`. Convex mixtures $\pi_\theta = (1-\theta)\pi_1 + \theta\pi_2$ ($\theta \in [0,1]$) further yield an uncountable continuum of distinct strictly ordered difference laws.
- **Kernel Hygiene:** `lean/mo-261580.lean` (`304` lines, `14,137` bytes, `14` theorems/lemmas, `2` definitions, `0` instances; SHA-256 `53097be0c5a20b5a2f785e5900d8b4a6037232cd84d5861cb95c27a1af395843`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, Erlang(2,1) convolution, comonotonic pushforward,
#    exact CDF/PDF/moment/KS/convex-order invariants, mixture continuum, and 200k MC check (~0.39s)
python3 scripts/01_verify_artifact.py lean/mo-261580.lean lean/OMAStatements/S_mo_261580.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_261580
lake env lean mo-261580.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: Exact match to OMA.S_mo_261580.main; refutes uniqueness of difference law from marginals and Y < X.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_261580.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-261580.lean`, `lean/OMAStatements/S_mo_261580.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent pure-stdlib Python analytical + quadrature + Monte Carlo verifier (0.39s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / StackExchange / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
