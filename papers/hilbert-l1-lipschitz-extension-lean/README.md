# Hilbert-to-$\ell_1$/$L_1$ Lipschitz Extension ($K = 9\sqrt{2},\, 18$) & Continuous $L_1(\Omega,\mu)$ Markov Cotype 2 in Lean 4

[![Lean 4.34.1 & Python CI](https://github.com/h1neolzr7f/hilbert-l1-lipschitz-extension-lean/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/h1neolzr7f/hilbert-l1-lipschitz-extension-lean/actions/workflows/lean_ci.yml)
[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1-blue.svg)](https://lean-lang.org/)
[![Dual-Kernel Verified](https://img.shields.io/badge/Dual--Kernel-Lean%204%20%2B%20nanoda__bin-brightgreen.svg)](#dual-kernel-verification)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24815209.svg)](https://doi.org/10.5281/zenodo.24815209)
[![License: CC-BY-4.0](https://img.shields.io/badge/License-CC--BY--4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

A complete, self-contained, **dual-kernel verified** Lean 4.34.1 + Mathlib proof of **Keith Ball's (1992) Hilbert-to-$\ell_1$ Lipschitz extension problem** with explicit universal constants **$K_{\mathbb{R}} = 9\sqrt{2} \approx 12.73$** and **$K_{\mathbb{C}} = 18$**, together with a reusable Mathlib-grade cut-decomposition framework (`HasCutDecomp E`) establishing sharp non-reversible **metric Markov cotype 2** for continuous Lebesgue spaces $L_1(\Omega, \mu; \mathbb{R})$ ($C^2 = 1944$) and $L_1(\Omega, \mu; \mathbb{C})$ ($C^2 = 3888$) over **arbitrary measure spaces**.

> **Series context:** Third installment of the Litang Academic Club dual-kernel verified metric-geometry series, going strictly upstream of our discrete $\ell_1$ Markov cotype 2 release ([DOI `10.5281/zenodo.24811658`](https://doi.org/10.5281/zenodo.24811658)) and our differentiation-free Lang–Plaut counterexample ([DOI `10.5281/zenodo.24813579`](https://doi.org/10.5281/zenodo.24813579)).

## Headline Original Breakthroughs

| Aspect | Mendel–Naor (2013/2014) | `openai/math` (Oct 2026) | **This Repository (Dual-Kernel Certified)** |
|---|---|---|---|
| **Ball's Hilbert $\to \ell_1$ constant** | Implicit $K < \infty$ | Black-box citation of Mendel–Naor | **Explicit $K_{\mathbb{R}} = 9\sqrt{2} \approx 12.73$, $K_{\mathbb{C}} = 18$** (two-scale $9$ between new points) |
| **Domain Hilbert space $H$** | Separable Hilbert | $\ell_2$ (via Mendel–Naor) | **Any real inner product space $H$** (even non-separable!) |
| **Target Banach spaces** | $\ell_1(\mathbb{N}, \mathbb{R})$ | $\ell_1(\mathbb{N}, \mathbb{R}/\mathbb{C})$ | $\ell_1(\iota, \mathbb{R})$, $\ell_1(\iota, \mathbb{C})$ (any $\iota$), **continuous $L_1(\Omega,\mu;\mathbb{R}/\mathbb{C})$** (any measure space) |
| **Proof architecture** | Spectral calculus + Markov type 2 | Cites Mendel–Naor + $\times 24$ comparison | **Direct Neumann excursion-martingale + exact Hilbert Dirichlet minimization + finite-dim Hahn–Banach + Tychonoff** |
| **Continuous $L_1(\Omega,\mu)$ cotype 2** | Open | Not treated | **$C^2 = 1944$ (real), $C^2 = 3888$ (complex)**, arbitrary non-reversible stationary chains |
| **Trusted Computing Base** | — | Informal preprint | **Pure Mathlib `Challenge.lean`** (0 custom defs, 0 `sorry`, Lean 4.34.1 + Rust `nanoda_bin`) |

## Five Dual-Kernel Certified Theorems (`Challenge.lean`)

Every theorem in [`Challenge.lean`](Challenge.lean) imports **only `Mathlib`** with **zero custom definitions**:

1. **`ball_extension_hilbert_to_l1_real`**: Global Lipschitz extension from any subset $S \subseteq H$ of any real inner product space $H$ into `lp (fun _ : ι => ℝ) 1` with constant **$9\sqrt{2}\,L$**.
2. **`ball_extension_hilbert_to_l1_complex`**: Global Lipschitz extension into `lp (fun _ : ι => ℂ) 1` with constant **$18\,L$**.
3. **`ball_extension_hilbert_to_Lp1_real_finite`**: Two-scale finite-to-finite extension into continuous `MeasureTheory.Lp ℝ 1 μ` for **any** measure space $(\Omega, \mu)$ ($162L^2$ anchor-to-new, $81L^2$ new-to-new).
4. **`Lp1_real_markov_cotype_two`**: Sharp non-reversible metric Markov cotype 2 of continuous `MeasureTheory.Lp ℝ 1 μ` with **$C^2 = 1944$** ($C = 18\sqrt{6}$) over any measure space.
5. **`Lp1_complex_markov_cotype_two`**: Sharp non-reversible metric Markov cotype 2 of continuous `MeasureTheory.Lp ℂ 1 μ` with **$C^2 = 3888$** ($C = 36\sqrt{3}$) over any measure space.

## Repository Layout (4,042 Lines of Lean 4)

- [`Challenge.lean`](Challenge.lean) (81 lines) — Pure-Mathlib Trusted Computing Base (5 theorems, 0 custom definitions).
- [`Solution.lean`](Solution.lean) (69 lines) — Discharges all 5 theorems from `L1Extension.Main`.
- [`L1Extension/CutCone.lean`](L1Extension/CutCone.lean) (311 lines) — Reusable `HasCutDecomp E` typeclass + instances for `lp 1`, continuous `MeasureTheory.Lp ℝ 1 μ` (any measure space), and `WithLp 1 (E₁ × E₂)`.
- [`L1Extension/Excursion.lean`](L1Extension/Excursion.lean) (975 lines) — Direct substochastic Neumann-series excursion-martingale + exact Hilbert Dirichlet minimization + finite-dimensional Hahn–Banach two-scale extension.
- [`L1Extension/LpMarkovCotype.lean`](L1Extension/LpMarkovCotype.lean) (477 lines) — Universal `HasCutDecomp` Markov cotype 2 + continuous `Lp ℝ 1 μ` (`1944`) & `Lp ℂ 1 μ` (`3888`).
- [`L1Extension/Main.lean`](L1Extension/Main.lean) (533 lines) — Tychonoff compactness on $H \times \iota \to \mathbb{R}$ (`9√2` real, `18` complex) + all 5 headline exports.
- [`L1Extension/FlatPotential.lean`](L1Extension/FlatPotential.lean), [`Comparison.lean`](L1Extension/Comparison.lean), [`Cuts.lean`](L1Extension/Cuts.lean), [`Resolvent.lean`](L1Extension/Resolvent.lean) — Self-contained foundational layers.
- [`scripts/probe_ball_extension.py`](scripts/probe_ball_extension.py) — Zero-dependency Python stdlib numerical verification suite.
- [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) — Complete preprint manuscript.
- [`reports/AUDIT.md`](reports/AUDIT.md) & [`reports/palomar_audit.json`](reports/palomar_audit.json) — Dual-kernel verification report.

## Dual-Kernel Verification

```text
Exporting #[..., ball_extension_hilbert_to_l1_real, ball_extension_hilbert_to_l1_complex,
  ball_extension_hilbert_to_Lp1_real_finite, Lp1_real_markov_cotype_two,
  Lp1_complex_markov_cotype_two, propext, Classical.choice, Quot.sound, ...]
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

## Quick Reproduction

```bash
# 1. Run zero-dependency numerical verifier (< 3s, Python stdlib only)
python3 scripts/probe_ball_extension.py

# 2. Build & check Lean 4.34.1 + Mathlib proofs (requires >= 16 GiB RAM)
lake exe cache get
lake build L1Extension Solution
```

## Authors & Citation

Litang Academic Club (理塘学术俱乐部): litangking, yv bian, hanhai bei, freeman, 12gg, YAN SANG, JKLORI, zorda, and Jasm1ne. See [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json) for full ORCID metadata. Corresponding author: `dinglitangking@gmail.com` (`h1neolzr7f`).

> **Research lineage & prior art**: Ball's 1992 Hilbert-to-$L_1$ question was first resolved qualitatively by Assaf Naor (Sept 2026, [arXiv:2609.07564](https://arxiv.org/abs/2609.07564)), and $\ell_1$ metric Markov cotype 2 was independently proved by OpenAI Math (Oct 2026). This repository introduces our direct excursion-martingale proof ($K_\mathbb{R}\le 9\sqrt{2}$, $K_\mathbb{C}\le 18$) and continuous $L_1(\Omega,\mu)$ `HasCutDecomp` framework. For our sharpened follow-up proving exact zero-regularity optimality/uniqueness ($K_{\mathrm{flat}}=8$, unique $\varphi_2$) and tightened explicit upper bounds ($K_\mathbb{R}\le 2\sqrt{2}$, $K_\mathbb{C}\le 8\sqrt{2}/\pi$, $C^2\le 32$ / $52$), see **[sharp-ball-l1-cotype-lean v1.1.0](https://github.com/h1neolzr7f/sharp-ball-l1-cotype-lean)**.

## For Reviewers & Automated Agents (Machine-Readable Verification)

- **Independent CI Build & Axiom Audit**: [GitHub Actions (`lean_ci.yml`)](https://github.com/h1neolzr7f/hilbert-l1-lipschitz-extension-lean/actions/workflows/lean_ci.yml) rebuilds `L1Extension` and `Solution` on clean `ubuntu-latest` against pinned [`lake-manifest.json`](lake-manifest.json) (`mathlib v4.34.1`, rev `d13f23b723b8a846827a245b89c10fc7d3f11612`), audits zero `sorry`/`native_decide`, checks `#print axioms` (`propext`, `Classical.choice`, `Quot.sound` only), and runs [`scripts/probe_ball_extension.py`](scripts/probe_ball_extension.py).
- **Zero-TCB Formal Statements**: [`Challenge.lean`](Challenge.lean) (5 pure-Mathlib theorems) vs. [`Solution.lean`](Solution.lean); dual-kernel audit (`Lean 4.34.1` + Rust `nanoda_bin`) recorded in [`reports/AUDIT.md`](reports/AUDIT.md).
- **Direct Preprint & DOI Verification (Agent-Friendly, No Browser PoW Gate)**:
  - Zenodo public JSON API: `https://zenodo.org/api/records/24815209` (Concept DOI `10.5281/zenodo.24815208`)
  - Zenodo record page: `https://zenodo.org/records/24815209`
  - GitHub Release & PDF mirror: `https://github.com/h1neolzr7f/hilbert-l1-lipschitz-extension-lean/releases/tag/v1.0.0`
  - Full Club Catalog (`llms.txt`): `https://h1neolzr7f.github.io/litang-academic-club/llms.txt`
