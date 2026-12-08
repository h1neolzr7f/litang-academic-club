# A Differentiation-Free, Dual-Kernel Verified Counterexample to the Lang–Plaut Problem with Sharpened Doubling Constants

[![Lean 4.34.1 & Python CI](https://github.com/h1neolzr7f/lang-plaut-doubling-hilbert-lean/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/h1neolzr7f/lang-plaut-doubling-hilbert-lean/actions/workflows/lean_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4.34.1-blue.svg)](https://lean-lang.org/)
[![Dual-Kernel Verified](https://img.shields.io/badge/Verified-Lean4%20%2B%20Rust%20nanoda__bin-brightgreen.svg)](reports/palomar_audit.json)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24813579.svg)](https://doi.org/10.5281/zenodo.24813579)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC%20BY%204.0-lightgrey.svg)](LICENSE)

Complete, self-contained, **dual-kernel verified** Lean 4.34.1 + Mathlib formalization answering the **Lang–Plaut (2001) open problem** negatively, together with a completely differentiation-free proof architecture, a **30.9× sharper doubling constant**, and an unconditional compact Hilbert-space obstruction.

## Main Formally Verified Results

All three headline theorems are stated directly in pure Mathlib with **zero custom definitions in the Trusted Computing Base** (`Challenge.lean`), compile with **zero `sorry`**, use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and pass **both** the Lean 4.34.1 default kernel and the independent Rust `nanoda_bin` kernel via `comparator` + `lean4export`:

| Result | Lean Declaration | Sept 2026 Preprint | This Work |
| :--- | :--- | :--- | :--- |
| **Sharp $\ell_2$ Counterexample** | `LangPlaut.Main.lang_plaut_l2_sharp` | $\le 76{,}800$ (ratio $1000$), target $\mathbb{R}^k$ | **$\le 2{,}484$** (ratio $64$, **30.9× sharper**), **any fin.-dim. real normed space $Y$** |
| **Verbatim Theorem 1** | `LangPlaut.Main.lang_plaut_l2_verbatim` | $\le 76{,}800$, target $\mathbb{R}^k$ | Certified verbatim |
| **Compact Hilbert Obstruction** | `LangPlaut.Main.lang_plaut_compact_hilbert` | General Banach (via Dvoretzky) | **Every infinite-dim. real Hilbert space $H$**, compact $K \subset H$, universal doubling **$\le 2{,}484^2 = 6{,}170{,}256$** (unconditional from Mathlib, zero Dvoretzky axioms) |

## Key Mathematical Refinements

1. **Zero Differentiation Machinery (`LangPlaut/GridEnergy.lean`, `LangPlaut/NonEmbed.lean`)**: Replaces 2D Rademacher differentiability, Lebesgue differentiation points, Fubini null-set slicing, and absolute continuity on lines with exact continuous-edge rectangle slopes (`rectU`, `rectV`) and exact finite-grid telescoping on a fine subdivision $\delta = r/M$ ($M = \lceil 20D \rceil + 1$). Crossing separation closes strictly above $1$ via explicit Lipschitz corner control ($\sqrt{2} - 0.01 - 0.4 > 1.004 > 1$).
2. **30.9× Sharper Doubling Constant (`LangPlaut/Doubling.lean`)**: Scale ratio $64$ ($r_j = 64^{-j}$), closed strips, a $6\times 6$ base cell grid of side $t/3$, and at most $69$ intermediate labels give exact squared-diameter bound $\left(\frac{2}{9} + \frac{32}{4095}\right)t^2 = \frac{314}{1365}t^2 < \frac{1}{4}t^2$ (positive slack $\frac{109}{5460}t^2$) and doubling constant **$2{,}484$**.
3. **Unconditional Compact Obstruction in Every Infinite-Dimensional Real Hilbert Space (`LangPlaut/Main.lean`)**: Combines Tychonoff compactness on closed balls, explicit Gram–Schmidt orthonormal isometric placement (distortion $1$), subset doubling transfer ($N_0 \mapsto N_0^2$), and geometric cluster assembly ($a_k = 2^{-(k+1)}$, $\eta = 1/100$, Case 2 requiring at most $6$ balls) to obtain universal compact doubling constant **$2{,}484^2 = 6{,}170{,}256$** purely from Mathlib.

> **Scope note:** Our compact theorem applies unconditionally to every infinite-dimensional real Hilbert space $H$. Extending from Hilbert spaces to arbitrary infinite-dimensional real Banach spaces additionally uses Dvoretzky's theorem, which is not yet in Mathlib and is intentionally excluded rather than postulated as an axiom.

## Repository Structure

```text
├── Challenge.lean                # Pure-Mathlib Palomar specification (0 custom TCB defs)
├── Solution.lean                 # Thin delegation to LangPlaut.Main
├── LangPlaut.lean                # Root library import
├── LangPlaut/
│   ├── LexMax.lean               # Lexicographic max, variance identity, Haar packing (208 lines)
│   ├── Doubling.lean             # Closed-strip construction & 2,484 / 76,800 doubling (768 lines)
│   ├── GridEnergy.lean           # Continuous-edge rectU/rectV slopes & telescoping (500 lines)
│   ├── NonEmbed.lean             # Differentiation-free finite-grid contradiction (1,593 lines)
│   └── Main.lean                 # Finite-dim Y reduction, Tychonoff, compact Hilbert (678 lines)
├── paper/
│   ├── main.tex                  # Preprint LaTeX source
│   ├── refs.bib                  # Primary-source bibliography
│   └── main.pdf                  # Compiled preprint PDF
├── scripts/
│   └── probe_lang_plaut.py       # Zero-dependency stdlib numerical verifier
└── reports/
    ├── palomar_audit.json        # Dual-kernel comparator + nanoda_bin certification log
    ├── python_verification.json  # Numerical cross-check report
    ├── prior_art_report.json     # Primary-source prior-art audit
    └── verification_report.json  # Combined verification manifest
```

## Reproducing the Verification

```bash
# 1. Build and check all Lean 4 modules (Lean 4.34.1 + Mathlib)
lake exe cache get
lake build LangPlaut Solution

# 2. Run independent zero-dependency Python numerical stress tests
python3 scripts/probe_lang_plaut.py
```

## Authors & Disclosure

**Litang Academic Club (理塘学术俱乐部)**: litangking (corresponding author: `dinglitangking@gmail.com`), yv bian, hanhai bei, freeman, 12gg, YAN SANG, JKLORI, zorda, and Jasm1ne. Full ORCID metadata is provided in [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json).

*AI-assistance disclosure:* Proof engineering, constant sharpening, Lean 4 formalization, and manuscript drafting were carried out with AI assistance and verified end-to-end by both the Lean 4.34.1 kernel and the independent Rust `nanoda_bin` kernel.

## For Reviewers & Automated Agents (Machine-Readable Verification)

- **Independent CI Build & Axiom Audit**: [GitHub Actions (`lean_ci.yml`)](https://github.com/h1neolzr7f/lang-plaut-doubling-hilbert-lean/actions/workflows/lean_ci.yml) rebuilds `LangPlaut` and `Solution` on clean `ubuntu-latest` against pinned [`lake-manifest.json`](lake-manifest.json) (`mathlib v4.34.1`, rev `d13f23b723b8a846827a245b89c10fc7d3f11612`), audits zero `sorry`/`native_decide`, checks `#print axioms` (`propext`, `Classical.choice`, `Quot.sound` only), and runs [`scripts/probe_lang_plaut.py`](scripts/probe_lang_plaut.py).
- **Zero-TCB Formal Statements**: [`Challenge.lean`](Challenge.lean) (3 pure-Mathlib theorems) vs. [`Solution.lean`](Solution.lean); dual-kernel audit (`Lean 4.34.1` + Rust `nanoda_bin`) recorded in [`reports/palomar_audit.json`](reports/palomar_audit.json).
- **Direct Preprint & DOI Verification (Agent-Friendly, No Browser PoW Gate)**:
  - Zenodo public JSON API: `https://zenodo.org/api/records/24813579` (Concept DOI `10.5281/zenodo.24813578`)
  - Zenodo record page: `https://zenodo.org/records/24813579`
  - GitHub Release & PDF mirror: `https://github.com/h1neolzr7f/lang-plaut-doubling-hilbert-lean/releases/tag/v1.0.0`
  - Full Club Catalog (`llms.txt`): `https://h1neolzr7f.github.io/litang-academic-club/llms.txt`
