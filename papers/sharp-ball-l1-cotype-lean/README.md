# Exact Variational Optimality ($K = 8$, Unique $\varphi_2$) and Improved Explicit Constants for Ball's Hilbert-to-$\ell_1$ Lipschitz Extension Problem and Continuous $L_1(\Omega,\mu)$ Metric Markov Cotype Two

[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1%20%2B%20Mathlib-blue.svg)](https://lean-lang.org/)
[![Dual-Kernel Verified](https://img.shields.io/badge/Dual--Kernel-Lean%204%20%2B%20Rust%20nanoda-brightgreen.svg)](reports/AUDIT.md)
[![Lean & Python CI](https://github.com/h1neolzr7f/sharp-ball-l1-cotype-lean/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/h1neolzr7f/sharp-ball-l1-cotype-lean/actions/workflows/lean_ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24831973.svg)](https://doi.org/10.5281/zenodo.24831973)
[![v1.1.0 DOI](https://img.shields.io/badge/Zenodo%20v1.1.0-10.5281%2Fzenodo.24833486-blue.svg)](https://doi.org/10.5281/zenodo.24833486)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Standalone, pure-Mathlib Lean 4.34.1 formalization certifying **nine theorems** for Keith Ball's (1992) Hilbert-to-$\ell_1$ Lipschitz extension problem and Mendel–Naor's non-reversible $L_1(\Omega,\mu)$ metric Markov cotype 2, verified simultaneously by the **Lean 4.34.1 kernel**, the independent **Rust `nanoda_bin` kernel** (`comparator` + `lean4export`), and **GitHub Actions CI** with a pinned `lake-manifest.json` (zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

## Mathematical Positioning & Prior Art

- **Resolution of Ball's 1992 problem**: Assaf Naor first resolved Keith Ball's (1992) Hilbert-to-$L_1$ Lipschitz extension problem affirmatively in September 2026 via *de-Höldering factorization* ([arXiv:2609.07564](https://arxiv.org/abs/2609.07564), also yielding $O(\sqrt{\log n})$ vertex cut sparsifiers). In October 2026, OpenAI Math independently proved metric Markov cotype 2 for $\ell_1(\mathbb{N},\mathbb{R})$ with $C^2 = 3024$ ($C = 12\sqrt{21}$) and deduced Ball's extension corollary with an unspecified constant $K < \infty$ via Mendel–Naor (2014).
- **Our complementary contribution**: We establish an **exact zero-regularity variational characterization** (existence, matching lower bound $K \ge 8$, and pointwise uniqueness $\varphi \equiv \varphi_2$ on $[0,1]$ without continuity or measurability hypotheses) together with **explicit improved upper bounds** for global real/complex Ball extension and continuous $L_1(\Omega,\mu)$ non-reversible metric Markov cotype 2, all formally certified in Lean 4.34.1 + Rust `nanoda_bin`.

## Summary of Certified Results & Bounds

> **Terminology note**: Only the flat quartic Bregman constant $K_{\mathrm{flat}} = 8$ (with unique extremizer $\varphi_2$) has a matching lower bound and is *exact/sharp*. The global Ball extension and metric Markov cotype 2 constants below are *improved explicit upper bounds*; matching global lower bounds remain open.

| Quantity / Theorem | Naor (Sep 2026) / OpenAI (Oct 2026) | Prior ([DOI 24815209](https://doi.org/10.5281/zenodo.24815209)) | **This Work (`v1.1.0`)** | Reduction vs. OpenAI |
|---|---:|---:|---:|---:|
| Flat quartic Bregman $K_{\mathrm{flat}}$ | `108` (OpenAI) | `81` | **`8`** *(exact min & **unique** $\varphi_2$, zero regularity!)* | **13.5×** |
| Geometric-to-Cesàro $G(p)/W$ | `28` (OpenAI) | `24` | **`2`** *(within $4/3\times$ of linear lower bound $3/2$)* | **14.0×** |
| Global Ball $K_{\mathbb{R}}(H, \ell_1(\iota,\mathbb{R}))$ | $K < \infty$ (Naor / OpenAI) | $9\sqrt{2} \approx 12.73$ | **$\le 2\sqrt{2} \approx 2.8284$** *(explicit upper bound)* | **4.5×** vs. prior |
| Global Ball $K_{\mathbb{C}}(H, \ell_1(\iota,\mathbb{C}))$ | — | `18` | **$\le 8\sqrt{2}/\pi \approx 3.6013$** *(Grünbaum–Rutovitz)* | **5.0×** vs. prior |
| Multi-point two-scale $L_1(\mu;\mathbb{R})$ (anc / int)\* | — | $(162L^2,\, 81L^2)$ | **$(\frac{16}{3}L^2,\, 8L^2)$** | **30.4× / 10.1×** |
| Real $L_1(\Omega,\mu;\mathbb{R})$ Markov cotype $C^2$ ($C$) | `3024` ($54.99$, $\ell_1(\mathbb{N})$) | `1944` ($44.09$) | **`32`** ($4\sqrt{2} \approx 5.66$; with **`6×` anchor weight**) | **94.5×** in $C^2$ (**9.72×** in $C$) |
| Complex $L_1(\Omega,\mu;\mathbb{C})$ cotype $C^2$ ($C$) | `6048` ($77.77$, naive) | `3888` ($62.35$) | **`512/π² + ε`** & integer **`52`** ($7.21$) | **116.3×** in $C^2$ (**10.78×** in $C$) |

\* *Important remark on $k=1$*: For extending to a **single** new point ($k = 1$) alone, trivial nearest-neighbor selection + the triangle inequality already gives constant `2` (`< 4/√3 ≈ 2.3094`) in *every* metric space. The genuine role of $\frac{16}{3}L^2$ (`4/√3`) is as the anchor-to-new half of the **simultaneous multi-point ($k \ge 2$)** two-scale extension, where nearest-neighbor fails with infinite Lipschitz distortion across Voronoi boundaries.

## Four Mathematical Components

1. **Exact Existence, Optimality ($K = 8$), and Zero-Regularity Uniqueness of $\varphi_2$** ([`FlatPotential.lean`](SharpBallCotype/FlatPotential.lean)):
   The piecewise-quadratic S-curve $\varphi_2(r) = 2r^2$ ($r \le \frac12$), $1-2(1-r)^2$ ($r > \frac12$) achieves $K = 8$ via the exact 3-line sum-of-squares identity $8R - 4\|2a+\delta\|_{2,w}^2\|\delta\|_{2,w}^2 = 16\langle a,\delta\rangle_w^2 + (4\langle a,\delta\rangle_w + 2\|\delta\|_{2,w}^2)^2 \ge 0$. Conversely, purely finite telescoping on `Fin 2` proves both $K \ge 8$ and **pointwise uniqueness** ($\forall x \in [0,1],\, \varphi(x) = \varphi_2(x)$) for *any* function $\varphi : \mathbb{R} \to \mathbb{R}$ with $\varphi(0)=0, \varphi(1)=1$, assuming **zero** continuity, monotonicity, or measurability.
2. **Boundary-Potential Recycling in Ball's Excursion Martingale** ([`Excursion.lean`](SharpBallCotype/Excursion.lean)):
   Recycling $8\sum c_{r,a} V_{z_a}(h_r) \ge 2\sum c_{r,a}\|y_r - f(a)\|_E^2$ back into the LHS boosts the anchor weight from `1` to `3`, yielding simultaneous two-scale constants `(16/3) L²` and `8 L²` into continuous $L_1(\Omega,\mu;\mathbb{R})$ and global real extension upper bound `2√2`.
3. **Inverse-Geometric Upper-Window Averaging + Anchor Recycling** ([`Comparison.lean`](SharpBallCotype/Comparison.lean), [`LpMarkovCotype.lean`](SharpBallCotype/LpMarkovCotype.lean)):
   Averaging $D(s) \le 2D(u) + 2D(s-u)$ over $u \in \{m+1,\dots,t\}$ with inverse-geometric weights $w_u \propto q^{-u}$ at $p = 2/(t+2)$ yields $G(2/(t+2)) \le 2W_t$ (kernel-decided pure-`ℕ` check for $2 \le t \le 21$ and piecewise-convex endpoint proof for $t \ge 22$). Recycling $-8\,\mathrm{Pot}(0)$ in the resolvent telescoping sum further strengthens the real cotype bound to `6 * anchor + t * edge ≤ 32 * W` (`hasCutDecomp_markov_cotype_two_6_32`).
4. **Grünbaum–Rutovitz $M$-Gon Complex Tight Frames** ([`ComplexProjection.lean`](SharpBallCotype/ComplexProjection.lean)):
   Equispaced complex $M$-gon projections $J_M(z)_k = \operatorname{Re}(e^{-ik\pi/M} z)$ with exact Fourier synthesis $P_M(g) = \frac{2}{M}\sum_k e^{ik\pi/M} g_k$ achieve asymptotic distortion $4/\pi \approx 1.2732$ (breaking the $\sqrt{2}$ coordinate-splitting barrier), giving global complex Ball extension `≤ 8√2 / π ≈ 3.6013`, asymptotic complex $L_1$ cotype `512/π² + ε`, and explicit clean integer `C² = 52` at $M = 20$.

## Reproduction & Verification

```bash
# 1. Build and verify all 9 theorems with the pinned Lean 4.34.1 + Mathlib manifest
lake exe cache get
lake build SharpBallCotype Solution

# 2. Run independent zero-dependency Python verifier
python3 scripts/probe_sharp_ball_cotype.py
```

Full dual-kernel certification logs (`Lean 4.34.1` + Rust `nanoda_bin`), SHA-256 checksums, and transparent verification-scope notes (including Landlock sandbox status on container kernels) are archived in [`reports/`](reports/).

## Citation

See [`CITATION.cff`](CITATION.cff) and [`paper/main.tex`](paper/main.tex).

## For Reviewers & Automated Agents (Direct Machine-Readable Verification)

Because Zenodo web URLs (`doi.org` / `zenodo.org/records/...`) may present a browser proof-of-work check to automated crawlers, all verification artifacts are also exposed via direct machine-readable endpoints:

- **Independent CI Build & Axiom Audit**: [GitHub Actions (`lean_ci.yml`)](https://github.com/h1neolzr7f/sharp-ball-l1-cotype-lean/actions/workflows/lean_ci.yml) independently rebuilds `SharpBallCotype` and `Solution` on fresh `ubuntu-latest` against pinned [`lake-manifest.json`](lake-manifest.json) (`mathlib v4.34.1`, rev `d13f23b723b8a846827a245b89c10fc7d3f11612`), audits zero `sorry`/`native_decide`, prints `#print axioms` for all 9 theorems, and runs [`scripts/probe_sharp_ball_cotype.py`](scripts/probe_sharp_ball_cotype.py).
- **Zero-TCB Formal Statements & Dual-Kernel Logs**: [`Challenge.lean`](Challenge.lean) (9 pure-Mathlib theorems) vs. [`Solution.lean`](Solution.lean); full audit summary in [`reports/AUDIT.md`](reports/AUDIT.md), checksums in [`reports/verification_report.json`](reports/verification_report.json), and verbatim `comparator` + `nanoda_bin` log (`109.16s`, exit `0`) in [`reports/palomar_dual_kernel.log`](reports/palomar_dual_kernel.log).
- **Direct Preprint & DOI Endpoints (No Browser PoW Gate)**:
  - Zenodo public JSON API (`v1.1.0`): `https://zenodo.org/api/records/24833486` (Concept DOI `10.5281/zenodo.24831973`)
  - Direct PDF download (GitHub Release mirror): `https://github.com/h1neolzr7f/sharp-ball-l1-cotype-lean/releases/download/v1.1.0/sharp-ball-l1-cotype-lean-v1.1.0.pdf`
  - Full Litang Academic Club Catalog (`llms.txt`): `https://h1neolzr7f.github.io/litang-academic-club/llms.txt`
