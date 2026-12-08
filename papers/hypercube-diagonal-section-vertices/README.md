# A Formally Verified Vertex Upper Bound for Diagonal Sections of the Hypercube

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/hypercube-diagonal-section-vertices/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/hypercube-diagonal-section-vertices/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772868.svg)](https://doi.org/10.5281/zenodo.24772868)
[![License: CC BY 4.0](https://img.shields.io/badge/Paper_License-CC_BY_4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![License: MIT](https://img.shields.io/badge/Code_License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-informational.svg)](lean/lean-toolchain)

Complete, self-contained, and machine-checked Lean 4 proof of the refined vertex upper bound for diagonal sections of the $n$-dimensional unit hypercube (MathOverflow Question 415983; formalized as `OMA.S_mo_415983.main` in `lefttosolve2/open-math-agents`):

$$|\operatorname{ext}([0,1]^n \cap V)| \;\le\; 2 + \binom{n}{m}(2^m - 2)$$

for every $n, m \in \mathbb{N}$ and every $m$-dimensional real linear subspace $V \le \mathbb{R}^n$ containing the all-ones vector $\mathbf{1} = (1, \dots, 1)$ (evaluated in extended cardinality `Set.encard : ℕ∞` with natural-number truncated subtraction).

## Authors

**litangking** ([0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), **yv bian** ([0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), **hanhai bei** ([0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), **freeman** ([0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), **12gg** ([0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), **YAN SANG** ([0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), **JKLORI** ([0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), and **zorda** ([0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)) — **Litang Academic Club (理塘学术俱乐部)**.

## Key Contributions

1. **Perturbation-Free Algebraic Proof (`lean/mo-415983.lean`)**: Completely bypasses generic-position perturbations and topological lower semi-continuity. For every extreme point $x \in \operatorname{ext}([0,1]^n \cap V)$:
   - `extreme_tight_kernel_trivial` proves via an explicit denominator-guarded step $\delta = \min_{i \in U} \frac{\min(x_i, 1 - x_i)}{|v_i| + 1} > 0$ that coordinate restriction of $V$ to the tight index set $T(x) = \{i : x_i \in \{0, 1\}\}$ has trivial kernel;
   - `exists_subset_card_finrank_trivial_ker` extracts a size-$m$ subset $I(x) \subseteq T(x)$ preserving trivial kernel via strong induction on $|T(x)|$ and `LinearIndependent`;
   - `card_nonconst_bool` counts non-constant Boolean signatures on $I(x)$ as $2^{|I|} \dot{-} 2$;
   - `main_proof` & `OMA.solution` construct an explicit injection from $E' = \operatorname{ext}(P) \setminus \{\mathbf{0}, \mathbf{1}\}$ into the finite dependent sigma type $\Sigma_{|I|=m} \{b : I \to \mathrm{Bool} \text{ non-constant}\}$ (using $\mathbf{1} \in V$ to rule out the all-ones signature and $x - y \in V$ for injectivity).
2. **Low-Dimensional Sharpness**: Proves the universal parallelogram law ($|\operatorname{ext}(P)| = 4$ for every $2$-dimensional diagonal section, $n \ge 2$) and the exact Euler ceiling ($|\operatorname{ext}(P)| \le 2n + 2$ for $m = 3$, attained for $n \in \{3, 4, 5, 6\}$).
3. **Dual Independent Verification**:
   - **Lean 4 Kernel Audit**: `325` lines (`15,226` bytes), `5` theorems/lemmas, `0` auxiliary definitions/instances, zero `sorry`/`axiom`/`native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` (`lefttosolve2/open-math-agents tools/check.sh`: `accepted`).
   - **Independent Exact-Rational Verifier (`scripts/01_verify_artifact.py`)**: Pure Python stdlib (`fractions.Fraction`) enumerating and checking `45` diagonal subspaces across all `20` dimension pairs $(n, m)$ for $2 \le n \le 6$ (`508` extreme points, `418` non-diagonal mapped) in `0.502 s`.

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to OMA.S_mo_415983.main.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_415983.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Structure

```text
.
├── lean/
│   ├── mo-415983.lean                  # 325-line kernel-verified Lean 4 proof (OMA.solution)
│   ├── OMAStatements/S_mo_415983.lean  # Upstream target statement (31 lines)
│   ├── lakefile.toml                   # Pinned Mathlib revision (0df444a360ea)
│   └── lean-toolchain                  # leanprover/lean4:v4.33.1
├── paper/
│   ├── main.tex                        # Publication-grade LaTeX preprint with TikZ figures
│   ├── refs.bib                        # Primary-source verified BibTeX references
│   └── main.pdf                        # Compiled A4 preprint PDF
├── scripts/
│   ├── 01_verify_artifact.py           # Stage 1: Independent exact-rational verifier
│   ├── 02_prior_art_audit.py           # Stage 2: Primary-source prior-art audit
│   ├── 03_review_harness.py            # Stage 3: Automated review & Zenodo readiness harness
│   └── 04_build_paper.py               # Stage 4: Tectonic build + PNG preview renderer
├── reports/
│   ├── verification_report.json        # Stage 1 exact-rational & static hygiene report
│   ├── prior_art_report.json           # Stage 2 timestamped prior-art audit
│   └── review_harness_report.json      # Stage 3 automated QA report
├── .zenodo.json                        # Zenodo deposit metadata (8 authors + ORCIDs)
├── CITATION.cff                        # CFF v1.2.0 citation metadata
├── LICENSE                             # Dual CC-BY-4.0 (paper) / MIT (code)
└── Makefile                            # One-command reproducibility (`make all`)
```

## Quick Reproduction

```bash
make verify     # Run independent exact-rational verification (pure Python 3 stdlib)
make paper      # Compile paper/main.tex via tectonic and render page previews
make audit      # Run claim-evidence, traceability, typography & Zenodo readiness harness
make all        # Run verify + paper + audit end-to-end
```

## Artifact Checksums (SHA-256)

- `lean/mo-415983.lean`: `9da8997963c0fe2b20276a759e72064b12317b7d0bd2b64a51b90c963d819188`
- `lean/OMAStatements/S_mo_415983.lean`: `10f349ff518d83d969c094cd4bfef250860606d3dbd41b8d04f16260bf3a1aed`

## Attribution

Original problem posed by **Vanessa** on [MathOverflow 415983](https://mathoverflow.net/questions/415983) (February 12, 2022), with comments by **Dr. Richard Klitzing** and **Guillaume Aubrun**; formal statement `OMA.S_mo_415983.main` from `lefttosolve2/open-math-agents`.

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_415983.lean`](lean/OMAStatements/S_mo_415983.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (n m : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ V = m → (1 : Fin n → ℝ) ∈ V →
    (Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))).encard ≤
      ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
  sorry
```
