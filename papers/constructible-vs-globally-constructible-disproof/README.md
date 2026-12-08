# Formally Verified Disproof of Global Constructibility in General Quasi-Compact Spaces (Görtz–Wedhorn Exercise 10.28(a))

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/constructible-vs-globally-constructible-disproof/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/constructible-vs-globally-constructible-disproof/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774373.svg)](https://doi.org/10.5281/zenodo.24774373)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 499696](https://mathoverflow.net/questions/499696) (posed by Yuhao Cheng on 2025-08-28 regarding Exercise 10.28(a) of Görtz and Wedhorn, *Algebraic Geometry I*; formalized in Lean 4 by `@thomasfredrickson` as `OMA.S_mo_499696.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_499696.lean`](lean/OMAStatements/S_mo_499696.lean) (third-party frozen statement by `@thomasfredrickson`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ (X : Type) [TopologicalSpace X], CompactSpace X →
      ∀ C : Set X, Constructible C ↔ GloballyConstructible C := by
  sorry
```

## Main Result

We formally **disprove** `OMA.S_mo_499696.main` (`OMA.disproof`) in Lean 4, refuting the claim of Görtz–Wedhorn Exercise 10.28(a) / Remark 10.40 that in every quasi-compact topological space $X$, locally constructible subsets coincide with globally constructible subsets:

- **Counterexample Pair:** $X = [0, 1] \subset \mathbb{R}$ (`Set.Icc (0 : ℝ) 1`) with the Euclidean topology and the open subset $C = (0, 1] = \{y \in X \mid 0 < y\}$.
- **Failure of Global Constructibility:** Because $X = [0, 1]$ is compact, Hausdorff, and connected, any retro-compact open subset $U \subseteq X$ is compact (by intersecting with $X$), hence closed, hence clopen, forcing $U \in \{\emptyset, X\}$ (`retroCompact_open_eq_empty_or_univ`). Consequently, the Boolean algebra of globally constructible subsets of $X$ collapses to $\{\emptyset, X\}$ (`globallyConstructible_eq_empty_or_univ`), excluding $C = (0, 1]$ (`not_globallyConstructible_C`).
- **Local Constructibility Witness:** Covered by the two open sets $C = (0, 1]$ and $W_1 = [0, 1)$ (`constructible_C`):
  - On $C$, $C \cap C = \mathrm{univ}_C$ is trivially globally constructible (`globallyConstructible_univ`).
  - On $W_1 \simeq_t [0, 1)$, connectedness of $W_1$ (`W1HomeoIco`) combined with non-compactness of $W_1$ forces the **only** compact open subset of $W_1$ to be $\emptyset$ (`compact_open_W1_eq_empty`). Hence every open subset of $W_1$---in particular $C \cap W_1 = (0, 1)$---is **vacuously retro-compact** in $W_1$, and therefore globally constructible in $W_1$.
- **Structural Insight:** Because $C = (0, 1]$ is itself **open** yet fails to be retro-compact in $X$, the counterexample also refutes the intuitive belief (voiced in a MathOverflow comment) that local constructibility implies retro-compactness in general quasi-compact spaces. By contrast, we establish that no finite or Noetherian counterexample can exist, and reconcile the disproof with the true positive regimes in EGA I (Prop. 0.2.3.11) and Stacks Project (Tag 054E).
- **Kernel Hygiene:** `lean/mo-499696.lean` ($124$ lines, $4{,}645$ bytes, $9$ theorems/lemmas, $4$ definitions/abbreviations, $3$ instances; SHA-256 `5df5bac1f6d997694db1f96ce1d116ffffff55c2a239acd45fd082064c073c0d`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, symbolic interval-algebra model
#    (233 opens of X, 144 opens of W1, 50 subcover obstructions, 1,103 rationals),
#    all 389 finite topologies on n <= 4 points (5,930 triples, 0 counterexamples),
#    and the Stone space S = {0} U {1/n} comparison (~0.13s)
python3 scripts/01_verify_artifact.py lean/mo-499696.lean lean/OMAStatements/S_mo_499696.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_499696
lake env lean mo-499696.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: Refutes OMA.S_mo_499696.main using (0,1] inside compact [0,1] (missing Noetherian/spectral hypothesis).
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_499696.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-499696.lean`, `lean/OMAStatements/S_mo_499696.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only Python verifier (0.13s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / MO / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
