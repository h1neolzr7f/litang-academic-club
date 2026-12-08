# Formally Verified Non-Optimality of Minimal-Remainder Euclidean Division in $\mathbb{Z}[(1+\sqrt{-11})/2]$

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/euclidean-algorithm-minimal-remainder-nonoptimal/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/euclidean-algorithm-minimal-remainder-nonoptimal/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24773040.svg)](https://doi.org/10.5281/zenodo.24773040)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 143065](https://mathoverflow.net/questions/143065) (posed by Torsten Schoeneberg on 2013-09-24; formalized in Lean 4 by `@fabiengrilleau` as `OMA.S_mo_143065.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_143065.lean`](lean/OMAStatements/S_mo_143065.lean) (third-party frozen statement by `formalized by @fabiengrilleau`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    IsDomain O ∧
    (∀ z : O, 0 ≤ N z ∧ (N z = 0 ↔ z = 0)) ∧
    (∀ a b : O, b ≠ 0 → ∃ q r : O, a = q * b + r ∧ N r < N b) ∧
    Chain false A B 5 ∧ (∀ k, Chain false A B k → 5 ≤ k) ∧
    Chain true A B 6 ∧ (∀ k, Chain true A B k → k = 6) := by
  sorry
```

## Main Result

We formally prove `OMA.S_mo_143065.main` (`OMA.solution`) in Lean 4, demonstrating that greedily choosing a remainder of smallest Euclidean norm at every step does **not** always minimize the total number of Euclidean divisions:

- **Norm-Euclidean Ring:** $\mathcal{O} = \mathbb{Z}[\omega]$ with $\omega = (1+\sqrt{-11})/2$ ($\omega^2 = \omega - 3$) and field norm $N(x + y\omega) = x^2 + xy + 3y^2$. Certified to be a norm-Euclidean integral domain via an explicit sequential rounding bound $16\,N(r) \le 15\,N(b) < 16\,N(b)$ (`euclid_div`), sitting cleanly above the exact hexagonal Voronoi covering radius squared $R^2 = 9/11 < 1$.
- **Norm-Minimal Tie-Independent Counterexample:** For $A = -3 + 4\omega$ ($N(A) = 45$) and $B = -5 + 2\omega$ ($N(B) = 27$):
  - There exists a **5-step** arbitrary Euclidean division chain (`chain_false_5`: remainders $-4-\omega, 2-2\omega, \omega, -1, 0$), and **no** division chain reaches $0$ in fewer than $5$ steps (`noShort4` + `noShortChain_sound`).
  - **Every** greedy minimal-remainder division chain---allowing arbitrary tie-breaking among equal-norm remainders---takes **exactly 6 steps** (`exactGreedy6` + `exactGreedy_exists` + `exactGreedy_unique`), splitting at Step 3 into two negative-conjugate norm-5 remainders ($-1-\omega$ and $2-\omega$).
- **Landscape Sharpness:** An independent symmetry-reduced scan of all $515$ pairs with $0 < N(b) < N(a) \le 45$ confirms that $(A, B)$ with norms $(45, 27)$ is the **unique** norm-minimal strict (tie-independent) counterexample in $\mathbb{Z}[(1+\sqrt{-11})/2]$.
- **Kernel Hygiene:** `lean/mo-143065.lean` ($361$ lines, $15{,}506$ bytes, $26$ theorems/lemmas, $11$ definitions, $0$ instances; SHA-256 `bf836ac00360c00efbc9da4842c161ebb573ab28c98939b44aeaac84cfeb7ab0`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, Voronoi covering radius (R^2 = 9/11),
#    Lean's 15/16 division bound (13,520 pairs), all 28 arbitrary chains,
#    both 6-step greedy chains, and the 515-pair norm-minimality scan (~0.18s)
python3 scripts/01_verify_artifact.py lean/mo-143065.lean lean/OMAStatements/S_mo_143065.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_143065
lake env lean mo-143065.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to OMA.S_mo_143065.main (fixed witness pair A = -3+4w, B = -5+2w); broader Motzkin question noted in Scope.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_143065.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-143065.lean`, `lean/OMAStatements/S_mo_143065.lean` | Self-contained Lean 4.33.1 proof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only exact-arithmetic Python verifier (0.18s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
