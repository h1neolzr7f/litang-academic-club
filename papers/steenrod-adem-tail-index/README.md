# Last Index of Length-Preserving Terms in the Mod-Two Adem Expansion

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/steenrod-adem-tail-index/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/steenrod-adem-tail-index/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770151.svg)](https://doi.org/10.5281/zenodo.24770151)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 497814](https://mathoverflow.net/questions/497814) (formalized in Lean 4 as `OMA.S_mo_497814.main` in `lefttosolve2/open-math-agents`; proof submitted as [PR #185735](https://github.com/lefttosolve2/open-math-agents/pull/185735))

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_497814.lean`](lean/OMAStatements/S_mo_497814.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (n : ℕ) (I : List ℕ) (support : Finset (List ℕ)),
    I ≠ [] → Admissible I → (∀ J ∈ support, Admissible J) →
    Sq n * sqWord I - (∑ J ∈ support, sqWord J) ∈ ademIdeal →
    ∀ J ∈ support, J.length = I.length →
      I.getLast?.getD 0 ≤ J.getLast?.getD 0 := by
  sorry
```

## Main Result

In the mod-$2$ Steenrod algebra $\mathcal{A}_2$, let $I = (i_1, \dots, i_k)$ be any nonempty admissible sequence ($k \ge 1$, $i_r \ge 2 i_{r+1}$, $i_k > 0$) and let $n \ge 0$. For any admissible basis expansion

$$\mathrm{Sq}^n \mathrm{Sq}^I \equiv \sum_{J \in S} \mathrm{Sq}^J \pmod{\mathcal{I}_{\mathrm{Adem}}},$$

every length-preserving term $J = (j_1, \dots, j_k) \in S$ with $|J| = |I| = k$ satisfies

$$j_k \ge i_k.$$

- **Part A (Constructive Adem Reduction):** Introduces a tail-excess invariant (`AllGood` for length-$k$ words; `AlmostGood` with at most one exceptional index for length-$(k+1)$ words) and linear termination weight $\operatorname{wt}(w) = \sum_r (r+1) w_r$. Every single Adem rewrite step preserves `GoodWord` (`goodWord_stepWord`) and strictly decreases weight (`weight_stepWord_lt`), producing an admissible support $S^*$ in which every length-$k$ term satisfies $j_k \ge i_k$.
- **Part B (Self-Contained Serre–Cartan Independence):** Formalizes from scratch the polynomial representation $\mathcal{A}_2 \to \operatorname{End}_{\mathbb{F}_2}(\mathbb{F}_2[t_1,\dots,t_m])$ (`totalSq`, `sqOp`), proves all Adem relations via the Bullett–Macdonald generating-function identity (`bullett_macdonald_poly`, `sqOp_adem_relation`), and establishes linear independence of admissible monomials modulo `ademIdeal` via target-exponent unitriangularity (`coeff_sqWordOp_targetExp`, `admissible_linear_independent`), forcing $S = S^*$.
- **Kernel Hygiene:** 1,807 lines, 66 theorems/lemmas, 13 definitions, zero `sorry`, zero `axiom`, zero `native_decide`; axioms strictly within `[propext, Classical.choice, Quot.sound]` (`reports/lean_check_verdict.json`).

## Independent Reproduction (< 0.1 second)

```bash
# 1. Independently verify Lean hygiene, all 314 non-admissible Adem expansions (deg <= 16),
#    45 Bullett-Macdonald identities, and Serre-Cartan unitriangularity (Python 3 stdlib only)
python3 scripts/01_verify_independent.py lean/mo-497814.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_497814
lake env lean mo-497814.lean
```


## Scope & Methodology Disclosure

- **Statement Fidelity**: Exact match to MathOverflow #497814 for all n >= 0 and nonempty admissible sequences I in the mod-2 Steenrod algebra.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_497814.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-497814.lean`, `lean/OMAStatements/S_mo_497814.lean` | Self-contained Lean 4.33.1 proof & statement |
| `scripts/01_verify_independent.py` | Independent stdlib-only Python verifier (< 0.1s) |
| `scripts/02_audit_prior_art.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Machine-stamped Lean verdict, independent verification, prior-art, & review reports |
| `DEVIATIONS.md` | Statement fidelity, scope, and methodology audit |
| `.github/workflows/lean-verify.yml` | Public GitHub Actions Lean 4.33.1 kernel + Python CI |
