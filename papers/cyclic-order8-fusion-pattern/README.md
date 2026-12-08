# A Formally Verified Realization of an Asymmetric Order-8 Fusion Pattern in the Finite Simple Group $\mathrm{SL}_5(\mathbb{F}_{17})$

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/cyclic-order8-fusion-pattern/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/cyclic-order8-fusion-pattern/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772427.svg)](https://doi.org/10.5281/zenodo.24772427)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 156682](https://mathoverflow.net/questions/156682) (posed by Jack Schmidt on February 4, 2014; non-simple direct-product construction noted in comments by Noam D. Elkies; formalized in Lean 4 by `@huddster2000` as `OMA.S_mo_156682.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_156682.lean`](lean/OMAStatements/S_mo_156682.lean) (third-party frozen statement by `@huddster2000`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), IsSimpleGroup G ∧
      ∃ x : G, orderOf x = 8 ∧ IsConj (x ^ 2) (x ^ 2)⁻¹ ∧
        ¬ IsConj x (x ^ 3) ∧ ¬ IsConj x (x ^ 5) ∧ ¬ IsConj x (x ^ 7) := by
  sorry
```

## Main Result

We formally prove `OMA.S_mo_156682.main` (`OMA.solution`) by exhibiting an explicit finite simple group and an explicit diagonal element of order $8$:

- **Finite simple group:** $G = \mathrm{SL}_5(\mathbb{F}_{17}) \cong \mathrm{PSL}_5(\mathbb{F}_{17})$ (center-free because $\gcd(5, 16) = 1$, i.e., $c^5 = 1 \implies c = 1$ in $\mathbb{F}_{17}$), of order
  $$|G| = 338{,}200{,}968{,}038{,}818{,}404{,}584{,}356{,}577{,}280 = 2^{19} \cdot 3^4 \cdot 5 \cdot 17^{10} \cdot 29 \cdot 307 \cdot 88{,}741.$$
  Simplicity (`IsSimpleGroup G`) is proved completely from scratch inside Lean 4 via transvection generation (`Matrix.diagonal_transvection_induction`), normal closure of $T_{1,2}(1)$ under diagonal scaling and $A_5$ even-permutation conjugation, and an explicit double-commutator identity $W = [[A', T_{0,2}(1)], T_{1,0}(1)] = T_{1,2}(1)$ after conjugating any non-scalar matrix $A \in N \setminus \{1\}$ to satisfy $A' e_0 = e_1$.
- **Order-8 witness:** $x = \operatorname{diag}(2, 2, 8, 9, 16) \in \mathrm{SL}_5(\mathbb{F}_{17})$ has $\det(x) = 1$ and $\operatorname{ord}(x) = 8$.
- **Exact $C_8$ fusion pattern:**
  - The even permutation matrix $p = P_{(0\,2)(1\,3)} \in \mathrm{SL}_5(\mathbb{F}_{17})$ conjugates $x^2 = \operatorname{diag}(4, 4, 13, 13, 1)$ to $x^6 = (x^2)^{-1} = \operatorname{diag}(13, 13, 4, 4, 1)$.
  - The matrix traces of the four odd powers are pairwise distinct in $\mathbb{F}_{17}$:
    $$\operatorname{tr}(x) = 3,\quad \operatorname{tr}(x^3) = 15,\quad \operatorname{tr}(x^5) = 12,\quad \operatorname{tr}(x^7) = 0 \pmod{17},$$
    certifying $x \not\sim x^3, x^5, x^7$ and yielding the exact $7$-class fusion partition $\{1\}, \{x^4\}, \{x^2, x^6\}, \{x\}, \{x^3\}, \{x^5\}, \{x^7\}$ with $|\mathrm{Aut}_G(\langle x^2 \rangle)| = 2$ and $|\mathrm{Aut}_G(\langle x \rangle)| = 1$.
- **Diagonal minimality over $\mathbb{F}_{17}$:** Exhaustive enumeration over all $8$th-root diagonal multisets in $\mathrm{SL}_n(\mathbb{F}_{17})$ ($n \in \{2, 3, 4, 5\}$) yields $0$ witnesses for $n=2, 3$, $4$ witnesses in $\mathrm{SL}_4(\mathbb{F}_{17})$ that all collapse in $\mathrm{PSL}_4(\mathbb{F}_{17})$ via $(-I_4)x^7 \sim x$, and $12$ surviving witnesses in $\mathrm{SL}_5(\mathbb{F}_{17}) = \mathrm{PSL}_5(\mathbb{F}_{17})$.
- **Kernel Hygiene:** `lean/mo-156682.lean` ($706$ lines, $31{,}981$ bytes, $22$ theorems/lemmas, $6$ definitions/abbrevs, $1$ instance; SHA-256 `845638894df0bc02d8e72cee22c092a53a6ba8f127717ef60c81e2b85cc137b0`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 0.1 second)

```bash
# 1. Independently verify Lean hygiene, SL_5(F_17) order & trivial center, C_8 fusion partition,
#    all 320 diagPair + 320 A_5 transvection + 64 double-commutator identities, and n=2..5 minimality (~0.09s)
python3 scripts/01_verify_artifact.py lean/mo-156682.lean lean/OMAStatements/S_mo_156682.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_156682
lake env lean mo-156682.lean
```

## Scope & Methodology Disclosure

- **Statement Fidelity**: Exact match to MathOverflow #156682 for finite simple groups.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_156682.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-156682.lean`, `lean/OMAStatements/S_mo_156682.lean` | Self-contained Lean 4.33.1 proof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only exact $\mathbb{F}_{17}$ matrix verifier (0.09s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
| `DEVIATIONS.md` | Statement fidelity, scope, and methodology audit |
| `.github/workflows/lean-verify.yml` | Public GitHub Actions Lean 4.33.1 kernel + Python CI |
