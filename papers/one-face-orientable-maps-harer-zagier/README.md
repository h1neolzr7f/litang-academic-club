# Exact Enumeration of One-Vertex One-Face Orientable Maps via an Iterated Chapuy Bijection: A Formally Verified Lean 4 Proof

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/one-face-orientable-maps-harer-zagier/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/one-face-orientable-maps-harer-zagier/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24771374.svg)](https://doi.org/10.5281/zenodo.24771374)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [OEIS A035319](https://oeis.org/A035319) (Harer–Zagier one-face orientable map enumeration; statement formalized in Lean 4 as `OMA.S_oeis_a035319.main` in `lefttosolve2/open-math-agents`; proof PR #184754)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_oeis_a035319.lean`](lean/OMAStatements/S_oeis_a035319.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ n : ℕ,
      mapCount n = (4 * n).factorial / (2 ^ (2 * n) * (2 * n + 1).factorial) ∧
        mapCount n = oddDoubleFact (4 * n - 1) / (2 * n + 1) := by
  sorry
```

## Main Result

For every integer $n \ge 0$, let $\mathrm{mapCount}(n)$ denote the number of rooted orientable maps of genus $n$ with one vertex, one face, and $2n$ edges—equivalently, fixed-point-free edge involutions $\alpha$ on $4n$ darts whose face permutation $\alpha \circ \rho_{4n}$ (with $\rho_{4n} = \texttt{finRotate}\,(4n)$) is a single $4n$-cycle. We prove formally in Lean 4 (`OMA.solution`):

$$\mathrm{mapCount}(n) = \frac{(4n)!}{2^{2n}(2n+1)!} = \frac{(4n-1)!!}{2n+1}.$$

- **Fixed-Point-Free Involutions & Drops (`fpfSuccEquiv`, `orbitCount_odd`, `card_drops`):** Recursive pairing proves $|\mathrm{FPFInvol}(2k)| = (2k-1)!!$ and $\operatorname{sgn}(\alpha) = (-1)^k$. On $N = 4n$ darts, every $\alpha \in \mathrm{FPFInvol}(4n)$ induces an odd face count $\operatorname{orbitCount}(\alpha\rho_{4n})$, and every unicellular map $\alpha \in \mathrm{MapInvol}(n-1)$ has exactly $|\mathrm{drops}(\alpha)| = 2n$ drops.
- **Canonical Cycle Coordinates & Block Swaps (`pos`, `blockSwap_conj`, `sameCycle_split`, `sameCycle_merge`):** Right-multiplying a full $N$-cycle $r$ by $\mathrm{cyc3}(a,b,c)$ ($\operatorname{pos}_r(a) < \operatorname{pos}_r(b) < \operatorname{pos}_r(c)$) yields a new full cycle whose coordinate is $\mathrm{blockSwap}(p_a,p_b,p_c) \circ \operatorname{pos}_r$, while simultaneously splitting one face orbit into three ($+2$ faces) or merging three orbits into one ($-2$ faces) on $s = \alpha r$.
- **Iterated Chapuy Bijection (`fwdLoop`, `bwdLoop`, `chapuyEquiv`):** Iterating forward $3$-cycle splits until $\tau$ becomes the strictly largest orbit minimum and conjugating by $q = \operatorname{pos}(r_f)$ establishes an explicit equivalence $\mathrm{MapPair}(n-1) \simeq \mathrm{NonMapFPF}(n-1)$ between unicellular maps paired with a drop and *all* non-unicellular involutions on $4n$ darts. Partitioning $\mathrm{FPFInvol}(4n)$ immediately yields $(2n+1)\,\mathrm{mapCount}(n) = (4n-1)!!$.
- **Kernel Hygiene:** 3,344 lines (163,113 bytes), 116 lemmas/theorems, 36 definitions, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide` (`reports/verification_report.json`).

## Independent Reproduction (~1 second)

```bash
# 1. Run static Lean hygiene audit + exhaustive Python bijection replay (n = 1, 2, 3) & closed-form checks (n = 0..50)
python3 scripts/01_verify_artifact.py lean/oeis-a035319.lean reports/verification_report.json

# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex

```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_oeis_a035319
lake env lean oeis-a035319.lean
```

## Scope & Methodology Disclosure

- **Statement Fidelity**: Exact match to OEIS A035319 for all genus n >= 0.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_oeis_a035319.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/oeis-a035319.lean`, `lean/OMAStatements/S_oeis_a035319.lean` | Self-contained Lean 4.33.1 proof & statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only Python bijection, enumeration & hygiene verifier |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Machine-stamped independent verification, prior-art, & review reports |
| `DEVIATIONS.md` | Statement fidelity, scope, and methodology audit |
| `.github/workflows/lean-verify.yml` | Public GitHub Actions Lean 4.33.1 kernel + Python CI |
