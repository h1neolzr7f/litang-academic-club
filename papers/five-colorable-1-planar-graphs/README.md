# A Formally Verified Disproof of Five-Colorability for Minimum-Degree-7 1-Planar Graphs

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/five-colorable-1-planar-graphs/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/five-colorable-1-planar-graphs/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770135.svg)](https://doi.org/10.5281/zenodo.24770135)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 474314](https://mathoverflow.net/questions/474314) (statement formalized in Lean 4 by `@saphitv` as `OMA.S_mo_474314.main` in `lefttosolve2/open-math-agents`; disproof submitted as PR #185569)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_474314.lean`](lean/OMAStatements/S_mo_474314.lean) (third-party frozen statement by `@saphitv`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsOnePlanar G → (SevenConnected G ∨ G.minDegree = 7) → G.Colorable 5 := by
  sorry
```

## Main Result

We construct an explicit **$48$-vertex, $177$-edge** straight-line **$1$-planar graph** $G$ with:

$$\delta(G) = 7, \qquad \chi(G) = 6 \quad (\text{not } 5\text{-colorable}),$$

refuting the minimum-degree-$7$ five-colorability question of MathOverflow~474314 and formally disproving `OMA.S_mo_474314.main` (`OMA.disproof`).

- **Geometric Construction:** Two disjoint copies of the $24$-vertex, $84$-edge, $7$-regular augmented rhombicuboctahedron $R^+$ (Fabrici–Madaras 2007; $18$ crossed square faces each, $\kappa(R^+) = 7$, $\chi(R^+) = 4$) are nested via an affine Schlegel projection and bridged across concentric triangular faces $\{0,1,2\}$ and $\{3,4,5\}$ by $3$ uncrossed radial edges and $3$ crossing trapezoid diagonal pairs ($9$ bridge edges total).
- **Combinatorial Properties:** The bridge creates a $K_6$ clique on $\{0,1,2,3,4,5\}$ (ruling out any proper $5$-coloring by the pigeonhole principle), gives the $6$ bridge vertices degree $10$, and leaves all $42$ remaining vertices with degree $7$, so $\delta(G) = 7$. An explicit proper $6$-coloring confirms $\chi(G) = 6$.
- **Scope Honesty:** Because $\{0,1,2\}$ and $\{3,4,5\}$ are $3$-vertex cuts, our counterexample has $\kappa(G) = 3$. It completely refutes the formalized disjunction `SevenConnected G ∨ G.minDegree = 7 → G.Colorable 5` via its right disjunct (`Or.inr minDegree_eq_seven`), while leaving the stronger $7$-vertex-connected conjecture (`SevenConnected G → G.Colorable 5`) open.
- **Kernel Hygiene:** `lean/mo-474314.lean` ($1{,}422$ lines, $45{,}838$ bytes, $59$ lemmas/theorems, $25$ definitions, SHA-256 `200f9948dd6b99b6307afc837646c98e3a31466bf5a9e64baab42bbc606765a4`), zero `sorry`, zero `axiom`, zero `native_decide`; axioms strictly within `[propext, Classical.choice, Quot.sound]`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify all 8,496 vertex-edge pairs, 15,576 edge pairs (exact rational arithmetic),
#    vertex connectivity kappa(G)=3, K_6 clique, and explicit 6-coloring (Python 3 stdlib only, ~0.40s)
python3 scripts/01_verify_independent.py lean/mo-474314.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_474314
lake env lean mo-474314.lean
```


## Scope & Methodology Disclosure

- **Statement Fidelity**: Refutes the formalized disjunction (SevenConnected G \/ G.minDegree = 7 -> G.Colorable 5) via the minDegree = 7 branch using a 48-vertex, 177-edge straight-line 1-planar graph with chi(G) = 6 and kappa(G) = 3; the stronger 7-vertex-connected question remains open.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_474314.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-474314.lean`, `lean/OMAStatements/S_mo_474314.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_independent.py` | Independent stdlib-only exact-rational Python verifier (0.40s) |
| `scripts/02_audit_prior_art.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
| `DEVIATIONS.md` | Statement fidelity, scope, and methodology audit |
| `.github/workflows/lean-verify.yml` | Public GitHub Actions Lean 4.33.1 kernel + Python CI |
