# Distinct Baer Involutions Fixing the Same Subplane: A Formally Verified Construction via the Hall Plane of Order 9

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/baer-involutions-same-plane/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/baer-involutions-same-plane/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772468.svg)](https://doi.org/10.5281/zenodo.24772468)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 433260](https://mathoverflow.net/questions/433260) (posed by `THC` on 2022-10-26, unanswered as of audit; formalized in Lean 4 by `@Aryan-Poonacha` as `OMA.S_mo_433260.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_433260.lean`](lean/OMAStatements/S_mo_433260.lean) (third-party frozen statement by `@Aryan-Poonacha`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∃ q : ℕ, 2 ≤ q ∧
      ∃ (big : Inc (size (q^2))) (small : Inc (size q))
        (points lines : Fin (size q) → Fin (size (q^2)))
        (σ α : Equiv.Perm (Fin (size (q^2)))),
        isPlane big ∧ isPlane small ∧ Function.Injective points ∧ Function.Injective lines ∧
        (∀ l p, small l p = big (lines l) (points p)) ∧
        σ ≠ α ∧ fixes big points σ ∧ fixes big points α := by
  sorry
```

## Main Result

We formally prove `OMA.S_mo_433260.main` (`OMA.solution`) at the strictly minimal non-Desarguesian square order $q^2 = 9$ ($q = 3$):

- **Ambient plane:** The $91$-point Hall translation plane $\Pi(H_9)$ of order $9$, coordinatized by the $9$-element Hall right quasifield / Dickson–Hall nearfield $H_9 = \mathbb{F}_3 \times \mathbb{F}_3$ with $(H_9^\times, \circ) \cong Q_8$.
- **Baer subplane:** The $13$-point prime projective plane $\Pi(\mathbb{F}_3) \cong \mathrm{PG}(2, 3)$ of order $3$, embedded via $a \mapsto (a, 0)$ ($13$ secant lines of size $4$, $78$ exterior lines of size $1$).
- **Minimalist Lean 4 plane builder:** A $7$-axiom finite right-quasifield structure `QuasiField` upgraded directly from `Configuration.HasLines` to `Configuration.ProjectivePlane` via Mathlib's finite double-counting theorem `HasLines.hasPoints rfl`.
- **Distinct Baer involutions fixing $\Pi(\mathbb{F}_3)$ pointwise:** Lifting the two involutory quasifield automorphisms $\phi_0(a, b) = (a, -b)$ and $\phi_1(a, b) = (a + b, -b)$ of $H_9$ via `liftAut` yields two distinct Baer involutions $\sigma \neq \alpha$ of $\Pi(H_9)$ (separated at the slope point at infinity $(0, 1)$, where $\phi_0(0,1) = (0,2) \neq (1,2) = \phi_1(0,1)$), both fixing $\Pi(\mathbb{F}_3)$ pointwise. Moreover, $\mathrm{Aut}(\Pi(H_9))_{(\Pi(\mathbb{F}_3))} \cong \mathrm{Aut}(H_9) \cong S_3$ contains precisely three pairwise non-commuting Baer involutions (in sharp contrast to Galois uniqueness $|\mathrm{Gal}(\mathbb{F}_{q^2}/\mathbb{F}_q)| = 2$ in Desarguesian $\mathrm{PG}(2, q^2)$).
- **Kernel Hygiene:** `lean/mo-433260.lean` ($664$ lines, $25{,}834$ bytes, $16$ theorems/lemmas, $19$ definitions/structures/abbreviations, $0$ instances; SHA-256 `7e5985771d41e5fde6f7661ff033b0d32e2726a81953d59f4d8bf47495a93e3b`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, Hall nearfield H_9 axioms (729 triples),
#    Aut(H_9) ~= S_3 (5,040 perms), Pi(F_3) & Pi(H_9) incidence axioms (4,095 pairs),
#    non-Desarguesian certificate, Baer involutions (8,281 checks each), and
#    Desarguesian PG(2, q^2) uniqueness contrast for q in {2, 3, 4} (~0.68s)
python3 scripts/01_verify_artifact.py lean/mo-433260.lean lean/OMAStatements/S_mo_433260.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_433260
lake env lean mo-433260.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to MathOverflow #433260.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_433260.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade 11-page A4 preprint PDF & LaTeX/BibTeX source |
| `lean/mo-433260.lean`, `lean/OMAStatements/S_mo_433260.lean` | Self-contained Lean 4.33.1 proof & verbatim upstream statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only combinatorial & algebraic Python verifier (0.68s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
