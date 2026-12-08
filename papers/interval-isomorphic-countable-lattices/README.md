# Continuum Many Pairwise Non-Isomorphic Interval-Isomorphic Lattices on $\omega$: A Formally Verified Lean 4 Proof via Priestley Duality

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/interval-isomorphic-countable-lattices/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/interval-isomorphic-countable-lattices/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24771352.svg)](https://doi.org/10.5281/zenodo.24771352)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 339700](https://mathoverflow.net/questions/339700) (posed by Sudharsan Rajendiran; statement formalized in Lean 4 by `@AndrewG179` as `OMA.S_mo_339700.main`, PR #174470; proof PR #185713)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_339700.lean`](lean/OMAStatements/S_mo_339700.lean) (third-party frozen statement by `Sudharsan Rajendiran`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∃ F : Set ℕ → Lattice ℕ,
      (∀ s, @IntervalIsomorphic ℕ (F s)) ∧
      ∀ s t, s ≠ t →
        IsEmpty (@OrderIso ℕ ℕ (F s).toLE (F t).toLE) := by
  sorry
```

## Main Result

A lattice $(L, \le)$ is **interval-isomorphic** if $L \cong [a, b]$ for every strict pair $a < b$ in $L$. We prove formally in Lean 4 (`OMA.solution`) that there exist $2^{\aleph_0}$ pairwise non-isomorphic countable interval-isomorphic lattices on $\omega = \mathbb{N}$—in fact, every lattice in our family is a countable **bounded distributive** lattice:

- **Coding Gadgets & $k \ge 3$ Elimination (`Mo339700.Diamond`, `hasDiamond_pi_elim`, `hasDiamond_convex_elim`):** Define $\mathrm{Diamond}(k)$ with a $k$-element middle antichain and $\mathrm{HasDiamond}(\alpha, k)$ for open intervals forming a $k$-element antichain. While $\mathrm{Diamond}(0)^2$ creates a spurious $2$-diamond, for every $k \ge 3$, $\mathrm{HasDiamond}$ survives products and order-convex restrictions iff it occurs in an atomic factor.
- **Convex-Product Universe & Lattice $L(S)$ (`Mo339700.Spec`, `Mo339700.L`):** For each $S \subseteq \mathbb{N}$, let $\mathrm{Allowed}(S) = \{0\} \cup \{s+3 : s \in S\}$ and form the countable product poset $X(S) = \prod_{n \in \mathbb{N}} \mathrm{seq}_S(n)$ containing every nonempty convex subset of a finite product of allowed diamonds with infinite multiplicity. Its finitely-supported upper sets form a countably infinite bounded distributive lattice $L(S)$.
- **Interval Self-Similarity (`Mo339700.interval_isomorphic_L`):** For every $A < B$ in $L(S)$ with common support bound $N$, the prefix difference $C_0 = (B \setminus A)\!\upharpoonright_N$ is nonempty and convex, hence belongs to $\mathrm{Spec}(S)$; fiber-preserving reindexing absorbs $C_0$ back into $X(S)$, inducing $L(S) \simeq_o [A, B]$.
- **Elementary Priestley Duality & Continuum Separation (`PrimeFilter.equivX`, `hasDiamond_X_iff`, `not_orderIso_latticeNat`):** Finite-prefix localization establishes $X(S) \simeq_o \mathrm{PrimeFilter}(L(S))$ without topology or Zorn's lemma, and $\mathrm{HasDiamond}(X(S), s+3) \iff s \in S$ recovers $S$ from the isomorphism type of $L(S)$.
- **Kernel Hygiene:** 1,532 lines (71,834 bytes), 32 lemmas/theorems, 35 definitions/structures, 8 instances, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `decide` (`reports/verification_report.json`).

## Independent Reproduction (< 1 second)

```bash
# 1. Run static Lean hygiene audit + independent Python structural verification (~0.18s)
python3 scripts/01_verify_artifact.py lean/mo-339700.lean reports/verification_report.json

# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex

```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_339700
lake env lean mo-339700.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to MathOverflow #339700, proving the stronger bounded distributive lattice version.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_339700.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-339700.lean`, `lean/OMAStatements/S_mo_339700.lean` | Self-contained Lean 4.33.1 proof & statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only Python structural & hygiene verifier |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `reports/` | Machine-stamped independent verification, prior-art, & review reports |
