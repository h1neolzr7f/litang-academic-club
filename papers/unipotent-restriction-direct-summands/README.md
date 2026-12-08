# A Formally Verified Disproof of the Direct Summand Conjecture for Restrictions to Maximal Unipotent Lie Subalgebras

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/unipotent-restriction-direct-summands/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/unipotent-restriction-direct-summands/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24771425.svg)](https://doi.org/10.5281/zenodo.24771425)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 443843](https://mathoverflow.net/questions/443843) (posed by Leonid Positselski; negative answer noted in comments by Qixian Zhao and confirmed by Leonid Positselski; formalized in Lean 4 by `@Aryan-Poonacha` as `OMA.S_mo_443843.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_443843.lean`](lean/OMAStatements/S_mo_443843.lean) (third-party frozen statement by `@Aryan-Poonacha`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g],
    LieAlgebra.radical ℂ g = ⊥ → ∀ n : LieSubalgebra ℂ g, Maximal Unipotent n →
    ∀ (N : Type) [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
      (ρ : n →ₗ⁅ℂ⁆ Module.End ℂ N), (∀ x, IsNilpotent (ρ x)) →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : FiniteDimensional ℂ M)
      (σ : g →ₗ⁅ℂ⁆ Module.End ℂ M) (j : N →ₗ[ℂ] M) (p : M →ₗ[ℂ] N),
      p.comp j = LinearMap.id ∧ ∀ x : n,
        (σ (x : g)).comp j = j.comp (ρ x) ∧ p.comp (σ (x : g)) = (ρ x).comp p := by
  sorry
```

## Main Result

We formally disprove `OMA.S_mo_443843.main` (`OMA.disproof`) by exhibiting an explicit finite-dimensional complex counterexample:

- **Semisimple Lie algebra:** $\mathfrak{g} = \mathfrak{sl}_2(\mathbb{C}) \times \mathfrak{sl}_2(\mathbb{C})$ ($\dim_{\mathbb{C}} \mathfrak{g} = 6$, semisimple rank $2$ — the minimal possible semisimple rank since the statement holds in rank $1$).
- **Maximal unipotent subalgebra:** $\mathfrak{n} = \operatorname{span}_{\mathbb{C}}\{E_1, E_2\} \cong \mathbb{C}^2$ ($\dim_{\mathbb{C}} \mathfrak{n} = 2$, abelian, $(\operatorname{ad} x)^3 = 0$ for all $x \in \mathfrak{n}$), proved maximal via the explicit $\mathfrak{sl}_2$ cubic adjoint identity $(\operatorname{ad} x)^3(v) = 4(h^2 + ef)[x,v]$.
- **Nilpotent $\mathfrak{n}$-module:** $N = \mathbb{C}[x,y]/(x,y)^2$ ($\dim_{\mathbb{C}} N = 3$, $\rho(x)^2 = 0$ for all $x \in \mathfrak{n}$).
- **Weyl-free universal obstruction:** Without invoking Weyl's complete reducibility theorem or the Casimir operator, `lean/mo-443843.lean` proves directly from the $\mathfrak{sl}_2$ commutation relations and Fitting's lemma that every finite-dimensional complex $\mathfrak{sl}_2$-module satisfies
  $$M = \ker(E) \oplus \operatorname{im}(F),$$
  which immediately forces $\ker(\sigma(E_1)\sigma(E_2)) = \ker(\sigma(E_1)) + \ker(\sigma(E_2))$ in every finite-dimensional $\mathfrak{g}$-module $M$. Because $v_0 = (1,0,0) \in N$ satisfies $\rho(E_1)\rho(E_2) v_0 = 0$ yet $v_0 \notin \ker\rho(E_1) + \ker\rho(E_2)$, no $\mathfrak{n}$-equivariant section-retraction pair $(j, p)$ with $p \circ j = \mathrm{id}_N$ can exist.
- **Kernel Hygiene:** `lean/mo-443843.lean` ($996$ lines, $45{,}473$ bytes, $61$ theorems/lemmas, $16$ definitions/structures, $23$ instances; SHA-256 `1311ae6999cb606e22326a145b8df259da1d4868016e076a9ab07eac19993123`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, Killing form (det = 16,384), 216 Jacobi triples,
#    cubic adjoint identity, N = Q[x,y]/(x,y)^2 obstruction, and exact Hom_n non-splitting
#    across all 25 irreducible modules V_a x V_b (0 <= a, b <= 4) via exact Fraction arithmetic (~0.44s)
python3 scripts/01_verify_artifact.py lean/mo-443843.lean lean/OMAStatements/S_mo_443843.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_443843
lake env lean mo-443843.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to MathOverflow #443843.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_443843.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-443843.lean`, `lean/OMAStatements/S_mo_443843.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only exact-rational Python verifier (0.44s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
