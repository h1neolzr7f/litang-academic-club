# Exact Enumeration and Structure of Corner-to-Corner Grid Hamiltonian Paths: A Formally Verified Recursive Equivalence in Lean 4

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/grid-hamiltonian-corner-paths/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/grid-hamiltonian-corner-paths/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774118.svg)](https://doi.org/10.5281/zenodo.24774118)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 480706](https://mathoverflow.net/questions/480706) (posed by Nate River on 2024-10-15; formalized in Lean 4 by Marcus Buffett as `OMA.S_mo_480706.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_480706.lean`](lean/OMAStatements/S_mo_480706.lean) (third-party frozen statement by `Marcus Buffett`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ n : ℕ, Odd (n + 1) →
    letI : DecidableRel (@latticeAdj (n + 1)) := fun u v => inferInstanceAs (Decidable (_ = 1))
    Nat.card (CornerPaths n) =
      continuations latticeAdj (Fin.last n, Fin.last n) ((n + 1) ^ 2 - 1)
        (0, 0) (univ.erase (0, 0)) := by sorry
```

## Main Result

We formally prove `OMA.S_mo_480706.main` (`OMA.solution`) in Lean 4, establishing the exact cardinality identity between the extensional set of opposite-corner Hamiltonian paths `CornerPaths n` on the $(n+1)\times(n+1)$ square lattice graph and the executable recursive state-space counter `continuations`:

- **General Finite-Graph Theorem (`MO480706Proof.card_contList`):** Rather than arguing by ad-hoc grid coordinates, our proof defines the general path type `ContList adj dest k u S` for *any* type `V` with `[DecidableEq V]`, *any* decidable binary relation `adj : V → V → Prop`, arbitrary step budget `k : ℕ`, endpoints `u, dest : V`, and finite vertex pool `S : Finset V`. It establishes finiteness constructively via an explicit injection into `Fin k → S` (`finite_contList`) and proves `Nat.card (ContList adj dest k u S) = continuations adj dest k u S` by structural recursion on `k` via an explicit dependent-sum type equivalence (`Equiv`) and `Nat.card_sigma`.
- **Parity-Free Grid Specialization (`OMA.solution`):** Specializing `card_contList` via an identity-on-lists equivalence `CornerPaths n ≃ ContList (@latticeAdj (n + 1)) (Fin.last n, Fin.last n) ((n + 1)^2 - 1) (0, 0) (univ.erase (0, 0))` proves the theorem for **all** $n \in \mathbb{N}$ without even invoking `Odd (n + 1)` (both sides vanish identically on even grids by checkerboard bipartiteness).
- **Independent Enumeration & Structural Analysis (`< 1s`):** Our pure-stdlib Python verifier independently cross-checks verbatim `continuations` recursion against exhaustive enumeration on $1\times 1$ through $5\times 5$ grids and general directed/undirected graphs, computes exact Klein-four symmetry orbits and $90^\circ$ turn-count distributions on $3\times 3$ (`2` paths) and $5\times 5$ (`104` paths: `52` East + `52` North, `16` centrally symmetric paths, `30` $V_4$-orbits, turns spanning `8` to `18`), and computes five odd square-grid terms of [OEIS A001184](https://oeis.org/A001184) up to $9\times 9$ (`1, 2, 104, 111712, 2688307514`) plus the $6\times 6$ rectangular grid array ([OEIS A333580](https://oeis.org/A333580)) using an independent plug-connectivity frontier transfer-matrix DP engine.
- **Kernel Hygiene:** `lean/mo-480706.lean` (`126` lines, `5,844` bytes, `4` theorems/lemmas, `1` definition, `0` instances; SHA-256 `6ceb2d82d88a97d3061584d0b745f6fe9af13189385e149498ac71702dcc76cc`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, verbatim continuations vs. CornerPaths (1x1..5x5),
#    general-graph card_contList suite, 5x5 symmetry/turn structure, and independent
#    plug-connectivity frontier DP up to 9x9 (OEIS A001184) & 6x6 (OEIS A333580)
python3 scripts/01_verify_artifact.py lean/mo-480706.lean lean/OMAStatements/S_mo_480706.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_480706
lake env lean mo-480706.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: SCOPE CAVEAT: Proves equivalence between corner-to-corner grid Hamiltonian paths and the recursive continuation count; closed-form/asymptotic constant remains open.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_480706.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade 11-page preprint PDF & LaTeX/BibTeX source |
| `lean/mo-480706.lean`, `lean/OMAStatements/S_mo_480706.lean` | Self-contained Lean 4.33.1 proof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only Python verifier + frontier transfer-matrix engine |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
