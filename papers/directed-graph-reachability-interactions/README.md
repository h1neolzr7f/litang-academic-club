# Formally Verified Directed-Graph Reachability and Maximum Interaction Count Under Asymmetric Separation

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/directed-graph-reachability-interactions/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/directed-graph-reachability-interactions/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774528.svg)](https://doi.org/10.5281/zenodo.24774528)
[![License: CC BY 4.0](https://img.shields.io/badge/Paper%20License-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![License: MIT](https://img.shields.io/badge/Code%20License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

Companion repository and reproducible verification artifact for the formally verified Lean 4 proof **`OMA.solution`** of **`OMA.S_mo_368779.main`** (addressing the finite-vertex formalization of [MathOverflow Question 368779](https://mathoverflow.net/questions/368779) posed by AB\_IM in `lefttosolve2/open-math-agents`).

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_368779.lean`](lean/OMAStatements/S_mo_368779.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (n N : ℕ) (A B : Finset (Fin n)), A.Nonempty → B.Nonempty →
    A.card = B.card → n ≤ N →
    ((best A B N = none ↔ ¬ ∃ E, Feasible A B N E) ∧
      ∀ E ∈ best A B N, Feasible A B N E ∧
        ∀ F, Feasible A B N F → interactions F ≤ interactions E) := by sorry
```

## Main Result

Let $V = \mathrm{Fin}\,n$, let $A, B \subseteq V$ be vertex subsets, and let $N \in \mathbb{N}$ be an edge budget. A directed graph $E \subseteq V \times V$ is **feasible** ($\mathrm{Feasible}(A, B, N, E)$) if $|E| = N$, every $a \in A$ reaches at least one $b \in B$ via a directed path ($\mathrm{Path}(E, a, b)$, reflexive-transitive closure `Relation.ReflTransGen`), and no $b \in B$ reaches any $a \in A$. Its **interaction count** $\mathrm{interactions}(E)$ is the cardinality of $\{(u, v) \in V \times V : \mathrm{Path}(E, u, v)\}$.

The kernel-verified Lean 4 theorem **`OMA.solution`** ([`lean/mo-368779.lean`](lean/mo-368779.lean), 82 lines, 3,296 bytes; zero `sorry`, zero `axiom`, zero `native_decide`) proves soundness, completeness, and global optimality of the executable search procedure `best A B N`:

1. `best A B N = none ↔ ¬ ∃ E, Feasible A B N E`, and
2. for every `E ∈ best A B N`, `Feasible A B N E` holds and `interactions F ≤ interactions E` for every feasible `F`.

The proof bridges propositional `Relation.ReflTransGen` reachability and noncomputable `Set.ncard` to the executable Knaster–Tarski closure test `reach`, finite edge-set enumerator `candidates`, computable cardinality `score`, and `List.argmax` optimizer `best`. Remarkably, the proof holds unconditionally without invoking the hypotheses `A.Nonempty`, `B.Nonempty`, `A.card = B.card`, or `n ≤ N`.

In addition, the accompanying paper proves the exact fixed-vertex combinatorial feasibility and saturation theorem for disjoint $A, B$ with $|A| = |B| = k \ge 1$ ($2k \le n$):
- Feasibility holds if and only if $n \le N \le n^2 - k(n - k)$ (and fails whenever $A \cap B \neq \emptyset$).
- Every feasible digraph satisfies $\mathrm{interactions}(E) \le n^2 - k(n - k)$, attained for all feasible $N$ when $k = 1$ and for all $n + 1 \le N \le n^2 - k(n - k)$ when $k \ge 2$.
- At the critical budget $N = n$ with $k \ge 2$, the optimum drops strictly below $n^2 - k(n - k)$ (with exact value $n^2 - 2n + 3$ when $k = 2$).

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: Verifies soundness and optimality of the finite search procedure in OMA.S_mo_368779.main.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_368779.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Structure

```text
directed-graph-reachability-interactions/
├── lean/
│   ├── lean-toolchain                  # Pinned Lean v4.33.1
│   ├── lakefile.toml                   # Pinned Mathlib rev 0df444a360ea...
│   ├── OMAStatements/S_mo_368779.lean  # Upstream formal statement (45 lines, 1,984 bytes)
│   └── mo-368779.lean                  # Kernel-verified proof (82 lines, 3,296 bytes)
├── paper/
│   ├── main.tex                        # LaTeX preprint with bespoke TikZ vector figures
│   ├── refs.bib                        # Crossref-verified BibTeX bibliography
│   └── main.pdf                        # Compiled A4 preprint PDF
├── scripts/
│   ├── 01_verify_artifact.py           # Stage 1: Independent stdlib Python verifier
│   ├── 02_prior_art_audit.py           # Stage 2: Primary-source prior-art & DOI audit
│   ├── 03_review_harness.py            # Stage 3: Claim-evidence & Zenodo readiness audit
│   └── 04_build_paper.py               # Stage 4: Tectonic compilation & PNG QA
├── reports/
│   ├── verification_report.json        # Stage 1 cryptographic & exhaustive verification report
│   ├── prior_art_report.json           # Stage 2 primary-source & Crossref verification report
│   └── review_harness_report.json      # Stage 3 automated review & automated QA report
├── Makefile
├── CITATION.cff
├── LICENSE
└── .zenodo.json
```

## Cryptographic Checksums (SHA-256)

| Artifact | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| [`lean/mo-368779.lean`](lean/mo-368779.lean) | 82 | 3,296 | `94629289fb8c0a367d47b318902e3a073e97d4ede9be24ff108a3cf8de63b272` |
| [`lean/OMAStatements/S_mo_368779.lean`](lean/OMAStatements/S_mo_368779.lean) | 45 | 1,984 | `20459b8872cef3b611c73a34d824b5c5e3efaf2b063626b9fcf7ab52442aad9f` |

## Reproducing the Verification & Paper

```bash
# 1. Run independent stdlib Python verification (~2 s)
make verify

# 2. Run primary-source prior-art & Crossref DOI audit
make prior-art

# 3. Compile LaTeX preprint via tectonic
make paper

# 4. Run automated claim-evidence, declaration traceability & Zenodo readiness audit
make audit
```

## Authors

**litangking** ([ORCID](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), **yv bian** ([ORCID](https://orcid.org/0009-0002-6149-1264)), **hanhai bei** ([ORCID](https://orcid.org/0009-0002-3372-995X)), **freeman** ([ORCID](https://orcid.org/0009-0004-0913-7297)), **12gg** ([ORCID](https://orcid.org/0009-0001-2046-7703)), **YAN SANG** ([ORCID](https://orcid.org/0009-0001-8935-8572)), **JKLORI** ([ORCID](https://orcid.org/0009-0003-8860-3972)), **zorda** ([ORCID](https://orcid.org/0009-0003-7762-847X)), and **Jasm1ne** ([ORCID](https://orcid.org/0009-0002-4589-3749)) — *Litang Academic Club (理塘学术俱乐部)*.
