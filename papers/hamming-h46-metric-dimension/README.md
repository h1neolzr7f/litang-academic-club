# A Formally Verified Proof that the Metric Dimension of the Hamming Graph $H(4,6)$ is $10$

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/hamming-h46-metric-dimension/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/hamming-h46-metric-dimension/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24978474.svg)](https://doi.org/10.5281/zenodo.24978474)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf) · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Source:** [MathOverflow Question 514640](https://mathoverflow.net/questions/514640) (including Abdollahi's 10-probe upper bound; statement & early exhaustive search by `@joce` in PR [#124876](https://github.com/lefttosolve2/open-math-agents/pull/124876))  
**Related Work (v1.1.0):** An earlier Lean 4 proof submission appeared on Dec 2, 2026 in PR [#181828](https://github.com/lefttosolve2/open-math-agents/pull/181828), predating our upstream proof PR [#186434](https://github.com/lefttosolve2/open-math-agents/pull/186434). We present an independent construction $W_{10}$ and an alternative lower bound via special-fiber acyclicity (275 canonical classes) with a finite Lean-kernel certificate.

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_514640.lean`](lean/OMAStatements/S_mo_514640.lean) (exact match to MathOverflow #514640; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
abbrev Word := Fin 4 → Fin 6

def Resolves (S : Finset Word) : Prop :=
  Function.Injective (fun x : Word => fun s : S => hammingDist x s.val)

theorem main : IsLeast {k : ℕ | ∃ S : Finset Word, S.card = k ∧ Resolves S} 10 := by
  sorry
```

## Main Result

We prove that the exact metric dimension of the four-dimensional senary Hamming graph $H(4,6) = K_6^{\square 4}$ is $\dim(H(4,6)) = 10$:

- **Upper Bound ($\dim \le 10$):** Explicit inclusion-minimal $10$-word resolving set $W_{10} \subset \{0,1,2,3,4,5\}^4$ (a distance-$3$ code), certified injective on all $6^4 = 1{,}296$ vertices via a depth-$11$ balanced BST inside the Lean 4 kernel (`MO514640.exists_ten_resolving`).
- **Lower Bound ($\dim \ge 10$):** Base-$5$ fiber linearization + a **Special-Fiber Acyclicity Theorem** (`MO514640.no_closed_cycle`) + $S_4 \times S_9$ canonicalization collapsing all $6^{36} \approx 1.03 \times 10^{28}$ candidate $9$-tuples to **275 canonical acyclic profiles**, refuted by a **7,066-token** row-symmetry-reduced MRV certificate checked strictly via `decide` (`MO514640.no_nine_resolving`).
- **Kernel Hygiene:** `lean/mo-514640.lean` (3,720 lines, 155 lemmas/theorems, SHA-256 `aee31ec7201afb2661a057cac7b252619f8f97a8b31fcadcaa7d504169d359ee`), zero `sorry`, zero `axiom`, zero `native_decide`; axioms strictly within `[propext, Classical.choice, Quot.sound]`, continuously verified on GitHub-hosted runners in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml).

## Independent Verification

### 1. Lean 4 Kernel Check (Authoritative)

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_514640
lake env lean mo-514640.lean
```

### 2. Zero-Dependency Python Replay (< 1 second)

```bash
# Independently checks W_10 across all 839,160 vertex pairs and replays all 275 profiles / 7,066 tokens
python3 scripts/01_verify_independent.py lean/mo-514640.lean reports/verification_report.json
```

## Scope & Methodology Disclosure

This work is an open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests entirely on the Lean 4.33.1 kernel verification against the third-party frozen statement (`OMA.S_mo_514640.main`) and the independent replay script. See [`DEVIATIONS.md`](DEVIATIONS.md) for the statement fidelity audit.

## Repository Layout

| Path | Description |
|---|---|
| `lean/OMAStatements/S_mo_514640.lean` | Frozen third-party Lean 4 statement (`@joce`) |
| `lean/mo-514640.lean` | Complete 3,720-line Lean 4.33.1 + Mathlib proof |
| `DEVIATIONS.md` | Statement fidelity, scope, and methodology audit |
| `.github/workflows/lean-verify.yml` | Public GitHub Actions Lean 4 kernel + Python CI |
| `scripts/01_verify_independent.py` | Independent stdlib-only Python verifier (0.20s) |
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | 9-page preprint PDF and LaTeX/BibTeX source |
| `reports/` | Archived Lean kernel verdict, replay, and prior-art reports |
