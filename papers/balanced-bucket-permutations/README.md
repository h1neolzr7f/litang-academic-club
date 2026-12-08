# Formally Verified Discrepancy Bounds for Balanced Bucket Permutations and Permutation-Based Consistent Hashing

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/balanced-bucket-permutations/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/balanced-bucket-permutations/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770129.svg)](https://doi.org/10.5281/zenodo.24770129)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 110769](https://mathoverflow.net/questions/110769) (statement formalized in Lean 4 by `@strickvl` as `OMA.S_mo_110769.main`, PR #131954)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_110769.lean`](lean/OMAStatements/S_mo_110769.lean) (third-party frozen statement by `@strickvl`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    (∃ build : (n m g : ℕ) → Option (Fin m → Equiv.Perm (Fin n)), ∀ n m g,
      ((build n m g).isSome ↔ ∃ r : Fin m → Equiv.Perm (Fin n),
        balanced (fun i a => (r i a).val) g) ∧
      ∀ r, build n m g = some r → balanced (fun i a => (r i a).val) g) ∧
    (∀ r : Fin 1024 → Fin 32 ≃ Fin 32, violation r 1 2 ∧ violation r 29 1) ∧
    (∀ b t m : ℕ, 0 < m → 2*m ≤ b.choose t →
      ∀ (r : Fin m → Option (Fin b × Bool) ≃ Fin (2*b+1)) (g : ℝ),
      balanced (fun i a => (r i a).val) g → c t * Real.sqrt m / (4*4^t) ≤ g) ∧
    (∀ r : Fin 840 → Option (Fin 31) ≃ Fin 32,
      ∃ S : Finset (Option (Fin 31)), none ∈ S ∧ 4 ≤ S.card ∧ S.card ≤ 7 ∧
        ∃ a ∈ S, ∃ d ∈ S, 1 < |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S d|) ∧
    (∀ n : ℕ, balanced (@opposite n) 1) := by
  sorry
```

## Main Results

We formally prove all five conjuncts of `OMA.S_mo_110769.main` governing load balancing in permutation-based consistent hashing, where each of $m$ items ranks $n$ buckets and selects the first live bucket in any nonempty subset $S$:

1. **Deterministic Feasibility Builder (`part1_build`):** Existence of a total map `build : (n m g : ℕ) → Option (Fin m → Equiv.Perm (Fin n))` returning a $g$-balanced family whenever one exists.
2. **Finite Obstructions for $32$ Buckets and $1{,}024$ Rows (`hole_violation_1_2`, `hole_violation_29_1`):**
   - *Gap $> 2$ (at least $3$ items):* Popoviciu's variance bound combined with a $p = 2/3$ biased level-$2$ Walsh–Fourier Bessel inequality yields the exact rational contradiction $4(S_2 - S_1^2/14{,}880) \ge 294{,}938{,}624 / 9{,}152{,}595 \approx 32.2246 > 32$.
   - *Gap $> 1$ within three failures ($|S| \ge 29$):* A $0/1/2/3$-deletion finite counting argument forces a bijection $s : \mathrm{Fin}\,32 \to \mathrm{Fin}\,32$ of unique second-position excesses and yields five disjoint winning-row sets totaling $32 + 2 + 1 + 1 + 1 = 37 > 36$.
3. **Asymptotic Discrepancy Lower Bound (`hole_general_lower_bound`):** For $2b+1$ buckets and $0 < m$ rows with $2m \le \binom{b}{t}$, every $g$-balanced table satisfies
   $$g \ge \frac{c_t \sqrt{m}}{4 \cdot 4^t}, \qquad c_t = \frac{2^t (t!)^2}{(2t+1)!},$$
   proved without any spectral theorem via a spectrum-free Gram-matrix Frobenius/Cauchy–Schwarz rank bound $(\operatorname{tr} G)^2 \le m\|G\|_F^2$ and Beta-integral diagonal evaluation.
4. **The $840$-Row Small-Subset Obstruction (`hole_840_obstruction`):** For $840$ rows on $32$ buckets, $840$ divides cleanly by $4,5,6,7$, forcing exact averages; linear dependence of $4{,}495 = \binom{31}{3}$ triple-indicator vectors in $\mathbb{R}^{840}$ contradicts strict positive definiteness of their Gram matrix certified via $\int_0^1 x^3(1-x)^3\,dx = 1/140$.
5. **Two Opposite Orderings (`part5_opposite`):** Two opposite linear orders achieve discrepancy gap $1$ for every bucket count $n \in \mathbb{N}$.

- **Kernel Hygiene:** 2,843 lines, 136,720 bytes, 77 theorems/lemmas, 21 definitions; zero `sorry`, zero `axiom`, zero `native_decide`; axioms strictly within `[propext, Classical.choice, Quot.sound]` (`reports/lean_check_verdict.json`, audit token `OMA_AUDIT_f32adec1e160e6b2d4c3fad4b2482669`).

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, exact rational Bessel/Beta bounds, and opposite orderings (Python 3 stdlib only, ~0.05s)
python3 scripts/01_verify_independent.py lean/mo-110769.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_110769
lake env lean mo-110769.lean
```


## Scope & Methodology Disclosure

- **Statement Fidelity**: Matches the 5-part formalized benchmark specification OMA.S_mo_110769.main capturing finite-bucket (n=32, m=840/1024) and asymptotic discrepancy obstructions for permutation-based consistent hashing.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_110769.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-110769.lean`, `lean/OMAStatements/S_mo_110769.lean` | Self-contained Lean 4.33.1 proof & statement |
| `scripts/01_verify_independent.py` | Independent stdlib-only Python exact verifier (~0.05s) |
| `scripts/02_audit_prior_art.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Machine-stamped Lean verdict, independent replay, prior-art, & review reports |
| `DEVIATIONS.md` | Statement fidelity, scope, and methodology audit |
| `.github/workflows/lean-verify.yml` | Public GitHub Actions Lean 4.33.1 kernel + Python CI |
