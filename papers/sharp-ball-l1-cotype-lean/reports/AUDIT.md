# Audit Record — `sharp-ball-l1-cotype-lean` (`v1.1.0`)

> Follows PalomarPolicy v10 (hostile-evidence audit) & Alpöge `AUDIT.md` reproducibility standard.

- **Toolchain**: `leanprover/lean4:v4.34.1` (Mathlib pinned in `lake-manifest.json`, rev `d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Dual-Kernel (`comparator` + `lean4export` + Rust `nanoda_bin`)**: `PASS` (`109.16s` wall time, single-pass across all **9** pure-Mathlib theorems)
- **Independent GitHub Actions CI**: `.github/workflows/lean_ci.yml` (rebuilds `SharpBallCotype` + `Solution`, checks `#print axioms` on all 9 theorems, runs Python verifier)
- **Independent Python Verifier (`scripts/probe_sharp_ball_cotype.py`)**: `PASS` (all 4 test suites)
- **Automation Disclosed**: `True`
- **Overall Palomar Gate**: `ACCEPT`

## Verbatim Dual-Kernel Verdict (`v1.1.0`)
```
=== COMPARATOR EXIT: 0 (109.16s) ===
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

## Verification Scope & Landlock Sandbox Note
During the Colab High-Mem CPU container run of `comparator`, the host Linux kernel reported Landlock ABI `v0` (lacking Landlock ABI v1/v2), so `landrun` logged `[landrun:warn] Landlock is not available on this kernel: the sandbox is disabled entirely`. This affects filesystem sandboxing of the `comparator` wrapper only; full independent kernel type-checking by both the **Lean 4.34.1 default kernel** and the **Rust `nanoda_bin` kernel** executed in full over the exported environment. In addition, `v1.1.0` adds a pinned `lake-manifest.json` and an independent GitHub Actions workflow (`.github/workflows/lean_ci.yml`) so any third party can verify the build and axiom audit on an independent CI runner without trusting any external log.

## Verbatim `#print axioms` Record (All 9 Flagship Theorems)
- `variational_flat_potential_optimal_lower_bound`: `['propext', 'Classical.choice', 'Quot.sound']`
- `variational_flat_potential_unique_extremizer`: `['propext', 'Classical.choice', 'Quot.sound']`
- `ball_extension_hilbert_to_l1_real_sharp`: `['propext', 'Classical.choice', 'Quot.sound']`
- `ball_extension_hilbert_to_l1_real_one_point`: `['propext', 'Classical.choice', 'Quot.sound']`
- `ball_extension_hilbert_to_l1_complex_grunbaum`: `['propext', 'Classical.choice', 'Quot.sound']`
- `ball_extension_hilbert_to_Lp1_real_finite_sharp`: `['propext', 'Classical.choice', 'Quot.sound']`
- `Lp1_real_markov_cotype_two_sharp`: `['propext', 'Classical.choice', 'Quot.sound']`
- `Lp1_complex_markov_cotype_two_grunbaum`: `['propext', 'Classical.choice', 'Quot.sound']`
- `Lp1_complex_markov_cotype_two_52`: `['propext', 'Classical.choice', 'Quot.sound']`
