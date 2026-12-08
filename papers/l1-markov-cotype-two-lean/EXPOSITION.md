# Metric Markov Cotype Two of $\ell_1$: Complete Lean 4 Formalization and Sharpened Constants

## 1. Mathematical Overview

Mendel and Naor (2013, *Nonlinear spectral calculus and super-expanders*, Question 1.15) asked whether the Banach space $\ell_1$ has **metric Markov cotype 2**. By Mendel–Naor (2013, Corollary 1.13), a positive answer resolves Keith Ball's problem on Lipschitz extension from subsets of Hilbert space into $\ell_1$ (via universal Hilbert-to-$\ell_1$ Lipschitz extension with constant $O(N_2(\ell_1))$).

An October 2026 preprint in `openai/math` (*Metric Markov Cotype Two of $\ell_1$*) gave a self-contained proof establishing:
- **Theorem 1.2 (Real $\ell_1$)**: $N_2(\ell_1(\mathbb{R})) \le 12\sqrt{21} \approx 54.99$ ($C^2 = 3024$) for all finite reversible Markov chains;
- **Corollary 5.1 (Complex $\ell_1$)**: $N_2(\ell_1(\mathbb{C})) \le 12\sqrt{42} \approx 77.77$ ($C^2 = 6048$).

This formalization provides an **end-to-end, zero-`sorry`, zero-custom-axiom Lean 4.34.1 + Mathlib proof** of both verbatim results **and strictly sharpens and generalizes them**:

| Result | Original (`openai/math`) | This Formalization (Verified in Lean 4 + `nanoda_bin`) |
|---|---|---|
| Real $\ell_1$ constant $C^2$ ($C$) | $3024$ ($12\sqrt{21} \approx 54.99$) | **$1944$ ($18\sqrt{6} \approx 44.09$, 35.7% smaller $C^2$)** |
| Complex $\ell_1$ constant $C^2$ ($C$) | $6048$ ($12\sqrt{42} \approx 77.77$) | **$3888$ ($36\sqrt{3} \approx 62.35$, 35.7% smaller $C^2$)** |
| Index set | $\mathbb{N}$ (`lp (fun _ : ℕ => ℝ) 1`) | **Arbitrary type $\iota$** (`lp (fun _ : ι => ℝ) 1` and `ℂ`) |
| Markov chain hypothesis | Reversible ($\pi_i A_{ij} = \pi_j A_{ji}$) | **Arbitrary stationary** ($\pi A = \pi$, reversibility not required) |
| Explicit witness formula | Remarked in Section 4.3 (`eq:median`) | **Formally proved coordinatewise**: $y_i(k) = \sum_{j_1,j_2,j_3} G_{ij_1} G_{ij_2} G_{ij_3} \mathrm{med}_3(x_{j_1}(k), x_{j_2}(k), x_{j_3}(k))$ |

Both verbatim statements (`Solution.theorem_1_2_l1_real` and `Solution.corollary_5_1_l1_complex`) are also formally derived as immediate corollaries and certified in the same pure-Mathlib `Challenge.lean`.

> **Scope note (Academic Integrity)**: Corollary 5.2 of the preprint (universal Hilbert-to-$\ell_1$ Lipschitz extension) combines Theorem 1.2 with the external theorem Mendel–Naor (2013, Corollary 1.13). In this repository we formalize and certify the complete self-contained core (Theorem 1.2, Corollary 5.1, our sharpened `1944`/`3888` generalizations, and the expected-median identity) from Mathlib alone, without introducing any unformalized external axioms.

---

## 2. Proof Architecture & Key Improvements

The entire proof is split into 4 modular, zero-`sorry` Lean 4 files (~2,150 LOC total), avoiding abstract measure spaces or continuous-time filtrations altogether in favor of exact finite-sum algebra and elementary telescoping:

### Module 1: `FlatPotential` — Zero-Integral Quartic Potential Bound (Sharpened `108 → 81`)
For the cubic smoothing polynomial $\varphi(r) = 3r^2 - 2r^3$ on $[0, 1]$ and any weighted finite space $(w, \mathcal{B})$ with $w \ge 0$, let
$$V_z(u) := \|u - z\|_{2,w}^4 = \left(\sum_{B} w_B (u_B - z_B)^2\right)^2$$
for any binary anchor $z \in \{0, 1\}^{\mathcal{B}}$. The preprint proved via an integral Taylor remainder that
$$\|\varphi(u') - \varphi(u)\|_{1,w}^2 \le 108 \left(V_z(u') - V_z(u) - \langle \nabla V_z(u), u' - u \rangle\right).$$
We prove two improvements:
1. **Zero-integral algebraic proof**: For every $a = u - z$, $\delta = u' - u$, expanding $V_z(u') - V_z(u) - 4\|a\|_2^2 \langle a, \delta \rangle$ yields the exact nonnegative remainder
   $$R = (2 \langle a, \delta \rangle + \|\delta\|_2^2)^2 + 2 \|a\|_2^2 \|\delta\|_2^2 =: X + 2Y.$$
   For binary $z_B \in \{0, 1\}$ and $u_B, u'_B \in [0, 1]$, we prove the elementary polynomial bound $|\varphi(u'_B) - \varphi(u_B)| \le 6 |u_B - z_B|\,|\delta_B| + 3 \delta_B^2$ by exact factorization (no derivatives or integrals).
2. **Sharp constant $81$ instead of $108$**: Cauchy–Schwarz gives $\|\varphi(u') - \varphi(u)\|_{1,w} \le 6\sqrt{Y} + 3\|\delta\|_2^2$. Since $\|\delta\|_2^2 = (2\langle a, \delta\rangle + \|\delta\|_2^2) - 2\langle a, \delta\rangle \le \sqrt{X} + 2\sqrt{Y}$, we obtain
   $$\|\varphi(u') - \varphi(u)\|_{1,w} \le 12\sqrt{Y} + 3\sqrt{X}.$$
   An exact sum-of-squares identity then yields:
   $$81(2Y + X) - (12\sqrt{Y} + 3\sqrt{X})^2 = 18(\sqrt{Y} - 2\sqrt{X})^2 \ge 0.$$
   Hence $\|\varphi(u') - \varphi(u)\|_{1,w}^2 \le \mathbf{81}\,R$ (`flat_quartic_bound_81`).

### Module 2: `Comparison` — Stationary Chains & Sharp `28 → 24` Geometric-to-Cesàro Bound
For any pseudometric space $(X, d)$, any stationary stochastic matrix $(\pi, A)$ ($\pi A = \pi$, reversibility not needed), and $D(s) := \sum_{i,j} \pi_i (A^s)_{ij} d(x_i, x_j)^2$, $W := \frac{1}{t}\sum_{s=1}^t D(s)$:
1. Subadditivity $\sqrt{D(r+s)} \le \sqrt{D(r)} + \sqrt{D(s)}$ (`sqrt_stepDistSq_add_le`) and endpoint control $D(t) \le 4W$ (`stepDistSq_le_four_cesaro`).
2. **Sharp constant $24$ instead of $28$**: Writing $s = jt + r$ ($0 \le r < t$) and applying the exact sum-of-squares inequality
   $$(a + b)^2 \le \tfrac{3}{2} a^2 + 3 b^2 \qquad \left(\tfrac{3}{2}a^2 + 3b^2 - (a+b)^2 = \tfrac{1}{2}(a - 2b)^2 \ge 0\right)$$
   instead of $2a^2 + 2b^2$, combined with the geometric second moment $\sum_{s=0}^\infty p q^s s^2 = 2t^2 + t \le 3t^2$ and $(1 - q^t)^{-1} \le 2$ ($p = 1/(t+1)$, $q = t/(t+1)$), gives:
   $$\sum_{s=0}^\infty p q^s D(s) \le \frac{3}{2} \cdot 3 \cdot (4W) + 3 \cdot (2W) = 18W + 6W = \mathbf{24}\,W$$
   (`geometric_le_24_cesaro`).

### Module 3: `Cuts` — Exact Finite Cut Representation & Expected-Median Identity on `lp (fun _ : ι => ℝ) 1`
For any index type $\iota$ and finite tuple $x : \mathrm{Fin}\,n \to \ell_1(\iota, \mathbb{R})$ ($n \ge 1$), using the finite set of proper nonempty cuts $\mathcal{B} = \{B \subset \mathrm{Fin}\,n \mid B \neq \emptyset, B \neq \mathrm{univ}\}$ and coordinatewise sorting (`Tuple.sort`):
- Exact reconstruction $T(z_i) = x_i$ (`cut_reconstruct`);
- Exact $\ell_1$ and $\ell_2^2$ cut-distance identities $\|x_i - x_j\|_1 = \sum_B w_B |z_i(B) - z_j(B)| = \sum_B w_B (z_i(B) - z_j(B))^2$ (`cut_distance`);
- Contraction $\|T(u) - T(u')\|_1 \le \sum_B w_B |u_B - u'_B|$ (`cut_contraction`);
- **Expected-median identity (`cut_expected_median`)**: For any probability vector $G$ on $\mathrm{Fin}\,n$ and $h(B) = \sum_j G_j z_j(B)$,
  $$T(\varphi \circ h)(k) = \sum_{j_1,j_2,j_3} G_{j_1} G_{j_2} G_{j_3} \mathrm{med}_3(x_{j_1}(k), x_{j_2}(k), x_{j_3}(k)),$$
  using the exact $\{0, 1\}^3$ identity $\mathbf{1}_{a+b+c \ge 2} = ab + ac + bc - 2abc$.

### Module 4: `Main` — Measure-Free Algebraic Martingale Telescoping & Complex Transfer
Let $G_{ij} = \sum_{s=0}^\infty p q^s (A^s)_{ij}$ be the resolvent kernel (`resolvent`) satisfying the exact harmonic identity $G_{ij} = p \delta_{ij} + q \sum_k A_{ik} G_{kj}$ (`resolvent_harmonic`), and set $h_i = \sum_j G_{ij} z_j$, $y_i = T(\varphi \circ h_i)$.
- Instead of building a stopped Markov-chain probability space, we apply `flat_quartic_bound_81` at every anchor $k$ and state $i$; the harmonic identity makes the linear gradient term vanish identically (`hlin_zero`).
- Multiplying by $\pi_k (A^m)_{ki} q^m$, summing over $k, i \in \mathrm{Fin}\,n$ and $m = 0, \dots, L-1$, using stationarity $\sum_k \pi_k (A^m)_{ki} = \pi_i$ on the left and telescoping $q^{m+1}\mathrm{Pot}(m+1) - q^m \mathrm{Pot}(m)$ on the right, and taking $L \to \infty$ gives:
  $$B_{\mathrm{cost}} + t E_A \le 81 \sum_{s=0}^\infty p q^s D(s) \le 81 \cdot 24 W = \mathbf{1944}\,W.$$
- For complex $\ell_1(\iota, \mathbb{C})$, the canonical real-imaginary splitting $\ell_1(\iota, \mathbb{C}) \hookrightarrow \ell_1(\iota \oplus \iota, \mathbb{R})$ has distortion $\sqrt{2}$, immediately yielding $C^2 = 2 \times 1944 = \mathbf{3888}$ ($C = 36\sqrt{3}$).

---

## 3. Dual-Kernel Verification & Trusted Computing Base

The `Challenge.lean` interface imports **only `Mathlib`** — zero custom definitions enter the Trusted Computing Base. All 4 theorems in `Challenge.lean` / `Solution.lean` were independently verified in a single pass through the Palomar dual-kernel pipeline:
- **Lean 4.34.1 default kernel** (`leanprover/lean4:v4.34.1`, Mathlib `v4.34.1`): accepted (`0` `sorry`, axioms restricted to `{propext, Classical.choice, Quot.sound}`).
- **Independent Rust kernel (`nanoda_bin`) via `comparator` + `lean4export`**:
  - `nanoda kernel accepts the solution`
  - `Lean default kernel accepts the solution`
  - `Your solution is okay!`
- **Independent numerical sanity check**: `probe_l1_markov_cotype.py` tested 100 random reversible and non-reversible chains (`max_flat_ratio = 6.6457 ≤ 81.0`, `max_median_err = 3.55e-15`, `max_cotype_C2 = 0.6949 ≤ 1944.0`).

## 4. Automation & AI Assistance Disclosure

This formalization (including the sharpened `81`/`24` constants, the measure-free algebraic telescoping reformulation, Lean 4 proof engineering, and dual-kernel verification workflow) was produced with AI assistance and mechanically checked end-to-end by both the Lean 4.34.1 kernel and the independent Rust `nanoda_bin` kernel via `comparator`. Every statement in `Challenge.lean` is written directly in standard Mathlib terms for immediate human audit.
