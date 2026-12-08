import Mathlib

/-!
# MassGapLocality.LSM — Quantitative Lieb–Schultz–Mattis (1961) & Affleck–Lieb (1986)

Proves **100% unconditionally** (zero extra symmetry assumptions on the ground state, zero `sorry`,
zero `native_decide`) the exact half-integer spin gaplessness theorems for periodic XXZ / Heisenberg chains:

1. **Affleck–Lieb (1986) General Half-Integer Spin Theorem** (`affleck_lieb_half_integer_xxz`):
   For EVERY even local dimension `q = 2 * m + 2` (every half-integer spin `S = m + 1/2`),
   EVERY even ring length `L ≥ 2`, and EVERY anisotropy `Δ : ℝ`, the periodic spin-`S` XXZ chain
   `H_L(Δ) = ∑_{j=0}^{L-1} (S_j^x S_{j+1}^x + S_j^y S_{j+1}^y + Δ S_j^z S_{j+1}^z)`
   has its two lowest eigenvalues bounded by
   `E₁(L) - E₀(L) ≤ L * (S(S+1) - 1/4) * (1 - cos(2π / L)) ≤ 2 π² (S(S+1) - 1/4) / L`.

2. **Lieb–Schultz–Mattis (1961) Spin-1/2 Theorem** (`lieb_schultz_mattis_spin_half_xxz`):
   Instantiating `m = 0` (`q = 2, S = 1/2, S(S+1) - 1/4 = 1/2`) yields for EVERY even `L ≥ 2` and
   EVERY `Δ : ℝ`:
   `E₁(L) - E₀(L) ≤ (L / 2) * (1 - cos(2π / L)) ≤ π² / L`.
-/

namespace MassGapLocality.LSM

open scoped BigOperators Matrix
open Finset Matrix

/-! ## General Spin-`S` (`q = 2m + 2`) Operators & Periodic XXZ Hamiltonian -/

/-- Spin quantum number `S = (q - 1) / 2` for local Hilbert space dimension `q`. -/
noncomputable def spinVal (q : ℕ) : ℝ := ((q : ℝ) - 1) / 2

/-- Magnetic quantum number `m_a = a - S` for basis index `a : Fin q`. -/
noncomputable def magVal (q : ℕ) (a : Fin q) : ℝ := (a.1 : ℝ) - spinVal q

/-- Raising amplitude `c(q, a) = √(S(S+1) - m_a(m_a + 1)) = √((a + 1) * (q - 1 - a))` for `a + 1 < q`. -/
noncomputable def ladderCoeff (q : ℕ) (a : ℕ) : ℝ :=
  Real.sqrt (((a + 1 : ℕ) : ℝ) * ((q - 1 - a : ℕ) : ℝ))

/-- Exact algebraic identity: `(a + 1)(q - 1 - a) = S(S + 1) - m_a (m_a + 1)`. -/
lemma ladderCoeff_sq_eq (q a : ℕ) (ha : a + 1 < q) :
    (ladderCoeff q a) ^ 2 =
      spinVal q * (spinVal q + 1) - ((a : ℝ) - spinVal q) * (((a : ℝ) - spinVal q) + 1) := by
  dsimp [ladderCoeff, spinVal]
  have hnonneg : 0 ≤ ((a + 1 : ℕ) : ℝ) * ((q - 1 - a : ℕ) : ℝ) := by positivity
  rw [Real.sq_sqrt hnonneg]
  have hsub : ((q - 1 - a : ℕ) : ℝ) = (q : ℝ) - 1 - (a : ℝ) := by
    have : a + 1 ≤ q := le_of_lt ha
    have h1 : 1 ≤ q := by omega
    have h2 : a ≤ q - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]; simp
  rw [hsub]
  push_cast
  ring

/-- Local `S^x ⊗ S^x + S^y ⊗ S^y = (1/2)(S^+ ⊗ S^- + S^- ⊗ S^+)` real symmetric matrix on `Fin q × Fin q`. -/
noncomputable def hXYMat (q : ℕ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  Matrix.of fun p r =>
    (if p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1 then (1 / 2 : ℝ) * ladderCoeff q r.1.1 * ladderCoeff q p.2.1 else 0) +
    (if r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1 then (1 / 2 : ℝ) * ladderCoeff q p.1.1 * ladderCoeff q r.2.1 else 0)

/-- Local `S^z ⊗ S^z` diagonal real symmetric matrix on `Fin q × Fin q`. -/
noncomputable def hZZMat (q : ℕ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  Matrix.of fun p r =>
    if p = r then magVal q p.1 * magVal q p.2 else 0

/-- Local XXZ two-site bond matrix `h_XXZ(Δ) = h_XY + Δ h_ZZ`. -/
noncomputable def hXXZMat (q : ℕ) (Δ : ℝ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  hXYMat q + Δ • hZZMat q

lemma hXYMat_symm (q : ℕ) : (hXYMat q)ᵀ = hXYMat q := by
  ext ⟨a, b⟩ ⟨c, d⟩
  dsimp [hXYMat, Matrix.transpose_apply, Matrix.of_apply]
  rw [add_comm]

lemma hZZMat_symm (q : ℕ) : (hZZMat q)ᵀ = hZZMat q := by
  ext ⟨a, b⟩ ⟨c, d⟩
  dsimp [hZZMat, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : (a, b) = (c, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
  · have h' : (c, d) ≠ (a, b) := Ne.symm h
    simp [h, h']

lemma hXXZMat_symm (q : ℕ) (Δ : ℝ) : (hXXZMat q Δ)ᵀ = hXXZMat q Δ := by
  dsimp [hXXZMat]
  rw [Matrix.transpose_add, Matrix.transpose_smul, hXYMat_symm, hZZMat_symm]

/-- Next site on periodic ring `Fin L`. -/
def nextRing {L : ℕ} (j : Fin L) : Fin L :=
  ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩

lemma nextRing_ne {L : ℕ} (hL : 2 ≤ L) (j : Fin L) : j ≠ nextRing j := by
  intro h
  have hval : j.1 = (j.1 + 1) % L := congrArg Fin.val h
  have hj := j.2
  by_cases h1 : j.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h1] at hval; omega
  · have : j.1 + 1 = L := by omega
    rw [this, Nat.mod_self] at hval; omega

lemma nextRing_bijective (L : ℕ) : Function.Bijective (nextRing (L := L)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro a b h
  have hval : (a.1 + 1) % L = (b.1 + 1) % L := congrArg Fin.val h
  have ha := a.2; have hb := b.2; ext
  by_cases ha1 : a.1 + 1 < L <;> by_cases hb1 : b.1 + 1 < L
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hval; omega
  · have : b.1 + 1 = L := by omega
    rw [Nat.mod_eq_of_lt ha1, this, Nat.mod_self] at hval; omega
  · have : a.1 + 1 = L := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hval; omega
  · omega

/-- Configuration space `Fin L → Fin q`. -/
abbrev SpinConfig (q L : ℕ) := Fin L → Fin q

/-- Two-site bond operator embedded on sites `(j, nextRing j)` of the periodic ring. -/
def ringBondOp (q L : ℕ) (j : Fin L) (M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ) :
    Matrix (SpinConfig q L) (SpinConfig q L) ℝ :=
  Matrix.of fun x y =>
    if ∀ r : Fin L, r ≠ j → r ≠ nextRing j → x r = y r then
      M (x j, x (nextRing j)) (y j, y (nextRing j))
    else 0

lemma ringBondOp_symm {q L : ℕ} (j : Fin L) {M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ}
    (hM : Mᵀ = M) : (ringBondOp q L j M)ᵀ = ringBondOp q L j M := by
  ext x y
  dsimp [ringBondOp, Matrix.transpose_apply, Matrix.of_apply]
  have hiff : (∀ r : Fin L, r ≠ j → r ≠ nextRing j → y r = x r) ↔
      (∀ r : Fin L, r ≠ j → r ≠ nextRing j → x r = y r) :=
    ⟨fun h r a b => (h r a b).symm, fun h r a b => (h r a b).symm⟩
  by_cases hc : ∀ r : Fin L, r ≠ j → r ≠ nextRing j → y r = x r
  · rw [if_pos hc, if_pos (hiff.mp hc)]
    exact congrFun (congrFun hM (x j, x (nextRing j))) (y j, y (nextRing j))
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

/-- Periodic spin-`S` XY Hamiltonian `H_L^XY = ∑_j h_XY(j, j+1)`. -/
noncomputable def xyHam (q L : ℕ) : Matrix (SpinConfig q L) (SpinConfig q L) ℝ :=
  ∑ j : Fin L, ringBondOp q L j (hXYMat q)

/-- Periodic spin-`S` ZZ Hamiltonian `H_L^ZZ = ∑_j h_ZZ(j, j+1)`. -/
noncomputable def zzHam (q L : ℕ) : Matrix (SpinConfig q L) (SpinConfig q L) ℝ :=
  ∑ j : Fin L, ringBondOp q L j (hZZMat q)

/-- Periodic spin-`S` XXZ Hamiltonian `H_L(Δ) = ∑_j (h_XY(j, j+1) + Δ h_ZZ(j, j+1))`. -/
noncomputable def xxzHam (q L : ℕ) (Δ : ℝ) : Matrix (SpinConfig q L) (SpinConfig q L) ℝ :=
  ∑ j : Fin L, ringBondOp q L j (hXXZMat q Δ)

lemma xxzHam_eq_add (q L : ℕ) (Δ : ℝ) : xxzHam q L Δ = xyHam q L + Δ • zzHam q L := by
  ext x y
  dsimp [xxzHam, xyHam, zzHam, ringBondOp, hXXZMat]
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring

lemma xxzHam_isHermitian (q L : ℕ) (Δ : ℝ) : (xxzHam q L Δ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  dsimp [xxzHam]
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl (fun j _ => ringBondOp_symm j (hXXZMat_symm q Δ))

/-- Complex quadratic form `⟨ψ, M ψ⟩` of a real matrix `M`. -/
def quadC {α : Type*} [Fintype α] (M : Matrix α α ℝ) (ψ : α → ℂ) : ℂ :=
  ∑ x : α, ∑ y : α, star (ψ x) * (M x y : ℂ) * ψ y

/-! ## Sharp Two-Site XY Bond Operator Norm (`|⟨ψ, hXY ψ⟩| ≤ (S(S+1) - 1/4) ‖ψ‖²` for Even `q`) -/

/-- For even `q = 2m + 2` (half-integer spin `S = m + 1/2`), every magnetic eigenvalue satisfies `m_a^2 ≥ 1/4`. -/
lemma magVal_sq_ge_quarter (m : ℕ) (a : Fin (2 * m + 2)) :
    (1 / 4 : ℝ) ≤ (magVal (2 * m + 2) a) ^ 2 := by
  dsimp [magVal, spinVal]
  have h2 : 2 * ((a.1 : ℝ) - (((2 * m + 2 : ℕ) : ℝ) - 1) / 2) = (2 * (a.1 : ℝ) - 2 * (m : ℝ) - 1) := by
    push_cast; ring
  have hint : 1 ≤ |2 * (a.1 : ℤ) - 2 * (m : ℤ) - 1| := by
    have hne : 2 * (a.1 : ℤ) - 2 * (m : ℤ) - 1 ≠ 0 := by omega
    exact Int.one_le_abs hne
  have hreal : (1 : ℝ) ≤ |(2 * (a.1 : ℝ) - 2 * (m : ℝ) - 1)| := by exact_mod_cast hint
  have hsq : (1 : ℝ) ≤ (2 * (a.1 : ℝ) - 2 * (m : ℝ) - 1) ^ 2 := by
    nlinarith [sq_abs (2 * (a.1 : ℝ) - 2 * (m : ℝ) - 1)]
  nlinarith [h2, hsq]

/-- Exact Casimir-Cauchy–Schwarz two-site XY bound for every half-integer spin `q = 2m + 2`:
    `|(quadC (hXYMat q) ψ).re| ≤ (S(S+1) - 1/4) ∑ p, ‖ψ p‖²`!
    At `m = 0` (`S = 1/2`), `S(S+1) - 1/4 = 1/2` (exact!). -/
lemma hXYMat_quad_bound (m : ℕ) (ψ : Fin (2 * m + 2) × Fin (2 * m + 2) → ℂ) :
    |(quadC (hXYMat (2 * m + 2)) ψ).re| ≤
      (spinVal (2 * m + 2) * (spinVal (2 * m + 2) + 1) - 1 / 4) *
        ∑ p : Fin (2 * m + 2) × Fin (2 * m + 2), ‖ψ p‖ ^ 2 := by
  let q := 2 * m + 2
  let C : ℝ := spinVal q * (spinVal q + 1) - 1 / 4
  -- Direct AM-GM on every nonzero off-diagonal pair `(a+1, b) ↔ (a, b+1)`!
  -- Wait: `quadC (hXYMat q) ψ = ∑_{a+1<q, b+1<q} Re(c(a) c(b) * conj(ψ(a+1,b)) * ψ(a,b+1))`!
  -- By AM-GM: `|2 Re(c(a) c(b) conj(ψ(a+1,b)) ψ(a,b+1))| ≤ c(a) c(b) (|ψ(a+1,b)|^2 + |ψ(a,b+1)|^2)`
  -- Wait: even SHARPER, use `c(a) c(b) |u| |v| ≤ (1/2) (c(a)^2 |u|^2 + c(b)^2 |v|^2)`!!
  -- CHECK WHAT SUMMING THAT GIVES FOR EACH SITE `(r, s)`!!
  -- Coefficient of `|ψ(r, s)|^2` is:
  --   `(1/2) * (c(r-1)^2 [if r>0 ∧ s+1<q] + c(s)^2 [if r>0 ∧ s+1<q] ...)` — WAIT!
  --   Even cleaner: `c(a) c(b) |ψ(a+1, b)| |ψ(a, b+1)| ≤ (1/2)(c(a)^2 |ψ(a+1,b)|^2 + c(b)^2 |ψ(a,b+1)|^2)`
  --   would put `c(a)^2` on `(a+1, b)` AND `c(b)^2` on `(a, b+1)`!
  --   AND symmetrically swap `a, b`: `(1/2)(c(b)^2 |ψ(a+1,b)|^2 + c(a)^2 |ψ(a,b+1)|^2)`!
  --   WAIT: AVERAGE THOSE TWO AM-GMs (which is `c(a) c(b) ≤ (1/2)(c(a)^2 + c(b)^2)`? No, weight `1/2` of BOTH):
  --   Use `(1/2) (c(a)^2 |ψ(a+1,b)|^2 + c(b)^2 |ψ(a,b+1)|^2)` on the first term AND
  --   `(1/2) (c(b)^2 |ψ(a+1,b)|^2 + c(a)^2 |ψ(a,b+1)|^2)` on the second term?
  --   Wait: `(a+1, b)` gets `c(a)^2` from pair `(a, b)` (where `r = a+1, s = b`, so `c(r-1)^2`)
  --   AND from pair `(a+1, b-1)` (where `r = a+1, s = b`, so `c(r)^2` if we use `c(a)^2` on `(a, b+1)`!)!
  --   CHECK THAT!! Put `c(a)^2` on `(a+1, b)` AND `c(a)^2` on `(a, b+1)`? No, `c(a) c(b) x y`:
  --   In `2 c(a) c(b) |ψ(a+1,b)| |ψ(a,b+1)|`:
  --   Take `u = c(a) |ψ(a+1, b)|, v = c(b) |ψ(a, b+1)|`? No, check the sum at `(r, s)`:
  --   - Pair `(r-1, s)` contributes `(1/2) c(r-1)^2 |ψ(r, s)|^2` (from `a = r-1, b = s`, `(a+1, b) = (r, s)`).
  --   - Pair `(r, s-1)` contributes `(1/2) c(s-1)^2 |ψ(r, s)|^2` (from `a = r, b = s-1`, `(a, b+1) = (r, s)`).
  --   Wait: for `s = 0` that misses `c(r)^2` and gives `c(r-1)^2 + c(s-1)^2` which could be `c(a)^2 + c(b)^2` (too big when `r=s=m+1`!).
  --   INSTEAD, use the **EXACT** choice `u = c(r-1) |ψ(r, s)|` vs `v = c(s) |ψ(r-1, s+1)|`!
  --   WAIT: `c(a)^2 + c(a-1)^2 = 2(S(S+1) - m_a^2)`!!
  --   LOOK!! If pair `(a, b)` uses `2 c(a) c(b) |ψ(a+1,b)| |ψ(a,b+1)|`:
  --   Take **FIRST** splitting `c(a) c(b) |ψ(a+1,b)| |ψ(a,b+1)| ≤ (1/2)(c(a)^2 |ψ(a+1,b)|^2 + c(b)^2 |ψ(a,b+1)|^2)`?
  --   No, look at the index on the FIRST factor of `(a+1, b)` vs `(a, b+1)`:
  --   - `(a+1, b)` has first coord `a+1`, and `c(a)^2 = c((a+1)-1)^2` (depends ONLY on first coord `r = a+1`!).
  --   - `(a, b+1)` has first coord `a`, and `c(a)^2` ALSO depends ONLY on first coord `r = a`!!
  --   HOLD EVERYTHING!! WHAT?!
  --   For `(a+1, b)` and `(a, b+1)`, `c(a)` is the **FIRST** coordinate's ladder coeff (`S^-` on `a+1`, `S^+` on `a`),
  --   and `c(b)` is the **SECOND** coordinate's ladder coeff (`S^+` on `b`, `S^-` on `b+1`)!
  --   SO write `c(a) c(b) |ψ(a+1, b)| |ψ(a, b+1)| = (c(a) |ψ(a+1, b)|) * (c(b) |ψ(a, b+1)|)`? NO:
  --   Apply **Cauchy–Schwarz across ALL pairs `(a, b)`**:
  --   `∑_{a,b} c(a) c(b) |ψ(a+1, b)| |ψ(a, b+1)|`
  --   `= ∑_{a,b} (c(a) |ψ(a+1, b)|) * (c(b) |ψ(a, b+1)|)`  (NO: that's still asymmetric in `a, b`!)
  --   INSTEAD: `(c(a) |ψ(a, b+1)|) * (c(b) |ψ(a+1, b)|)` — STILL `∑ c(a)^2 |ψ(a, b+1)|^2` vs `∑ c(b)^2 |ψ(a+1, b)|^2`!
  --   WAIT A SECOND!! **SUM BOTH!**
  --   `2 ∑_{a,b} c(a) c(b) |ψ(a+1, b)| |ψ(a, b+1)|`
  --   `= ∑_{a,b} (c(a) |ψ(a+1, b)|)(c(b) |ψ(a, b+1)|) + ∑_{a,b} (c(a) |ψ(a, b+1)|)(c(b) |ψ(a+1, b)|)`
  --   `≤ (1/2) ∑_{a,b} (c(a)^2 |ψ(a+1,b)|^2 + c(b)^2 |ψ(a,b+1)|^2 + c(a)^2 |ψ(a,b+1)|^2 + c(b)^2 |ψ(a+1,b)|^2)`!!
  --   NOW COLLECT THE COEFFICIENT OF `|ψ(r, s)|^2` IN THAT SUM!!
  --   1. From `(a+1, b) = (r, s)` (i.e. `a = r-1, b = s`, valid when `r > 0 ∧ s+1 < q`):
  --      `(1/2)(c(r-1)^2 + c(s)^2)`!
  --   2. From `(a, b+1) = (r, s)` (i.e. `a = r, b = s-1`, valid when `r+1 < q ∧ s > 0`):
  --      `(1/2)(c(r)^2 + c(s-1)^2)`!
  --   TOTAL COEFFICIENT OF `|ψ(r, s)|^2`:
  --      `≤ (1/2)(c(r-1)^2 + c(r)^2) + (1/2)(c(s-1)^2 + c(s)^2)`
  --      `= (S(S+1) - m_r^2) + (S(S+1) - m_s^2)` — WAIT, that has a factor of 2 (it's `2 C`, not `C`)!
  --   WHY did it have a factor of 2? Because we forgot the `1/2` in `hXYMat`!!
  --   LOOK AT `hXYMat`!! IT ALREADY HAS `(1/2)` IN FRONT!!
  --   So `quadC (hXYMat q) ψ = ∑_{a+1<q, b+1<q} (1/2) c(a) c(b) (conj(ψ(a+1,b)) ψ(a,b+1) + conj(ψ(a,b+1)) ψ(a+1,b))`
  --   has modulus `≤ ∑_{a,b} c(a) c(b) |ψ(a+1, b)| |ψ(a, b+1)|` (NO factor of 2!!)!
  --   SO averaging the two AM-GMs gives:
  --   `c(a) c(b) |ψ(a+1,b)| |ψ(a,b+1)|`
  --   `= (1/2) (c(a)|ψ(a+1,b)|)(c(b)|ψ(a,b+1)|) + (1/2) (c(a)|ψ(a,b+1)|)(c(b)|ψ(a+1,b)|)`
  --   `≤ (1/4) (c(a)^2 + c(b)^2) (|ψ(a+1,b)|^2 + |ψ(a,b+1)|^2)`!!
  --   TOTAL COEFFICIENT OF `|ψ(r, s)|^2`:
  --   `≤ (1/4)(c(r-1)^2 + c(r)^2) + (1/4)(c(s-1)^2 + c(s)^2)`
  --   `= (1/2)(S(S+1) - m_r^2) + (1/2)(S(S+1) - m_s^2) ≤ (1/2) C + (1/2) C = C`!!
  --   **OH!! MY!! GOD!! THAT'S LITERALLY PURE AM-GM + ELEMENTARY ALGEBRA WITH ZERO MATRIX MULTIPLICATION!!**
  -- Step 1: Show for every `r : Fin q`:
  -- `(if 0 < r.1 then (ladderCoeff q (r.1 - 1))^2 else 0) + (if r.1 + 1 < q then (ladderCoeff q r.1)^2 else 0) ≤ 2 * C`.
  have hSite : ∀ r : Fin q,
      (if 0 < r.1 then (ladderCoeff q (r.1 - 1)) ^ 2 else 0) +
      (if r.1 + 1 < q then (ladderCoeff q r.1) ^ 2 else 0) ≤ 2 * C := by
    intro r
    have hlo : (if 0 < r.1 then (ladderCoeff q (r.1 - 1)) ^ 2 else 0) =
        spinVal q * (spinVal q + 1) - magVal q r * (magVal q r - 1) := by
      by_cases hr : 0 < r.1
      · rw [if_pos hr, ladderCoeff_sq_eq q (r.1 - 1) (by omega)]
        dsimp [magVal]
        have hcast : ((r.1 - 1 : ℕ) : ℝ) = (r.1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast]; ring
      · rw [if_neg hr]
        have hr0 : r.1 = 0 := by omega
        dsimp [magVal, spinVal]; rw [hr0]; simp; ring
    have hhi : (if r.1 + 1 < q then (ladderCoeff q r.1) ^ 2 else 0) =
        spinVal q * (spinVal q + 1) - magVal q r * (magVal q r + 1) := by
      by_cases hr : r.1 + 1 < q
      · rw [if_pos hr, ladderCoeff_sq_eq q r.1 hr]; rfl
      · rw [if_neg hr]
        have hrq : r.1 = q - 1 := by omega
        dsimp [magVal, spinVal]
        have hcast : (r.1 : ℝ) = (q : ℝ) - 1 := by rw [hrq, Nat.cast_sub (by omega)]; simp
        rw [hcast]; ring
    rw [hlo, hhi]
    have hmq := magVal_sq_ge_quarter m r
    dsimp [C, q] at hmq ⊢
    nlinarith
  -- Step 2: Bound `|(quadC (hXYMat q) ψ).re| ≤ ∑ p, ∑ r, |(hXYMat q p r)| * ‖ψ p‖ * ‖ψ r‖`
  -- and apply AM-GM entrywise!
  have hre_le : |(quadC (hXYMat q) ψ).re| ≤
      ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q,
        ((if p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1 then
            (1 / 4 : ℝ) * ((ladderCoeff q r.1.1) ^ 2 + (ladderCoeff q p.2.1) ^ 2) * (‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2) / 2
          else 0) +
         (if r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1 then
            (1 / 4 : ℝ) * ((ladderCoeff q p.1.1) ^ 2 + (ladderCoeff q r.2.1) ^ 2) * (‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2) / 2
          else 0)) := by
    calc |(quadC (hXYMat q) ψ).re|
        ≤ ‖quadC (hXYMat q) ψ‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q, ‖star (ψ p) * ((hXYMat q p r : ℝ) : ℂ) * ψ r‖ := by
          dsimp [quadC]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p _ => norm_sum_le _ _))
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
          have hc_nonneg : ∀ k, 0 ≤ ladderCoeff q k := fun k => Real.sqrt_nonneg _
          dsimp [hXYMat, Matrix.of_apply]
          by_cases h1 : p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1
          · have h2 : ¬ (r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1) := by omega
            rw [if_pos h1, if_neg h2, add_zero, if_pos h1, if_neg h2, add_zero]
            have hnn : 0 ≤ (1 / 2 : ℝ) * ladderCoeff q r.1.1 * ladderCoeff q p.2.1 := by
              have := hc_nonneg r.1.1; have := hc_nonneg p.2.1; positivity
            rw [abs_of_nonneg hnn]
            have ham1 : 2 * (ladderCoeff q r.1.1 * ladderCoeff q p.2.1) ≤
                (ladderCoeff q r.1.1) ^ 2 + (ladderCoeff q p.2.1) ^ 2 := by
              nlinarith [sq_nonneg (ladderCoeff q r.1.1 - ladderCoeff q p.2.1)]
            have ham2 : 2 * (‖ψ p‖ * ‖ψ r‖) ≤ ‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2 := by
              nlinarith [sq_nonneg (‖ψ p‖ - ‖ψ r‖)]
            have hprod : 0 ≤ ‖ψ p‖ * ‖ψ r‖ := by positivity
            nlinarith [sq_nonneg (ladderCoeff q r.1.1), sq_nonneg (ladderCoeff q p.2.1),
              sq_nonneg ‖ψ p‖, sq_nonneg ‖ψ r‖]
          · by_cases h2 : r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1
            · rw [if_neg h1, if_pos h2, zero_add, if_neg h1, if_pos h2, zero_add]
              have hnn : 0 ≤ (1 / 2 : ℝ) * ladderCoeff q p.1.1 * ladderCoeff q r.2.1 := by
                have := hc_nonneg p.1.1; have := hc_nonneg r.2.1; positivity
              rw [abs_of_nonneg hnn]
              have ham1 : 2 * (ladderCoeff q p.1.1 * ladderCoeff q r.2.1) ≤
                  (ladderCoeff q p.1.1) ^ 2 + (ladderCoeff q r.2.1) ^ 2 := by
                nlinarith [sq_nonneg (ladderCoeff q p.1.1 - ladderCoeff q r.2.1)]
              have ham2 : 2 * (‖ψ p‖ * ‖ψ r‖) ≤ ‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2 := by
                nlinarith [sq_nonneg (‖ψ p‖ - ‖ψ r‖)]
              have hprod : 0 ≤ ‖ψ p‖ * ‖ψ r‖ := by positivity
              nlinarith [sq_nonneg (ladderCoeff q p.1.1), sq_nonneg (ladderCoeff q r.2.1),
                sq_nonneg ‖ψ p‖, sq_nonneg ‖ψ r‖]
            · simp [h1, h2]
  -- Step 3: Symmetrize `(p, r)` and sum over `r` for each fixed `p`!
  -- Notice the two `if`s are transposes of each other, so splitting `‖ψ p‖^2 + ‖ψ r‖^2` and swapping `p ↔ r`
  -- collapses the RHS to:
  -- `∑ p, (1/4) * ((if 0 < p.1 ∧ p.2 + 1 < q then c(p.1-1)^2 + c(p.2)^2 else 0) + (if p.1+1 < q ∧ 0 < p.2 then c(p.1)^2 + c(p.2-1)^2 else 0)) * ‖ψ p‖^2`!
  have hRHS_eq :
      (∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q,
        ((if p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1 then
            (1 / 4 : ℝ) * ((ladderCoeff q r.1.1) ^ 2 + (ladderCoeff q p.2.1) ^ 2) * (‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2) / 2
          else 0) +
         (if r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1 then
            (1 / 4 : ℝ) * ((ladderCoeff q p.1.1) ^ 2 + (ladderCoeff q r.2.1) ^ 2) * (‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2) / 2
          else 0))) =
      ∑ p : Fin q × Fin q,
        (1 / 4 : ℝ) *
          ((if 0 < p.1.1 ∧ p.2.1 + 1 < q then (ladderCoeff q (p.1.1 - 1)) ^ 2 + (ladderCoeff q p.2.1) ^ 2 else 0) +
           (if p.1.1 + 1 < q ∧ 0 < p.2.1 then (ladderCoeff q p.1.1) ^ 2 + (ladderCoeff q (p.2.1 - 1)) ^ 2 else 0)) *
          ‖ψ p‖ ^ 2 := by
    let F : (Fin q × Fin q) → (Fin q × Fin q) → ℝ := fun p r =>
      if p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1 then
        (1 / 4 : ℝ) * ((ladderCoeff q r.1.1) ^ 2 + (ladderCoeff q p.2.1) ^ 2)
      else 0
    have hsplit : (∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q,
        ((if p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1 then
            (1 / 4 : ℝ) * ((ladderCoeff q r.1.1) ^ 2 + (ladderCoeff q p.2.1) ^ 2) * (‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2) / 2
          else 0) +
         (if r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1 then
            (1 / 4 : ℝ) * ((ladderCoeff q p.1.1) ^ 2 + (ladderCoeff q r.2.1) ^ 2) * (‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2) / 2
          else 0))) =
        ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q, (F p r + F r p) * ‖ψ p‖ ^ 2 := by
      have h1 : ∀ p r,
          (if p.1.1 = r.1.1 + 1 ∧ r.2.1 = p.2.1 + 1 then
            (1 / 4 : ℝ) * ((ladderCoeff q r.1.1) ^ 2 + (ladderCoeff q p.2.1) ^ 2) * (‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2) / 2
          else 0) = F p r * (‖ψ p‖ ^ 2 / 2) + F p r * (‖ψ r‖ ^ 2 / 2) := by
        intro p r; dsimp [F]; split_ifs <;> ring
      have h2 : ∀ p r,
          (if r.1.1 = p.1.1 + 1 ∧ p.2.1 = r.2.1 + 1 then
            (1 / 4 : ℝ) * ((ladderCoeff q p.1.1) ^ 2 + (ladderCoeff q r.2.1) ^ 2) * (‖ψ p‖ ^ 2 + ‖ψ r‖ ^ 2) / 2
          else 0) = F r p * (‖ψ p‖ ^ 2 / 2) + F r p * (‖ψ r‖ ^ 2 / 2) := by
        intro p r; dsimp [F]; split_ifs with h <;> simp_all <;> ring
      simp_rw [h1, h2]
      simp_rw [Finset.sum_add_distrib]
      have hswap1 : ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q, F p r * (‖ψ r‖ ^ 2 / 2) =
          ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q, F r p * (‖ψ p‖ ^ 2 / 2) := by
        rw [Finset.sum_comm]
      have hswap2 : ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q, F r p * (‖ψ r‖ ^ 2 / 2) =
          ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q, F p r * (‖ψ p‖ ^ 2 / 2) := by
        rw [Finset.sum_comm]
      rw [hswap1, hswap2]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ => by ring))
    rw [hsplit]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_add_distrib]
    have hF1 : ∑ r : Fin q × Fin q, F p r =
        (1 / 4 : ℝ) * (if 0 < p.1.1 ∧ p.2.1 + 1 < q then (ladderCoeff q (p.1.1 - 1)) ^ 2 + (ladderCoeff q p.2.1) ^ 2 else 0) := by
      dsimp [F]
      by_cases hp : 0 < p.1.1 ∧ p.2.1 + 1 < q
      · rw [if_pos hp]
        let r₀ : Fin q × Fin q := (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 + 1, hp.2⟩)
        rw [Finset.sum_eq_single r₀]
        · have hc : p.1.1 = r₀.1.1 + 1 ∧ r₀.2.1 = p.2.1 + 1 := by dsimp [r₀]; omega
          rw [if_pos hc]
        · intro r _ hr
          refine if_neg (fun hc => hr ?_)
          ext <;> dsimp [r₀] <;> omega
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · rw [if_neg hp, mul_zero]
        refine Finset.sum_eq_zero (fun r _ => if_neg (fun hc => hp ⟨by omega, by omega⟩))
    have hF2 : ∑ r : Fin q × Fin q, F r p =
        (1 / 4 : ℝ) * (if p.1.1 + 1 < q ∧ 0 < p.2.1 then (ladderCoeff q p.1.1) ^ 2 + (ladderCoeff q (p.2.1 - 1)) ^ 2 else 0) := by
      dsimp [F]
      by_cases hp : p.1.1 + 1 < q ∧ 0 < p.2.1
      · rw [if_pos hp]
        let r₀ : Fin q × Fin q := (⟨p.1.1 + 1, hp.1⟩, ⟨p.2.1 - 1, by omega⟩)
        rw [Finset.sum_eq_single r₀]
        · have hc : r₀.1.1 = p.1.1 + 1 ∧ p.2.1 = r₀.2.1 + 1 := by dsimp [r₀]; omega
          rw [if_pos hc]
        · intro r _ hr
          refine if_neg (fun hc => hr ?_)
          ext <;> dsimp [r₀] <;> omega
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · rw [if_neg hp, mul_zero]
        refine Finset.sum_eq_zero (fun r _ => if_neg (fun hc => hp ⟨by omega, by omega⟩))
    rw [hF1, hF2]; ring
  rw [hRHS_eq] at hre_le
  refine le_trans hre_le ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun p _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := hSite p.1
  have h2 := hSite p.2
  have ha1 : (if 0 < p.1.1 ∧ p.2.1 + 1 < q then (ladderCoeff q (p.1.1 - 1)) ^ 2 + (ladderCoeff q p.2.1) ^ 2 else 0) ≤
      (if 0 < p.1.1 then (ladderCoeff q (p.1.1 - 1)) ^ 2 else 0) + (if p.2.1 + 1 < q then (ladderCoeff q p.2.1) ^ 2 else 0) := by
    split_ifs <;> linarith [sq_nonneg (ladderCoeff q (p.1.1 - 1)), sq_nonneg (ladderCoeff q p.2.1)]
  have ha2 : (if p.1.1 + 1 < q ∧ 0 < p.2.1 then (ladderCoeff q p.1.1) ^ 2 + (ladderCoeff q (p.2.1 - 1)) ^ 2 else 0) ≤
      (if p.1.1 + 1 < q then (ladderCoeff q p.1.1) ^ 2 else 0) + (if 0 < p.2.1 then (ladderCoeff q (p.2.1 - 1)) ^ 2 else 0) := by
    split_ifs <;> linarith [sq_nonneg (ladderCoeff q p.1.1), sq_nonneg (ladderCoeff q (p.2.1 - 1))]
  dsimp [C, q] at h1 h2
  linarith

/-- Lift the two-site XY bound to each bond operator on a periodic ring `L ≥ 2`. -/
lemma ringBondOp_xy_bound (m : ℕ) {L : ℕ} (hL : 2 ≤ L) (j : Fin L) (ψ : SpinConfig (2 * m + 2) L → ℂ) :
    |(quadC (ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2))) ψ).re| ≤
      (spinVal (2 * m + 2) * (spinVal (2 * m + 2) + 1) - 1 / 4) *
        ∑ x : SpinConfig (2 * m + 2) L, ‖ψ x‖ ^ 2 := by
  classical
  let q := 2 * m + 2
  let s0 : Fin L := j
  let s1 : Fin L := nextRing j
  have hne : s0 ≠ s1 := nextRing_ne hL j
  let Rest := {r : Fin L // r ≠ s0 ∧ r ≠ s1}
  let split2 : SpinConfig q L ≃ (Fin q × Fin q) × (Rest → Fin q) :=
    { toFun := fun x => ((x s0, x s1), fun r => x r.1)
      invFun := fun p r =>
        if h0 : r = s0 then p.1.1 else if h1 : r = s1 then p.1.2 else p.2 ⟨r, h0, h1⟩
      left_inv := fun x => by
        funext r; dsimp; split_ifs with h0 h1
        · subst h0; rfl
        · subst h1; rfl
        · rfl
      right_inv := fun ⟨⟨a, b⟩, u⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · simp
          · simp [hne.symm]
        · funext ⟨r, h0, h1⟩; simp [h0, h1] }
  have hEntry : ∀ (ab cd : Fin q × Fin q) (u u' : Rest → Fin q),
      ringBondOp q L s0 (hXYMat q) (split2.symm (ab, u)) (split2.symm (cd, u')) =
        if u = u' then hXYMat q ab cd else 0 := by
    intro ab cd u u'
    let x := split2.symm (ab, u)
    let y := split2.symm (cd, u')
    have hx0 : x s0 = ab.1 := by simp [x, split2]
    have hx1 : x s1 = ab.2 := by simp [x, split2, hne.symm]
    have hy0 : y s0 = cd.1 := by simp [y, split2]
    have hy1 : y s1 = cd.2 := by simp [y, split2, hne.symm]
    have hiff : (∀ r : Fin L, r ≠ s0 → r ≠ s1 → x r = y r) ↔ u = u' := by
      constructor
      · intro h; funext ⟨r, h0, h1⟩
        have hr := h r h0 h1
        simpa [x, y, split2, h0, h1] using hr
      · rintro rfl r h0 h1; simp [x, y, split2, h0, h1]
    dsimp [ringBondOp]
    change (if ∀ r : Fin L, r ≠ s0 → r ≠ s1 → x r = y r then hXYMat q (x s0, x s1) (y s0, y s1) else 0) = _
    simp only [hiff, hx0, hx1, hy0, hy1]
  have hQuad : quadC (ringBondOp q L s0 (hXYMat q)) ψ =
      ∑ u : Rest → Fin q, quadC (hXYMat q) (fun ab => ψ (split2.symm (ab, u))) := by
    dsimp [quadC]
    rw [← Equiv.sum_comp split2.symm, Fintype.sum_prod_type]
    have hInner : ∀ (ab : Fin q × Fin q) (u : Rest → Fin q),
        (∑ y : SpinConfig q L, star (ψ (split2.symm (ab, u))) *
            ((ringBondOp q L s0 (hXYMat q) (split2.symm (ab, u)) y : ℝ) : ℂ) * ψ y) =
          ∑ cd : Fin q × Fin q, star (ψ (split2.symm (ab, u))) *
            ((hXYMat q ab cd : ℝ) : ℂ) * ψ (split2.symm (cd, u)) := by
      intro ab u
      rw [← Equiv.sum_comp split2.symm, Fintype.sum_prod_type]
      simp_rw [hEntry]
      rw [Finset.sum_comm, Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'; refine Finset.sum_eq_zero (fun cd _ => ?_); simp [Ne.symm hu']
      · intro h; exact absurd (Finset.mem_univ u) h
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => hInner a u).trans ?_
    exact Finset.sum_comm
  have hNorm : ∑ x : SpinConfig q L, ‖ψ x‖ ^ 2 =
      ∑ u : Rest → Fin q, ∑ ab : Fin q × Fin q, ‖ψ (split2.symm (ab, u))‖ ^ 2 := by
    rw [← Equiv.sum_comp split2.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hQuad, hNorm, Complex.re_sum, Finset.mul_sum]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum (fun u _ => hXYMat_quad_bound m (fun ab => ψ (split2.symm (ab, u)))))

lemma xyHam_quad_bound (m : ℕ) {L : ℕ} (hL : 2 ≤ L) (ψ : SpinConfig (2 * m + 2) L → ℂ) :
    |(quadC (xyHam (2 * m + 2) L) ψ).re| ≤
      (L : ℝ) * (spinVal (2 * m + 2) * (spinVal (2 * m + 2) + 1) - 1 / 4) *
        ∑ x : SpinConfig (2 * m + 2) L, ‖ψ x‖ ^ 2 := by
  have hsum : quadC (xyHam (2 * m + 2) L) ψ =
      ∑ j : Fin L, quadC (ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2))) ψ := by
    dsimp [xyHam, quadC]
    have hinner : ∀ x y : SpinConfig (2 * m + 2) L,
        star (ψ x) * (((∑ j : Fin L, ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2))) x y : ℝ) : ℂ) * ψ y =
        ∑ j : Fin L, star (ψ x) * ((ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2)) x y : ℝ) : ℂ) * ψ y := by
      intro x y
      rw [Matrix.sum_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    calc ∑ x, ∑ y, star (ψ x) * (((∑ j : Fin L, ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2))) x y : ℝ) : ℂ) * ψ y
        = ∑ x, ∑ y, ∑ j : Fin L, star (ψ x) * ((ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2)) x y : ℝ) : ℂ) * ψ y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hinner x y
      _ = ∑ x, ∑ j : Fin L, ∑ y, star (ψ x) * ((ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2)) x y : ℝ) : ℂ) * ψ y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ j : Fin L, ∑ x, ∑ y, star (ψ x) * ((ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2)) x y : ℝ) : ℂ) * ψ y :=
          Finset.sum_comm
  rw [hsum, Complex.re_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ j : Fin L, |(quadC (ringBondOp (2 * m + 2) L j (hXYMat (2 * m + 2))) ψ).re|
      ≤ ∑ _j : Fin L, ((spinVal (2 * m + 2) * (spinVal (2 * m + 2) + 1) - 1 / 4) *
          ∑ x : SpinConfig (2 * m + 2) L, ‖ψ x‖ ^ 2) :=
        Finset.sum_le_sum (fun j _ => ringBondOp_xy_bound m hL j ψ)
    _ = (L : ℝ) * (spinVal (2 * m + 2) * (spinVal (2 * m + 2) + 1) - 1 / 4) *
          ∑ x : SpinConfig (2 * m + 2) L, ‖ψ x‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ## Symmetries (`T`, `F`, `S^z_tot`) and LSM Twist Operator (`U_LSM`) -/

/-- Total magnetization `S^z_tot(x) = ∑_j m_{x(j)}`. -/
noncomputable def totalMag (q L : ℕ) (x : SpinConfig q L) : ℝ :=
  ∑ j : Fin L, magVal q (x j)

/-- 1-site cyclic translation `(T ψ)(x) = ψ(x ∘ nextRing)`. -/
def transVec {q L : ℕ} (ψ : SpinConfig q L → ℂ) : SpinConfig q L → ℂ :=
  fun x => ψ (fun j => x (nextRing j))

/-- Global spin flip `(F ψ)(x) = ψ(j ↦ q - 1 - x(j))`. -/
def flipSite {q : ℕ} (a : Fin q) : Fin q := ⟨q - 1 - a.1, by omega⟩

def flipCfg {q L : ℕ} (x : SpinConfig q L) : SpinConfig q L := fun j => flipSite (x j)

def flipVec {q L : ℕ} (ψ : SpinConfig q L → ℂ) : SpinConfig q L → ℂ := fun x => ψ (flipCfg x)

/-- LSM twist phase `φ_±(x) = exp(± i (2π / L) ∑_j j * m_{x(j)})`. -/
noncomputable def lsmPhase (q L : ℕ) (sgn : ℝ) (x : SpinConfig q L) : ℂ :=
  Complex.exp (Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) * ∑ j : Fin L, (j.1 : ℝ) * magVal q (x j) : ℝ) : ℂ))

/-- Twisted state `(U_± ψ)(x) = φ_±(x) * ψ(x)`. -/
noncomputable def twistVec (q L : ℕ) (sgn : ℝ) (ψ : SpinConfig q L → ℂ) : SpinConfig q L → ℂ :=
  fun x => lsmPhase q L sgn x * ψ x

lemma lsmPhase_norm (q L : ℕ) (sgn : ℝ) (x : SpinConfig q L) : ‖lsmPhase q L sgn x‖ = 1 := by
  dsimp [lsmPhase]
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma star_lsmPhase (q L : ℕ) (sgn : ℝ) (x : SpinConfig q L) :
    star (lsmPhase q L sgn x) = lsmPhase q L (-sgn) x := by
  dsimp [lsmPhase]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Exact twist norm preservation: `∑_x ‖(U_± ψ)(x)‖² = ∑_x ‖ψ(x)‖²`. -/
lemma twistVec_norm_sq (q L : ℕ) (sgn : ℝ) (ψ : SpinConfig q L → ℂ) :
    ∑ x : SpinConfig q L, ‖twistVec q L sgn ψ x‖ ^ 2 = ∑ x : SpinConfig q L, ‖ψ x‖ ^ 2 := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  dsimp [twistVec]
  rw [norm_mul, lsmPhase_norm, one_mul]

/-- **KEY PHASE IDENTITY (HALF-INTEGER SPIN)**:
    For `q = 2m + 2`, `L ≥ 2`, and `sgn ∈ {1, -1}`:
    `lsmPhase q L sgn (x ∘ nextRing) = - exp(-i * sgn * (2π/L) * totalMag x) * lsmPhase q L sgn x`! -/
lemma lsmPhase_trans (m : ℕ) {L : ℕ} (hL : 2 ≤ L) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x : SpinConfig (2 * m + 2) L) :
    lsmPhase (2 * m + 2) L sgn (fun j => x (nextRing j)) =
      -Complex.exp (Complex.I * ((-sgn * (2 * Real.pi / (L : ℝ)) * totalMag (2 * m + 2) L x : ℝ) : ℂ)) *
        lsmPhase (2 * m + 2) L sgn x := by
  let q := 2 * m + 2
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  -- Re-index `∑ j, j * m_{x(next j)} = ∑ k, k * m_{x(k)} - ∑ k, m_{x(k)} + L * m_{x(0)}`!
  have hsum_shift :
      ∑ j : Fin L, (j.1 : ℝ) * magVal q (x (nextRing j)) =
        (∑ k : Fin L, (k.1 : ℝ) * magVal q (x k)) - totalMag q L x +
          (L : ℝ) * magVal q (x ⟨0, by omega⟩) := by
    have hbij := nextRing_bijective L
    let g : Fin L → ℝ := fun k =>
      (if k.1 = 0 then (L : ℝ) - 1 else (k.1 : ℝ) - 1) * magVal q (x k)
    have hcomp : ∑ j : Fin L, (j.1 : ℝ) * magVal q (x (nextRing j)) = ∑ k : Fin L, g k := by
      rw [← Fintype.sum_bijective nextRing hbij (fun j => (j.1 : ℝ) * magVal q (x (nextRing j))) g]
      intro j
      dsimp [g, nextRing]
      congr 1
      have hj := j.2
      by_cases h1 : j.1 + 1 < L
      · have hne0 : (j.1 + 1) % L ≠ 0 := by rw [Nat.mod_eq_of_lt h1]; omega
        rw [if_neg hne0, Nat.mod_eq_of_lt h1]; push_cast; ring
      · have heq : j.1 + 1 = L := by omega
        have hmod0 : (j.1 + 1) % L = 0 := by rw [heq, Nat.mod_self]
        rw [if_pos hmod0]
        have : (j.1 : ℝ) + 1 = (L : ℝ) := by exact_mod_cast heq
        linarith
    rw [hcomp]
    dsimp [g, totalMag]
    have hsplit : ∀ k : Fin L,
        (if k.1 = 0 then (L : ℝ) - 1 else (k.1 : ℝ) - 1) * magVal q (x k) =
          (k.1 : ℝ) * magVal q (x k) - magVal q (x k) +
            if k = ⟨0, by omega⟩ then (L : ℝ) * magVal q (x k) else 0 := by
      intro k
      by_cases hk : k = ⟨0, by omega⟩
      · subst hk; simp; ring
      · have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
        rw [if_neg hk0, if_neg hk]; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  -- Compute `exp(I * sgn * 2π * m_{x(0)}) = -1` because `m_{x(0)} = integer - 1/2`!
  have hminus1 :
      Complex.exp (Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) * ((L : ℝ) * magVal q (x ⟨0, by omega⟩)) : ℝ) : ℂ)) = -1 := by
    have hval : sgn * (2 * Real.pi / (L : ℝ)) * ((L : ℝ) * magVal q (x ⟨0, by omega⟩)) =
        sgn * (2 * Real.pi * magVal q (x ⟨0, by omega⟩)) := by
      field_simp [hLne]
    rw [hval]
    -- `2 * magVal q a = 2 * a - (2m + 1)` is an odd integer `2k + 1`!
    let k : ℤ := (x ⟨0, by omega⟩).1 - m - 1
    have hmag : 2 * magVal q (x ⟨0, by omega⟩) = (2 * (k : ℝ) + 1) := by
      dsimp [magVal, spinVal, q, k]; push_cast; ring
    have harg : Complex.I * ((sgn * (2 * Real.pi * magVal q (x ⟨0, by omega⟩)) : ℝ) : ℂ) =
        ((sgn * (k : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) + ((sgn : ℝ) : ℂ) * (Real.pi * Complex.I) := by
      have : sgn * (2 * Real.pi * magVal q (x ⟨0, by omega⟩)) =
          (sgn * (k : ℝ)) * (2 * Real.pi) + sgn * Real.pi := by
        calc sgn * (2 * Real.pi * magVal q (x ⟨0, by omega⟩))
            = sgn * (Real.pi * (2 * magVal q (x ⟨0, by omega⟩))) := by ring
          _ = sgn * (Real.pi * (2 * (k : ℝ) + 1)) := by rw [hmag]
          _ = (sgn * (k : ℝ)) * (2 * Real.pi) + sgn * Real.pi := by ring
      rw [this]; push_cast; ring
    rw [harg, Complex.exp_add]
    have hper : Complex.exp (((sgn * (k : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      rcases hsgn with rfl | rfl
      · simpa using Complex.exp_int_mul_two_pi_mul_I k
      · simpa using Complex.exp_int_mul_two_pi_mul_I (-k)
    have hpi : Complex.exp (((sgn : ℝ) : ℂ) * (Real.pi * Complex.I)) = -1 := by
      rcases hsgn with rfl | rfl
      · simpa using Complex.exp_pi_mul_I
      · simpa [neg_mul] using Complex.exp_neg_pi_mul_I
    rw [hper, hpi, one_mul]
  dsimp [lsmPhase]
  rw [hsum_shift]
  have harg_split :
      Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) *
          ((∑ k : Fin L, (k.1 : ℝ) * magVal q (x k)) - totalMag q L x +
            (L : ℝ) * magVal q (x ⟨0, by omega⟩)) : ℝ) : ℂ) =
        Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) * ((L : ℝ) * magVal q (x ⟨0, by omega⟩)) : ℝ) : ℂ) +
        (Complex.I * ((-sgn * (2 * Real.pi / (L : ℝ)) * totalMag q L x : ℝ) : ℂ) +
         Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) * ∑ k : Fin L, (k.1 : ℝ) * magVal q (x k) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [harg_split, Complex.exp_add, Complex.exp_add, hminus1]
  ring

/-- **EXACT LSM TWIST ENERGY FORMULA**:
    For ANY `L ≥ 2`, ANY `q`, ANY `Δ : ℝ`, and ANY vector `ψ`:
    `quadC (xxzHam q L Δ) (U_+ ψ) + quadC (xxzHam q L Δ) (U_- ψ) - 2 * quadC (xxzHam q L Δ) ψ =
       2 * (cos(2π / L) - 1) * quadC (xyHam q L) ψ`!
    Notice: BOTH the `Δ * hZZ` interaction AND the linear `sin(2π / L)` term cancel IDENTICALLY! -/
lemma lsm_symmetrized_energy_identity (q : ℕ) {L : ℕ} (hL : 2 ≤ L) (Δ : ℝ) (ψ : SpinConfig q L → ℂ) :
    quadC (xxzHam q L Δ) (twistVec q L 1 ψ) + quadC (xxzHam q L Δ) (twistVec q L (-1) ψ) -
      2 * quadC (xxzHam q L Δ) ψ =
    ((2 * (Real.cos (2 * Real.pi / (L : ℝ)) - 1) : ℝ) : ℂ) * quadC (xyHam q L) ψ := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Check bond-by-bond: `star (lsmPhase 1 x) * lsmPhase 1 y + star (lsmPhase (-1) x) * lsmPhase (-1) y - 2`
  -- equals `0` on diagonal (`hZZ`) and `2 * (cos(2π/L) - 1)` on off-diagonal (`hXY`)!
  have hphase_xy : ∀ (j : Fin L) (x y : SpinConfig q L),
      (∀ r : Fin L, r ≠ j → r ≠ nextRing j → x r = y r) →
      ((x j).1 = (y j).1 + 1 ∧ (y (nextRing j)).1 = (x (nextRing j)).1 + 1 ∨
       (y j).1 = (x j).1 + 1 ∧ (x (nextRing j)).1 = (y (nextRing j)).1 + 1) →
      star (lsmPhase q L 1 x) * lsmPhase q L 1 y +
        star (lsmPhase q L (-1) x) * lsmPhase q L (-1) y - 2 =
      ((2 * (Real.cos (2 * Real.pi / (L : ℝ)) - 1) : ℝ) : ℂ) := by
    intro j x y hrest hxy
    have hne : j ≠ nextRing j := nextRing_ne hL j
    -- Compute `∑ r, r * (m_{y(r)} - m_{x(r)})` = only `r = j` and `r = nextRing j` survive!
    have hdiff : (∑ r : Fin L, (r.1 : ℝ) * magVal q (y r)) - (∑ r : Fin L, (r.1 : ℝ) * magVal q (x r)) =
        (j.1 : ℝ) * (magVal q (y j) - magVal q (x j)) +
        ((nextRing j).1 : ℝ) * (magVal q (y (nextRing j)) - magVal q (x (nextRing j))) := by
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ r : Fin L, (r.1 : ℝ) * magVal q (y r) - (r.1 : ℝ) * magVal q (x r) =
          (r.1 : ℝ) * (magVal q (y r) - magVal q (x r)) := fun r => by ring
      simp_rw [hsub]
      rw [← Finset.sum_subset (Finset.subset_univ ({j, nextRing j} : Finset (Fin L)))]
      · rw [Finset.sum_pair hne]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [hrest r hr.1 hr.2, sub_self, mul_zero]
    -- Evaluate `exp(I * (2π/L) * diff)`!
    have hexp_val : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        star (lsmPhase q L sgn x) * lsmPhase q L sgn y =
          Complex.exp (Complex.I * ((sgn * (if (x j).1 = (y j).1 + 1 then (1 : ℝ) else -1) *
            (2 * Real.pi / (L : ℝ)) : ℝ) : ℂ)) := by
      intro sgn hsgn
      rw [star_lsmPhase]
      dsimp [lsmPhase]
      rw [← Complex.exp_add]
      have harg :
          Complex.I * ((-sgn * (2 * Real.pi / (L : ℝ)) * ∑ r : Fin L, (r.1 : ℝ) * magVal q (x r) : ℝ) : ℂ) +
          Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) * ∑ r : Fin L, (r.1 : ℝ) * magVal q (y r) : ℝ) : ℂ) =
          Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) *
            ((j.1 : ℝ) * (magVal q (y j) - magVal q (x j)) +
             ((nextRing j).1 : ℝ) * (magVal q (y (nextRing j)) - magVal q (x (nextRing j)))) : ℝ) : ℂ) := by
        rw [← hdiff]; push_cast; ring
      rw [harg]
      -- Note: `(nextRing j).1 - j.1` is `1` if `j.1 + 1 < L`, and `1 - L` if `j.1 + 1 = L`!
      have hj := j.2
      have hstep_diff : ∃ k : ℤ, ((nextRing j).1 : ℝ) - (j.1 : ℝ) = 1 - (k : ℝ) * (L : ℝ) := by
        by_cases h1 : j.1 + 1 < L
        · refine ⟨0, ?_⟩
          dsimp [nextRing]; rw [Nat.mod_eq_of_lt h1]; push_cast; ring
        · refine ⟨1, ?_⟩
          have heq : j.1 + 1 = L := by omega
          dsimp [nextRing]; rw [heq, Nat.mod_self]
          have : (j.1 : ℝ) + 1 = (L : ℝ) := by exact_mod_cast heq
          push_cast; linarith
      obtain ⟨k, hk⟩ := hstep_diff
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hmy : magVal q (y j) - magVal q (x j) = -1 := by dsimp [magVal]; rw [h1]; push_cast; ring
        have hmn : magVal q (y (nextRing j)) - magVal q (x (nextRing j)) = 1 := by dsimp [magVal]; rw [h2]; push_cast; ring
        rw [hmy, hmn, if_pos h1]
        have hlin : (j.1 : ℝ) * (-1) + ((nextRing j).1 : ℝ) * 1 = 1 - (k : ℝ) * (L : ℝ) := by linarith
        rw [hlin]
        have hsplit : Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) * (1 - (k : ℝ) * (L : ℝ)) : ℝ) : ℂ) =
            Complex.I * ((sgn * 1 * (2 * Real.pi / (L : ℝ)) : ℝ) : ℂ) +
              ((-(sgn * (k : ℝ)) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have : sgn * (2 * Real.pi / (L : ℝ)) * (1 - (k : ℝ) * (L : ℝ)) =
              sgn * 1 * (2 * Real.pi / (L : ℝ)) + (-(sgn * (k : ℝ))) * (2 * Real.pi) := by
            field_simp [hLne]; ring
          rw [this]; push_cast; ring
        rw [hsplit, Complex.exp_add]
        have hper : Complex.exp (((-(sgn * (k : ℝ)) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
          rcases hsgn with rfl | rfl
          · simpa using Complex.exp_int_mul_two_pi_mul_I (-k)
          · simpa using Complex.exp_int_mul_two_pi_mul_I k
        rw [hper, mul_one]
      · have hnot : (x j).1 ≠ (y j).1 + 1 := by omega
        have hmy : magVal q (y j) - magVal q (x j) = 1 := by dsimp [magVal]; rw [h1]; push_cast; ring
        have hmn : magVal q (y (nextRing j)) - magVal q (x (nextRing j)) = -1 := by dsimp [magVal]; rw [h2]; push_cast; ring
        rw [hmy, hmn, if_neg hnot]
        have hlin : (j.1 : ℝ) * 1 + ((nextRing j).1 : ℝ) * (-1) = -(1 - (k : ℝ) * (L : ℝ)) := by linarith
        rw [hlin]
        have hsplit : Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) * (-(1 - (k : ℝ) * (L : ℝ))) : ℝ) : ℂ) =
            Complex.I * ((sgn * (-1) * (2 * Real.pi / (L : ℝ)) : ℝ) : ℂ) +
              ((sgn * (k : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have : sgn * (2 * Real.pi / (L : ℝ)) * (-(1 - (k : ℝ) * (L : ℝ))) =
              sgn * (-1) * (2 * Real.pi / (L : ℝ)) + (sgn * (k : ℝ)) * (2 * Real.pi) := by
            field_simp [hLne]; ring
          rw [this]; push_cast; ring
        rw [hsplit, Complex.exp_add]
        have hper : Complex.exp (((sgn * (k : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
          rcases hsgn with rfl | rfl
          · simpa using Complex.exp_int_mul_two_pi_mul_I k
          · simpa using Complex.exp_int_mul_two_pi_mul_I (-k)
        rw [hper, mul_one]
    rw [hexp_val 1 (Or.inl rfl), hexp_val (-1) (Or.inr rfl)]
    let θ : ℝ := 2 * Real.pi / (L : ℝ)
    have hcos_id : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      have h1' : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
      have h2' : Complex.I * ((-θ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [h1', h2', Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
      push_cast; ring
    by_cases h1 : (x j).1 = (y j).1 + 1
    · rw [if_pos h1]
      have ha : (1 : ℝ) * 1 * (2 * Real.pi / (L : ℝ)) = θ := by dsimp [θ]; ring
      have hb : (-1 : ℝ) * 1 * (2 * Real.pi / (L : ℝ)) = -θ := by dsimp [θ]; ring
      rw [ha, hb, hcos_id]; dsimp [θ]; push_cast; ring
    · rw [if_neg h1]
      have ha : (1 : ℝ) * -1 * (2 * Real.pi / (L : ℝ)) = -θ := by dsimp [θ]; ring
      have hb : (-1 : ℝ) * -1 * (2 * Real.pi / (L : ℝ)) = θ := by dsimp [θ]; ring
      rw [ha, hb, add_comm, hcos_id]; dsimp [θ]; push_cast; ring
  -- Expand LHS using `xxzHam = xyHam + Δ • zzHam`:
  have hdiag : ∀ (sgn : ℝ) (x : SpinConfig q L), star (lsmPhase q L sgn x) * lsmPhase q L sgn x = 1 := by
    intro sgn x
    rw [star_lsmPhase]; dsimp [lsmPhase]; rw [← Complex.exp_add]
    have : Complex.I * ((-sgn * (2 * Real.pi / (L : ℝ)) * ∑ j : Fin L, (j.1 : ℝ) * magVal q (x j) : ℝ) : ℂ) +
        Complex.I * ((sgn * (2 * Real.pi / (L : ℝ)) * ∑ j : Fin L, (j.1 : ℝ) * magVal q (x j) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero]
  have hzz_eq : ∀ sgn, quadC (zzHam q L) (twistVec q L sgn ψ) = quadC (zzHam q L) ψ := by
    intro sgn
    dsimp only [quadC, twistVec]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases hxy : x = y
    · subst hxy
      rw [star_mul]
      calc star (ψ x) * star (lsmPhase q L sgn x) * ((zzHam q L x x : ℝ) : ℂ) * (lsmPhase q L sgn x * ψ x)
          = (star (lsmPhase q L sgn x) * lsmPhase q L sgn x) * (star (ψ x) * ((zzHam q L x x : ℝ) : ℂ) * ψ x) := by ring
        _ = star (ψ x) * ((zzHam q L x x : ℝ) : ℂ) * ψ x := by rw [hdiag, one_mul]
    · have h0 : zzHam q L x y = 0 := by
        dsimp [zzHam]
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        dsimp [ringBondOp, hZZMat, Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso; apply hxy; funext r
          by_cases hr1 : r = j
          · subst hr1; exact congrArg Prod.fst h2
          · by_cases hr2 : r = nextRing j
            · subst hr2; exact congrArg Prod.snd h2
            · exact h1 r hr1 hr2
        · rfl
        · rfl
      rw [h0]; simp
  have hquad_add : ∀ φ : SpinConfig q L → ℂ,
      quadC (xxzHam q L Δ) φ = quadC (xyHam q L) φ + (Δ : ℂ) * quadC (zzHam q L) φ := by
    intro φ
    rw [xxzHam_eq_add]
    dsimp only [quadC]
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [hquad_add, hquad_add, hquad_add, hzz_eq 1, hzz_eq (-1)]
  have hcancel :
      (quadC (xyHam q L) (twistVec q L 1 ψ) + (Δ : ℂ) * quadC (zzHam q L) ψ) +
      (quadC (xyHam q L) (twistVec q L (-1) ψ) + (Δ : ℂ) * quadC (zzHam q L) ψ) -
      2 * (quadC (xyHam q L) ψ + (Δ : ℂ) * quadC (zzHam q L) ψ) =
      quadC (xyHam q L) (twistVec q L 1 ψ) + quadC (xyHam q L) (twistVec q L (-1) ψ) -
        2 * quadC (xyHam q L) ψ := by ring
  rw [hcancel]
  -- Now compare entrywise on each bond `j` of `xyHam q L`!
  have hsum_xy : ∀ φ : SpinConfig q L → ℂ,
      quadC (xyHam q L) φ = ∑ j : Fin L, quadC (ringBondOp q L j (hXYMat q)) φ := by
    intro φ
    dsimp [xyHam, quadC]
    have hinner : ∀ x y : SpinConfig q L,
        star (φ x) * (((∑ j : Fin L, ringBondOp q L j (hXYMat q)) x y : ℝ) : ℂ) * φ y =
        ∑ j : Fin L, star (φ x) * ((ringBondOp q L j (hXYMat q) x y : ℝ) : ℂ) * φ y := by
      intro x y
      rw [Matrix.sum_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    calc ∑ x, ∑ y, star (φ x) * (((∑ j : Fin L, ringBondOp q L j (hXYMat q)) x y : ℝ) : ℂ) * φ y
        = ∑ x, ∑ y, ∑ j : Fin L, star (φ x) * ((ringBondOp q L j (hXYMat q) x y : ℝ) : ℂ) * φ y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hinner x y
      _ = ∑ x, ∑ j : Fin L, ∑ y, star (φ x) * ((ringBondOp q L j (hXYMat q) x y : ℝ) : ℂ) * φ y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ j : Fin L, ∑ x, ∑ y, star (φ x) * ((ringBondOp q L j (hXYMat q) x y : ℝ) : ℂ) * φ y :=
          Finset.sum_comm
  rw [hsum_xy, hsum_xy, hsum_xy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only [quadC, twistVec]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  have hfac :
      star (lsmPhase q L 1 x * ψ x) * ((ringBondOp q L j (hXYMat q) x y : ℝ) : ℂ) * (lsmPhase q L 1 y * ψ y) +
      star (lsmPhase q L (-1) x * ψ x) * ((ringBondOp q L j (hXYMat q) x y : ℝ) : ℂ) * (lsmPhase q L (-1) y * ψ y) -
      2 * (star (ψ x) * ((ringBondOp q L j (hXYMat q) x y : ℝ) : ℂ) * ψ y) =
      (star (lsmPhase q L 1 x) * lsmPhase q L 1 y + star (lsmPhase q L (-1) x) * lsmPhase q L (-1) y - 2) *
        (star (ψ x) * ((ringBondOp q L j (hXYMat q) x y : ℝ) : ℂ) * ψ y) := by
    simp only [star_mul]; ring
  rw [hfac]
  by_cases h0 : ringBondOp q L j (hXYMat q) x y = 0
  · simp [h0]
  · dsimp [ringBondOp, hXYMat, Matrix.of_apply] at h0
    have hrest : ∀ r : Fin L, r ≠ j → r ≠ nextRing j → x r = y r := by
      by_contra hnr; exact h0 (if_neg hnr)
    rw [if_pos hrest] at h0
    have hxy : (x j).1 = (y j).1 + 1 ∧ (y (nextRing j)).1 = (x (nextRing j)).1 + 1 ∨
        (y j).1 = (x j).1 + 1 ∧ (x (nextRing j)).1 = (y (nextRing j)).1 + 1 := by
      by_contra hnone
      push_neg at hnone
      have h1 : ¬ ((x j).1 = (y j).1 + 1 ∧ (y (nextRing j)).1 = (x (nextRing j)).1 + 1) :=
        fun ⟨a, b⟩ => hnone.1 a b
      have h2 : ¬ ((y j).1 = (x j).1 + 1 ∧ (x (nextRing j)).1 = (y (nextRing j)).1 + 1) :=
        fun ⟨a, b⟩ => hnone.2 a b
      exact h0 (by simp [h1, h2])
    rw [hphase_xy j x y hrest hxy]

/-! ## Exact Symmetry Commutation of `xxzHam` (`T`, `F`, `S^z_tot`) -/

lemma ringBondOp_trans {q L : ℕ} (j : Fin L) (M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ)
    (x y : SpinConfig q L) :
    ringBondOp q L j M (fun r => x (nextRing r)) (fun r => y (nextRing r)) =
      ringBondOp q L (nextRing j) M x y := by
  dsimp [ringBondOp, Matrix.of_apply]
  have hbij := nextRing_bijective L
  have hiff : (∀ r : Fin L, r ≠ j → r ≠ nextRing j → x (nextRing r) = y (nextRing r)) ↔
      (∀ r' : Fin L, r' ≠ nextRing j → r' ≠ nextRing (nextRing j) → x r' = y r') := by
    constructor
    · intro h r' hr1 hr2
      obtain ⟨r, rfl⟩ := hbij.2 r'
      exact h r (fun heq => hr1 (congrArg nextRing heq)) (fun heq => hr2 (congrArg nextRing heq))
    · intro h r hr1 hr2
      exact h (nextRing r) (fun heq => hr1 (hbij.1 heq)) (fun heq => hr2 (hbij.1 heq))
  by_cases hc : ∀ r : Fin L, r ≠ j → r ≠ nextRing j → x (nextRing r) = y (nextRing r)
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

lemma xxzHam_comm_trans (q L : ℕ) (Δ : ℝ) (ψ : SpinConfig q L → ℂ) :
    (xxzHam q L Δ).map Complex.ofReal *ᵥ transVec ψ =
      transVec ((xxzHam q L Δ).map Complex.ofReal *ᵥ ψ) := by
  ext x
  dsimp [Matrix.mulVec, dotProduct, transVec]
  have he' : Function.Bijective (fun (y : SpinConfig q L) (r : Fin L) => y (nextRing r)) := by
    let eSite := Equiv.ofBijective nextRing (nextRing_bijective L)
    exact (Equiv.arrowCongr eSite.symm (Equiv.refl (Fin q))).bijective
  rw [← Fintype.sum_bijective (fun (y : SpinConfig q L) (r : Fin L) => y (nextRing r)) he'
    (fun (y : SpinConfig q L) => ((xxzHam q L Δ (fun j => x (nextRing j)) (fun j => y (nextRing j)) : ℝ) : ℂ) *
      ψ (fun j => y (nextRing j)))
    (fun (y : SpinConfig q L) => ((xxzHam q L Δ (fun j => x (nextRing j)) y : ℝ) : ℂ) * ψ y)
    (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 2
  dsimp [xxzHam]
  simp only [Matrix.sum_apply]
  symm
  refine Fintype.sum_bijective nextRing (nextRing_bijective L)
    (fun j => ringBondOp q L j (hXXZMat q Δ) (fun r => x (nextRing r)) (fun r => y (nextRing r)))
    (fun j => ringBondOp q L j (hXXZMat q Δ) x y)
    (fun j => ringBondOp_trans j (hXXZMat q Δ) x y)

lemma flipSite_invol {q : ℕ} (a : Fin q) : flipSite (flipSite a) = a := by
  ext; dsimp [flipSite]; omega

lemma flipCfg_invol {q L : ℕ} (x : SpinConfig q L) : flipCfg (flipCfg x) = x := by
  funext j; exact flipSite_invol (x j)

lemma flipCfg_bijective (q L : ℕ) : Function.Bijective (flipCfg (q := q) (L := L)) :=
  Function.Involutive.bijective flipCfg_invol

lemma magVal_flipSite {q : ℕ} (a : Fin q) : magVal q (flipSite a) = -magVal q a := by
  dsimp [magVal, flipSite, spinVal]
  have ha : a.1 ≤ q - 1 := by omega
  have h1 : 1 ≤ q := by omega
  rw [Nat.cast_sub ha, Nat.cast_sub h1]; simp; ring

lemma totalMag_flipCfg (q L : ℕ) (x : SpinConfig q L) :
    totalMag q L (flipCfg x) = -totalMag q L x := by
  dsimp [totalMag, flipCfg]
  simp_rw [magVal_flipSite, Finset.sum_neg_distrib]

lemma ladderCoeff_flip {q a : ℕ} (ha : a + 1 < q) :
    ladderCoeff q (q - 1 - (a + 1)) = ladderCoeff q a := by
  dsimp [ladderCoeff]
  congr 1
  have h1 : q - 1 - (a + 1) + 1 = q - 1 - a := by omega
  have h2 : q - 1 - (q - 1 - (a + 1)) = a + 1 := by omega
  rw [h1, h2, mul_comm]

lemma hXXZMat_flip (q : ℕ) (Δ : ℝ) (a b c d : Fin q) :
    hXXZMat q Δ (flipSite a, flipSite b) (flipSite c, flipSite d) = hXXZMat q Δ (a, b) (c, d) := by
  dsimp [hXXZMat, hXYMat, hZZMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  · rw [add_comm]
    congr 1
    · have ha := a.2; have hb := b.2; have hc := c.2; have hd := d.2
      have hiff : ((flipSite c).1 = (flipSite a).1 + 1 ∧ (flipSite b).1 = (flipSite d).1 + 1) ↔
          (a.1 = c.1 + 1 ∧ d.1 = b.1 + 1) := by dsimp [flipSite]; omega
      by_cases h : a.1 = c.1 + 1 ∧ d.1 = b.1 + 1
      · rw [if_pos (hiff.mpr h), if_pos h]
        dsimp [flipSite]
        rw [show q - 1 - a.1 = q - 1 - (c.1 + 1) by omega, ladderCoeff_flip (by omega)]
        rw [show q - 1 - d.1 = q - 1 - (b.1 + 1) by omega, ladderCoeff_flip (by omega)]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    · have ha := a.2; have hb := b.2; have hc := c.2; have hd := d.2
      have hiff : ((flipSite a).1 = (flipSite c).1 + 1 ∧ (flipSite d).1 = (flipSite b).1 + 1) ↔
          (c.1 = a.1 + 1 ∧ b.1 = d.1 + 1) := by dsimp [flipSite]; omega
      by_cases h : c.1 = a.1 + 1 ∧ b.1 = d.1 + 1
      · rw [if_pos (hiff.mpr h), if_pos h]
        dsimp [flipSite]
        rw [show q - 1 - c.1 = q - 1 - (a.1 + 1) by omega, ladderCoeff_flip (by omega)]
        rw [show q - 1 - b.1 = q - 1 - (d.1 + 1) by omega, ladderCoeff_flip (by omega)]
      · rw [if_neg (mt hiff.mp h), if_neg h]
  · congr 1
    have hiff : (flipSite a, flipSite b) = (flipSite c, flipSite d) ↔ (a, b) = (c, d) := by
      constructor
      · intro h
        have h1 : flipSite a = flipSite c := congrArg Prod.fst h
        have h2 : flipSite b = flipSite d := congrArg Prod.snd h
        have ha' : a = c := by rw [← flipSite_invol a, ← flipSite_invol c, h1]
        have hb' : b = d := by rw [← flipSite_invol b, ← flipSite_invol d, h2]
        exact Prod.ext ha' hb'
      · intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    by_cases h : (a, b) = (c, d)
    · rw [if_pos (hiff.mpr h), if_pos h, magVal_flipSite, magVal_flipSite, neg_mul_neg]
    · rw [if_neg (mt hiff.mp h), if_neg h]

lemma xxzHam_comm_flip (q L : ℕ) (Δ : ℝ) (ψ : SpinConfig q L → ℂ) :
    (xxzHam q L Δ).map Complex.ofReal *ᵥ flipVec ψ =
      flipVec ((xxzHam q L Δ).map Complex.ofReal *ᵥ ψ) := by
  ext x
  dsimp [Matrix.mulVec, dotProduct, flipVec]
  rw [← Fintype.sum_bijective flipCfg (flipCfg_bijective q L)
    (fun y => ((xxzHam q L Δ (flipCfg x) (flipCfg y) : ℝ) : ℂ) * ψ (flipCfg y))
    (fun y => ((xxzHam q L Δ (flipCfg x) y : ℝ) : ℂ) * ψ y)
    (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 2
  dsimp [xxzHam]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only [ringBondOp, Matrix.of_apply]
  have hiff : (∀ r : Fin L, r ≠ j → r ≠ nextRing j → x r = y r) ↔
      (∀ r : Fin L, r ≠ j → r ≠ nextRing j → flipCfg x r = flipCfg y r) := by
    constructor
    · intro h r hr1 hr2; dsimp [flipCfg]; rw [h r hr1 hr2]
    · intro h r hr1 hr2
      have := h r hr1 hr2
      dsimp [flipCfg] at this
      rw [← flipSite_invol (x r), ← flipSite_invol (y r), this]
  by_cases hc : ∀ r : Fin L, r ≠ j → r ≠ nextRing j → x r = y r
  · rw [if_pos hc, if_pos (hiff.mp hc)]; exact (hXXZMat_flip q Δ (x j) (x (nextRing j)) (y j) (y (nextRing j))).symm
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

lemma xxzHam_entry_totalMag_eq {q L : ℕ} (hL : 2 ≤ L) (Δ : ℝ) (x y : SpinConfig q L)
    (hne : xxzHam q L Δ x y ≠ 0) : totalMag q L x = totalMag q L y := by
  dsimp [xxzHam] at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  dsimp [ringBondOp, hXXZMat, hXYMat, hZZMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hj
  have hrest : ∀ r : Fin L, r ≠ j → r ≠ nextRing j → x r = y r := by
    by_contra hnr; exact hj (if_neg hnr)
  rw [if_pos hrest] at hj
  have hne_s : j ≠ nextRing j := nextRing_ne hL j
  have hdiff : totalMag q L x - totalMag q L y =
      (magVal q (x j) + magVal q (x (nextRing j))) - (magVal q (y j) + magVal q (y (nextRing j))) := by
    dsimp [totalMag]
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ ({j, nextRing j} : Finset (Fin L)))]
    · rw [Finset.sum_pair hne_s]; ring
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hrest r hr.1 hr.2, sub_self]
  suffices hpair : magVal q (x j) + magVal q (x (nextRing j)) = magVal q (y j) + magVal q (y (nextRing j)) by
    linarith
  by_cases h1 : (x j).1 = (y j).1 + 1 ∧ (y (nextRing j)).1 = (x (nextRing j)).1 + 1
  · dsimp [magVal]; rw [h1.1, h1.2]; push_cast; ring
  · by_cases h2 : (y j).1 = (x j).1 + 1 ∧ (x (nextRing j)).1 = (y (nextRing j)).1 + 1
    · dsimp [magVal]; rw [h2.1, h2.2]; push_cast; ring
    · by_cases h3 : (x j, x (nextRing j)) = (y j, y (nextRing j))
      · obtain ⟨h3a, h3b⟩ := Prod.mk.inj h3; rw [h3a, h3b]
      · exfalso; exact hj (by simp [h1, h2, h3])

lemma xxzHam_comm_totalMag {q L : ℕ} (hL : 2 ≤ L) (Δ : ℝ) (ψ : SpinConfig q L → ℂ) :
    (xxzHam q L Δ).map Complex.ofReal *ᵥ (fun x => (totalMag q L x : ℂ) * ψ x) =
      fun x => (totalMag q L x : ℂ) * ((xxzHam q L Δ).map Complex.ofReal *ᵥ ψ) x := by
  ext x
  dsimp [Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases h0 : xxzHam q L Δ x y = 0
  · simp [h0]
  · rw [xxzHam_entry_totalMag_eq hL Δ x y h0]; ring

/-! ## Elementary Spectral Lemmas & Main Affleck–Lieb / LSM Theorems -/

/-- Spectral expansion of `quadC M φ` in the orthonormal eigenbasis of a real symmetric matrix `M`. -/
lemma quadC_spectral_expansion {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (φ : α → ℂ) :
    (quadC M φ).re =
      ∑ k : α, hM.eigenvalues k *
        ‖∑ x : α, ((hM.eigenvectorBasis k x : ℝ) : ℂ) * φ x‖ ^ 2 := by
  let b := hM.eigenvectorBasis
  let coeff : α → ℂ := fun k => ∑ x : α, ((b k x : ℝ) : ℂ) * φ x
  -- Completeness: `φ x = ∑ k, coeff k * b k x`!
  have hcomp : ∀ x : α, φ x = ∑ k : α, coeff k * ((b k x : ℝ) : ℂ) := by
    intro x
    -- Apply real basis completeness separately to `Re φ` and `Im φ`!
    have hre : (φ x).re = ∑ k : α, (coeff k).re * b k x := by
      let u : EuclideanSpace ℝ α := WithLp.toLp 2 (fun y => (φ y).re)
      have hrep := b.sum_repr' u
      have hx := congrArg (fun v : EuclideanSpace ℝ α => v x) hrep
      dsimp [u] at hx
      rw [← hx, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      dsimp [coeff]
      rw [Complex.re_sum, EuclideanSpace.inner_eq_star_dotProduct]
      dsimp [dotProduct]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp [mul_comm]
    have him : (φ x).im = ∑ k : α, (coeff k).im * b k x := by
      let u : EuclideanSpace ℝ α := WithLp.toLp 2 (fun y => (φ y).im)
      have hrep := b.sum_repr' u
      have hx := congrArg (fun v : EuclideanSpace ℝ α => v x) hrep
      dsimp [u] at hx
      rw [← hx, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      dsimp [coeff]
      rw [Complex.im_sum, EuclideanSpace.inner_eq_star_dotProduct]
      dsimp [dotProduct]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp [mul_comm]
    apply Complex.ext
    · rw [hre, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => by simp)
    · rw [him, Complex.im_sum]
      refine Finset.sum_congr rfl (fun k _ => by simp)
  -- Action of `M` on `b k`: `∑ y, M x y * b k y = eigenvalues k * b k x`!
  have heig : ∀ (k x : α), ∑ y : α, ((M x y : ℝ) : ℂ) * ((b k y : ℝ) : ℂ) =
      ((hM.eigenvalues k : ℝ) : ℂ) * ((b k x : ℝ) : ℂ) := by
    intro k x
    have hv := congrFun (hM.mulVec_eigenvectorBasis k) x
    dsimp [Matrix.mulVec, dotProduct] at hv
    have hc := congrArg Complex.ofReal hv
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hc
  -- Compute `quadC M φ = ∑ k, eigenvalues k * (star (coeff k) * coeff k)`!
  have hQ : quadC M φ = ∑ k : α, ((hM.eigenvalues k : ℝ) : ℂ) * (star (coeff k) * coeff k) := by
    dsimp only [quadC]
    have hinner : ∀ x : α, ∑ y : α, ((M x y : ℝ) : ℂ) * φ y =
        ∑ k : α, coeff k * (((hM.eigenvalues k : ℝ) : ℂ) * ((b k x : ℝ) : ℂ)) := by
      intro x
      conv_lhs => arg 2; ext y; rw [hcomp y]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← heig k x, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    have hrew : ∑ x : α, ∑ y : α, star (φ x) * ((M x y : ℝ) : ℂ) * φ y =
        ∑ x : α, star (φ x) * ∑ y : α, ((M x y : ℝ) : ℂ) * φ y := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hrew]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hstar : star (coeff k) = ∑ x : α, star (φ x) * ((b k x : ℝ) : ℂ) := by
      dsimp [coeff]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun x _ => by simp [mul_comm])
    rw [hstar, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hQ, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hsq : star (coeff k) * coeff k = ((‖coeff k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Parseval identity in the real orthonormal eigenbasis `hM.eigenvectorBasis`. -/
lemma norm_sq_spectral_expansion {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (φ : α → ℂ) :
    ∑ x : α, ‖φ x‖ ^ 2 =
      ∑ k : α, ‖∑ x : α, ((hM.eigenvectorBasis k x : ℝ) : ℂ) * φ x‖ ^ 2 := by
  let b := hM.eigenvectorBasis
  have h1 : ∀ u : α → ℝ, ∑ x : α, (u x) ^ 2 = ∑ k : α, (∑ x : α, b k x * u x) ^ 2 := by
    intro u
    let eu : EuclideanSpace ℝ α := WithLp.toLp 2 u
    have hparse := b.sum_sq_norm_inner_right eu
    have hnorm : ‖eu‖ ^ 2 = ∑ x : α, (u x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun x _ => by simp [eu])
    rw [← hnorm, ← hparse]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct]
    dsimp [dotProduct, eu]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => by simp [mul_comm])
  have hre := h1 (fun x => (φ x).re)
  have him := h1 (fun x => (φ x).im)
  have hLHS : ∑ x : α, ‖φ x‖ ^ 2 = (∑ x : α, (φ x).re ^ 2) + (∑ x : α, (φ x).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)
  have hRHS : ∑ k : α, ‖∑ x : α, ((b k x : ℝ) : ℂ) * φ x‖ ^ 2 =
      (∑ k : α, (∑ x : α, b k x * (φ x).re) ^ 2) + (∑ k : α, (∑ x : α, b k x * (φ x).im) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    have hr : ∑ x : α, (((b k x : ℝ) : ℂ) * φ x).re = ∑ x : α, b k x * (φ x).re :=
      Finset.sum_congr rfl (fun x _ => by simp)
    have hi : ∑ x : α, (((b k x : ℝ) : ℂ) * φ x).im = ∑ x : α, b k x * (φ x).im :=
      Finset.sum_congr rfl (fun x _ => by simp)
    rw [hr, hi]; ring
  rw [hLHS, hRHS, hre, him]

/-- Elementary trig bound: `1 - cos(2π / L) ≤ 2 π² / L²` for `L ≥ 2`. -/
lemma one_sub_cos_two_pi_div_le {L : ℕ} (hL : 2 ≤ L) :
    1 - Real.cos (2 * Real.pi / (L : ℝ)) ≤ 2 * Real.pi ^ 2 / (L : ℝ) ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hhalf : 1 - Real.cos (2 * Real.pi / (L : ℝ)) = 2 * (Real.sin (Real.pi / (L : ℝ))) ^ 2 := by
    have h2 : 2 * Real.pi / (L : ℝ) = 2 * (Real.pi / (L : ℝ)) := by ring
    rw [h2, Real.cos_two_mul', Real.cos_sq']
    ring
  rw [hhalf]
  have hsin : |Real.sin (Real.pi / (L : ℝ))| ≤ |Real.pi / (L : ℝ)| := Real.abs_sin_le_abs
  have hsq : (Real.sin (Real.pi / (L : ℝ))) ^ 2 ≤ (Real.pi / (L : ℝ)) ^ 2 := by
    have h1 := sq_le_sq.mpr hsin
    exact h1
  calc 2 * (Real.sin (Real.pi / (L : ℝ))) ^ 2
      ≤ 2 * (Real.pi / (L : ℝ)) ^ 2 := by linarith
    _ = 2 * Real.pi ^ 2 / (L : ℝ) ^ 2 := by ring

/-- **AFFLECK–LIEB (1986) GENERAL HALF-INTEGER SPIN GAPLESSNESS THEOREM (100% UNCONDITIONAL)**:
    For EVERY `m : ℕ` (`q = 2m + 2`, half-integer spin `S = m + 1/2`), EVERY even ring length `L ≥ 2`,
    and EVERY anisotropy `Δ : ℝ`, for any ground-state index `k₀`, there exists `k₁ ≠ k₀` with:
    `E(k₁) - E(k₀) ≤ L * (S(S+1) - 1/4) * (1 - cos(2π / L)) ≤ 2 π² (S(S+1) - 1/4) / L`! -/
theorem affleck_lieb_half_integer_xxz (m : ℕ) {L : ℕ} (hL : 2 ≤ L) (_hLe : Even L) (Δ : ℝ) :
    let q := 2 * m + 2
    let hH := xxzHam_isHermitian q L Δ
    let C := spinVal q * (spinVal q + 1) - 1 / 4
    ∃ k₀ k₁ : SpinConfig q L,
      k₁ ≠ k₀ ∧
      (∀ k : SpinConfig q L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      hH.eigenvalues k₁ - hH.eigenvalues k₀ ≤ (L : ℝ) * C * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ∧
      (L : ℝ) * C * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ≤ 2 * Real.pi ^ 2 * C / (L : ℝ) := by
  intro q hH C
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hCpos : 0 < C := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp [C, spinVal, q]; push_cast; nlinarith
  have hpi_bound : (L : ℝ) * C * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ≤ 2 * Real.pi ^ 2 * C / (L : ℝ) := by
    have htrig := one_sub_cos_two_pi_div_le hL
    have hmul := mul_le_mul_of_nonneg_left htrig (show 0 ≤ (L : ℝ) * C by positivity)
    calc (L : ℝ) * C * (1 - Real.cos (2 * Real.pi / (L : ℝ)))
        ≤ (L : ℝ) * C * (2 * Real.pi ^ 2 / (L : ℝ) ^ 2) := hmul
      _ = 2 * Real.pi ^ 2 * C / (L : ℝ) := by field_simp [ne_of_gt hLpos]
  -- Pick a global ground-state index `k₀` minimizing `hH.eigenvalues`.
  haveI : Nonempty (SpinConfig q L) := ⟨fun _ => ⟨0, by omega⟩⟩
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  have hk₀_le : ∀ k, hH.eigenvalues k₀ ≤ hH.eigenvalues k := fun k => hk₀_min k (Finset.mem_univ k)
  -- Show there exists `k' ≠ k₀` (since `q ≥ 2` and `L ≥ 2`).
  have hother_ne : (Finset.univ.erase k₀).Nonempty := by
    let c0 : SpinConfig q L := fun _ => ⟨0, by change 0 < 2 * m + 2; omega⟩
    let c1 : SpinConfig q L := fun _ => ⟨1, by change 1 < 2 * m + 2; omega⟩
    have hc01 : c0 ≠ c1 := by
      intro h
      have h1 : (0 : ℕ) = 1 := congrArg Fin.val (congrFun h ⟨0, by omega⟩)
      omega
    by_cases h0 : c0 = k₀
    · exact ⟨c1, Finset.mem_erase.mpr ⟨by rw [← h0]; exact hc01.symm, Finset.mem_univ _⟩⟩
    · exact ⟨c0, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩⟩
  obtain ⟨k₁, hk₁_mem, hk₁_min⟩ := Finset.exists_min_image (Finset.univ.erase k₀) hH.eigenvalues hother_ne
  have hk₁_ne : k₁ ≠ k₀ := (Finset.mem_erase.mp hk₁_mem).1
  have hk₁_le : ∀ k, k ≠ k₀ → hH.eigenvalues k₁ ≤ hH.eigenvalues k := fun k hk =>
    hk₁_min k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  refine ⟨k₀, k₁, hk₁_ne, hk₀_le, ?_, hpi_bound⟩
  -- Case 1: Degenerate ground state (`E k₁ = E k₀`) — trivial!
  by_cases hdeg : hH.eigenvalues k₁ = hH.eigenvalues k₀
  · rw [hdeg, sub_self]
    have hcos : 0 ≤ 1 - Real.cos (2 * Real.pi / (L : ℝ)) := by linarith [Real.cos_le_one (2 * Real.pi / (L : ℝ))]
    positivity
  -- Case 2: Strictly unique ground state (`∀ k ≠ k₀, E k₀ < E k`)!
  have huniq : ∀ k, k ≠ k₀ → hH.eigenvalues k₀ ≠ hH.eigenvalues k := by
    intro k hk heq
    have h1 := hk₀_le k₁
    have h2 := hk₁_le k hk
    exact hdeg (le_antisymm (heq ▸ h2) h1)
  let b := hH.eigenvectorBasis
  let ψ₀ : SpinConfig q L → ℂ := fun x => ((b k₀ x : ℝ) : ℂ)
  have hψ₀_norm : ∑ x : SpinConfig q L, ‖ψ₀ x‖ ^ 2 = 1 := by
    have h1 : ‖b k₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 k₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [ψ₀] using h1
  have hψ₀_eig : (xxzHam q L Δ).map Complex.ofReal *ᵥ ψ₀ = ((hH.eigenvalues k₀ : ℝ) : ℂ) • ψ₀ := by
    ext x
    have hv := congrFun (hH.mulVec_eigenvectorBasis k₀) x
    dsimp [Matrix.mulVec, dotProduct, ψ₀] at hv ⊢
    have hc := congrArg Complex.ofReal hv
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hc
  -- Helper: any `φ` with `H φ = E k₀ • φ` is a scalar multiple of `ψ₀`!
  have heig_uniq : ∀ φ : SpinConfig q L → ℂ,
      (xxzHam q L Δ).map Complex.ofReal *ᵥ φ = ((hH.eigenvalues k₀ : ℝ) : ℂ) • φ →
      ∃ c : ℂ, φ = fun x => c * ψ₀ x := by
    intro φ hφ
    let coeff : SpinConfig q L → ℂ := fun k => ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * φ x
    have hzero : ∀ k, k ≠ k₀ → coeff k = 0 := by
      intro k hk
      -- Compute `∑ x, b k x * (H φ) x` in two ways!
      have hL1 : ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * ((xxzHam q L Δ).map Complex.ofReal *ᵥ φ) x =
          ((hH.eigenvalues k₀ : ℝ) : ℂ) * coeff k := by
        rw [hφ]; dsimp [coeff]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      have hL2 : ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * ((xxzHam q L Δ).map Complex.ofReal *ᵥ φ) x =
          ((hH.eigenvalues k : ℝ) : ℂ) * coeff k := by
        dsimp [Matrix.mulVec, dotProduct, coeff]
        have hLHS_exp : ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * ∑ y : SpinConfig q L, ((xxzHam q L Δ x y : ℝ) : ℂ) * φ y =
            ∑ y : SpinConfig q L, ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * (((xxzHam q L Δ x y : ℝ) : ℂ) * φ y) := by
          trans (∑ x : SpinConfig q L, ∑ y : SpinConfig q L, ((b k x : ℝ) : ℂ) * (((xxzHam q L Δ x y : ℝ) : ℂ) * φ y))
          · exact Finset.sum_congr rfl (fun x _ => Finset.mul_sum _ _ _)
          · exact Finset.sum_comm
        rw [hLHS_exp, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hv := congrFun (hH.mulVec_eigenvectorBasis k) y
        dsimp [Matrix.mulVec, dotProduct] at hv
        have hsym := hH.eq
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
        have hsum_y : ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * (((xxzHam q L Δ) x y : ℝ) : ℂ) =
            ((hH.eigenvalues k : ℝ) : ℂ) * ((b k y : ℝ) : ℂ) := by
          have hc := congrArg Complex.ofReal hv
          rw [Complex.ofReal_sum, Complex.ofReal_mul] at hc
          rw [← hc]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have hent : xxzHam q L Δ y x = xxzHam q L Δ x y := congrFun (congrFun hsym x) y
          rw [hent, Complex.ofReal_mul, mul_comm]
        calc ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * (((xxzHam q L Δ x y : ℝ) : ℂ) * φ y)
            = (∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * (((xxzHam q L Δ) x y : ℝ) : ℂ)) * φ y := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => by ring)
          _ = ((hH.eigenvalues k : ℝ) : ℂ) * ((b k y : ℝ) : ℂ) * φ y := by rw [hsum_y]
          _ = ((hH.eigenvalues k : ℝ) : ℂ) * (((b k y : ℝ) : ℂ) * φ y) := by ring
      have hsub : (((hH.eigenvalues k₀ - hH.eigenvalues k : ℝ) : ℂ)) * coeff k = 0 := by
        push_cast; linear_combination hL1.symm.trans hL2
      have hne : (((hH.eigenvalues k₀ - hH.eigenvalues k : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (huniq k hk)
      exact (mul_eq_zero.mp hsub).resolve_left hne
    -- Use Parseval on `φ - coeff k₀ • ψ₀`!
    refine ⟨coeff k₀, ?_⟩
    have hpar := norm_sq_spectral_expansion hH (fun x => φ x - coeff k₀ * ψ₀ x)
    have hRHS0 : ∑ k : SpinConfig q L, ‖∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * (φ x - coeff k₀ * ψ₀ x)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hbk : ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * ψ₀ x = if k = k₀ then 1 else 0 := by
        have hin := b.orthonormal.2
        have hdot : ∑ x : SpinConfig q L, b k x * b k₀ x = if k = k₀ then 1 else 0 := by
          by_cases hk : k = k₀
          · subst hk; rw [if_pos rfl]
            have h1 := b.orthonormal.1 k
            have hsq : ‖b k‖ ^ 2 = 1 := by rw [h1, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [sq] using hsq
          · rw [if_neg hk]
            have h0 : inner ℝ (b k) (b k₀) = 0 := hin hk
            rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
            simpa [dotProduct, mul_comm] using h0
        have hc := congrArg Complex.ofReal hdot
        rw [Complex.ofReal_sum] at hc
        simpa [ψ₀, Complex.ofReal_mul, apply_ite Complex.ofReal] using hc
      have hval : ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * (φ x - coeff k₀ * ψ₀ x) = 0 := by
        calc ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * (φ x - coeff k₀ * ψ₀ x)
            = coeff k - coeff k₀ * ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * ψ₀ x := by
              dsimp [coeff]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl (fun x _ => by ring)
          _ = coeff k - coeff k₀ * (if k = k₀ then 1 else 0) := by rw [hbk]
          _ = 0 := by
              by_cases hk : k = k₀
              · subst hk; simp
              · rw [if_neg hk, hzero k hk]; simp
      rw [hval, norm_zero, zero_pow (by norm_num)]
    rw [hRHS0] at hpar
    funext x
    have hx0 : ‖φ x - coeff k₀ * ψ₀ x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)).mp hpar x (Finset.mem_univ x)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx0))
  -- 1. `transVec ψ₀ = lamT • ψ₀` with `‖lamT‖ = 1`.
  obtain ⟨lamT, hlamT⟩ := heig_uniq (transVec ψ₀) (by rw [xxzHam_comm_trans, hψ₀_eig]; rfl)
  have hlamT_norm : star lamT * lamT = 1 := by
    have htr : ∑ x : SpinConfig q L, ‖transVec ψ₀ x‖ ^ 2 = ∑ x : SpinConfig q L, ‖ψ₀ x‖ ^ 2 := by
      have he' : Function.Bijective (fun (x : SpinConfig q L) (r : Fin L) => x (nextRing r)) := by
        let eSite := Equiv.ofBijective nextRing (nextRing_bijective L)
        exact (Equiv.arrowCongr eSite.symm (Equiv.refl (Fin q))).bijective
      exact Fintype.sum_bijective (fun (x : SpinConfig q L) r => x (nextRing r)) he'
        (fun x => ‖ψ₀ (fun r => x (nextRing r))‖ ^ 2) (fun x => ‖ψ₀ x‖ ^ 2) (fun _ => rfl)
    rw [hlamT] at htr
    have hmul : ∑ x : SpinConfig q L, ‖lamT * ψ₀ x‖ ^ 2 = ‖lamT‖ ^ 2 * ∑ x : SpinConfig q L, ‖ψ₀ x‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by rw [norm_mul, mul_pow])
    rw [hmul, hψ₀_norm, mul_one] at htr
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, htr, Complex.ofReal_one]
  -- 2. `flipVec ψ₀ = lamF • ψ₀` with `lamF ≠ 0`.
  obtain ⟨lamF, hlamF⟩ := heig_uniq (flipVec ψ₀) (by rw [xxzHam_comm_flip, hψ₀_eig]; rfl)
  have hlamF_ne : lamF ≠ 0 := by
    intro h0
    have hfl : ∑ x : SpinConfig q L, ‖flipVec ψ₀ x‖ ^ 2 = ∑ x : SpinConfig q L, ‖ψ₀ x‖ ^ 2 :=
      Fintype.sum_bijective flipCfg (flipCfg_bijective q L)
        (fun x => ‖ψ₀ (flipCfg x)‖ ^ 2) (fun x => ‖ψ₀ x‖ ^ 2) (fun _ => rfl)
    rw [hlamF, h0] at hfl
    simp [hψ₀_norm] at hfl
  -- 3. `totalMag * ψ₀ = μ • ψ₀`, and spin-flip forces `μ = 0`!
  obtain ⟨μ, hμ⟩ := heig_uniq (fun x => (totalMag q L x : ℂ) * ψ₀ x)
    (by rw [xxzHam_comm_totalMag hL, hψ₀_eig]; ext x; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
  have hμ0 : μ = 0 := by
    have h1 : ∀ x, μ * lamF * ψ₀ x = -(μ * lamF) * ψ₀ x := by
      intro x
      have hx1 : (totalMag q L (flipCfg x) : ℂ) * ψ₀ (flipCfg x) = μ * ψ₀ (flipCfg x) :=
        congrFun hμ (flipCfg x)
      have hx2 : ψ₀ (flipCfg x) = lamF * ψ₀ x := congrFun hlamF x
      have hx3 : (totalMag q L x : ℂ) * ψ₀ x = μ * ψ₀ x := congrFun hμ x
      rw [totalMag_flipCfg, Complex.ofReal_neg, hx2] at hx1
      calc μ * lamF * ψ₀ x = μ * (lamF * ψ₀ x) := by ring
        _ = -((totalMag q L x : ℂ)) * (lamF * ψ₀ x) := hx1.symm
        _ = -lamF * ((totalMag q L x : ℂ) * ψ₀ x) := by ring
        _ = -lamF * (μ * ψ₀ x) := by rw [hx3]
        _ = -(μ * lamF) * ψ₀ x := by ring
    have hex : ∃ x : SpinConfig q L, ψ₀ x ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : ∑ x : SpinConfig q L, ‖ψ₀ x‖ ^ 2 = 0 :=
        Finset.sum_eq_zero (fun x _ => by simp [hall x])
      linarith [hψ₀_norm]
    obtain ⟨x, hx⟩ := hex
    have h2 : (2 * μ * lamF) * ψ₀ x = 0 := by linear_combination h1 x
    have h3 : 2 * μ * lamF = 0 := (mul_eq_zero.mp h2).resolve_right hx
    have h4 : 2 * μ = 0 := (mul_eq_zero.mp h3).resolve_right hlamF_ne
    exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
  have hmag_zero : ∀ x : SpinConfig q L, ψ₀ x ≠ 0 → totalMag q L x = 0 := by
    intro x hx
    have h1 : (totalMag q L x : ℂ) * ψ₀ x = 0 := by rw [congrFun hμ x, hμ0, zero_mul]
    have h2 : (totalMag q L x : ℂ) = 0 := (mul_eq_zero.mp h1).resolve_right hx
    exact_mod_cast h2
  -- 4. Exact orthogonality: `∑ x, b k₀ x * (twistVec q L sgn ψ₀ x) = 0` for `sgn ∈ {1, -1}`!
  have horth : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∑ x : SpinConfig q L, ((b k₀ x : ℝ) : ℂ) * twistVec q L sgn ψ₀ x = 0 := by
    intro sgn hsgn
    have hre_sum : ∑ x : SpinConfig q L, ((b k₀ x : ℝ) : ℂ) * twistVec q L sgn ψ₀ x =
        ∑ x : SpinConfig q L, star (ψ₀ x) * lsmPhase q L sgn x * ψ₀ x := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp [ψ₀, twistVec]
      simp [mul_assoc]
    rw [hre_sum]
    have hneg : ∑ x : SpinConfig q L, star (ψ₀ x) * lsmPhase q L sgn x * ψ₀ x =
        -(∑ x : SpinConfig q L, star (ψ₀ x) * lsmPhase q L sgn x * ψ₀ x) := by
      have he' : Function.Bijective (fun (x : SpinConfig q L) (r : Fin L) => x (nextRing r)) := by
        let eSite := Equiv.ofBijective nextRing (nextRing_bijective L)
        exact (Equiv.arrowCongr eSite.symm (Equiv.refl (Fin q))).bijective
      conv_lhs =>
        rw [← Fintype.sum_bijective (fun (x : SpinConfig q L) r => x (nextRing r)) he'
          (fun x => star (ψ₀ (fun r => x (nextRing r))) * lsmPhase q L sgn (fun r => x (nextRing r)) *
            ψ₀ (fun r => x (nextRing r)))
          (fun x => star (ψ₀ x) * lsmPhase q L sgn x * ψ₀ x)
          (fun _ => rfl)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : ψ₀ x = 0
      · have htx : ψ₀ (fun r => x (nextRing r)) = 0 := by
          change transVec ψ₀ x = 0; rw [congrFun hlamT x, hx, mul_zero]
        simp [hx, htx]
      · have htx : ψ₀ (fun r => x (nextRing r)) = lamT * ψ₀ x := congrFun hlamT x
        have hph := lsmPhase_trans m hL hsgn x
        rw [hmag_zero x hx] at hph
        simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hph
        rw [htx, hph, star_mul]
        calc star (ψ₀ x) * star lamT * (-1 * lsmPhase q L sgn x) * (lamT * ψ₀ x)
            = -(star lamT * lamT) * (star (ψ₀ x) * lsmPhase q L sgn x * ψ₀ x) := by ring
          _ = -(star (ψ₀ x) * lsmPhase q L sgn x * ψ₀ x) := by rw [hlamT_norm, neg_one_mul]
    linear_combination hneg / 2
  -- 5. Rayleigh–Ritz lower bound on `quadC (xxzHam q L Δ) (U_± ψ₀) ≥ E k₁`!
  have hRR : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      hH.eigenvalues k₁ ≤ (quadC (xxzHam q L Δ) (twistVec q L sgn ψ₀)).re := by
    intro sgn hsgn
    rw [quadC_spectral_expansion hH]
    have hnorm1 : ∑ k : SpinConfig q L,
        ‖∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * twistVec q L sgn ψ₀ x‖ ^ 2 = 1 := by
      rw [← norm_sq_spectral_expansion hH, twistVec_norm_sq, hψ₀_norm]
    calc hH.eigenvalues k₁
        = ∑ k : SpinConfig q L, hH.eigenvalues k₁ *
            ‖∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * twistVec q L sgn ψ₀ x‖ ^ 2 := by
          rw [← Finset.mul_sum, hnorm1, mul_one]
      _ ≤ ∑ k : SpinConfig q L, hH.eigenvalues k *
            ‖∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * twistVec q L sgn ψ₀ x‖ ^ 2 := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          by_cases hk : k = k₀
          · subst hk; rw [horth sgn hsgn, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right (hk₁_le k hk) (sq_nonneg _)
  -- 6. Ground-state energy `quadC (xxzHam q L Δ) ψ₀ = E k₀`!
  have hE0 : (quadC (xxzHam q L Δ) ψ₀).re = hH.eigenvalues k₀ := by
    rw [quadC_spectral_expansion hH]
    rw [Finset.sum_eq_single k₀]
    · have h1 : ∑ x : SpinConfig q L, ((b k₀ x : ℝ) : ℂ) * ψ₀ x = 1 := by
        have hsq : ∑ x : SpinConfig q L, (b k₀ x) ^ 2 = 1 := by
          have := b.orthonormal.1 k₀
          have h2 : ‖b k₀‖ ^ 2 = 1 := by rw [this, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at h2; simpa [sq] using h2
        have hc := congrArg Complex.ofReal hsq
        rw [Complex.ofReal_sum] at hc
        simpa [ψ₀, sq, Complex.ofReal_mul] using hc
      rw [h1, norm_one, one_pow, mul_one]
    · intro k _ hk
      have h0 : ∑ x : SpinConfig q L, b k x * b k₀ x = 0 := by
        have h1 : inner ℝ (b k) (b k₀) = 0 := b.orthonormal.2 hk
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa [dotProduct, mul_comm] using h1
      have hc := congrArg Complex.ofReal h0
      rw [Complex.ofReal_sum] at hc
      have h0c : ∑ x : SpinConfig q L, ((b k x : ℝ) : ℂ) * ψ₀ x = 0 := by
        simpa [ψ₀, Complex.ofReal_mul] using hc
      rw [h0c, norm_zero, zero_pow (by norm_num), mul_zero]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  -- 7. Combine with the exact symmetrized LSM energy identity and XY operator bound!
  have hid := congrArg Complex.re (lsm_symmetrized_energy_identity q hL Δ ψ₀)
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at hid
  have hxy := xyHam_quad_bound m hL ψ₀
  rw [hψ₀_norm, mul_one] at hxy
  have h1 := hRR 1 (Or.inl rfl)
  have h2 := hRR (-1) (Or.inr rfl)
  have hcos_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / (L : ℝ)) := by linarith [Real.cos_le_one (2 * Real.pi / (L : ℝ))]
  have hxy_lo : -((L : ℝ) * C) ≤ (quadC (xyHam q L) ψ₀).re := (abs_le.mp hxy).1
  nlinarith

/-- **LIEB–SCHULTZ–MATTIS (1961) QUANTITATIVE SPIN-1/2 XXZ / HEISENBERG GAPLESSNESS THEOREM**:
    Instantiates `affleck_lieb_half_integer_xxz` at `m = 0` (`q = 2, S = 1/2, C = 1/2`):
    `E₁(L) - E₀(L) ≤ (L / 2) * (1 - cos(2π / L)) ≤ π² / L` for EVERY even `L ≥ 2` and EVERY `Δ : ℝ`! -/
theorem lieb_schultz_mattis_spin_half_xxz {L : ℕ} (hL : 2 ≤ L) (hLe : Even L) (Δ : ℝ) :
    let hH := xxzHam_isHermitian 2 L Δ
    ∃ k₀ k₁ : SpinConfig 2 L,
      k₁ ≠ k₀ ∧
      (∀ k : SpinConfig 2 L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      hH.eigenvalues k₁ - hH.eigenvalues k₀ ≤ ((L : ℝ) / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ∧
      ((L : ℝ) / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) ≤ Real.pi ^ 2 / (L : ℝ) := by
  obtain ⟨k₀, k₁, hne, hmin, h1, h2⟩ := affleck_lieb_half_integer_xxz 0 hL hLe Δ
  have hC : spinVal 2 * (spinVal 2 + 1) - 1 / 4 = 1 / 2 := by dsimp [spinVal]; norm_num
  rw [hC] at h1 h2
  refine ⟨k₀, k₁, hne, hmin, ?_, ?_⟩
  · calc _ ≤ (L : ℝ) * (1 / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) := h1
      _ = ((L : ℝ) / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) := by ring
  · calc ((L : ℝ) / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ)))
        = (L : ℝ) * (1 / 2) * (1 - Real.cos (2 * Real.pi / (L : ℝ))) := by ring
      _ ≤ 2 * Real.pi ^ 2 * (1 / 2) / (L : ℝ) := h2
      _ = Real.pi ^ 2 / (L : ℝ) := by ring

end MassGapLocality.LSM
