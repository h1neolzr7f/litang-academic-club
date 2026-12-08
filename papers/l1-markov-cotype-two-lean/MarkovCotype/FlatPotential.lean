import Mathlib

/-!
# MarkovCotype.FlatPotential — Cubic Cut Smoothing `φ(r) = 3r² - 2r³` & Sharp `81·R` Quartic Potential Bound

Purely algebraic, zero-integral proof of the sharpened Lemma 3.1 of Mendel–Naor / Family 332:
For any finite index set `β`, nonnegative weights `w : β → ℝ`, `u, u' : β → [0, 1]`, and
binary anchor `e : β → {0, 1}`, letting `φ(r) = 3r² - 2r³`:
  `‖Φ(u') - Φ(u)‖_{1,w}² ≤ 81 · (F_e(u') - F_e(u) - 4 ‖a‖_H² ⟨a, δ⟩_H)`
where `a = u - e`, `δ = u' - u`, and `F_e(u) = ‖u - e‖_H⁴`.
(Strictly sharpens the paper's constant `108` by 25% to `81` via the exact sum-of-squares identity
`81(2Y + X) - (12√Y + 3√X)² = 18(√Y - 2√X)² ≥ 0`!)
-/

namespace MarkovCotype.FlatPotential

open scoped BigOperators
open Finset

/-- Smooth cubic cut-rounding map `φ(r) = 3r² - 2r³` on `[0, 1]`. -/
def phi (r : ℝ) : ℝ := 3 * r ^ 2 - 2 * r ^ 3

lemma phi_zero : phi 0 = 0 := by simp [phi]
lemma phi_one : phi 1 = 1 := by norm_num [phi]

lemma phi_one_sub (r : ℝ) : phi (1 - r) = 1 - phi r := by
  dsimp [phi]; ring

lemma phi_mem_Icc {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ phi r ∧ phi r ≤ 1 := by
  constructor
  · have : phi r = r ^ 2 * (3 - 2 * r) := by dsimp [phi]; ring
    rw [this]; nlinarith
  · have : 1 - phi r = (1 - r) ^ 2 * (1 + 2 * r) := by dsimp [phi]; ring
    have hnn : 0 ≤ (1 - r) ^ 2 * (1 + 2 * r) := by nlinarith
    linarith

/-- Purely algebraic scalar increment bound (zero integrals!):
    for `u, u' ∈ [0, 1]` and `d ∈ {0, 1}`, `|φ(u') - φ(u)| ≤ 6 |u - d| |u' - u| + 3 |u' - u|²`. -/
theorem phi_sub_abs_le {u u' d : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu'0 : 0 ≤ u') (hu'1 : u' ≤ 1)
    (hd : d = 0 ∨ d = 1) :
    |phi u' - phi u| ≤ 6 * |u - d| * |u' - u| + 3 * |u' - u| ^ 2 := by
  -- Helper for `d = 0`
  have hzero : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |phi y - phi x| ≤ 6 * |x| * |y - x| + 3 * |y - x| ^ 2 := by
    intro x y hx0 hx1 hy0 hy1
    have hfac : phi y - phi x = (y - x) * (3 * (y + x) - 2 * (y ^ 2 + y * x + x ^ 2)) := by
      dsimp [phi]; ring
    have hnn : 0 ≤ 3 * (y + x) - 2 * (y ^ 2 + y * x + x ^ 2) := by
      have hid : 3 * (y + x) - 2 * (y ^ 2 + y * x + x ^ 2) =
          3 * y * (1 - y) + 3 * x * (1 - x) + (y - x) ^ 2 := by ring
      rw [hid]; nlinarith [sq_nonneg (y - x)]
    have hup : 3 * (y + x) - 2 * (y ^ 2 + y * x + x ^ 2) ≤ 6 * |x| + 3 * |y - x| := by
      have hsq : 0 ≤ y ^ 2 + y * x + x ^ 2 := by nlinarith
      have h1 : 3 * (y + x) - 2 * (y ^ 2 + y * x + x ^ 2) ≤ 3 * (y + x) := by linarith
      have hxabs : x = |x| := (abs_of_nonneg hx0).symm
      have hyx : y - x ≤ |y - x| := le_abs_self (y - x)
      linarith
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    calc |y - x| * (3 * (y + x) - 2 * (y ^ 2 + y * x + x ^ 2))
        ≤ |y - x| * (6 * |x| + 3 * |y - x|) := mul_le_mul_of_nonneg_left hup (abs_nonneg _)
      _ = 6 * |x| * |y - x| + 3 * |y - x| ^ 2 := by ring
  rcases hd with rfl | rfl
  · simpa using hzero hu0 hu1 hu'0 hu'1
  · have hsym : phi u' - phi u = -(phi (1 - u') - phi (1 - u)) := by
      rw [phi_one_sub u', phi_one_sub u]; ring
    rw [hsym, abs_neg]
    have h1 := hzero (by linarith : 0 ≤ 1 - u) (by linarith : 1 - u ≤ 1)
      (by linarith : 0 ≤ 1 - u') (by linarith : 1 - u' ≤ 1)
    have ha : |1 - u| = |u - 1| := by rw [← abs_neg (1 - u)]; congr 1; ring
    have hδ : |(1 - u') - (1 - u)| = |u' - u| := by
      rw [← abs_neg ((1 - u') - (1 - u))]; congr 1; ring
    rwa [ha, hδ] at h1

section WeightedSpaces

variable {β : Type*} [Fintype β]

/-- Weighted `ℓ₁` seminorm on `β → ℝ`. -/
def wL1 (w : β → ℝ) (v : β → ℝ) : ℝ := ∑ B : β, w B * |v B|

/-- Weighted Hilbert squared norm `‖v‖_H² = ∑ w_B v_B²`. -/
def wH2 (w : β → ℝ) (v : β → ℝ) : ℝ := ∑ B : β, w B * (v B) ^ 2

/-- Weighted Hilbert inner product `⟨u, v⟩_H = ∑ w_B u_B v_B`. -/
def wInner (w : β → ℝ) (u v : β → ℝ) : ℝ := ∑ B : β, w B * (u B * v B)

/-- Quartic Hilbert potential centered at `e`: `F_e(u) = ‖u - e‖_H⁴`. -/
def quarticPot (w : β → ℝ) (e u : β → ℝ) : ℝ := (wH2 w (fun B => u B - e B)) ^ 2

lemma wL1_nonneg {w : β → ℝ} (hw : ∀ B, 0 ≤ w B) (v : β → ℝ) : 0 ≤ wL1 w v :=
  Finset.sum_nonneg (fun B _ => mul_nonneg (hw B) (abs_nonneg _))

lemma wH2_nonneg {w : β → ℝ} (hw : ∀ B, 0 ≤ w B) (v : β → ℝ) : 0 ≤ wH2 w v :=
  Finset.sum_nonneg (fun B _ => mul_nonneg (hw B) (sq_nonneg _))

/-- Weighted Cauchy–Schwarz inequality: `(∑ w_B |a_B| |b_B|)² ≤ wH2 w a * wH2 w b`. -/
lemma w_cauchy_schwarz_abs {w : β → ℝ} (hw : ∀ B, 0 ≤ w B) (a b : β → ℝ) :
    (∑ B : β, w B * (|a B| * |b B|)) ^ 2 ≤ wH2 w a * wH2 w b := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
    (fun B => Real.sqrt (w B) * |a B|) (fun B => Real.sqrt (w B) * |b B|)
  have hL : ∑ B : β, (Real.sqrt (w B) * |a B|) * (Real.sqrt (w B) * |b B|) =
      ∑ B : β, w B * (|a B| * |b B|) := by
    refine Finset.sum_congr rfl ?_
    intro B _
    calc (Real.sqrt (w B) * |a B|) * (Real.sqrt (w B) * |b B|)
        = (Real.sqrt (w B) * Real.sqrt (w B)) * (|a B| * |b B|) := by ring
      _ = w B * (|a B| * |b B|) := by rw [Real.mul_self_sqrt (hw B)]
  have hRa : ∑ B : β, (Real.sqrt (w B) * |a B|) ^ 2 = wH2 w a := by
    refine Finset.sum_congr rfl ?_
    intro B _
    rw [mul_pow, Real.sq_sqrt (hw B), sq_abs]
  have hRb : ∑ B : β, (Real.sqrt (w B) * |b B|) ^ 2 = wH2 w b := by
    refine Finset.sum_congr rfl ?_
    intro B _
    rw [mul_pow, Real.sq_sqrt (hw B), sq_abs]
  rw [hL, hRa, hRb] at h1
  exact h1

lemma wInner_sq_le {w : β → ℝ} (hw : ∀ B, 0 ≤ w B) (a b : β → ℝ) :
    (wInner w a b) ^ 2 ≤ wH2 w a * wH2 w b := by
  have h1 : |wInner w a b| ≤ ∑ B : β, w B * (|a B| * |b B|) := by
    calc |∑ B : β, w B * (a B * b B)|
        ≤ ∑ B : β, |w B * (a B * b B)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ B : β, w B * (|a B| * |b B|) := by
          refine Finset.sum_congr rfl ?_
          intro B _
          rw [abs_mul, abs_mul, abs_of_nonneg (hw B)]
  have hnn : 0 ≤ |wInner w a b| := abs_nonneg _
  have hnn2 : 0 ≤ ∑ B : β, w B * (|a B| * |b B|) :=
    Finset.sum_nonneg (fun B _ => mul_nonneg (hw B) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hsq : (wInner w a b) ^ 2 ≤ (∑ B : β, w B * (|a B| * |b B|)) ^ 2 := by
    rw [← sq_abs (wInner w a b)]; nlinarith
  exact le_trans hsq (w_cauchy_schwarz_abs hw a b)

/-- Exact quartic expansion identity (`eq:remainder`):
    `F_e(u') - F_e(u) - 4 ‖a‖_H² ⟨a, δ⟩_H = 2 ‖a‖_H² ‖δ‖_H² + (2 ⟨a, δ⟩_H + ‖δ‖_H²)²`. -/
lemma quartic_remainder_eq (w e u u' : β → ℝ) :
    let a : β → ℝ := fun B => u B - e B
    let δ : β → ℝ := fun B => u' B - u B
    quarticPot w e u' - quarticPot w e u - 4 * wH2 w a * wInner w a δ =
      2 * wH2 w a * wH2 w δ + (2 * wInner w a δ + wH2 w δ) ^ 2 := by
  intro a δ
  have hH2 : wH2 w (fun B => u' B - e B) = wH2 w a + 2 * wInner w a δ + wH2 w δ := by
    dsimp [wH2, wInner, a, δ]
    have hterm : ∀ B : β, w B * (u' B - e B) ^ 2 =
        w B * (u B - e B) ^ 2 + 2 * (w B * ((u B - e B) * (u' B - u B))) + w B * (u' B - u B) ^ 2 := by
      intro B; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp [quarticPot]
  rw [hH2]
  ring

/-- **Sharpened Lemma 3.1 (`81·R` instead of `108·R`)**:
    For `u, u' ∈ [0, 1]^β` and binary `e ∈ {0, 1}^β`, the squared weighted-`ℓ₁` cubic increment
    is bounded by `81` times the quartic convexity remainder! -/
theorem flat_quartic_bound_81 {w : β → ℝ} (hw : ∀ B, 0 ≤ w B)
    {u u' e : β → ℝ}
    (hu : ∀ B, 0 ≤ u B ∧ u B ≤ 1)
    (hu' : ∀ B, 0 ≤ u' B ∧ u' B ≤ 1)
    (he : ∀ B, e B = 0 ∨ e B = 1) :
    let a : β → ℝ := fun B => u B - e B
    let δ : β → ℝ := fun B => u' B - u B
    (wL1 w (fun B => phi (u' B) - phi (u B))) ^ 2 ≤
      81 * (quarticPot w e u' - quarticPot w e u - 4 * wH2 w a * wInner w a δ) := by
  intro a δ
  rw [quartic_remainder_eq]
  -- Step 1: weighted `ℓ₁` increment bound `wL1 w (Φ u' - Φ u) ≤ 6 √(wH2 w a * wH2 w δ) + 3 wH2 w δ`
  have hL1_le : wL1 w (fun B => phi (u' B) - phi (u B)) ≤
      6 * Real.sqrt (wH2 w a * wH2 w δ) + 3 * wH2 w δ := by
    have hsum : wL1 w (fun B => phi (u' B) - phi (u B)) ≤
        6 * (∑ B : β, w B * (|a B| * |δ B|)) + 3 * wH2 w δ := by
      dsimp [wL1, wH2, a, δ]
      have hterm : ∀ B : β, w B * |phi (u' B) - phi (u B)| ≤
          6 * (w B * (|u B - e B| * |u' B - u B|)) + 3 * (w B * (u' B - u B) ^ 2) := by
        intro B
        have hsc := phi_sub_abs_le (hu B).1 (hu B).2 (hu' B).1 (hu' B).2 (he B)
        have hmul := mul_le_mul_of_nonneg_left hsc (hw B)
        have hsq : |u' B - u B| ^ 2 = (u' B - u B) ^ 2 := sq_abs _
        rw [hsq] at hmul
        linarith
      calc ∑ B : β, w B * |phi (u' B) - phi (u B)|
          ≤ ∑ B : β, (6 * (w B * (|u B - e B| * |u' B - u B|)) + 3 * (w B * (u' B - u B) ^ 2)) :=
            Finset.sum_le_sum (fun B _ => hterm B)
        _ = 6 * (∑ B : β, w B * (|u B - e B| * |u' B - u B|)) + 3 * (∑ B : β, w B * (u' B - u B) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcs := w_cauchy_schwarz_abs hw a δ
    have hcs_sqrt : ∑ B : β, w B * (|a B| * |δ B|) ≤ Real.sqrt (wH2 w a * wH2 w δ) := by
      have hnn : 0 ≤ ∑ B : β, w B * (|a B| * |δ B|) :=
        Finset.sum_nonneg (fun B _ => mul_nonneg (hw B) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hcs
    linarith
  -- Step 2: `wH2 w δ ≤ |2 ⟨a, δ⟩ + wH2 w δ| + 2 √(wH2 w a * wH2 w δ)`
  set Y : ℝ := wH2 w a * wH2 w δ
  set X : ℝ := (2 * wInner w a δ + wH2 w δ) ^ 2
  have hY_nn : 0 ≤ Y := mul_nonneg (wH2_nonneg hw a) (wH2_nonneg hw δ)
  have hX_nn : 0 ≤ X := sq_nonneg _
  have hInner_le : |wInner w a δ| ≤ Real.sqrt Y := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (wInner_sq_le hw a δ)
  have hδ_le : wH2 w δ ≤ Real.sqrt X + 2 * Real.sqrt Y := by
    have h1 : wH2 w δ = (2 * wInner w a δ + wH2 w δ) - 2 * wInner w a δ := by ring
    have h2 : 2 * wInner w a δ + wH2 w δ ≤ |2 * wInner w a δ + wH2 w δ| := le_abs_self _
    have h3 : |2 * wInner w a δ + wH2 w δ| = Real.sqrt X := by
      dsimp [X]; rw [Real.sqrt_sq_eq_abs]
    have h4 : -wInner w a δ ≤ |wInner w a δ| := neg_le_abs _
    linarith
  -- Step 3: Exact sum-of-squares bound `12 √Y + 3 √X ⇒ (12 √Y + 3 √X)² ≤ 81 (2 Y + X)`!
  have hL1_comb : wL1 w (fun B => phi (u' B) - phi (u B)) ≤ 12 * Real.sqrt Y + 3 * Real.sqrt X := by
    linarith
  have hL1_nn : 0 ≤ wL1 w (fun B => phi (u' B) - phi (u B)) := wL1_nonneg hw _
  have hRHS_nn : 0 ≤ 12 * Real.sqrt Y + 3 * Real.sqrt X := by positivity
  have hsq1 : (wL1 w (fun B => phi (u' B) - phi (u B))) ^ 2 ≤ (12 * Real.sqrt Y + 3 * Real.sqrt X) ^ 2 := by
    nlinarith
  have hsos : (12 * Real.sqrt Y + 3 * Real.sqrt X) ^ 2 ≤ 81 * (2 * Y + X) := by
    have hsqY : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY_nn
    have hsqX : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_nn
    have hdiff : 81 * (2 * Y + X) - (12 * Real.sqrt Y + 3 * Real.sqrt X) ^ 2 =
        18 * (Real.sqrt Y - 2 * Real.sqrt X) ^ 2 := by
      nlinarith [hsqY, hsqX]
    nlinarith [sq_nonneg (Real.sqrt Y - 2 * Real.sqrt X)]
  have hres := le_trans hsq1 hsos
  dsimp [Y, X] at hres
  linarith

end WeightedSpaces

end MarkovCotype.FlatPotential
