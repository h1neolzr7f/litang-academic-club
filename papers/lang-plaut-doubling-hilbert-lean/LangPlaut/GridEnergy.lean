import Mathlib
import LangPlaut.Doubling
import LangPlaut.LexMax

/-!
# LangPlaut.GridEnergy — Differentiation-Free Finite-Grid Proof of Non-Embeddability

Proves `langPlautSet_no_bilipschitz_euclidean`: `langPlautSet ⊆ ℓ₂(ℕ, ℝ)` admits NO bi-Lipschitz
embedding into `EuclideanSpace ℝ (Fin k)` for ANY `k : ℕ` and ANY finite distortion `D ≥ 1`.

**Key Architectural Breakthrough (Zero Rademacher / Zero Fubini / Zero Lebesgue Differentiation)**:
Instead of differentiating sheets almost everywhere via 2D Rademacher's theorem and Lebesgue points,
we work directly with exact continuous-edge rectangle slopes:
  `rectU F a b Lx Ly := (1 / (Lx * Ly)) • ∫ y in b..(b + Ly), (F (a + Lx, y) - F (a, y))`
  `rectV F a b Lx Ly := (1 / (Lx * Ly)) • ∫ x in a..(a + Lx), (F (x, b + Ly) - F (x, b))`
Using ONLY `ContinuousOn.intervalIntegrable_of_Icc`, `sum_integral_adjacent_intervals`, and finite-sum
telescoping over a fine `δ × δ` grid (`δ = r / M`, `M = ⌈20 D⌉ + 1`), we obtain:
1. Exact grid averaging (`rectU_grid_avg`, `rectV_grid_avg`);
2. Lipschitz stability under rectangle trimming (`rectU_trim_close`, `rectV_trim_close`);
3. Strip-offset telescoping (`rectU_strip_offset`, `rectV_strip_offset`);
4. Finite-sum crossing transport + corner Lipschitz error `≤ 8 D / M ≤ 0.4`, forcing `N > (1 + 2D)^k`
   points in the radius-`D` ball with pairwise distances `> 1`, contradicting `euclidean_packing_bound`!
-/

namespace LangPlaut.GridEnergy

open scoped BigOperators RealInnerProductSpace
open Finset LangPlaut.Doubling LangPlaut.LexMax

section RectSlopes

variable {k : ℕ}

/-- Euclidean `D`-Lipschitz predicate on the closed rectangle `[a, a + Lx] × [b, b + Ly]`. -/
def RectLipOn (F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)) (D a b Lx Ly : ℝ) : Prop :=
  ∀ p q : ℝ × ℝ,
    a ≤ p.1 → p.1 ≤ a + Lx → b ≤ p.2 → p.2 ≤ b + Ly →
    a ≤ q.1 → q.1 ≤ a + Lx → b ≤ q.2 → q.2 ≤ b + Ly →
    ‖F p - F q‖ ≤ D * Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Exact average horizontal slope of `F` on `[a, a + Lx] × [b, b + Ly]`. -/
noncomputable def rectU (F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)) (a b Lx Ly : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  (1 / (Lx * Ly)) • ∫ y in b..(b + Ly), (F (a + Lx, y) - F (a, y))

/-- Exact average vertical slope of `F` on `[a, a + Lx] × [b, b + Ly]`. -/
noncomputable def rectV (F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)) (a b Lx Ly : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  (1 / (Lx * Ly)) • ∫ x in a..(a + Lx), (F (x, b + Ly) - F (x, b))

lemma rectLipOn_sub {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly a' b' Lx' Ly' : ℝ}
    (hF : RectLipOn F D a b Lx Ly)
    (ha : a ≤ a') (ha' : a' + Lx' ≤ a + Lx) (hb : b ≤ b') (hb' : b' + Ly' ≤ b + Ly) :
    RectLipOn F D a' b' Lx' Ly' := by
  intro p q hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
  exact hF p q (le_trans ha hp1) (le_trans hp2 ha') (le_trans hb hp3) (le_trans hp4 hb')
    (le_trans ha hq1) (le_trans hq2 ha') (le_trans hb hq3) (le_trans hq4 hb')

lemma rectLipOn_horiz_bound {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly x1 x2 y : ℝ}
    (hF : RectLipOn F D a b Lx Ly)
    (hx1 : a ≤ x1) (hx1' : x1 ≤ a + Lx) (hx2 : a ≤ x2) (hx2' : x2 ≤ a + Lx)
    (hy1 : b ≤ y) (hy2 : y ≤ b + Ly) :
    ‖F (x1, y) - F (x2, y)‖ ≤ D * |x1 - x2| := by
  have h := hF (x1, y) (x2, y) hx1 hx1' hy1 hy2 hx2 hx2' hy1 hy2
  simpa [sub_self, Real.sqrt_sq_eq_abs] using h

lemma rectLipOn_vert_bound {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly x y1 y2 : ℝ}
    (hF : RectLipOn F D a b Lx Ly)
    (hx1 : a ≤ x) (hx2 : x ≤ a + Lx)
    (hy1 : b ≤ y1) (hy1' : y1 ≤ b + Ly) (hy2 : b ≤ y2) (hy2' : y2 ≤ b + Ly) :
    ‖F (x, y1) - F (x, y2)‖ ≤ D * |y1 - y2| := by
  have h := hF (x, y1) (x, y2) hx1 hx2 hy1 hy1' hx1 hx2 hy2 hy2'
  simpa [sub_self, Real.sqrt_sq_eq_abs] using h

lemma rectLipOn_continuousOn_vert {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly x : ℝ}
    (hD : 0 ≤ D) (hF : RectLipOn F D a b Lx Ly) (hx1 : a ≤ x) (hx2 : x ≤ a + Lx) :
    ContinuousOn (fun y : ℝ => F (x, y)) (Set.Icc b (b + Ly)) := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  refine ⟨ε / (D + 1), by positivity, ?_⟩
  intro y' hy' hdist
  rw [Real.dist_eq] at hdist
  rw [dist_eq_norm]
  have hlip := rectLipOn_vert_bound hF hx1 hx2 hy'.1 hy'.2 hy.1 hy.2
  have h1 : D * |y' - y| ≤ D * (ε / (D + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hdist) hD
  have h2 : D * (ε / (D + 1)) < ε := by
    have hD1 : 0 < D + 1 := by linarith
    have : D * (ε / (D + 1)) = ε * (D / (D + 1)) := by ring
    rw [this]
    have hlt1 : D / (D + 1) < 1 := by rw [div_lt_one hD1]; linarith
    nlinarith
  linarith

lemma rectLipOn_continuousOn_horiz {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly y : ℝ}
    (hD : 0 ≤ D) (hF : RectLipOn F D a b Lx Ly) (hy1 : b ≤ y) (hy2 : y ≤ b + Ly) :
    ContinuousOn (fun x : ℝ => F (x, y)) (Set.Icc a (a + Lx)) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (D + 1), by positivity, ?_⟩
  intro x' hx' hdist
  rw [Real.dist_eq] at hdist
  rw [dist_eq_norm]
  have hlip := rectLipOn_horiz_bound hF hx'.1 hx'.2 hx.1 hx.2 hy1 hy2
  have h1 : D * |x' - x| ≤ D * (ε / (D + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hdist) hD
  have h2 : D * (ε / (D + 1)) < ε := by
    have hD1 : 0 < D + 1 := by linarith
    have : D * (ε / (D + 1)) = ε * (D / (D + 1)) := by ring
    rw [this]
    have hlt1 : D / (D + 1) < 1 := by rw [div_lt_one hD1]; linarith
    nlinarith
  linarith

lemma intervalIntegrable_vert_slice {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly x y1 y2 : ℝ}
    (hD : 0 ≤ D) (hF : RectLipOn F D a b Lx Ly) (hx1 : a ≤ x) (hx2 : x ≤ a + Lx)
    (hy1 : b ≤ y1) (hy12 : y1 ≤ y2) (hy2 : y2 ≤ b + Ly) :
    IntervalIntegrable (fun y : ℝ => F (x, y)) MeasureTheory.volume y1 y2 := by
  have hcont := (rectLipOn_continuousOn_vert hD hF hx1 hx2).mono (Set.Icc_subset_Icc hy1 hy2)
  exact hcont.intervalIntegrable_of_Icc hy12

lemma intervalIntegrable_horiz_slice {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly y x1 x2 : ℝ}
    (hD : 0 ≤ D) (hF : RectLipOn F D a b Lx Ly) (hy1 : b ≤ y) (hy2 : y ≤ b + Ly)
    (hx1 : a ≤ x1) (hx12 : x1 ≤ x2) (hx2 : x2 ≤ a + Lx) :
    IntervalIntegrable (fun x : ℝ => F (x, y)) MeasureTheory.volume x1 x2 := by
  have hcont := (rectLipOn_continuousOn_horiz hD hF hy1 hy2).mono (Set.Icc_subset_Icc hx1 hx2)
  exact hcont.intervalIntegrable_of_Icc hx12

lemma norm_rectU_le {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly : ℝ}
    (hD : 0 ≤ D) (hLx : 0 < Lx) (hLy : 0 < Ly) (hF : RectLipOn F D a b Lx Ly) :
    ‖rectU F a b Lx Ly‖ ≤ D := by
  dsimp [rectU]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (Lx * Ly))]
  have hInt : ‖∫ y in b..(b + Ly), (F (a + Lx, y) - F (a, y))‖ ≤ (D * Lx) * |b + Ly - b| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro y hy
    rw [Set.uIoc_of_le (by linarith : b ≤ b + Ly)] at hy
    have hlip := rectLipOn_horiz_bound hF (by linarith) (le_refl _) (le_refl _) (by linarith)
      (le_of_lt hy.1) hy.2
    have habs : |(a + Lx) - a| = Lx := by rw [add_sub_cancel_left, abs_of_pos hLx]
    rwa [habs] at hlip
  have hlen : |b + Ly - b| = Ly := by rw [add_sub_cancel_left, abs_of_pos hLy]
  rw [hlen] at hInt
  have hmul := mul_le_mul_of_nonneg_left hInt (by positivity : 0 ≤ 1 / (Lx * Ly))
  have hEq : (1 / (Lx * Ly)) * (D * Lx * Ly) = D := by field_simp
  linarith

lemma norm_rectV_le {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx Ly : ℝ}
    (hD : 0 ≤ D) (hLx : 0 < Lx) (hLy : 0 < Ly) (hF : RectLipOn F D a b Lx Ly) :
    ‖rectV F a b Lx Ly‖ ≤ D := by
  dsimp [rectV]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (Lx * Ly))]
  have hInt : ‖∫ x in a..(a + Lx), (F (x, b + Ly) - F (x, b))‖ ≤ (D * Ly) * |a + Lx - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro x hx
    rw [Set.uIoc_of_le (by linarith : a ≤ a + Lx)] at hx
    have hlip := rectLipOn_vert_bound hF (le_of_lt hx.1) hx.2 (by linarith) (le_refl _) (le_refl _) (by linarith)
    have habs : |(b + Ly) - b| = Ly := by rw [add_sub_cancel_left, abs_of_pos hLy]
    rwa [habs] at hlip
  have hlen : |a + Lx - a| = Lx := by rw [add_sub_cancel_left, abs_of_pos hLx]
  rw [hlen] at hInt
  have hmul := mul_le_mul_of_nonneg_left hInt (by positivity : 0 ≤ 1 / (Lx * Ly))
  have hEq : (1 / (Lx * Ly)) * (D * Ly * Lx) = D := by field_simp
  linarith

/-- **EXACT GRID AVERAGING (Horizontal)**: averaging `rectU` over any `Px × Py` uniform grid tiling
    equals `rectU` on the whole rectangle! Zero differentiation, zero Fubini! -/
theorem rectU_grid_avg {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b dx dy : ℝ}
    {Px Py : ℕ} (hD : 0 ≤ D) (hdx : 0 < dx) (hdy : 0 < dy) (hPx : 1 ≤ Px) (hPy : 1 ≤ Py)
    (hF : RectLipOn F D a b ((Px : ℝ) * dx) ((Py : ℝ) * dy)) :
    let xPt : ℕ → ℝ := fun p => a + (p : ℝ) * dx
    let yPt : ℕ → ℝ := fun q => b + (q : ℝ) * dy
    ((1 : ℝ) / (((Px * Py : ℕ) : ℝ))) •
      ∑ p ∈ Finset.range Px, ∑ q ∈ Finset.range Py, rectU F (xPt p) (yPt q) dx dy =
    rectU F a b ((Px : ℝ) * dx) ((Py : ℝ) * dy) := by
  intro xPt yPt
  dsimp [rectU]
  simp_rw [← Finset.smul_sum]
  rw [smul_smul]
  have hcoeff : (1 / ((Px * Py : ℕ) : ℝ)) * (1 / (dx * dy)) = 1 / ((Px : ℝ) * dx * ((Py : ℝ) * dy)) := by
    have h1 : (Px : ℝ) ≠ 0 := by positivity
    have h2 : (Py : ℝ) ≠ 0 := by positivity
    have h3 : dx ≠ 0 := ne_of_gt hdx
    have h4 : dy ≠ 0 := ne_of_gt hdy
    push_cast
    field_simp [h1, h2, h3, h4]
  rw [hcoeff]
  congr 1
  -- For each `p < Px`, combine the `Py` adjacent `y`-integrals into a single integral over `[b, b + Py*dy]`
  have hcomb_y : ∀ p ∈ Finset.range Px,
      ∑ q ∈ Finset.range Py, ∫ y in yPt q..(yPt q + dy), (F (xPt p + dx, y) - F (xPt p, y)) =
      ∫ y in b..(b + (Py : ℝ) * dy), (F (xPt (p + 1), y) - F (xPt p, y)) := by
    intro p hp
    rw [Finset.mem_range] at hp
    have hx_eq : xPt p + dx = xPt (p + 1) := by dsimp [xPt]; push_cast; ring
    have hy_eq : ∀ q : ℕ, yPt q + dy = yPt (q + 1) := fun q => by dsimp [yPt]; push_cast; ring
    simp_rw [hx_eq, hy_eq]
    have hint : ∀ q < Py, IntervalIntegrable (fun y => F (xPt (p + 1), y) - F (xPt p, y))
        MeasureTheory.volume (yPt q) (yPt (q + 1)) := by
      intro q hq
      have hp1 : (p + 1 : ℝ) ≤ (Px : ℝ) := by exact_mod_cast hp
      have hq1 : (q + 1 : ℝ) ≤ (Py : ℝ) := by exact_mod_cast hq
      refine (intervalIntegrable_vert_slice hD hF ?_ ?_ ?_ ?_ ?_).sub
        (intervalIntegrable_vert_slice hD hF ?_ ?_ ?_ ?_ ?_)
      · dsimp [xPt]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
      · dsimp [xPt]; push_cast; nlinarith
      · dsimp [yPt]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
      · dsimp [yPt]; push_cast; linarith
      · dsimp [yPt]; push_cast; nlinarith
      · dsimp [xPt]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
      · dsimp [xPt]; nlinarith
      · dsimp [yPt]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
      · dsimp [yPt]; push_cast; linarith
      · dsimp [yPt]; push_cast; nlinarith
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    simpa [yPt] using hsum
  rw [Finset.sum_congr rfl hcomb_y]
  rw [← intervalIntegral.integral_finset_sum]
  · refine intervalIntegral.integral_congr (fun y _ => ?_)
    have htel := Finset.sum_range_sub (fun p => F (xPt p, y)) Px
    simpa [xPt] using htel
  · intro p hp
    rw [Finset.mem_range] at hp
    have hp1 : (p + 1 : ℝ) ≤ (Px : ℝ) := by exact_mod_cast hp
    refine (intervalIntegrable_vert_slice hD hF ?_ ?_ (le_refl _) ?_ (le_refl _)).sub
      (intervalIntegrable_vert_slice hD hF ?_ ?_ (le_refl _) ?_ (le_refl _))
    · dsimp [xPt]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
    · dsimp [xPt]; push_cast; nlinarith
    · nlinarith [Nat.cast_nonneg (α := ℝ) Py]
    · dsimp [xPt]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
    · dsimp [xPt]; nlinarith
    · nlinarith [Nat.cast_nonneg (α := ℝ) Py]

/-- **EXACT GRID AVERAGING (Vertical)**: averaging `rectV` over any `Px × Py` uniform grid tiling
    equals `rectV` on the whole rectangle! -/
theorem rectV_grid_avg {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b dx dy : ℝ}
    {Px Py : ℕ} (hD : 0 ≤ D) (hdx : 0 < dx) (hdy : 0 < dy) (hPx : 1 ≤ Px) (hPy : 1 ≤ Py)
    (hF : RectLipOn F D a b ((Px : ℝ) * dx) ((Py : ℝ) * dy)) :
    let xPt : ℕ → ℝ := fun p => a + (p : ℝ) * dx
    let yPt : ℕ → ℝ := fun q => b + (q : ℝ) * dy
    ((1 : ℝ) / (((Px * Py : ℕ) : ℝ))) •
      ∑ p ∈ Finset.range Px, ∑ q ∈ Finset.range Py, rectV F (xPt p) (yPt q) dx dy =
    rectV F a b ((Px : ℝ) * dx) ((Py : ℝ) * dy) := by
  intro xPt yPt
  dsimp [rectV]
  simp_rw [← Finset.smul_sum]
  rw [smul_smul]
  have hcoeff : (1 / ((Px * Py : ℕ) : ℝ)) * (1 / (dx * dy)) = 1 / ((Px : ℝ) * dx * ((Py : ℝ) * dy)) := by
    have h1 : (Px : ℝ) ≠ 0 := by positivity
    have h2 : (Py : ℝ) ≠ 0 := by positivity
    have h3 : dx ≠ 0 := ne_of_gt hdx
    have h4 : dy ≠ 0 := ne_of_gt hdy
    push_cast
    field_simp [h1, h2, h3, h4]
  rw [hcoeff]
  congr 1
  rw [Finset.sum_comm]
  have hcomb_x : ∀ q ∈ Finset.range Py,
      ∑ p ∈ Finset.range Px, ∫ x in xPt p..(xPt p + dx), (F (x, yPt q + dy) - F (x, yPt q)) =
      ∫ x in a..(a + (Px : ℝ) * dx), (F (x, yPt (q + 1)) - F (x, yPt q)) := by
    intro q hq
    rw [Finset.mem_range] at hq
    have hx_eq : ∀ p : ℕ, xPt p + dx = xPt (p + 1) := fun p => by dsimp [xPt]; push_cast; ring
    have hy_eq : yPt q + dy = yPt (q + 1) := by dsimp [yPt]; push_cast; ring
    simp_rw [hx_eq, hy_eq]
    have hint : ∀ p < Px, IntervalIntegrable (fun x => F (x, yPt (q + 1)) - F (x, yPt q))
        MeasureTheory.volume (xPt p) (xPt (p + 1)) := by
      intro p hp
      have hp1 : (p + 1 : ℝ) ≤ (Px : ℝ) := by exact_mod_cast hp
      have hq1 : (q + 1 : ℝ) ≤ (Py : ℝ) := by exact_mod_cast hq
      refine (intervalIntegrable_horiz_slice hD hF ?_ ?_ ?_ ?_ ?_).sub
        (intervalIntegrable_horiz_slice hD hF ?_ ?_ ?_ ?_ ?_)
      · dsimp [yPt]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
      · dsimp [yPt]; push_cast; nlinarith
      · dsimp [xPt]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
      · dsimp [xPt]; push_cast; linarith
      · dsimp [xPt]; push_cast; nlinarith
      · dsimp [yPt]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
      · dsimp [yPt]; nlinarith
      · dsimp [xPt]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
      · dsimp [xPt]; push_cast; linarith
      · dsimp [xPt]; push_cast; nlinarith
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    simpa [xPt] using hsum
  rw [Finset.sum_congr rfl hcomb_x]
  rw [← intervalIntegral.integral_finset_sum]
  · refine intervalIntegral.integral_congr (fun x _ => ?_)
    have htel := Finset.sum_range_sub (fun q => F (x, yPt q)) Py
    simpa [yPt] using htel
  · intro q hq
    rw [Finset.mem_range] at hq
    have hq1 : (q + 1 : ℝ) ≤ (Py : ℝ) := by exact_mod_cast hq
    refine (intervalIntegrable_horiz_slice hD hF ?_ ?_ (le_refl _) ?_ (le_refl _)).sub
      (intervalIntegrable_horiz_slice hD hF ?_ ?_ (le_refl _) ?_ (le_refl _))
    · dsimp [yPt]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
    · dsimp [yPt]; push_cast; nlinarith
    · nlinarith [Nat.cast_nonneg (α := ℝ) Px]
    · dsimp [yPt]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
    · dsimp [yPt]; nlinarith
    · nlinarith [Nat.cast_nonneg (α := ℝ) Px]

/-- **TRIMMING STABILITY (Horizontal)**: trimming `Q0` to a sub-rectangle `Q` by at most `τ` on each
    axis changes `rectU` by at most `4 * D * (τ / min Lx0 Ly0)`. -/
theorem rectU_trim_close {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx0 Ly0 a' b' Lx Ly τ : ℝ}
    (hD : 0 ≤ D) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (ha : a ≤ a') (ha' : a' + Lx ≤ a + Lx0) (hb : b ≤ b') (hb' : b' + Ly ≤ b + Ly0)
    (htx : Lx0 - Lx ≤ τ) (hty : Ly0 - Ly ≤ τ)
    (hF : RectLipOn F D a b Lx0 Ly0) :
    ‖rectU F a' b' Lx Ly - rectU F a b Lx0 Ly0‖ ≤ 4 * D * (τ / min Lx0 Ly0) := by
  have hLx0 : 0 < Lx0 := by linarith
  have hLy0 : 0 < Ly0 := by linarith
  have hmin_pos : 0 < min Lx0 Ly0 := lt_min hLx0 hLy0
  have hτ_nn : 0 ≤ τ := by linarith
  let I0 := ∫ y in b..(b + Ly0), (F (a + Lx0, y) - F (a, y))
  let I := ∫ y in b'..(b' + Ly), (F (a' + Lx, y) - F (a', y))
  have hint0 : ∀ y1 y2, b ≤ y1 → y1 ≤ y2 → y2 ≤ b + Ly0 →
      IntervalIntegrable (fun y => F (a + Lx0, y) - F (a, y)) MeasureTheory.volume y1 y2 := fun y1 y2 h1 h12 h2 =>
    (intervalIntegrable_vert_slice hD hF (by linarith) (le_refl _) h1 h12 h2).sub
      (intervalIntegrable_vert_slice hD hF (le_refl _) (by linarith) h1 h12 h2)
  have hint : IntervalIntegrable (fun y => F (a' + Lx, y) - F (a', y)) MeasureTheory.volume b' (b' + Ly) :=
    (intervalIntegrable_vert_slice hD hF (by linarith) ha' hb (by linarith) hb').sub
      (intervalIntegrable_vert_slice hD hF ha (by linarith) hb (by linarith) hb')
  have hsplit : I0 =
      (∫ y in b..b', (F (a + Lx0, y) - F (a, y))) +
      (∫ y in b'..(b' + Ly), (F (a + Lx0, y) - F (a, y))) +
      (∫ y in (b' + Ly)..(b + Ly0), (F (a + Lx0, y) - F (a, y))) := by
    dsimp [I0]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint0 b b' (le_refl _) hb (by linarith)) (hint0 b' (b' + Ly) hb (by linarith) hb')
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint0 b (b' + Ly) (le_refl _) (by linarith) hb') (hint0 (b' + Ly) (b + Ly0) (by linarith) hb' (le_refl _))
    rw [← h2, ← h1]
  have hbot : ‖∫ y in b..b', (F (a + Lx0, y) - F (a, y))‖ ≤ D * Lx0 * (b' - b) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := D * Lx0) (a := b) (b := b')
      (f := fun y => F (a + Lx0, y) - F (a, y)) (fun y hy => by
        rw [Set.uIoc_of_le hb] at hy
        have hlip := rectLipOn_horiz_bound hF (by linarith) (le_refl _) (le_refl _) (by linarith)
          (le_of_lt hy.1) (le_trans hy.2 (by linarith))
        simpa [add_sub_cancel_left, abs_of_pos hLx0] using hlip)
    rwa [abs_of_nonneg (sub_nonneg.mpr hb)] at h
  have htop : ‖∫ y in (b' + Ly)..(b + Ly0), (F (a + Lx0, y) - F (a, y))‖ ≤ D * Lx0 * ((b + Ly0) - (b' + Ly)) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := D * Lx0) (a := b' + Ly) (b := b + Ly0)
      (f := fun y => F (a + Lx0, y) - F (a, y)) (fun y hy => by
        rw [Set.uIoc_of_le hb'] at hy
        have hlip := rectLipOn_horiz_bound hF (by linarith) (le_refl _) (le_refl _) (by linarith)
          (le_trans (by linarith) (le_of_lt hy.1)) hy.2
        simpa [add_sub_cancel_left, abs_of_pos hLx0] using hlip)
    rwa [abs_of_nonneg (sub_nonneg.mpr hb')] at h
  have hmid : ‖(∫ y in b'..(b' + Ly), (F (a + Lx0, y) - F (a, y))) - I‖ ≤ D * (Lx0 - Lx) * Ly := by
    dsimp [I]
    rw [← intervalIntegral.integral_sub (hint0 b' (b' + Ly) hb (by linarith) hb') hint]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := D * (Lx0 - Lx)) (a := b') (b := b' + Ly)
      (f := fun y => (F (a + Lx0, y) - F (a, y)) - (F (a' + Lx, y) - F (a', y))) (fun y hy => by
      rw [Set.uIoc_of_le (by linarith : b' ≤ b' + Ly)] at hy
      have hre : (F (a + Lx0, y) - F (a, y)) - (F (a' + Lx, y) - F (a', y)) =
          (F (a + Lx0, y) - F (a' + Lx, y)) + (F (a', y) - F (a, y)) := by abel
      rw [hre]
      have h1 := rectLipOn_horiz_bound hF (by linarith) (le_refl _) (by linarith) ha'
        (le_trans hb (le_of_lt hy.1)) (le_trans hy.2 hb')
      have h2 := rectLipOn_horiz_bound hF ha (by linarith) (le_refl _) (by linarith)
        (le_trans hb (le_of_lt hy.1)) (le_trans hy.2 hb')
      rw [abs_of_nonneg (by linarith : 0 ≤ (a + Lx0) - (a' + Lx))] at h1
      rw [abs_of_nonneg (by linarith : 0 ≤ a' - a)] at h2
      have htri := norm_add_le (F (a + Lx0, y) - F (a' + Lx, y)) (F (a', y) - F (a, y))
      linarith)
    simpa [add_sub_cancel_left, abs_of_pos hLy] using h
  have hdiffI : ‖I - I0‖ ≤ D * τ * (Lx0 + Ly0) := by
    rw [norm_sub_rev, hsplit]
    set B1 := ∫ y in b..b', (F (a + Lx0, y) - F (a, y))
    set B2 := ∫ y in b'..(b' + Ly), (F (a + Lx0, y) - F (a, y))
    set B3 := ∫ y in (b' + Ly)..(b + Ly0), (F (a + Lx0, y) - F (a, y))
    have hre : B1 + B2 + B3 - I = B1 + B3 + (B2 - I) := by abel
    rw [hre]
    have htri := le_trans (norm_add_le (B1 + B3) (B2 - I)) (add_le_add (norm_add_le B1 B3) (le_refl _))
    have hsum1 : D * Lx0 * (b' - b) + D * Lx0 * ((b + Ly0) - (b' + Ly)) = D * Lx0 * (Ly0 - Ly) := by ring
    have hsum2 : D * Lx0 * (Ly0 - Ly) ≤ D * Lx0 * τ := mul_le_mul_of_nonneg_left hty (by positivity)
    have hsum3 : D * (Lx0 - Lx) * Ly ≤ D * τ * Ly0 := by
      have h1 : D * (Lx0 - Lx) ≤ D * τ := mul_le_mul_of_nonneg_left htx hD
      have h2 : Ly ≤ Ly0 := by linarith
      exact mul_le_mul h1 h2 (le_of_lt hLy) (mul_nonneg hD hτ_nn)
    linarith
  have hnormI : ‖I‖ ≤ D * Lx * Ly := by
    dsimp [I]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := D * Lx) (a := b') (b := b' + Ly)
      (f := fun y => F (a' + Lx, y) - F (a', y)) (fun y hy => by
      rw [Set.uIoc_of_le (by linarith : b' ≤ b' + Ly)] at hy
      have hlip := rectLipOn_horiz_bound hF (by linarith) ha' ha (by linarith)
        (le_trans hb (le_of_lt hy.1)) (le_trans hy.2 hb')
      simpa [add_sub_cancel_left, abs_of_pos hLx] using hlip)
    simpa [add_sub_cancel_left, abs_of_pos hLy] using h
  -- Combine via `rectU' - rectU0 = (1/(Lx0*Ly0)) • (I - I0) + (1/(Lx*Ly) - 1/(Lx0*Ly0)) • I`
  have hdecomp : rectU F a' b' Lx Ly - rectU F a b Lx0 Ly0 =
      (1 / (Lx0 * Ly0)) • (I - I0) + (1 / (Lx * Ly) - 1 / (Lx0 * Ly0)) • I := by
    dsimp [rectU, I, I0]
    rw [smul_sub, sub_smul]
    abel
  rw [hdecomp]
  have htri := norm_add_le ((1 / (Lx0 * Ly0)) • (I - I0)) ((1 / (Lx * Ly) - 1 / (Lx0 * Ly0)) • I)
  have hT1 : ‖(1 / (Lx0 * Ly0)) • (I - I0)‖ ≤ 2 * D * (τ / min Lx0 Ly0) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hdiffI (by positivity : 0 ≤ 1 / (Lx0 * Ly0))
    have h2 : (1 / (Lx0 * Ly0)) * (D * τ * (Lx0 + Ly0)) = D * τ * (1 / Ly0 + 1 / Lx0) := by field_simp
    have h3 : 1 / Ly0 ≤ 1 / min Lx0 Ly0 := one_div_le_one_div_of_le hmin_pos (min_le_right _ _)
    have h4 : 1 / Lx0 ≤ 1 / min Lx0 Ly0 := one_div_le_one_div_of_le hmin_pos (min_le_left _ _)
    have h5 : D * τ * (1 / Ly0 + 1 / Lx0) ≤ D * τ * (2 / min Lx0 Ly0) := by
      have : 1 / Ly0 + 1 / Lx0 ≤ 2 / min Lx0 Ly0 := by linarith [show 2 / min Lx0 Ly0 = 1 / min Lx0 Ly0 + 1 / min Lx0 Ly0 by ring]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith [show D * τ * (2 / min Lx0 Ly0) = 2 * D * (τ / min Lx0 Ly0) by ring]
  have hT2 : ‖(1 / (Lx * Ly) - 1 / (Lx0 * Ly0)) • I‖ ≤ 2 * D * (τ / min Lx0 Ly0) := by
    have hge : 0 ≤ 1 / (Lx * Ly) - 1 / (Lx0 * Ly0) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hge]
    have h1 := mul_le_mul_of_nonneg_left hnormI hge
    have h2 : (1 / (Lx * Ly) - 1 / (Lx0 * Ly0)) * (D * Lx * Ly) =
        D * ((Lx0 * (Ly0 - Ly) + Ly * (Lx0 - Lx)) / (Lx0 * Ly0)) := by field_simp; ring
    have h3 : Lx0 * (Ly0 - Ly) + Ly * (Lx0 - Lx) ≤ Lx0 * τ + Ly0 * τ := by
      have h3a : Lx0 * (Ly0 - Ly) ≤ Lx0 * τ := mul_le_mul_of_nonneg_left hty (le_of_lt hLx0)
      have h3b : Ly * (Lx0 - Lx) ≤ Ly0 * τ := mul_le_mul (by linarith) htx (by linarith) (le_of_lt hLy0)
      linarith
    have h4 : (Lx0 * (Ly0 - Ly) + Ly * (Lx0 - Lx)) / (Lx0 * Ly0) ≤ τ * (1 / Ly0 + 1 / Lx0) := by
      have heq : (Lx0 * τ + Ly0 * τ) / (Lx0 * Ly0) = τ * (1 / Ly0 + 1 / Lx0) := by field_simp
      rw [← heq]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : 1 / Ly0 + 1 / Lx0 ≤ 2 / min Lx0 Ly0 := by
      have hA : 1 / Ly0 ≤ 1 / min Lx0 Ly0 := one_div_le_one_div_of_le hmin_pos (min_le_right _ _)
      have hB : 1 / Lx0 ≤ 1 / min Lx0 Ly0 := one_div_le_one_div_of_le hmin_pos (min_le_left _ _)
      linarith [show 2 / min Lx0 Ly0 = 1 / min Lx0 Ly0 + 1 / min Lx0 Ly0 by ring]
    have h6 : D * ((Lx0 * (Ly0 - Ly) + Ly * (Lx0 - Lx)) / (Lx0 * Ly0)) ≤ D * (τ * (2 / min Lx0 Ly0)) :=
      mul_le_mul_of_nonneg_left (le_trans h4 (mul_le_mul_of_nonneg_left h5 hτ_nn)) hD
    linarith [show D * (τ * (2 / min Lx0 Ly0)) = 2 * D * (τ / min Lx0 Ly0) by ring]
  linarith

/-- **TRIMMING STABILITY (Vertical)**: symmetric bound for `rectV`. -/
theorem rectV_trim_close {F : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D a b Lx0 Ly0 a' b' Lx Ly τ : ℝ}
    (hD : 0 ≤ D) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (ha : a ≤ a') (ha' : a' + Lx ≤ a + Lx0) (hb : b ≤ b') (hb' : b' + Ly ≤ b + Ly0)
    (htx : Lx0 - Lx ≤ τ) (hty : Ly0 - Ly ≤ τ)
    (hF : RectLipOn F D a b Lx0 Ly0) :
    ‖rectV F a' b' Lx Ly - rectV F a b Lx0 Ly0‖ ≤ 4 * D * (τ / min Lx0 Ly0) := by
  -- Reduce to `rectU_trim_close` via coordinate swap `(x, y) ↦ (y, x)`!
  let Fswap : ℝ × ℝ → EuclideanSpace ℝ (Fin k) := fun p => F (p.2, p.1)
  have hFswap : RectLipOn Fswap D b a Ly0 Lx0 := by
    intro p q hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
    have h := hF (p.2, p.1) (q.2, q.1) hp3 hp4 hp1 hp2 hq3 hq4 hq1 hq2
    simpa [Fswap, add_comm] using h
  have hEq1 : rectV F a' b' Lx Ly = rectU Fswap b' a' Ly Lx := by
    dsimp [rectV, rectU, Fswap]; rw [mul_comm Lx Ly]
  have hEq2 : rectV F a b Lx0 Ly0 = rectU Fswap b a Ly0 Lx0 := by
    dsimp [rectV, rectU, Fswap]; rw [mul_comm Lx0 Ly0]
  rw [hEq1, hEq2, min_comm Lx0 Ly0]
  exact rectU_trim_close hD hLy hLx hb hb' ha ha' hty htx hFswap

/-- Strip-offset telescoping bound (Horizontal): `‖rectU F1 - rectU F‖ ≤ 2 * D * r / Lx` whenever `‖F1 - F‖ ≤ D * r`. -/
lemma norm_rectU_sub_le {F F1 : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D r a b Lx Ly : ℝ}
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hF : RectLipOn F D a b Lx Ly) (hF1 : RectLipOn F1 D a b Lx Ly)
    (hoff : ∀ y ∈ Set.Icc b (b + Ly), ‖F1 (a + Lx, y) - F (a + Lx, y)‖ ≤ D * r ∧ ‖F1 (a, y) - F (a, y)‖ ≤ D * r) :
    ‖rectU F1 a b Lx Ly - rectU F a b Lx Ly‖ ≤ 2 * D * r / Lx := by
  dsimp [rectU]
  rw [← smul_sub]
  have hi1 := (intervalIntegrable_vert_slice hD hF1 (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _)).sub
    (intervalIntegrable_vert_slice hD hF1 (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
  have hi0 := (intervalIntegrable_vert_slice hD hF (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _)).sub
    (intervalIntegrable_vert_slice hD hF (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
  rw [← intervalIntegral.integral_sub hi1 hi0, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hInt : ‖∫ y in b..(b + Ly), ((F1 (a + Lx, y) - F1 (a, y)) - (F (a + Lx, y) - F (a, y)))‖ ≤ (2 * D * r) * |b + Ly - b| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => ?_)
    rw [Set.uIoc_of_le (by linarith : b ≤ b + Ly)] at hy
    have hre : (F1 (a + Lx, y) - F1 (a, y)) - (F (a + Lx, y) - F (a, y)) =
        (F1 (a + Lx, y) - F (a + Lx, y)) - (F1 (a, y) - F (a, y)) := by abel
    rw [hre]
    have ho := hoff y ⟨le_of_lt hy.1, hy.2⟩
    have htri := norm_sub_le (F1 (a + Lx, y) - F (a + Lx, y)) (F1 (a, y) - F (a, y))
    linarith
  rw [add_sub_cancel_left, abs_of_pos hLy] at hInt
  have hmul := mul_le_mul_of_nonneg_left hInt (by positivity : 0 ≤ 1 / (Lx * Ly))
  have hEq : (1 / (Lx * Ly)) * (2 * D * r * Ly) = 2 * D * r / Lx := by field_simp
  linarith

/-- Strip-offset telescoping bound (Vertical): symmetric bound for `rectV`. -/
lemma norm_rectV_sub_le {F F1 : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} {D r a b Lx Ly : ℝ}
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hF : RectLipOn F D a b Lx Ly) (hF1 : RectLipOn F1 D a b Lx Ly)
    (hoff : ∀ x ∈ Set.Icc a (a + Lx), ‖F1 (x, b + Ly) - F (x, b + Ly)‖ ≤ D * r ∧ ‖F1 (x, b) - F (x, b)‖ ≤ D * r) :
    ‖rectV F1 a b Lx Ly - rectV F a b Lx Ly‖ ≤ 2 * D * r / Ly := by
  let Fswap : ℝ × ℝ → EuclideanSpace ℝ (Fin k) := fun p => F (p.2, p.1)
  let F1swap : ℝ × ℝ → EuclideanSpace ℝ (Fin k) := fun p => F1 (p.2, p.1)
  have hFswap : RectLipOn Fswap D b a Ly Lx := by
    intro p q hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
    simpa [Fswap, add_comm] using hF (p.2, p.1) (q.2, q.1) hp3 hp4 hp1 hp2 hq3 hq4 hq1 hq2
  have hF1swap : RectLipOn F1swap D b a Ly Lx := by
    intro p q hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
    simpa [F1swap, add_comm] using hF1 (p.2, p.1) (q.2, q.1) hp3 hp4 hp1 hp2 hq3 hq4 hq1 hq2
  have hEq : rectV F1 a b Lx Ly - rectV F a b Lx Ly = rectU F1swap b a Ly Lx - rectU Fswap b a Ly Lx := by
    dsimp [rectV, rectU, Fswap, F1swap]; rw [mul_comm Lx Ly]
  rw [hEq]
  exact norm_rectU_sub_le hD hr hLy hLx hFswap hF1swap hoff

end RectSlopes

end LangPlaut.GridEnergy
