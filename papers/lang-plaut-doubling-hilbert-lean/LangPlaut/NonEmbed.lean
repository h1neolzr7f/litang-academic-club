import Mathlib
import LangPlaut.Doubling
import LangPlaut.LexMax
import LangPlaut.GridEnergy

/-!
# LangPlaut.NonEmbed — Non-Embeddability of `langPlautSet` into Any `EuclideanSpace ℝ (Fin k)`

Assembles our differentiation-free finite-grid proof of `langPlautSet_no_bilipschitz_euclidean`:
no map `f : H2 → EuclideanSpace ℝ (Fin k)` can satisfy
  `dist z z' ≤ dist (f z) (f z') ≤ D * dist z z'` for all `z, z' ∈ langPlautSet`.
-/

namespace LangPlaut.NonEmbed

open scoped BigOperators RealInnerProductSpace
open Finset LangPlaut.Doubling LangPlaut.LexMax LangPlaut.GridEnergy

/-- Sheet map `p ↦ f (embedPoint p J col)` on `ℝ × ℝ`. -/
noncomputable def sheet {k : ℕ} (f : H2 → EuclideanSpace ℝ (Fin k)) (J : Finset ℕ) (col : ℕ → ℕ) :
    ℝ × ℝ → EuclideanSpace ℝ (Fin k) :=
  fun p => f (embedPoint p J col)

/-- A valid closed rectangle `[a, a + Lx] × [b, b + Ly]` inside the domain of `(J, col)`. -/
def ValidSheetRect (J : Finset ℕ) (col : ℕ → ℕ) (a b Lx Ly : ℝ) : Prop :=
  0 < Lx ∧ 0 < Ly ∧
  ∀ p : ℝ × ℝ, a ≤ p.1 → p.1 ≤ a + Lx → b ≤ p.2 → p.2 ≤ b + Ly → IsValidTuple p J col

lemma sheet_rectLipOn {k : ℕ} {f : H2 → EuclideanSpace ℝ (Fin k)} {D : ℝ}
    (hf : ∀ z ∈ langPlautSet, ∀ z' ∈ langPlautSet, dist (f z) (f z') ≤ D * dist z z')
    {J : Finset ℕ} {col : ℕ → ℕ} {a b Lx Ly : ℝ} (hV : ValidSheetRect J col a b Lx Ly) :
    RectLipOn (sheet f J col) D a b Lx Ly := by
  intro p q hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
  have hp_mem : embedPoint p J col ∈ langPlautSet := ⟨p, J, col, hV.2.2 p hp1 hp2 hp3 hp4, rfl⟩
  have hq_mem : embedPoint q J col ∈ langPlautSet := ⟨q, J, col, hV.2.2 q hq1 hq2 hq3 hq4, rfl⟩
  have h := hf _ hp_mem _ hq_mem
  rw [dist_eq_norm, dist_embedPoint_same_tuple] at h
  exact h

/-- Helper: pigeonhole on a nonempty `Finset`: there exists an element `≤` the average. -/
private lemma exists_le_finset_avg {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (g : ι → ℝ) :
    ∃ i ∈ I, g i ≤ (1 / (I.card : ℝ)) * ∑ j ∈ I, g j := by
  by_contra hall
  push Not at hall
  have hlt : ∑ i ∈ I, ((1 / (I.card : ℝ)) * ∑ j ∈ I, g j) < ∑ i ∈ I, g i :=
    Finset.sum_lt_sum_of_nonempty hI (fun i hi => hall i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hcard : (I.card : ℝ) ≠ 0 := by exact_mod_cast hI.card_pos.ne'
  have hEq : (I.card : ℝ) * ((1 / (I.card : ℝ)) * ∑ j ∈ I, g j) = ∑ j ∈ I, g j := by
    field_simp [hcard]
  linarith

/-- Helper: finite-sum Cauchy–Schwarz for `EuclideanSpace` vectors:
    `‖∑ i ∈ range m, v i‖ ≤ √m * √(∑ i ∈ range m, ‖v i‖²)`. -/
private lemma norm_sum_range_le_sqrt {k : ℕ} (m : ℕ) (v : ℕ → EuclideanSpace ℝ (Fin k)) :
    ‖∑ i ∈ Finset.range m, v i‖ ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ i ∈ Finset.range m, ‖v i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ Finset.range m, v i‖ ≤ ∑ i ∈ Finset.range m, ‖v i‖ := norm_sum_le _ _
  have hcs : (∑ i ∈ Finset.range m, ‖v i‖) ^ 2 ≤ (m : ℝ) * ∑ i ∈ Finset.range m, ‖v i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
    simpa using h
  have hnn_sum : 0 ≤ ∑ i ∈ Finset.range m, ‖v i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hnn_sq : 0 ≤ ∑ i ∈ Finset.range m, ‖v i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : (∑ i ∈ Finset.range m, ‖v i‖) ^ 2 ≤ (Real.sqrt (m : ℝ) * Real.sqrt (∑ i ∈ Finset.range m, ‖v i‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hnn_sq]
    exact hcs
  have hnn_r : 0 ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ i ∈ Finset.range m, ‖v i‖ ^ 2) := by positivity
  exact le_trans h1 (le_of_sq_le_sq (by simpa [sq] using hsq) hnn_r)

/-- Helper: vertical-edge average of `h = (F1 - F) / r` at `x0` over `[y0, y0 + δ]` is within `2*D*δ/r` of `h(x0, y0)`. -/
private lemma vert_edge_avg_close {k : ℕ} {F F1 : ℝ × ℝ → EuclideanSpace ℝ (Fin k)}
    {D r x0 y0 δ : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hδ : 0 < δ)
    (hF : ∀ y ∈ Set.Icc y0 (y0 + δ), ‖F (x0, y) - F (x0, y0)‖ ≤ D * |y - y0|)
    (hF1 : ∀ y ∈ Set.Icc y0 (y0 + δ), ‖F1 (x0, y) - F1 (x0, y0)‖ ≤ D * |y - y0|)
    (hInt : IntervalIntegrable (fun y => F1 (x0, y) - F (x0, y)) MeasureTheory.volume y0 (y0 + δ)) :
    ‖((1 / (r * δ)) • ∫ y in y0..(y0 + δ), (F1 (x0, y) - F (x0, y))) -
     (1 / r) • (F1 (x0, y0) - F (x0, y0))‖ ≤ 2 * D * δ / r := by
  have hconst : (1 / r) • (F1 (x0, y0) - F (x0, y0)) =
      (1 / (r * δ)) • ∫ _y in y0..(y0 + δ), (F1 (x0, y0) - F (x0, y0)) := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul]
    congr 1
    field_simp [ne_of_gt hr, ne_of_gt hδ]
  rw [hconst, ← smul_sub, ← intervalIntegral.integral_sub hInt intervalIntegrable_const,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (r * δ))]
  have hbound : ‖∫ y in y0..(y0 + δ), ((F1 (x0, y) - F (x0, y)) - (F1 (x0, y0) - F (x0, y0)))‖ ≤
      (2 * D * δ) * |y0 + δ - y0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => ?_)
    rw [Set.uIoc_of_le (by linarith : y0 ≤ y0 + δ)] at hy
    have hre : (F1 (x0, y) - F (x0, y)) - (F1 (x0, y0) - F (x0, y0)) =
        (F1 (x0, y) - F1 (x0, y0)) - (F (x0, y) - F (x0, y0)) := by abel
    rw [hre]
    have h1 := hF1 y ⟨le_of_lt hy.1, hy.2⟩
    have h2 := hF y ⟨le_of_lt hy.1, hy.2⟩
    have habs : |y - y0| ≤ δ := by rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.2]
    have htri := norm_sub_le (F1 (x0, y) - F1 (x0, y0)) (F (x0, y) - F (x0, y0))
    nlinarith
  rw [add_sub_cancel_left, abs_of_pos hδ] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / (r * δ))
  have hEq : (1 / (r * δ)) * (2 * D * δ * δ) = 2 * D * δ / r := by field_simp [ne_of_gt hr, ne_of_gt hδ]
  linarith

/-- Symmetric helper for horizontal-edge average at `y0` over `[x0, x0 + δ]`. -/
private lemma horiz_edge_avg_close {k : ℕ} {F F1 : ℝ × ℝ → EuclideanSpace ℝ (Fin k)}
    {D r x0 y0 δ : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hδ : 0 < δ)
    (hF : ∀ x ∈ Set.Icc x0 (x0 + δ), ‖F (x, y0) - F (x0, y0)‖ ≤ D * |x - x0|)
    (hF1 : ∀ x ∈ Set.Icc x0 (x0 + δ), ‖F1 (x, y0) - F1 (x0, y0)‖ ≤ D * |x - x0|)
    (hInt : IntervalIntegrable (fun x => F1 (x, y0) - F (x, y0)) MeasureTheory.volume x0 (x0 + δ)) :
    ‖((1 / (r * δ)) • ∫ x in x0..(x0 + δ), (F1 (x, y0) - F (x, y0))) -
     (1 / r) • (F1 (x0, y0) - F (x0, y0))‖ ≤ 2 * D * δ / r := by
  exact vert_edge_avg_close (F := fun p => F (p.2, p.1)) (F1 := fun p => F1 (p.2, p.1)) hD hr hδ hF hF1 hInt

/-- Helper: integer strip alignment for `ValidSheetRect` when adding level `j ∉ J` on a horizontal strip! -/
private lemma validSheetRect_insert_H {J : Finset ℕ} {col : ℕ → ℕ} {a b Lx Ly : ℝ}
    (hV : ValidSheetRect J col a b Lx Ly) {j i : ℕ} (hj : j ∉ J) (hi : i < NSeq j)
    {qInt : ℤ} (hqmod : qInt.emod (NSeq j : ℤ) = (i : ℤ))
    {x0 y0 dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hx1 : a ≤ x0) (hx2 : x0 + dx ≤ a + Lx) (hy1 : b ≤ y0) (hy2 : y0 + dy ≤ b + Ly)
    (hstrip1 : (qInt : ℝ) * rSeq j ≤ y0) (hstrip2 : y0 + dy ≤ ((qInt + 1 : ℤ) : ℝ) * rSeq j) :
    ValidSheetRect (insert j J) (Function.update col j i) x0 y0 dx dy := by
  refine ⟨hdx, hdy, ?_⟩
  intro p hp1 hp2 hp3 hp4 k hk
  rcases Finset.mem_insert.mp hk with rfl | hkJ
  · rw [Function.update_self]
    refine ⟨hi, Or.inl ⟨qInt, hqmod, le_trans hstrip1 hp3, le_trans hp4 hstrip2⟩⟩
  · have hkj : k ≠ j := fun h => hj (h ▸ hkJ)
    rw [Function.update_of_ne hkj]
    exact hV.2.2 p (le_trans hx1 hp1) (le_trans hp2 hx2) (le_trans hy1 hp3) (le_trans hp4 hy2) k hkJ

/-- Helper: integer strip alignment for `ValidSheetRect` when adding level `j ∉ J` on a vertical strip! -/
private lemma validSheetRect_insert_V {J : Finset ℕ} {col : ℕ → ℕ} {a b Lx Ly : ℝ}
    (hV : ValidSheetRect J col a b Lx Ly) {j m : ℕ} (hj : j ∉ J) (hm : m < NSeq j)
    {qInt : ℤ} (hqmod : qInt.emod (NSeq j : ℤ) = (m : ℤ))
    {x0 y0 dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hx1 : a ≤ x0) (hx2 : x0 + dx ≤ a + Lx) (hy1 : b ≤ y0) (hy2 : y0 + dy ≤ b + Ly)
    (hstrip1 : (qInt : ℝ) * ((WSeq j : ℝ) * rSeq j) ≤ x0)
    (hstrip2 : x0 + dx ≤ ((qInt + 1 : ℤ) : ℝ) * ((WSeq j : ℝ) * rSeq j)) :
    ValidSheetRect (insert j J) (Function.update col j m) x0 y0 dx dy := by
  refine ⟨hdx, hdy, ?_⟩
  intro p hp1 hp2 hp3 hp4 k hk
  rcases Finset.mem_insert.mp hk with rfl | hkJ
  · rw [Function.update_self]
    refine ⟨hm, Or.inr ⟨qInt, hqmod, le_trans hstrip1 hp1, le_trans hp2 hstrip2⟩⟩
  · have hkj : k ≠ j := fun h => hj (h ▸ hkJ)
    rw [Function.update_of_ne hkj]
    exact hV.2.2 p (le_trans hx1 hp1) (le_trans hp2 hx2) (le_trans hy1 hp3) (le_trans hp4 hy2) k hkJ

/-- Helper: `(z * N + m).emod N = m % N` in `ℤ`. -/
private lemma int_mul_add_emod (z : ℤ) (m N : ℕ) :
    (z * (N : ℤ) + (m : ℤ)).emod (N : ℤ) = ((m % N : ℕ) : ℤ) := by
  change (z * (N : ℤ) + (m : ℤ)) % (N : ℤ) = ((m % N : ℕ) : ℤ)
  rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, ← Int.natCast_emod]

/-- Helper: reindexing `∑ p ∈ range (A * B), g p = ∑ a ∈ range A, ∑ b ∈ range B, g (a * B + b)`. -/
private lemma sum_range_mul_split {α : Type*} [AddCommMonoid α] (A B : ℕ) (hB : 0 < B) (g : ℕ → α) :
    ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, g (a * B + b) = ∑ p ∈ Finset.range (A * B), g p := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p => (p / B, p % B)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_range] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
      Finset.mem_range.mpr (Nat.mod_lt p hB)⟩
  · intro p1 _ p2 _ hEq
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; dsimp at h1 h2
    have d1 := Nat.div_add_mod p1 B; have d2 := Nat.div_add_mod p2 B
    rw [← d1, ← d2, h1, h2]
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hab
    have hlt : a * B + b < A * B := by
      have hmul := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hab.1)
      rw [Nat.succ_mul] at hmul; omega
    refine ⟨a * B + b, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), ?_⟩
    ext
    · dsimp; rw [mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hab.2, add_zero]
    · dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hab.2]
  · intro p _
    dsimp; have h := Nat.div_add_mod p B; rw [mul_comm] at h; rw [h]

/-- Helper: horizontal strip validity for fine row `q` on `[x0, x0 + lx] × [b + q*δ, b + (q+1)*δ]`. -/
private lemma validSheetRect_row_band {J : Finset ℕ} {col : ℕ → ℕ} {a b Lx Ly x0 lx δ : ℝ}
    {j N M q : ℕ} {ayInt : ℤ}
    (hV_Q : ValidSheetRect J col a b Lx Ly) (hj : j ∉ J) (hNj : NSeq j = N) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hb : b = (ayInt : ℝ) * ((N : ℝ) * rSeq j)) (hδ : δ = rSeq j / (M : ℝ))
    (hlx : 0 < lx) (hδ_pos : 0 < δ)
    (hx1 : a ≤ x0) (hx2 : x0 + lx ≤ a + Lx) (hy1 : b ≤ b + (q : ℝ) * δ) (hy2 : b + (q : ℝ) * δ + δ ≤ b + Ly) :
    ValidSheetRect (insert j J) (Function.update col j ((q / M) % N)) x0 (b + (q : ℝ) * δ) lx δ := by
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hhi_lt : (q / M) % N < NSeq j := by rw [hNj]; exact Nat.mod_lt _ (by omega)
  let d : ℕ := q / M
  let qInt : ℤ := ayInt * (N : ℤ) + (d : ℤ)
  have hqmod : qInt.emod (NSeq j : ℤ) = ((d % N : ℕ) : ℤ) := by
    rw [hNj]; exact int_mul_add_emod ayInt d N
  refine validSheetRect_insert_H hV_Q hj hhi_lt hqmod hlx hδ_pos hx1 hx2 hy1 hy2 ?_ ?_
  · rw [hb, hδ]
    have hdivR : (d : ℝ) * (M : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_mul_le_self q M
    have hmul := mul_le_mul_of_nonneg_right hdivR (show 0 ≤ rSeq j / (M : ℝ) by have := rSeq_pos j; positivity)
    have hL : (qInt : ℝ) * rSeq j = (ayInt : ℝ) * ((N : ℝ) * rSeq j) + ((d : ℝ) * (M : ℝ)) * (rSeq j / (M : ℝ)) := by
      have hMc : (M : ℝ) * (rSeq j / (M : ℝ)) = rSeq j := by rw [mul_comm]; exact div_mul_cancel₀ _ (ne_of_gt hM_rpos)
      have hqc : (qInt : ℝ) = (ayInt : ℝ) * (N : ℝ) + (d : ℝ) := by
        dsimp only [qInt]; rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      rw [mul_assoc (d : ℝ), hMc, hqc]; ring
    linarith only [hL, hmul]
  · rw [hb, hδ]
    have hdiv : q + 1 ≤ (d + 1) * M := by
      rw [mul_comm]; exact Nat.succ_le_of_lt (Nat.lt_mul_div_succ q (by omega : 0 < M))
    have hdivR : (q : ℝ) + 1 ≤ ((d : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hdiv
    have hmul := mul_le_mul_of_nonneg_right hdivR (show 0 ≤ rSeq j / (M : ℝ) by have := rSeq_pos j; positivity)
    have hR : ((qInt + 1 : ℤ) : ℝ) * rSeq j =
        (ayInt : ℝ) * ((N : ℝ) * rSeq j) + (((d : ℝ) + 1) * (M : ℝ)) * (rSeq j / (M : ℝ)) := by
      have hMc : (M : ℝ) * (rSeq j / (M : ℝ)) = rSeq j := by rw [mul_comm]; exact div_mul_cancel₀ _ (ne_of_gt hM_rpos)
      have hqc : ((qInt + 1 : ℤ) : ℝ) = (ayInt : ℝ) * (N : ℝ) + (d : ℝ) + 1 := by
        dsimp only [qInt]; rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_one]
      rw [mul_assoc ((d : ℝ) + 1), hMc, hqc]; ring
    have hL : (q : ℝ) * (rSeq j / (M : ℝ)) + rSeq j / (M : ℝ) = ((q : ℝ) + 1) * (rSeq j / (M : ℝ)) := by ring
    linarith only [hL, hR, hmul]

/-- Helper: vertical strip validity for fine col `p` on `[a + p*δ, a + (p+1)*δ] × [y0, y0 + ly]`. -/
private lemma validSheetRect_col_band {J : Finset ℕ} {col : ℕ → ℕ} {a b Lx Ly y0 ly δ : ℝ}
    {j N n M p : ℕ} {axInt : ℤ}
    (hV_Q : ValidSheetRect J col a b Lx Ly) (hj : j ∉ J)
    (hNj : NSeq j = N) (hWj : WSeq j = n) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (ha : a = (axInt : ℝ) * ((N : ℝ) * (n : ℝ) * rSeq j)) (hδ : δ = rSeq j / (M : ℝ))
    (hδ_pos : 0 < δ) (hly : 0 < ly)
    (hx1 : a ≤ a + (p : ℝ) * δ) (hx2 : a + (p : ℝ) * δ + δ ≤ a + Lx) (hy1 : b ≤ y0) (hy2 : y0 + ly ≤ b + Ly) :
    ValidSheetRect (insert j J) (Function.update col j ((p / (n * M)) % N)) (a + (p : ℝ) * δ) y0 δ ly := by
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hhi_lt : (p / (n * M)) % N < NSeq j := by rw [hNj]; exact Nat.mod_lt _ (by omega)
  let d : ℕ := p / (n * M)
  let pInt : ℤ := axInt * (N : ℤ) + (d : ℤ)
  have hpmod : pInt.emod (NSeq j : ℤ) = ((d % N : ℕ) : ℤ) := by
    rw [hNj]; exact int_mul_add_emod axInt d N
  refine validSheetRect_insert_V hV_Q hj hhi_lt hpmod hδ_pos hly hx1 hx2 hy1 hy2 ?_ ?_
  · rw [hWj, ha, hδ]
    have hdivR : (d : ℝ) * ((n : ℝ) * (M : ℝ)) ≤ (p : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self p (n * M)
    have hmul := mul_le_mul_of_nonneg_right hdivR (show 0 ≤ rSeq j / (M : ℝ) by have := rSeq_pos j; positivity)
    have hL : (pInt : ℝ) * ((n : ℝ) * rSeq j) =
        (axInt : ℝ) * ((N : ℝ) * (n : ℝ) * rSeq j) + ((d : ℝ) * ((n : ℝ) * (M : ℝ))) * (rSeq j / (M : ℝ)) := by
      have hMc : (M : ℝ) * (rSeq j / (M : ℝ)) = rSeq j := by rw [mul_comm]; exact div_mul_cancel₀ _ (ne_of_gt hM_rpos)
      have hM_cancel : ((n : ℝ) * (M : ℝ)) * (rSeq j / (M : ℝ)) = (n : ℝ) * rSeq j := by rw [mul_assoc, hMc]
      have hpc : (pInt : ℝ) = (axInt : ℝ) * (N : ℝ) + (d : ℝ) := by
        dsimp only [pInt]; rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      rw [mul_assoc (d : ℝ), hM_cancel, hpc]; ring
    linarith only [hL, hmul]
  · rw [hWj, ha, hδ]
    have hdiv : p + 1 ≤ (d + 1) * (n * M) := by
      rw [mul_comm]; exact Nat.succ_le_of_lt (Nat.lt_mul_div_succ p (Nat.mul_pos hn hM))
    have hdivR : (p : ℝ) + 1 ≤ ((d : ℝ) + 1) * ((n : ℝ) * (M : ℝ)) := by exact_mod_cast hdiv
    have hmul := mul_le_mul_of_nonneg_right hdivR (show 0 ≤ rSeq j / (M : ℝ) by have := rSeq_pos j; positivity)
    have hR : ((pInt + 1 : ℤ) : ℝ) * ((n : ℝ) * rSeq j) =
        (axInt : ℝ) * ((N : ℝ) * (n : ℝ) * rSeq j) + (((d : ℝ) + 1) * ((n : ℝ) * (M : ℝ))) * (rSeq j / (M : ℝ)) := by
      have hMc : (M : ℝ) * (rSeq j / (M : ℝ)) = rSeq j := by rw [mul_comm]; exact div_mul_cancel₀ _ (ne_of_gt hM_rpos)
      have hM_cancel : ((n : ℝ) * (M : ℝ)) * (rSeq j / (M : ℝ)) = (n : ℝ) * rSeq j := by rw [mul_assoc, hMc]
      have hpc : ((pInt + 1 : ℤ) : ℝ) = (axInt : ℝ) * (N : ℝ) + (d : ℝ) + 1 := by
        dsimp only [pInt]; rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_one]
      rw [mul_assoc ((d : ℝ) + 1), hM_cancel, hpc]; ring
    have hL : (p : ℝ) * (rSeq j / (M : ℝ)) + rSeq j / (M : ℝ) = ((p : ℝ) + 1) * (rSeq j / (M : ℝ)) := by ring
    linarith only [hL, hR, hmul]

/-- Helper: full vertical strip validity on `[a + s*(n*r), a + (s+1)*(n*r)] × [b + q*δ, b + (q+1)*δ]`. -/
private lemma validSheetRect_col_full_strip {J : Finset ℕ} {col : ℕ → ℕ} {a b Lx Ly δ : ℝ}
    {j N n M s q : ℕ} {axInt : ℤ}
    (hV_Q : ValidSheetRect J col a b Lx Ly) (hj : j ∉ J)
    (hNj : NSeq j = N) (hWj : WSeq j = n) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (ha : a = (axInt : ℝ) * ((N : ℝ) * (n : ℝ) * rSeq j)) (hδ : δ = rSeq j / (M : ℝ))
    (hδ_pos : 0 < δ)
    (hx1 : a ≤ a + ((s * (n * M) : ℕ) : ℝ) * δ)
    (hx2 : a + ((s * (n * M) : ℕ) : ℝ) * δ + (n : ℝ) * rSeq j ≤ a + Lx)
    (hy1 : b ≤ b + (q : ℝ) * δ) (hy2 : b + (q : ℝ) * δ + δ ≤ b + Ly) :
    ValidSheetRect (insert j J) (Function.update col j (s % N))
      (a + ((s * (n * M) : ℕ) : ℝ) * δ) (b + (q : ℝ) * δ) ((n : ℝ) * rSeq j) δ := by
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < rSeq j := rSeq_pos j
  have hhi_lt : s % N < NSeq j := by rw [hNj]; exact Nat.mod_lt _ (by omega)
  let pInt : ℤ := axInt * (N : ℤ) + (s : ℤ)
  have hpmod : pInt.emod (NSeq j : ℤ) = ((s % N : ℕ) : ℤ) := by
    rw [hNj]; exact int_mul_add_emod axInt s N
  refine validSheetRect_insert_V hV_Q hj hhi_lt hpmod (mul_pos hn_rpos hr_pos) hδ_pos hx1 hx2 hy1 hy2 ?_ ?_
  · rw [hWj, ha, hδ]; dsimp [pInt]; push_cast; field_simp [ne_of_gt hM_rpos]; ring_nf; exact le_refl _
  · rw [hWj, ha, hδ]; dsimp [pInt]; push_cast; field_simp [ne_of_gt hM_rpos]; ring_nf; exact le_refl _

set_option maxHeartbeats 400000 in
/-- Stage 3 (Steps 8–12): Given small total grid energy `< ε_tgt`, pigeonhole a single period
    block `(bx0, by0)` and derive a contradiction with `euclidean_packing_bound`. -/
private theorem block_crossing_contradiction {k : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (f : H2 → EuclideanSpace ℝ (Fin k))
    (hlo : ∀ z ∈ langPlautSet, ∀ z' ∈ langPlautSet, dist z z' ≤ dist (f z) (f z'))
    (hhi : ∀ z ∈ langPlautSet, ∀ z' ∈ langPlautSet, dist (f z) (f z') ≤ D * dist z z')
    (J : Finset ℕ) (col : ℕ → ℕ) (j : ℕ) (hj_notJ : j ∉ J)
    (N n M Bx By : ℕ)
    (hN_gt : (1 + 2 * D) ^ k < (N : ℝ)) (hN_pos : 1 ≤ N) (hn_pos : 1 ≤ n)
    (hM_gt : 20 * D < (M : ℝ)) (hM_pos : 1 ≤ M) (hBx_pos : 1 ≤ Bx) (hBy_pos : 1 ≤ By)
    (a b Lx Ly : ℝ) (hV_Q : ValidSheetRect J col a b Lx Ly)
    (hV_sq_F : ∀ pq ∈ Finset.range (Bx * (N * n * M)) ×ˢ Finset.range (By * (N * M)),
      ValidSheetRect J col (a + (pq.1 : ℝ) * (rSeq j / (M : ℝ))) (b + (pq.2 : ℝ) * (rSeq j / (M : ℝ)))
        (rSeq j / (M : ℝ)) (rSeq j / (M : ℝ)))
    (hV_sq_H : ∀ pq ∈ Finset.range (Bx * (N * n * M)) ×ˢ Finset.range (By * (N * M)),
      ValidSheetRect (insert j J) (Function.update col j ((pq.2 / M) % N))
        (a + (pq.1 : ℝ) * (rSeq j / (M : ℝ))) (b + (pq.2 : ℝ) * (rSeq j / (M : ℝ)))
        (rSeq j / (M : ℝ)) (rSeq j / (M : ℝ)))
    (hV_sq_V : ∀ pq ∈ Finset.range (Bx * (N * n * M)) ×ˢ Finset.range (By * (N * M)),
      ValidSheetRect (insert j J) (Function.update col j ((pq.1 / (n * M)) % N))
        (a + (pq.1 : ℝ) * (rSeq j / (M : ℝ))) (b + (pq.2 : ℝ) * (rSeq j / (M : ℝ)))
        (rSeq j / (M : ℝ)) (rSeq j / (M : ℝ)))
    (hE_tot : (1 / ((Finset.range (Bx * (N * n * M)) ×ˢ Finset.range (By * (N * M))).card : ℝ)) *
      ∑ pq ∈ Finset.range (Bx * (N * n * M)) ×ˢ Finset.range (By * (N * M)),
        ((n : ℝ) ^ 2 * ‖rectU (sheet f (insert j J) (Function.update col j ((pq.2 / M) % N)))
            (a + (pq.1 : ℝ) * (rSeq j / (M : ℝ))) (b + (pq.2 : ℝ) * (rSeq j / (M : ℝ)))
            (rSeq j / (M : ℝ)) (rSeq j / (M : ℝ)) -
          rectU (sheet f J col)
            (a + (pq.1 : ℝ) * (rSeq j / (M : ℝ))) (b + (pq.2 : ℝ) * (rSeq j / (M : ℝ)))
            (rSeq j / (M : ℝ)) (rSeq j / (M : ℝ))‖ ^ 2 +
         ‖rectV (sheet f (insert j J) (Function.update col j ((pq.1 / (n * M)) % N)))
            (a + (pq.1 : ℝ) * (rSeq j / (M : ℝ))) (b + (pq.2 : ℝ) * (rSeq j / (M : ℝ)))
            (rSeq j / (M : ℝ)) (rSeq j / (M : ℝ)) -
          rectV (sheet f J col)
            (a + (pq.1 : ℝ) * (rSeq j / (M : ℝ))) (b + (pq.2 : ℝ) * (rSeq j / (M : ℝ)))
            (rSeq j / (M : ℝ)) (rSeq j / (M : ℝ))‖ ^ 2) <
      1 / (80000 * (N : ℝ) ^ 3)) :
    False := by
  classical
  have hD0 : 0 ≤ D := by linarith
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let r : ℝ := rSeq j
  have hr_pos : 0 < r := rSeq_pos j
  let δ : ℝ := r / (M : ℝ)
  have hδ_gpos : 0 < δ := by dsimp [δ]; positivity
  let ε_tgt : ℝ := 1 / (80000 * (N : ℝ) ^ 3)
  let Px : ℕ := Bx * (N * n * M)
  let Py : ℕ := By * (N * M)
  let xPt (p : ℕ) : ℝ := a + (p : ℝ) * δ
  let yPt (q : ℕ) : ℝ := b + (q : ℝ) * δ
  let F := sheet f J col
  let Fi (i : ℕ) := sheet f (insert j J) (Function.update col j i)
  let rowCol (q : ℕ) : ℕ := (q / M) % N
  let colCol (p : ℕ) : ℕ := (p / (n * M)) % N
  let Grid : Finset (ℕ × ℕ) := Finset.range Px ×ˢ Finset.range Py
  let UF (pq : ℕ × ℕ) := rectU F (xPt pq.1) (yPt pq.2) δ δ
  let VF (pq : ℕ × ℕ) := rectV F (xPt pq.1) (yPt pq.2) δ δ
  let UH (pq : ℕ × ℕ) := rectU (Fi (rowCol pq.2)) (xPt pq.1) (yPt pq.2) δ δ
  let VV (pq : ℕ × ℕ) := rectV (Fi (colCol pq.1)) (xPt pq.1) (yPt pq.2) δ δ
  have hoff_Fi : ∀ (i : ℕ) (p : ℝ × ℝ), IsValidTuple p J col → IsValidTuple p (insert j J) (Function.update col j i) →
      ‖Fi i p - F p‖ ≤ D * r := by
    intro i p h1 h2
    have h := hhi _ ⟨p, insert j J, Function.update col j i, h2, rfl⟩ _ ⟨p, J, col, h1, rfl⟩
    rw [dist_eq_norm, dist_embedPoint_insert_base p J col j i hj_notJ] at h
    exact h
  let Energy (pq : ℕ × ℕ) : ℝ := (n : ℝ) ^ 2 * ‖UH pq - UF pq‖ ^ 2 + ‖VV pq - VF pq‖ ^ 2
  have hE_tot' : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, Energy pq < ε_tgt := hE_tot
  have hV_sq_F' : ∀ p q, (p, q) ∈ Grid → ValidSheetRect J col (xPt p) (yPt q) δ δ :=
    fun p q h => hV_sq_F (p, q) h
  have hV_sq_H' : ∀ p q, (p, q) ∈ Grid → ValidSheetRect (insert j J) (Function.update col j (rowCol q)) (xPt p) (yPt q) δ δ :=
    fun p q h => hV_sq_H (p, q) h
  have hV_sq_V' : ∀ p q, (p, q) ∈ Grid → ValidSheetRect (insert j J) (Function.update col j (colCol p)) (xPt p) (yPt q) δ δ :=
    fun p q h => hV_sq_V (p, q) h
  let NnM : ℕ := N * n * M
  let NM : ℕ := N * M
  have hNnM_pos : 1 ≤ NnM := Nat.mul_pos (Nat.mul_pos hN_pos hn_pos) hM_pos
  have hNM_pos : 1 ≤ NM := Nat.mul_pos hN_pos hM_pos
  let Blocks : Finset (ℕ × ℕ) := Finset.range Bx ×ˢ Finset.range By
  have hBlocks_ne : Blocks.Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  let blockE (bxy : ℕ × ℕ) : ℝ :=
    (1 / ((NnM * NM : ℕ) : ℝ)) *
      ∑ p ∈ Finset.range NnM, ∑ q ∈ Finset.range NM, Energy (bxy.1 * NnM + p, bxy.2 * NM + q)
  have hblocks_avg : (1 / (Blocks.card : ℝ)) * ∑ bxy ∈ Blocks, blockE bxy =
      (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, Energy pq := by
    dsimp only [blockE, Blocks, Grid]
    rw [← Finset.mul_sum, ← mul_assoc]
    have hcard_eq : (1 / ((Finset.range Bx ×ˢ Finset.range By).card : ℝ)) * (1 / ((NnM * NM : ℕ) : ℝ)) =
        1 / ((Finset.range Px ×ˢ Finset.range Py).card : ℝ) := by
      simp only [Finset.card_product, Finset.card_range, Px, Py, NnM, NM]
      push_cast; ring
    rw [hcard_eq]
    congr 1
    have hsum_x : ∀ g : ℕ → ℝ, ∑ bx ∈ Finset.range Bx, ∑ p ∈ Finset.range NnM, g (bx * NnM + p) =
        ∑ p ∈ Finset.range Px, g p := fun g => sum_range_mul_split Bx NnM hNnM_pos g
    have hsum_y : ∀ g : ℕ → ℝ, ∑ by_ ∈ Finset.range By, ∑ q ∈ Finset.range NM, g (by_ * NM + q) =
        ∑ q ∈ Finset.range Py, g q := fun g => sum_range_mul_split By NM hNM_pos g
    rw [Finset.sum_product, Finset.sum_product]
    calc ∑ bx ∈ Finset.range Bx, ∑ by_ ∈ Finset.range By, ∑ p ∈ Finset.range NnM, ∑ q ∈ Finset.range NM,
            Energy (bx * NnM + p, by_ * NM + q)
        = ∑ bx ∈ Finset.range Bx, ∑ p ∈ Finset.range NnM, ∑ by_ ∈ Finset.range By, ∑ q ∈ Finset.range NM,
            Energy (bx * NnM + p, by_ * NM + q) :=
          Finset.sum_congr rfl (fun bx _ => Finset.sum_comm)
      _ = ∑ bx ∈ Finset.range Bx, ∑ p ∈ Finset.range NnM, ∑ q ∈ Finset.range Py, Energy (bx * NnM + p, q) :=
          Finset.sum_congr rfl (fun bx _ => Finset.sum_congr rfl (fun p _ => hsum_y (fun q => Energy (bx * NnM + p, q))))
      _ = ∑ p ∈ Finset.range Px, ∑ q ∈ Finset.range Py, Energy (p, q) :=
          hsum_x (fun p => ∑ q ∈ Finset.range Py, Energy (p, q))
  obtain ⟨⟨bx0, by0⟩, hb0_mem, hb0_le⟩ := exists_le_finset_avg Blocks hBlocks_ne blockE
  have hb0_lt : blockE (bx0, by0) < ε_tgt := lt_of_le_of_lt hb0_le (hblocks_avg ▸ hE_tot')
  rcases Finset.mem_product.mp hb0_mem with ⟨hbx0, hby0⟩
  rw [Finset.mem_range] at hbx0 hby0
  -- Step 9: For each color `i : Fin N`, pick fine row `q_i` (`< M`) in color-`i` row AND fine column `p_i` (`< n * M`) in color-`i` col!
  let pOff : ℕ := bx0 * NnM
  let qOff : ℕ := by0 * NM
  have hrow_pick : ∀ i : Fin N, ∃ t_y < M,
      (1 / (NnM : ℝ)) * ∑ p ∈ Finset.range NnM, (n : ℝ) ^ 2 * ‖UH (pOff + p, qOff + (i.val * M + t_y)) - UF (pOff + p, qOff + (i.val * M + t_y))‖ ^ 2 <
        (N : ℝ) * ε_tgt := by
    intro i
    let rowG (t_y : ℕ) : ℝ :=
      (1 / (NnM : ℝ)) * ∑ p ∈ Finset.range NnM, (n : ℝ) ^ 2 * ‖UH (pOff + p, qOff + (i.val * M + t_y)) - UF (pOff + p, qOff + (i.val * M + t_y))‖ ^ 2
    obtain ⟨t_y, ht_mem, ht_le⟩ := exists_le_finset_avg (Finset.range M) ⟨0, Finset.mem_range.mpr (by omega)⟩ rowG
    rw [Finset.mem_range] at ht_mem
    refine ⟨t_y, ht_mem, lt_of_le_of_lt ht_le ?_⟩
    -- Average over `t_y < M` is `≤ N * blockE (bx0, by0) < N * ε_tgt`!
    have hsub : ∑ t_y ∈ Finset.range M, ∑ p ∈ Finset.range NnM,
          (n : ℝ) ^ 2 * ‖UH (pOff + p, qOff + (i.val * M + t_y)) - UF (pOff + p, qOff + (i.val * M + t_y))‖ ^ 2 ≤
        ∑ p ∈ Finset.range NnM, ∑ q ∈ Finset.range NM, Energy (pOff + p, qOff + q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun p _ => ?_)
      have himg : (Finset.range M).image (fun t_y => i.val * M + t_y) ⊆ Finset.range NM := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
        rw [Finset.mem_range] at ht ⊢
        dsimp [NM]; have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt); linarith
      calc ∑ t_y ∈ Finset.range M, (n : ℝ) ^ 2 * ‖UH (pOff + p, qOff + (i.val * M + t_y)) - UF (pOff + p, qOff + (i.val * M + t_y))‖ ^ 2
          ≤ ∑ t_y ∈ Finset.range M, Energy (pOff + p, qOff + (i.val * M + t_y)) :=
            Finset.sum_le_sum (fun t_y _ => by dsimp [Energy]; linarith [sq_nonneg ‖VV (pOff + p, qOff + (i.val * M + t_y)) - VF (pOff + p, qOff + (i.val * M + t_y))‖])
        _ = ∑ q ∈ (Finset.range M).image (fun t_y => i.val * M + t_y), Energy (pOff + p, qOff + q) := by
            symm; exact Finset.sum_image (fun a _ b _ h => by omega)
        _ ≤ ∑ q ∈ Finset.range NM, Energy (pOff + p, qOff + q) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun q _ _ => by dsimp [Energy]; positivity)
    dsimp only [rowG]
    rw [Finset.card_range, ← Finset.mul_sum, ← mul_assoc]
    have hcoeff : (1 / (M : ℝ)) * (1 / (NnM : ℝ)) = (N : ℝ) * (1 / ((NnM * NM : ℕ) : ℝ)) := by
      dsimp [NM]; push_cast; field_simp [ne_of_gt hM_rpos, ne_of_gt hN_rpos, show (NnM : ℝ) ≠ 0 by positivity]
    rw [hcoeff]
    have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (N : ℝ) * (1 / ((NnM * NM : ℕ) : ℝ)))
    have h2 : (N : ℝ) * blockE (bx0, by0) < (N : ℝ) * ε_tgt := mul_lt_mul_of_pos_left hb0_lt hN_rpos
    dsimp [blockE, pOff, qOff] at h2
    linarith
  have hcol_pick : ∀ m : Fin N, ∃ t_x < n * M,
      (1 / (NM : ℝ)) * ∑ q ∈ Finset.range NM, ‖VV (pOff + (m.val * (n * M) + t_x), qOff + q) - VF (pOff + (m.val * (n * M) + t_x), qOff + q)‖ ^ 2 <
        (N : ℝ) * ε_tgt := by
    intro m
    let colG (t_x : ℕ) : ℝ :=
      (1 / (NM : ℝ)) * ∑ q ∈ Finset.range NM, ‖VV (pOff + (m.val * (n * M) + t_x), qOff + q) - VF (pOff + (m.val * (n * M) + t_x), qOff + q)‖ ^ 2
    obtain ⟨t_x, ht_mem, ht_le⟩ := exists_le_finset_avg (Finset.range (n * M)) ⟨0, Finset.mem_range.mpr (by positivity)⟩ colG
    rw [Finset.mem_range] at ht_mem
    refine ⟨t_x, ht_mem, lt_of_le_of_lt ht_le ?_⟩
    have hsub : ∑ t_x ∈ Finset.range (n * M), ∑ q ∈ Finset.range NM,
          ‖VV (pOff + (m.val * (n * M) + t_x), qOff + q) - VF (pOff + (m.val * (n * M) + t_x), qOff + q)‖ ^ 2 ≤
        ∑ p ∈ Finset.range NnM, ∑ q ∈ Finset.range NM, Energy (pOff + p, qOff + q) := by
      have himg : (Finset.range (n * M)).image (fun t_x => m.val * (n * M) + t_x) ⊆ Finset.range NnM := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
        rw [Finset.mem_range] at ht ⊢
        dsimp [NnM]; have hmul := Nat.mul_le_mul_right (n * M) (Nat.succ_le_of_lt m.isLt)
        rw [Nat.succ_mul] at hmul; rw [Nat.mul_assoc]; omega
      calc ∑ t_x ∈ Finset.range (n * M), ∑ q ∈ Finset.range NM,
              ‖VV (pOff + (m.val * (n * M) + t_x), qOff + q) - VF (pOff + (m.val * (n * M) + t_x), qOff + q)‖ ^ 2
          ≤ ∑ t_x ∈ Finset.range (n * M), ∑ q ∈ Finset.range NM, Energy (pOff + (m.val * (n * M) + t_x), qOff + q) :=
            Finset.sum_le_sum (fun t_x _ => Finset.sum_le_sum (fun q _ => by dsimp [Energy]; linarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg ‖UH (pOff + (m.val * (n * M) + t_x), qOff + q) - UF (pOff + (m.val * (n * M) + t_x), qOff + q)‖)]))
        _ = ∑ p ∈ (Finset.range (n * M)).image (fun t_x => m.val * (n * M) + t_x), ∑ q ∈ Finset.range NM, Energy (pOff + p, qOff + q) := by
            symm; exact Finset.sum_image (fun a _ b _ h => by omega)
        _ ≤ ∑ p ∈ Finset.range NnM, ∑ q ∈ Finset.range NM, Energy (pOff + p, qOff + q) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun p _ _ => Finset.sum_nonneg (fun q _ => by dsimp [Energy]; positivity))
    dsimp only [colG]
    rw [Finset.card_range, ← Finset.mul_sum, ← mul_assoc]
    have hcoeff : (1 / ((n * M : ℕ) : ℝ)) * (1 / (NM : ℝ)) = (N : ℝ) * (1 / ((NnM * NM : ℕ) : ℝ)) := by
      dsimp [NnM]; push_cast; field_simp [ne_of_gt hM_rpos, ne_of_gt hn_rpos, ne_of_gt hN_rpos, show (NM : ℝ) ≠ 0 by positivity]
    rw [hcoeff]
    have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (N : ℝ) * (1 / ((NnM * NM : ℕ) : ℝ)))
    have h2 : (N : ℝ) * blockE (bx0, by0) < (N : ℝ) * ε_tgt := mul_lt_mul_of_pos_left hb0_lt hN_rpos
    dsimp [blockE, pOff, qOff] at h2
    linarith
  choose ty hty_lt hty_E using hrow_pick
  choose tx htx_lt htx_E using hcol_pick
  -- Fine indices inside the block: `qi i = qOff + (i * M + ty i)`, `pm m = pOff + (m * n * M + tx m)`
  let qi (i : Fin N) : ℕ := qOff + (i.val * M + ty i)
  let pm (m : Fin N) : ℕ := pOff + (m.val * (n * M) + tx m)
  have hqi_lt : ∀ i : Fin N, qi i < Py := by
    intro i; dsimp [qi, qOff, Py, NM]
    have h1 : i.val * M + ty i < N * M := by have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt); linarith [hty_lt i]
    have h2 : (by0 + 1) * (N * M) ≤ By * (N * M) := Nat.mul_le_mul_right (N * M) hby0
    linarith
  have hpm_lt : ∀ m : Fin N, pm m < Px := by
    intro m; dsimp [pm, pOff, Px, NnM]
    have h1 : m.val * (n * M) + tx m < N * n * M := by
      have hmul := Nat.mul_le_mul_right (n * M) (Nat.succ_le_of_lt m.isLt)
      rw [Nat.succ_mul] at hmul; rw [Nat.mul_assoc]; have := htx_lt m; omega
    have h2 : (bx0 + 1) * (N * n * M) ≤ Bx * (N * n * M) := Nat.mul_le_mul_right (N * n * M) hbx0
    linarith
  have hrowCol_qi : ∀ i : Fin N, rowCol (qi i) = i.val := by
    intro i; dsimp [rowCol, qi, qOff, NM]
    have h1 : by0 * (N * M) + (i.val * M + ty i) = (by0 * N + i.val) * M + ty i := by ring
    rw [h1, mul_comm (by0 * N + i.val) M, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt (hty_lt i), add_zero]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
  have hcolCol_pm : ∀ m : Fin N, colCol (pm m) = m.val := by
    intro m; dsimp [colCol, pm, pOff, NnM]
    have h1 : bx0 * (N * n * M) + (m.val * (n * M) + tx m) = (bx0 * N + m.val) * (n * M) + tx m := by ring
    rw [h1, mul_comm (bx0 * N + m.val) (n * M), Nat.mul_add_div (by positivity : 0 < n * M), Nat.div_eq_of_lt (htx_lt m), add_zero]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt m.isLt]
  -- Normalized offset `hOf i pt = (1 / r) • (Fi i pt - F pt)` and crossing points `c i m = (xPt (pm m), yPt (qi i))`
  let hOf (i : Fin N) (pt : ℝ × ℝ) : EuclideanSpace ℝ (Fin k) := (1 / r) • (Fi i.val pt - F pt)
  let zVec (i : Fin N) : EuclideanSpace ℝ (Fin k) := hOf i (xPt (pm i), yPt (qi i))
  -- Step 10: Bound `‖zVec i‖ ≤ D` and `1 < ‖zVec i - zVec m‖` for all `i ≠ m`!
  have hz_norm : ∀ i : Fin N, ‖zVec i‖ ≤ D := by
    intro i
    dsimp [zVec, hOf]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hmem : (pm i, qi i) ∈ Grid := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hpm_lt i), Finset.mem_range.mpr (hqi_lt i)⟩
    have hV1 := hV_sq_F' _ _ hmem
    have hV2 := hV_sq_H' _ _ hmem
    rw [hrowCol_qi i] at hV2
    have ho := hoff_Fi i.val (xPt (pm i), yPt (qi i))
      (hV1.2.2 _ (le_refl _) (by linarith) (le_refl _) (by linarith))
      (hV2.2.2 _ (le_refl _) (by linarith) (le_refl _) (by linarith))
    have hmul := mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 1 / r)
    have hEq : (1 / r) * (D * r) = D := by field_simp [ne_of_gt hr_pos]
    linarith
  -- Horizontal transport along row `qi i` between any `m1, m2 : Fin N`:
  have htrans_H : ∀ (i m1 m2 : Fin N),
      ‖hOf i (xPt (pm m1), yPt (qi i)) - hOf i (xPt (pm m2), yPt (qi i))‖ ≤
        (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) + 4 * D / (M : ℝ) := by
    intro i m1 m2
    let p1 := m1.val * (n * M) + tx m1
    let p2 := m2.val * (n * M) + tx m2
    have hp1_lt : p1 < NnM := by
      dsimp [p1, NnM]; have hmul := Nat.mul_le_mul_right (n * M) (Nat.succ_le_of_lt m1.isLt)
      rw [Nat.succ_mul] at hmul; rw [Nat.mul_assoc]; have := htx_lt m1; omega
    have hp2_lt : p2 < NnM := by
      dsimp [p2, NnM]; have hmul := Nat.mul_le_mul_right (n * M) (Nat.succ_le_of_lt m2.isLt)
      rw [Nat.succ_mul] at hmul; rw [Nat.mul_assoc]; have := htx_lt m2; omega
    let edgeAvg (p : ℕ) : EuclideanSpace ℝ (Fin k) :=
      (1 / (r * δ)) • ∫ y in yPt (qi i)..(yPt (qi i) + δ), (Fi i.val (xPt (pOff + p), y) - F (xPt (pOff + p), y))
    have hclose : ∀ p < NnM, ‖edgeAvg p - hOf i (xPt (pOff + p), yPt (qi i))‖ ≤ 2 * D / (M : ℝ) := by
      intro p hp
      have hp_px : pOff + p < Px := by
        have h1 : bx0 * NnM + p < (bx0 + 1) * NnM := by rw [Nat.succ_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right NnM (Nat.succ_le_of_lt hbx0))
      have hmem : (pOff + p, qi i) ∈ Grid := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_px, Finset.mem_range.mpr (hqi_lt i)⟩
      have hLF := sheet_rectLipOn hhi (hV_sq_F' _ _ hmem)
      have hLH := sheet_rectLipOn hhi (hrowCol_qi i ▸ hV_sq_H' _ _ hmem)
      have hInt := (intervalIntegrable_vert_slice hD0 hLH (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_vert_slice hD0 hLF (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
      have h := vert_edge_avg_close hD0 hr_pos hδ_gpos
        (fun y hy => rectLipOn_vert_bound hLF (le_refl _) (by linarith) hy.1 hy.2 (le_refl _) (by linarith))
        (fun y hy => rectLipOn_vert_bound hLH (le_refl _) (by linarith) hy.1 hy.2 (le_refl _) (by linarith))
        hInt
      have hEq : 2 * D * δ / r = 2 * D / (M : ℝ) := by dsimp [δ]; field_simp [ne_of_gt hr_pos, ne_of_gt hM_rpos]
      linarith
    have hstep : ∀ p < NnM, edgeAvg (p + 1) - edgeAvg p = (δ / r) • (UH (pOff + p, qi i) - UF (pOff + p, qi i)) := by
      intro p hp
      have hp_px : pOff + p < Px := by
        have h1 : bx0 * NnM + p < (bx0 + 1) * NnM := by rw [Nat.succ_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right NnM (Nat.succ_le_of_lt hbx0))
      have hmem : (pOff + p, qi i) ∈ Grid := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_px, Finset.mem_range.mpr (hqi_lt i)⟩
      have hLF := sheet_rectLipOn hhi (hV_sq_F' _ _ hmem)
      have hLH := sheet_rectLipOn hhi (hrowCol_qi i ▸ hV_sq_H' _ _ hmem)
      have hx1 : xPt (pOff + (p + 1)) = xPt (pOff + p) + δ := by dsimp [xPt]; push_cast; ring
      dsimp [edgeAvg, UH, UF, rectU]; rw [hrowCol_qi i, hx1, ← smul_sub, ← smul_sub, smul_smul]
      have hsc : δ / r * (1 / (δ * δ)) = 1 / (r * δ) := by field_simp [ne_of_gt hr_pos, ne_of_gt hδ_gpos]
      rw [hsc]
      congr 1
      have hi1 := (intervalIntegrable_vert_slice hD0 hLH (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_vert_slice hD0 hLF (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _))
      have hi0 := (intervalIntegrable_vert_slice hD0 hLH (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_vert_slice hD0 hLF (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
      have hiH := (intervalIntegrable_vert_slice hD0 hLH (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_vert_slice hD0 hLH (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
      have hiF := (intervalIntegrable_vert_slice hD0 hLF (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_vert_slice hD0 hLF (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
      rw [← intervalIntegral.integral_sub hi1 hi0, ← intervalIntegral.integral_sub hiH hiF]
      refine intervalIntegral.integral_congr (fun y _ => by abel)
    have hedge_diff : ‖edgeAvg p1 - edgeAvg p2‖ ≤ (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by
      have haux : ∀ a1 a2 : ℕ, a1 ≤ a2 → a2 < NnM → ‖edgeAvg a2 - edgeAvg a1‖ ≤ (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by
        intro a1 a2 hle ha2
        have htel : edgeAvg a2 - edgeAvg a1 = ∑ p ∈ Finset.Ico a1 a2, (edgeAvg (p + 1) - edgeAvg p) := by
          have hsplit := Finset.sum_range_add_sum_Ico (fun p => edgeAvg (p + 1) - edgeAvg p) hle
          rw [Finset.sum_range_sub edgeAvg a1, Finset.sum_range_sub edgeAvg a2] at hsplit
          calc edgeAvg a2 - edgeAvg a1
              = (edgeAvg a2 - edgeAvg 0) - (edgeAvg a1 - edgeAvg 0) := by abel
            _ = ((edgeAvg a1 - edgeAvg 0) + ∑ p ∈ Finset.Ico a1 a2, (edgeAvg (p + 1) - edgeAvg p)) - (edgeAvg a1 - edgeAvg 0) := by rw [← hsplit]
            _ = ∑ p ∈ Finset.Ico a1 a2, (edgeAvg (p + 1) - edgeAvg p) := by abel
        rw [htel]
        have hnorm_sum : ‖∑ p ∈ Finset.Ico a1 a2, (edgeAvg (p + 1) - edgeAvg p)‖ ≤
            ∑ p ∈ Finset.range NnM, (δ / r) * ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ := by
          calc _ ≤ ∑ p ∈ Finset.Ico a1 a2, ‖edgeAvg (p + 1) - edgeAvg p‖ := norm_sum_le _ _
            _ = ∑ p ∈ Finset.Ico a1 a2, (δ / r) * ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ := by
                refine Finset.sum_congr rfl (fun p hp => ?_)
                rw [Finset.mem_Ico] at hp
                rw [hstep p (by omega), norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            _ ≤ ∑ p ∈ Finset.range NnM, (δ / r) * ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hp; omega))
                  (fun _ _ _ => by positivity)
        have hcs : (∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖) ≤
            Real.sqrt (NnM : ℝ) * Real.sqrt (∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ ^ 2) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range NnM) (fun _ => (1 : ℝ)) (fun p => ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
          have hsq : (∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖) ^ 2 ≤
              (Real.sqrt (NnM : ℝ) * Real.sqrt (∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
            exact h
          exact le_of_sq_le_sq (by simpa [sq] using hsq) (by positivity)
        rw [← Finset.mul_sum] at hnorm_sum
        have hE_i := hty_E i
        rw [← Finset.mul_sum] at hE_i
        have hsum_sq : ∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ ^ 2 ≤
            (NnM : ℝ) * ((N : ℝ) * ε_tgt) / (n : ℝ) ^ 2 := by
          have h1 : (1 / (NnM : ℝ)) * ((n : ℝ) ^ 2 * ∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ ^ 2) ≤ (N : ℝ) * ε_tgt :=
            le_of_lt hE_i
          rw [le_div_iff₀ (sq_pos_of_pos hn_rpos)]
          have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg NnM)
          have hne : (NnM : ℝ) ≠ 0 := by positivity
          have hL : (NnM : ℝ) * ((1 / (NnM : ℝ)) * ((n : ℝ) ^ 2 * ∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ ^ 2)) =
              (∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ ^ 2) * (n : ℝ) ^ 2 := by
            field_simp [hne]
          linarith
        have hsqrt_le : Real.sqrt (∑ p ∈ Finset.range NnM, ‖UH (pOff + p, qi i) - UF (pOff + p, qi i)‖ ^ 2) ≤
            Real.sqrt (NnM : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) / (n : ℝ) := by
          have h1 := Real.sqrt_le_sqrt hsum_sq
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (le_of_lt hn_rpos)] at h1
          exact h1
        have hcomb : (δ / r) * (Real.sqrt (NnM : ℝ) * (Real.sqrt (NnM : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) / (n : ℝ))) =
            (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by
          have hsq : Real.sqrt (NnM : ℝ) * Real.sqrt (NnM : ℝ) = (NnM : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc _ = (δ / r) * ((Real.sqrt (NnM : ℝ) * Real.sqrt (NnM : ℝ)) / (n : ℝ)) * Real.sqrt ((N : ℝ) * ε_tgt) := by ring
            _ = (δ / r) * ((NnM : ℝ) / (n : ℝ)) * Real.sqrt ((N : ℝ) * ε_tgt) := by rw [hsq]
            _ = (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by
                dsimp [δ, NnM]; push_cast; field_simp [ne_of_gt hr_pos, ne_of_gt hM_rpos, ne_of_gt hn_rpos]
        have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ δ / r)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg (NnM : ℝ))) (by positivity : 0 ≤ δ / r)
        linarith
      rcases le_total p1 p2 with h12 | h21
      · rw [norm_sub_rev]; exact haux p1 p2 h12 hp2_lt
      · exact haux p2 p1 h21 hp1_lt
    have hre : hOf i (xPt (pm m1), yPt (qi i)) - hOf i (xPt (pm m2), yPt (qi i)) =
        (hOf i (xPt (pOff + p1), yPt (qi i)) - edgeAvg p1) + (edgeAvg p1 - edgeAvg p2) +
        (edgeAvg p2 - hOf i (xPt (pOff + p2), yPt (qi i))) := by
      dsimp [pm, p1, p2]; abel
    rw [hre]
    have htri := le_trans
      (norm_add_le ((hOf i (xPt (pOff + p1), yPt (qi i)) - edgeAvg p1) + (edgeAvg p1 - edgeAvg p2))
        (edgeAvg p2 - hOf i (xPt (pOff + p2), yPt (qi i))))
      (add_le_add (norm_add_le (hOf i (xPt (pOff + p1), yPt (qi i)) - edgeAvg p1) (edgeAvg p1 - edgeAvg p2)) (le_refl _))
    have hc1 := hclose p1 hp1_lt
    have hc2 := hclose p2 hp2_lt
    rw [norm_sub_rev] at hc1
    linarith [show 2 * D / (M : ℝ) + 2 * D / (M : ℝ) = 4 * D / (M : ℝ) by ring]
  -- Vertical transport along column `pm m` between any `i1, i2 : Fin N`:
  have htrans_V : ∀ (m i1 i2 : Fin N),
      ‖hOf m (xPt (pm m), yPt (qi i1)) - hOf m (xPt (pm m), yPt (qi i2))‖ ≤
        (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) + 4 * D / (M : ℝ) := by
    intro m i1 i2
    let q1 := i1.val * M + ty i1
    let q2 := i2.val * M + ty i2
    have hq1_lt : q1 < NM := by dsimp [q1, NM]; have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i1.isLt); linarith [hty_lt i1]
    have hq2_lt : q2 < NM := by dsimp [q2, NM]; have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i2.isLt); linarith [hty_lt i2]
    let edgeAvg (q : ℕ) : EuclideanSpace ℝ (Fin k) :=
      (1 / (r * δ)) • ∫ x in xPt (pm m)..(xPt (pm m) + δ), (Fi m.val (x, yPt (qOff + q)) - F (x, yPt (qOff + q)))
    have hclose : ∀ q < NM, ‖edgeAvg q - hOf m (xPt (pm m), yPt (qOff + q))‖ ≤ 2 * D / (M : ℝ) := by
      intro q hq
      have hq_py : qOff + q < Py := by
        have h1 : by0 * NM + q < (by0 + 1) * NM := by rw [Nat.succ_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right NM (Nat.succ_le_of_lt hby0))
      have hmem : (pm m, qOff + q) ∈ Grid := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hpm_lt m), Finset.mem_range.mpr hq_py⟩
      have hLF := sheet_rectLipOn hhi (hV_sq_F' _ _ hmem)
      have hLV := sheet_rectLipOn hhi (hcolCol_pm m ▸ hV_sq_V' _ _ hmem)
      have hInt := (intervalIntegrable_horiz_slice hD0 hLV (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_horiz_slice hD0 hLF (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
      have h := horiz_edge_avg_close hD0 hr_pos hδ_gpos
        (fun x hx => rectLipOn_horiz_bound hLF hx.1 hx.2 (le_refl _) (by linarith) (le_refl _) (by linarith))
        (fun x hx => rectLipOn_horiz_bound hLV hx.1 hx.2 (le_refl _) (by linarith) (le_refl _) (by linarith))
        hInt
      have hEq : 2 * D * δ / r = 2 * D / (M : ℝ) := by dsimp [δ]; field_simp [ne_of_gt hr_pos, ne_of_gt hM_rpos]
      linarith
    have hstep : ∀ q < NM, edgeAvg (q + 1) - edgeAvg q = (δ / r) • (VV (pm m, qOff + q) - VF (pm m, qOff + q)) := by
      intro q hq
      have hq_py : qOff + q < Py := by
        have h1 : by0 * NM + q < (by0 + 1) * NM := by rw [Nat.succ_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right NM (Nat.succ_le_of_lt hby0))
      have hmem : (pm m, qOff + q) ∈ Grid := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hpm_lt m), Finset.mem_range.mpr hq_py⟩
      have hLF := sheet_rectLipOn hhi (hV_sq_F' _ _ hmem)
      have hLV := sheet_rectLipOn hhi (hcolCol_pm m ▸ hV_sq_V' _ _ hmem)
      have hy1 : yPt (qOff + (q + 1)) = yPt (qOff + q) + δ := by dsimp [yPt]; push_cast; ring
      dsimp [edgeAvg, VV, VF, rectV]; rw [hcolCol_pm m, hy1, ← smul_sub, ← smul_sub, smul_smul]
      have hsc : δ / r * (1 / (δ * δ)) = 1 / (r * δ) := by field_simp [ne_of_gt hr_pos, ne_of_gt hδ_gpos]
      rw [hsc]
      congr 1
      have hi1 := (intervalIntegrable_horiz_slice hD0 hLV (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_horiz_slice hD0 hLF (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _))
      have hi0 := (intervalIntegrable_horiz_slice hD0 hLV (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_horiz_slice hD0 hLF (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
      have hiV := (intervalIntegrable_horiz_slice hD0 hLV (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_horiz_slice hD0 hLV (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
      have hiF := (intervalIntegrable_horiz_slice hD0 hLF (by linarith) (le_refl _) (le_refl _) (by linarith) (le_refl _)).sub
        (intervalIntegrable_horiz_slice hD0 hLF (le_refl _) (by linarith) (le_refl _) (by linarith) (le_refl _))
      rw [← intervalIntegral.integral_sub hi1 hi0, ← intervalIntegral.integral_sub hiV hiF]
      refine intervalIntegral.integral_congr (fun x _ => by abel)
    have hedge_diff : ‖edgeAvg q1 - edgeAvg q2‖ ≤ (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by
      have haux : ∀ a1 a2 : ℕ, a1 ≤ a2 → a2 < NM → ‖edgeAvg a2 - edgeAvg a1‖ ≤ (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by
        intro a1 a2 hle ha2
        have htel : edgeAvg a2 - edgeAvg a1 = ∑ q ∈ Finset.Ico a1 a2, (edgeAvg (q + 1) - edgeAvg q) := by
          have hsplit := Finset.sum_range_add_sum_Ico (fun q => edgeAvg (q + 1) - edgeAvg q) hle
          rw [Finset.sum_range_sub edgeAvg a1, Finset.sum_range_sub edgeAvg a2] at hsplit
          calc edgeAvg a2 - edgeAvg a1
              = (edgeAvg a2 - edgeAvg 0) - (edgeAvg a1 - edgeAvg 0) := by abel
            _ = ((edgeAvg a1 - edgeAvg 0) + ∑ q ∈ Finset.Ico a1 a2, (edgeAvg (q + 1) - edgeAvg q)) - (edgeAvg a1 - edgeAvg 0) := by rw [← hsplit]
            _ = ∑ q ∈ Finset.Ico a1 a2, (edgeAvg (q + 1) - edgeAvg q) := by abel
        rw [htel]
        have hnorm_sum : ‖∑ q ∈ Finset.Ico a1 a2, (edgeAvg (q + 1) - edgeAvg q)‖ ≤
            ∑ q ∈ Finset.range NM, (δ / r) * ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ := by
          calc _ ≤ ∑ q ∈ Finset.Ico a1 a2, ‖edgeAvg (q + 1) - edgeAvg q‖ := norm_sum_le _ _
            _ = ∑ q ∈ Finset.Ico a1 a2, (δ / r) * ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ := by
                refine Finset.sum_congr rfl (fun q hq => ?_)
                rw [Finset.mem_Ico] at hq
                rw [hstep q (by omega), norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            _ ≤ ∑ q ∈ Finset.range NM, (δ / r) * ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hq; omega))
                  (fun _ _ _ => by positivity)
        have hcs : (∑ q ∈ Finset.range NM, ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖) ≤
            Real.sqrt (NM : ℝ) * Real.sqrt (∑ q ∈ Finset.range NM, ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ ^ 2) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range NM) (fun _ => (1 : ℝ)) (fun q => ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
          have hsq : (∑ q ∈ Finset.range NM, ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖) ^ 2 ≤
              (Real.sqrt (NM : ℝ) * Real.sqrt (∑ q ∈ Finset.range NM, ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
            exact h
          exact le_of_sq_le_sq (by simpa [sq] using hsq) (by positivity)
        rw [← Finset.mul_sum] at hnorm_sum
        have hE_m := htx_E m
        have hsum_sq : ∑ q ∈ Finset.range NM, ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ ^ 2 ≤ (NM : ℝ) * ((N : ℝ) * ε_tgt) := by
          have hmul := mul_le_mul_of_nonneg_left (le_of_lt hE_m) (Nat.cast_nonneg NM)
          have hne : (NM : ℝ) ≠ 0 := by positivity
          have hL : (NM : ℝ) * ((1 / (NM : ℝ)) * ∑ q ∈ Finset.range NM, ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ ^ 2) =
              ∑ q ∈ Finset.range NM, ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ ^ 2 := by field_simp [hne]
          linarith
        have hsqrt_le : Real.sqrt (∑ q ∈ Finset.range NM, ‖VV (pm m, qOff + q) - VF (pm m, qOff + q)‖ ^ 2) ≤
            Real.sqrt (NM : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by
          have h1 := Real.sqrt_le_sqrt hsum_sq
          rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h1; exact h1
        have hcomb : (δ / r) * (Real.sqrt (NM : ℝ) * (Real.sqrt (NM : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt))) =
            (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by
          have hsq : Real.sqrt (NM : ℝ) * Real.sqrt (NM : ℝ) = (NM : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc _ = (δ / r) * (Real.sqrt (NM : ℝ) * Real.sqrt (NM : ℝ)) * Real.sqrt ((N : ℝ) * ε_tgt) := by ring
            _ = (δ / r) * (NM : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by rw [hsq]
            _ = (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) := by dsimp [δ, NM]; push_cast; field_simp [ne_of_gt hr_pos, ne_of_gt hM_rpos]
        have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ δ / r)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg (NM : ℝ))) (by positivity : 0 ≤ δ / r)
        linarith
      rcases le_total q1 q2 with h12 | h21
      · rw [norm_sub_rev]; exact haux q1 q2 h12 hq2_lt
      · exact haux q2 q1 h21 hq1_lt
    have hre : hOf m (xPt (pm m), yPt (qi i1)) - hOf m (xPt (pm m), yPt (qi i2)) =
        (hOf m (xPt (pm m), yPt (qOff + q1)) - edgeAvg q1) + (edgeAvg q1 - edgeAvg q2) +
        (edgeAvg q2 - hOf m (xPt (pm m), yPt (qOff + q2))) := by
      dsimp [qi, q1, q2]; abel
    rw [hre]
    have htri := le_trans
      (norm_add_le ((hOf m (xPt (pm m), yPt (qOff + q1)) - edgeAvg q1) + (edgeAvg q1 - edgeAvg q2))
        (edgeAvg q2 - hOf m (xPt (pm m), yPt (qOff + q2))))
      (add_le_add (norm_add_le (hOf m (xPt (pm m), yPt (qOff + q1)) - edgeAvg q1) (edgeAvg q1 - edgeAvg q2)) (le_refl _))
    have hc1 := hclose q1 hq1_lt
    have hc2 := hclose q2 hq2_lt
    rw [norm_sub_rev] at hc1
    linarith [show 2 * D / (M : ℝ) + 2 * D / (M : ℝ) = 4 * D / (M : ℝ) by ring]
  -- Step 11: Crossing separation `1 < ‖zVec i - zVec m‖` for all `i ≠ m`!
  have hz_sep : ∀ i m : Fin N, i ≠ m → 1 < ‖zVec i - zVec m‖ := by
    intro i m him
    have hval_ne : i.val ≠ m.val := fun h => him (Fin.ext h)
    let cPt : ℝ × ℝ := (xPt (pm m), yPt (qi i))
    have hmem : (pm m, qi i) ∈ Grid := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hpm_lt m), Finset.mem_range.mpr (hqi_lt i)⟩
    have hVH := hV_sq_H' _ _ hmem
    have hVV := hV_sq_V' _ _ hmem
    rw [hrowCol_qi i] at hVH
    rw [hcolCol_pm m] at hVV
    -- At `cPt`, BOTH `Fi i` and `Fi m` are valid points in `langPlautSet` at distance `√2 * r`!
    have hcross : Real.sqrt 2 ≤ ‖hOf i cPt - hOf m cPt‖ := by
      have h1 := hlo
        (embedPoint cPt (insert j J) (Function.update col j i.val))
        ⟨cPt, insert j J, Function.update col j i.val, hVH.2.2 cPt (le_refl _) (by linarith) (le_refl _) (by linarith), rfl⟩
        (embedPoint cPt (insert j J) (Function.update col j m.val))
        ⟨cPt, insert j J, Function.update col j m.val, hVV.2.2 cPt (le_refl _) (by linarith) (le_refl _) (by linarith), rfl⟩
      rw [dist_embedPoint_insert_distinct cPt J col j i.val m.val hj_notJ hval_ne, dist_eq_norm] at h1
      have hre : hOf i cPt - hOf m cPt = (1 / r) • (Fi i.val cPt - Fi m.val cPt) := by
        dsimp [hOf]; rw [← smul_sub]; congr 1; abel
      rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / r)
      have hL : (1 / r) * (Real.sqrt 2 * r) = Real.sqrt 2 := by field_simp [ne_of_gt hr_pos]
      dsimp only [Fi, sheet] at ⊢
      linarith only [hmul, hL]
    have hT1 := htrans_H i i m
    have hT2 := htrans_V m i m
    have htri : ‖hOf i cPt - hOf m cPt‖ ≤ ‖hOf i cPt - zVec i‖ + ‖zVec i - zVec m‖ + ‖zVec m - hOf m cPt‖ := by
      have hre : hOf i cPt - hOf m cPt = (hOf i cPt - zVec i) + (zVec i - zVec m) + (zVec m - hOf m cPt) := by abel
      rw [hre]
      exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) (le_refl _))
    have hT1' : ‖hOf i cPt - zVec i‖ ≤ (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) + 4 * D / (M : ℝ) := by
      rw [norm_sub_rev]; exact hT1
    have hT2' : ‖zVec m - hOf m cPt‖ ≤ (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) + 4 * D / (M : ℝ) := by
      rw [norm_sub_rev]; exact hT2
    -- Numeric closure: `√2 > 1.414`, `2 * N * √(N * ε_tgt) ≤ 1/100 = 0.01`, `8 * D / M < 0.4` ⇒ `> 1.004 > 1`!
    have hsqrt2 : (1.414 : ℝ) < Real.sqrt 2 := by
      have h1 : (1.414 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) h1
    have hω : (N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt) ≤ (1 / 200 : ℝ) := by
      have hsq : ((N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt)) ^ 2 = (1 / 80000 : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp [ε_tgt]
        field_simp [ne_of_gt hN_rpos]
      have h1 : ((N : ℝ) * Real.sqrt ((N : ℝ) * ε_tgt)) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by rw [hsq]; norm_num
      exact le_of_sq_le_sq (by simpa [sq] using h1) (by norm_num)
    have h8DM : 8 * D / (M : ℝ) < (0.4 : ℝ) := by
      rw [div_lt_iff₀ hM_rpos]; linarith
    have h44 : 4 * D / (M : ℝ) + 4 * D / (M : ℝ) = 8 * D / (M : ℝ) := by ring
    linarith only [hcross, htri, hT1', hT2', hsqrt2, hω, h8DM, h44]
  -- Step 12: Contradict `euclidean_packing_bound`!
  have hpack := euclidean_packing_bound hD0 zVec hz_norm hz_sep
  linarith


set_option maxHeartbeats 400000 in
/-- Stage 2 (Steps 6–7): Build the fine `δ × δ` grid on the period-aligned rectangle `Q`,
    establish mean & variance bounds, and invoke `block_crossing_contradiction`. -/
private theorem grid_energy_contradiction {k : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (f : H2 → EuclideanSpace ℝ (Fin k))
    (hlo : ∀ z ∈ langPlautSet, ∀ z' ∈ langPlautSet, dist z z' ≤ dist (f z) (f z'))
    (hhi : ∀ z ∈ langPlautSet, ∀ z' ∈ langPlautSet, dist (f z) (f z') ≤ D * dist z z')
    (K : Set (ℝ × ℝ))
    (hK_mem : ∀ (J' : Finset ℕ) (col' : ℕ → ℕ) (a' b' Lx' Ly' : ℝ),
      ValidSheetRect J' col' a' b' Lx' Ly' →
      (‖rectU (sheet f J' col') a' b' Lx' Ly'‖ ^ 2, ‖rectV (sheet f J' col') a' b' Lx' Ly'‖ ^ 2) ∈ K)
    (hK_box : K ⊆ Set.Icc (0 : ℝ) (D ^ 2) ×ˢ Set.Icc (0 : ℝ) (D ^ 2))
    (A B δ_lex α Lmin : ℝ)
    (hB_nn : 0 ≤ B)
    (hA_max : ∀ q ∈ K, q.1 ≤ A)
    (hδ_pos : 0 < δ_lex) (hα_pos : 0 < α) (hLmin_pos : 0 < Lmin)
    (J : Finset ℕ) (col : ℕ → ℕ) (j : ℕ) (hj_notJ : j ∉ J)
    (N n M Bx By : ℕ) (axInt ayInt : ℤ)
    (hN_gt : (1 + 2 * D) ^ k < (N : ℝ)) (hN_pos : 1 ≤ N) (hn_pos : 1 ≤ n)
    (hM_gt : 20 * D < (M : ℝ)) (hM_pos : 1 ≤ M) (hBx_pos : 1 ≤ Bx) (hBy_pos : 1 ≤ By)
    (hNj : NSeq j = N) (hWj : WSeq j = n)
    (hδ_near : ∀ q ∈ K, A - δ_lex < q.1 → q.2 ≤ B + (1 / (80000 * (N : ℝ) ^ 3)) / 24)
    (h4D2_n : 4 * D ^ 2 / (n : ℝ) ≤ δ_lex * (1 / (80000 * (N : ℝ) ^ 3)) / (48 * (D ^ 2 + 1)))
    (hα_le1 : α ≤ (1 / (80000 * (N : ℝ) ^ 3)) / (48 * (n : ℝ) ^ 2))
    (hα_le2 : α ≤ δ_lex * (1 / (80000 * (N : ℝ) ^ 3)) / (48 * (D ^ 2 + 1)))
    (hr_alpha2 : 4 * D ^ 2 * rSeq j / (Lmin / 2) < α / 4)
    (a b Lx Ly : ℝ)
    (ha_eq : a = (axInt : ℝ) * ((N : ℝ) * (n : ℝ) * rSeq j))
    (hb_eq : b = (ayInt : ℝ) * ((N : ℝ) * rSeq j))
    (hLx_def : Lx = (Bx : ℝ) * ((N : ℝ) * (n : ℝ) * rSeq j))
    (hLy_def : Ly = (By : ℝ) * ((N : ℝ) * rSeq j))
    (hLx_pos : 0 < Lx) (hLy_pos : 0 < Ly) (hLx_ge : Lmin / 2 ≤ Lx) (hLy_ge : Lmin / 2 ≤ Ly)
    (hV_Q : ValidSheetRect J col a b Lx Ly)
    (hAu : A - ‖rectU (sheet f J col) a b Lx Ly‖ ^ 2 ≤ α / 2)
    (hBv : B - ‖rectV (sheet f J col) a b Lx Ly‖ ^ 2 ≤ α / 2) :
    False := by
  classical
  have hD0 : 0 ≤ D := by linarith
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let r : ℝ := rSeq j
  have hr_pos : 0 < r := rSeq_pos j
  let ε_tgt : ℝ := 1 / (80000 * (N : ℝ) ^ 3)
  have hε_pos : 0 < ε_tgt := by dsimp [ε_tgt]; positivity
  let F := sheet f J col
  have hLipQ : RectLipOn F D a b Lx Ly := sheet_rectLipOn hhi hV_Q
  let u := rectU F a b Lx Ly
  let v := rectV F a b Lx Ly
  have hu_norm : ‖u‖ ≤ D := norm_rectU_le hD0 hLx_pos hLy_pos hLipQ
  have hv_norm : ‖v‖ ≤ D := norm_rectV_le hD0 hLx_pos hLy_pos hLipQ
  have hAu' : A - ‖u‖ ^ 2 ≤ α / 2 := hAu
  have hBv' : B - ‖v‖ ^ 2 ≤ α / 2 := hBv
  have hr_alpha2' : 4 * D ^ 2 * r / (Lmin / 2) < α / 4 := hr_alpha2
  have h4D2_n' : 4 * D ^ 2 / (n : ℝ) ≤ δ_lex * ε_tgt / (48 * (D ^ 2 + 1)) := h4D2_n
  -- Step 6: Fine `δ × δ` grid on `Q` (`δ = r / M`, `Px = Bx * N * n * M`, `Py = By * N * M`)!
  let δ : ℝ := r / (M : ℝ)
  have hδ_gpos : 0 < δ := by dsimp [δ]; positivity
  let Px : ℕ := Bx * (N * n * M)
  let Py : ℕ := By * (N * M)
  have hPx_pos : 1 ≤ Px := Nat.mul_pos hBx_pos (Nat.mul_pos (Nat.mul_pos hN_pos hn_pos) hM_pos)
  have hPy_pos : 1 ≤ Py := Nat.mul_pos hBy_pos (Nat.mul_pos hN_pos hM_pos)
  have hPx_dx : (Px : ℝ) * δ = Lx := by
    dsimp [Px, δ]; rw [hLx_def]; push_cast; field_simp [ne_of_gt hM_rpos]; ring
  have hPy_dy : (Py : ℝ) * δ = Ly := by
    dsimp [Py, δ]; rw [hLy_def]; push_cast; field_simp [ne_of_gt hM_rpos]; ring
  let xPt (p : ℕ) : ℝ := a + (p : ℝ) * δ
  let yPt (q : ℕ) : ℝ := b + (q : ℝ) * δ
  have hxPt_ge : ∀ p : ℕ, a ≤ xPt p := fun p => by
    dsimp [xPt]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (le_of_lt hδ_gpos)]
  have hxPt_le : ∀ {p : ℕ}, p < Px → xPt p + δ ≤ a + Lx := fun {p} hp => by
    dsimp [xPt]; rw [← hPx_dx]
    have hp1 : (p : ℝ) + 1 ≤ (Px : ℝ) := by exact_mod_cast hp
    have hmul := mul_le_mul_of_nonneg_right hp1 (le_of_lt hδ_gpos)
    linarith only [hmul]
  have hyPt_ge : ∀ q : ℕ, b ≤ yPt q := fun q => by
    dsimp [yPt]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (le_of_lt hδ_gpos)]
  have hyPt_le : ∀ {q : ℕ}, q < Py → yPt q + δ ≤ b + Ly := fun {q} hq => by
    dsimp [yPt]; rw [← hPy_dy]
    have hq1 : (q : ℝ) + 1 ≤ (Py : ℝ) := by exact_mod_cast hq
    have hmul := mul_le_mul_of_nonneg_right hq1 (le_of_lt hδ_gpos)
    linarith only [hmul]
  -- Added sheets `Fi i` for each color `i : ℕ` (`i < N`)
  let Fi (i : ℕ) := sheet f (insert j J) (Function.update col j i)
  -- Color index of fine row `q` and fine column `p`:
  let rowCol (q : ℕ) : ℕ := (q / M) % N
  let colCol (p : ℕ) : ℕ := (p / (n * M)) % N
  -- Fine grid index set `Grid := Finset.range Px ×ˢ Finset.range Py`
  let Grid : Finset (ℕ × ℕ) := Finset.range Px ×ˢ Finset.range Py
  have hGrid_ne : Grid.Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  have hGrid_card : (Grid.card : ℝ) = ((Px * Py : ℕ) : ℝ) := by
    dsimp [Grid]; rw [Finset.card_product, Finset.card_range, Finset.card_range]
  -- Validity of every fine square `(p, q) ∈ Grid` for `F`, `Fi (rowCol q)`, and `Fi (colCol p)`!
  have hV_sq_F : ∀ pq ∈ Grid, ValidSheetRect J col (xPt pq.1) (yPt pq.2) δ δ := by
    intro ⟨p, q⟩ hpq
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    rw [Finset.mem_range] at hp hq
    refine ⟨hδ_gpos, hδ_gpos, fun pt h1 h2 h3 h4 => hV_Q.2.2 pt ?_ ?_ ?_ ?_⟩
    · exact le_trans (hxPt_ge p) h1
    · exact le_trans h2 (hxPt_le hp)
    · exact le_trans (hyPt_ge q) h3
    · exact le_trans h4 (hyPt_le hq)
  have hV_sq_H : ∀ pq ∈ Grid, ValidSheetRect (insert j J) (Function.update col j (rowCol pq.2)) (xPt pq.1) (yPt pq.2) δ δ := by
    intro ⟨p, q⟩ hpq
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    rw [Finset.mem_range] at hp hq
    exact validSheetRect_row_band hV_Q hj_notJ hNj hN_pos hM_pos hb_eq rfl hδ_gpos hδ_gpos
      (hxPt_ge p) (hxPt_le hp) (hyPt_ge q) (hyPt_le hq)
  have hV_sq_V : ∀ pq ∈ Grid, ValidSheetRect (insert j J) (Function.update col j (colCol pq.1)) (xPt pq.1) (yPt pq.2) δ δ := by
    intro ⟨p, q⟩ hpq
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    rw [Finset.mem_range] at hp hq
    exact validSheetRect_col_band hV_Q hj_notJ hNj hWj hN_pos hn_pos hM_pos ha_eq rfl hδ_gpos hδ_gpos
      (hxPt_ge p) (hxPt_le hp) (hyPt_ge q) (hyPt_le hq)
  -- Define the 4 grid slope fields on `Grid`: `UF`, `VF`, `UH`, `UV`, `VV`!
  let UF (pq : ℕ × ℕ) := rectU F (xPt pq.1) (yPt pq.2) δ δ
  let VF (pq : ℕ × ℕ) := rectV F (xPt pq.1) (yPt pq.2) δ δ
  let UH (pq : ℕ × ℕ) := rectU (Fi (rowCol pq.2)) (xPt pq.1) (yPt pq.2) δ δ
  let UV (pq : ℕ × ℕ) := rectU (Fi (colCol pq.1)) (xPt pq.1) (yPt pq.2) δ δ
  let VV (pq : ℕ × ℕ) := rectV (Fi (colCol pq.1)) (xPt pq.1) (yPt pq.2) δ δ
  -- Membership in `K` for all squares!
  have hF_inK : ∀ pq ∈ Grid, (‖UF pq‖ ^ 2, ‖VF pq‖ ^ 2) ∈ K := fun pq hpq =>
    hK_mem J col (xPt pq.1) (yPt pq.2) δ δ (hV_sq_F pq hpq)
  have hH_leA : ∀ pq ∈ Grid, ‖UH pq‖ ^ 2 ≤ A := fun pq hpq =>
    hA_max _ (hK_mem (insert j J) (Function.update col j (rowCol pq.2)) (xPt pq.1) (yPt pq.2) δ δ (hV_sq_H pq hpq))
  have hV_inK : ∀ pq ∈ Grid, (‖UV pq‖ ^ 2, ‖VV pq‖ ^ 2) ∈ K := fun pq hpq =>
    hK_mem (insert j J) (Function.update col j (colCol pq.1)) (xPt pq.1) (yPt pq.2) δ δ (hV_sq_V pq hpq)
  -- Exact grid averages of `UF` and `VF`:
  have havg_UF : (1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, UF pq = u := by
    rw [hGrid_card]; dsimp [Grid, UF, u]
    rw [Finset.sum_product, ← hPx_dx, ← hPy_dy]
    exact rectU_grid_avg hD0 hδ_gpos hδ_gpos hPx_pos hPy_pos (by rwa [hPx_dx, hPy_dy])
  have havg_VF : (1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, VF pq = v := by
    rw [hGrid_card]; dsimp [Grid, VF, v]
    rw [Finset.sum_product, ← hPx_dx, ← hPy_dy]
    exact rectV_grid_avg hD0 hδ_gpos hδ_gpos hPx_pos hPy_pos (by rwa [hPx_dx, hPy_dy])
  -- Offset bound `‖Fi i p - F p‖ ≤ D * r` on any valid point for `Fi i`
  have hoff_Fi : ∀ (i : ℕ) (p : ℝ × ℝ), IsValidTuple p J col → IsValidTuple p (insert j J) (Function.update col j i) →
      ‖Fi i p - F p‖ ≤ D * r := by
    intro i p h1 h2
    have h := hhi _ ⟨p, insert j J, Function.update col j i, h2, rfl⟩ _ ⟨p, J, col, h1, rfl⟩
    rw [dist_eq_norm, dist_embedPoint_insert_base p J col j i hj_notJ] at h
    exact h
  -- Mean difference bounds for `UH`, `UV`, `VV`!
  -- (a) `‖avg UH - u‖ ≤ 2 * D * r / Lx`
  have hmean_UH : ‖(1 / (Grid.card : ℝ)) • (∑ pq ∈ Grid, UH pq) - u‖ ≤ 2 * D * r / Lx := by
    rw [← havg_UF, ← smul_sub, ← Finset.sum_sub_distrib, hGrid_card]
    dsimp [Grid]
    rw [Finset.sum_product_right]
    have hrow : ∀ q ∈ Finset.range Py,
        ‖(1 / (Px : ℝ)) • ∑ p ∈ Finset.range Px, (UH (p, q) - UF (p, q))‖ ≤ 2 * D * r / Lx := by
      intro q hq
      rw [Finset.sum_sub_distrib, smul_sub]
      have hq1 : (1 : ℝ) * δ = δ := one_mul δ
      have hrow_V : ValidSheetRect (insert j J) (Function.update col j (rowCol q)) a (yPt q) Lx δ := by
        rw [Finset.mem_range] at hq
        exact validSheetRect_row_band hV_Q hj_notJ hNj hN_pos hM_pos hb_eq rfl hLx_pos hδ_gpos
          (le_refl _) (le_refl _) (hyPt_ge q) (hyPt_le hq)
      have hLip_rowF : RectLipOn F D a (yPt q) ((Px : ℝ) * δ) ((1 : ℕ) * δ) := by
        rw [hPx_dx, Nat.cast_one, one_mul]
        rw [Finset.mem_range] at hq
        exact rectLipOn_sub hLipQ (le_refl _) (le_refl _) (hyPt_ge q) (hyPt_le hq)
      have hLip_rowH : RectLipOn (Fi (rowCol q)) D a (yPt q) ((Px : ℝ) * δ) ((1 : ℕ) * δ) := by
        rw [hPx_dx, Nat.cast_one, one_mul]; exact sheet_rectLipOn hhi hrow_V
      have havg1 := rectU_grid_avg (Py := 1) hD0 hδ_gpos hδ_gpos hPx_pos (le_refl 1) hLip_rowH
      have havg0 := rectU_grid_avg (Py := 1) hD0 hδ_gpos hδ_gpos hPx_pos (le_refl 1) hLip_rowF
      simp only [mul_one, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at havg1 havg0
      rw [hPx_dx] at havg1 havg0
      have hEq1 : (1 / (Px : ℝ)) • ∑ p ∈ Finset.range Px, UH (p, q) = rectU (Fi (rowCol q)) a (yPt q) Lx δ := havg1
      have hEq0 : (1 / (Px : ℝ)) • ∑ p ∈ Finset.range Px, UF (p, q) = rectU F a (yPt q) Lx δ := havg0
      rw [hEq1, hEq0]
      refine norm_rectU_sub_le hD0 (le_of_lt hr_pos) hLx_pos hδ_gpos (by rwa [hPx_dx, Nat.cast_one, one_mul] at hLip_rowF)
        (sheet_rectLipOn hhi hrow_V) ?_
      intro y hy
      rw [Finset.mem_range] at hq
      have hy_b : b ≤ y := le_trans (hyPt_ge q) hy.1
      have hy_t : y ≤ b + Ly := le_trans hy.2 (hyPt_le hq)
      exact ⟨hoff_Fi (rowCol q) (a + Lx, y) (hV_Q.2.2 _ (by linarith) (le_refl _) hy_b hy_t)
               (hrow_V.2.2 _ (by linarith) (le_refl _) hy.1 hy.2),
             hoff_Fi (rowCol q) (a, y) (hV_Q.2.2 _ (le_refl _) (by linarith) hy_b hy_t)
               (hrow_V.2.2 _ (le_refl _) (by linarith) hy.1 hy.2)⟩
    have hsplit_smul : (1 / ((Px * Py : ℕ) : ℝ)) • ∑ q ∈ Finset.range Py, ∑ p ∈ Finset.range Px, (UH (p, q) - UF (p, q)) =
        (1 / (Py : ℝ)) • ∑ q ∈ Finset.range Py, ((1 / (Px : ℝ)) • ∑ p ∈ Finset.range Px, (UH (p, q) - UF (p, q))) := by
      rw [← Finset.smul_sum, smul_smul]; congr 1; push_cast; ring
    rw [hsplit_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (Py : ℝ))]
    have hsum_le := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hrow)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (Py : ℝ))
    have hPy_ne : (Py : ℝ) ≠ 0 := by positivity
    have hEq : (1 / (Py : ℝ)) * ((Py : ℝ) * (2 * D * r / Lx)) = 2 * D * r / Lx := by field_simp [hPy_ne]
    linarith
  -- (b) `‖avg VV - v‖ ≤ 2 * D * r / Ly`
  have hmean_VV : ‖(1 / (Grid.card : ℝ)) • (∑ pq ∈ Grid, VV pq) - v‖ ≤ 2 * D * r / Ly := by
    rw [← havg_VF, ← smul_sub, ← Finset.sum_sub_distrib, hGrid_card]
    dsimp [Grid]
    rw [Finset.sum_product]
    have hcol : ∀ p ∈ Finset.range Px,
        ‖(1 / (Py : ℝ)) • ∑ q ∈ Finset.range Py, (VV (p, q) - VF (p, q))‖ ≤ 2 * D * r / Ly := by
      intro p hp
      rw [Finset.sum_sub_distrib, smul_sub]
      have hcol_V : ValidSheetRect (insert j J) (Function.update col j (colCol p)) (xPt p) b δ Ly := by
        rw [Finset.mem_range] at hp
        exact validSheetRect_col_band hV_Q hj_notJ hNj hWj hN_pos hn_pos hM_pos ha_eq rfl hδ_gpos hLy_pos
          (hxPt_ge p) (hxPt_le hp) (le_refl _) (le_refl _)
      have hLip_colF : RectLipOn F D (xPt p) b ((1 : ℕ) * δ) ((Py : ℝ) * δ) := by
        rw [hPy_dy, Nat.cast_one, one_mul]
        rw [Finset.mem_range] at hp
        exact rectLipOn_sub hLipQ (hxPt_ge p) (hxPt_le hp) (le_refl _) (le_refl _)
      have hLip_colV : RectLipOn (Fi (colCol p)) D (xPt p) b ((1 : ℕ) * δ) ((Py : ℝ) * δ) := by
        rw [hPy_dy, Nat.cast_one, one_mul]; exact sheet_rectLipOn hhi hcol_V
      have havg1 := rectV_grid_avg (Px := 1) hD0 hδ_gpos hδ_gpos (le_refl 1) hPy_pos hLip_colV
      have havg0 := rectV_grid_avg (Px := 1) hD0 hδ_gpos hδ_gpos (le_refl 1) hPy_pos hLip_colF
      simp only [one_mul, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one] at havg1 havg0
      rw [hPy_dy] at havg1 havg0
      have hEq1 : (1 / (Py : ℝ)) • ∑ q ∈ Finset.range Py, VV (p, q) = rectV (Fi (colCol p)) (xPt p) b δ Ly := havg1
      have hEq0 : (1 / (Py : ℝ)) • ∑ q ∈ Finset.range Py, VF (p, q) = rectV F (xPt p) b δ Ly := havg0
      rw [hEq1, hEq0]
      refine norm_rectV_sub_le hD0 (le_of_lt hr_pos) hδ_gpos hLy_pos (by rwa [hPy_dy, Nat.cast_one, one_mul] at hLip_colF)
        (sheet_rectLipOn hhi hcol_V) ?_
      intro x hx
      rw [Finset.mem_range] at hp
      have hx_a : a ≤ x := le_trans (hxPt_ge p) hx.1
      have hx_r : x ≤ a + Lx := le_trans hx.2 (hxPt_le hp)
      exact ⟨hoff_Fi (colCol p) (x, b + Ly) (hV_Q.2.2 _ hx_a hx_r (by linarith) (le_refl _))
               (hcol_V.2.2 _ hx.1 hx.2 (by linarith) (le_refl _)),
             hoff_Fi (colCol p) (x, b) (hV_Q.2.2 _ hx_a hx_r (le_refl _) (by linarith))
               (hcol_V.2.2 _ hx.1 hx.2 (le_refl _) (by linarith))⟩
    have hsplit_smul : (1 / ((Px * Py : ℕ) : ℝ)) • ∑ p ∈ Finset.range Px, ∑ q ∈ Finset.range Py, (VV (p, q) - VF (p, q)) =
        (1 / (Px : ℝ)) • ∑ p ∈ Finset.range Px, ((1 / (Py : ℝ)) • ∑ q ∈ Finset.range Py, (VV (p, q) - VF (p, q))) := by
      rw [← Finset.smul_sum, smul_smul]; congr 1; push_cast; ring
    rw [hsplit_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (Px : ℝ))]
    have hsum_le := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hcol)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (Px : ℝ))
    have hPx_ne : (Px : ℝ) ≠ 0 := by positivity
    have hEq : (1 / (Px : ℝ)) * ((Px : ℝ) * (2 * D * r / Ly)) = 2 * D * r / Ly := by field_simp [hPx_ne]
    linarith
  -- (c) `‖avg UV - u‖ ≤ 2 * D / n` (averaging `UV - UF` over each vertical strip of width `n * r = (n * M) * δ`!)
  have hmean_UV : ‖(1 / (Grid.card : ℝ)) • (∑ pq ∈ Grid, UV pq) - u‖ ≤ 2 * D / (n : ℝ) := by
    rw [← havg_UF, ← smul_sub, ← Finset.sum_sub_distrib, hGrid_card]
    dsimp [Grid]
    rw [Finset.sum_product_right]
    -- Group `p ∈ range (Bx * N * (n * M))` as `p = s * (n * M) + t` where `s < Bx * N` and `t < n * M`!
    let Sx : ℕ := Bx * N
    let nM : ℕ := n * M
    have hSx_pos : 1 ≤ Sx := Nat.mul_pos hBx_pos hN_pos
    have hnM_pos : 1 ≤ nM := Nat.mul_pos hn_pos hM_pos
    have hPx_fac : Px = Sx * nM := by dsimp [Px, Sx, nM]; ring
    have hstrip_avg : ∀ q ∈ Finset.range Py, ∀ s ∈ Finset.range Sx,
        ‖(1 / (nM : ℝ)) • ∑ t ∈ Finset.range nM, (UV (s * nM + t, q) - UF (s * nM + t, q))‖ ≤ 2 * D / (n : ℝ) := by
      intro q hq s hs
      rw [Finset.mem_range] at hq hs
      let mCol : ℕ := s % N
      have hcol_eq : ∀ t < nM, colCol (s * nM + t) = mCol := by
        intro t ht
        dsimp [colCol, mCol, nM]
        rw [mul_comm s (n * M), Nat.mul_add_div (by positivity : 0 < n * M), Nat.div_eq_of_lt ht, add_zero]
      have hsum_congr : ∑ t ∈ Finset.range nM, (UV (s * nM + t, q) - UF (s * nM + t, q)) =
          ∑ t ∈ Finset.range nM, (rectU (Fi mCol) (xPt (s * nM) + (t : ℝ) * δ) (yPt q) δ δ -
                                  rectU F (xPt (s * nM) + (t : ℝ) * δ) (yPt q) δ δ) := by
        refine Finset.sum_congr rfl (fun t ht => ?_)
        rw [Finset.mem_range] at ht
        have hx : xPt (s * nM + t) = xPt (s * nM) + (t : ℝ) * δ := by dsimp [xPt]; push_cast; ring
        dsimp [UV, UF]; rw [hcol_eq t ht, hx]
      rw [hsum_congr, Finset.sum_sub_distrib, smul_sub]
      have hnM_dx : (nM : ℝ) * δ = (n : ℝ) * r := by
        dsimp [nM, δ]; push_cast; field_simp [ne_of_gt hM_rpos]
      have hs1 : (s + 1) * nM ≤ Px := by rw [hPx_fac]; exact Nat.mul_le_mul_right nM hs
      have hs1R : ((s * nM : ℕ) : ℝ) * δ + (n : ℝ) * r ≤ (Px : ℝ) * δ := by
        rw [← hnM_dx]
        have hle : (((s + 1) * nM : ℕ) : ℝ) ≤ (Px : ℝ) := by exact_mod_cast hs1
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hδ_gpos)
        push_cast at hmul ⊢; linarith only [hmul]
      have hx_s_le : xPt (s * nM) + (n : ℝ) * r ≤ a + Lx := by dsimp [xPt]; rw [← hPx_dx]; linarith only [hs1R]
      have hstrip_V : ValidSheetRect (insert j J) (Function.update col j mCol) (xPt (s * nM)) (yPt q) ((n : ℝ) * r) δ :=
        validSheetRect_col_full_strip hV_Q hj_notJ hNj hWj hN_pos hn_pos hM_pos ha_eq rfl hδ_gpos
          (hxPt_ge (s * nM)) hx_s_le (hyPt_ge q) (hyPt_le hq)
      have hLip_sF : RectLipOn F D (xPt (s * nM)) (yPt q) ((nM : ℝ) * δ) ((1 : ℕ) * δ) := by
        rw [hnM_dx, Nat.cast_one, one_mul]
        have hs1 : (s + 1) * nM ≤ Px := by rw [hPx_fac]; exact Nat.mul_le_mul_right nM hs
        have hs1R : ((s * nM : ℕ) : ℝ) * δ + (n : ℝ) * r ≤ (Px : ℝ) * δ := by
          rw [← hnM_dx]
          have hle : (((s + 1) * nM : ℕ) : ℝ) ≤ (Px : ℝ) := by exact_mod_cast hs1
          have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hδ_gpos)
          push_cast at hmul ⊢; linarith only [hmul]
        exact rectLipOn_sub hLipQ (hxPt_ge (s * nM))
          (by dsimp [xPt]; rw [← hPx_dx]; linarith only [hs1R])
          (hyPt_ge q) (hyPt_le hq)
      have hLip_sV : RectLipOn (Fi mCol) D (xPt (s * nM)) (yPt q) ((nM : ℝ) * δ) ((1 : ℕ) * δ) := by
        rw [hnM_dx, Nat.cast_one, one_mul]; exact sheet_rectLipOn hhi hstrip_V
      have havg1 := rectU_grid_avg (Py := 1) hD0 hδ_gpos hδ_gpos hnM_pos (le_refl 1) hLip_sV
      have havg0 := rectU_grid_avg (Py := 1) hD0 hδ_gpos hδ_gpos hnM_pos (le_refl 1) hLip_sF
      simp only [mul_one, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at havg1 havg0
      rw [hnM_dx] at havg1 havg0
      rw [havg1, havg0]
      have hsub := norm_rectU_sub_le hD0 (le_of_lt hr_pos) (by positivity : 0 < (n : ℝ) * r) hδ_gpos
        (by rwa [hnM_dx, Nat.cast_one, one_mul] at hLip_sF) (sheet_rectLipOn hhi hstrip_V) ?_
      · have hEq : 2 * D * r / ((n : ℝ) * r) = 2 * D / (n : ℝ) := by field_simp [ne_of_gt hr_pos]
        linarith
      · intro y hy
        have hs1 : (s + 1) * nM ≤ Px := by rw [hPx_fac]; exact Nat.mul_le_mul_right nM hs
        have hs1R : ((s * nM : ℕ) : ℝ) * δ + (n : ℝ) * r ≤ (Px : ℝ) * δ := by
          rw [← hnM_dx]
          have hle : (((s + 1) * nM : ℕ) : ℝ) ≤ (Px : ℝ) := by exact_mod_cast hs1
          have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hδ_gpos)
          push_cast at hmul ⊢; linarith only [hmul]
        have hx_le : xPt (s * nM) + (n : ℝ) * r ≤ a + Lx := by dsimp [xPt]; rw [← hPx_dx]; linarith only [hs1R]
        have hx_le0 : xPt (s * nM) ≤ a + Lx := by linarith only [hx_le, show 0 ≤ (n : ℝ) * r by positivity]
        have hy_b : b ≤ y := le_trans (hyPt_ge q) hy.1
        have hy_t : y ≤ b + Ly := le_trans hy.2 (hyPt_le hq)
        exact ⟨hoff_Fi mCol (xPt (s * nM) + (n : ℝ) * r, y)
                 (hV_Q.2.2 _ (le_trans (hxPt_ge (s * nM)) (by linarith only [show 0 ≤ (n : ℝ) * r by positivity])) hx_le hy_b hy_t)
                 (hstrip_V.2.2 _ (by linarith only [show 0 ≤ (n : ℝ) * r by positivity]) (le_refl _) hy.1 hy.2),
               hoff_Fi mCol (xPt (s * nM), y)
                 (hV_Q.2.2 _ (hxPt_ge (s * nM)) hx_le0 hy_b hy_t)
                 (hstrip_V.2.2 _ (le_refl _) (by linarith only [show 0 ≤ (n : ℝ) * r by positivity]) hy.1 hy.2)⟩
    -- Reindex `∑ p ∈ range Px` into `∑ s ∈ range Sx, ∑ t ∈ range nM`
    have hreidx : ∀ q : ℕ, ∑ p ∈ Finset.range Px, (UV (p, q) - UF (p, q)) =
        ∑ s ∈ Finset.range Sx, ∑ t ∈ Finset.range nM, (UV (s * nM + t, q) - UF (s * nM + t, q)) := by
      intro q; rw [hPx_fac]; exact (sum_range_mul_split Sx nM hnM_pos (fun p => UV (p, q) - UF (p, q))).symm
    simp_rw [hreidx]
    have hpull : (1 / ((Px * Py : ℕ) : ℝ)) • ∑ q ∈ Finset.range Py, ∑ s ∈ Finset.range Sx,
          ∑ t ∈ Finset.range nM, (UV (s * nM + t, q) - UF (s * nM + t, q)) =
        (1 / ((Py * Sx : ℕ) : ℝ)) • ∑ q ∈ Finset.range Py, ∑ s ∈ Finset.range Sx,
          ((1 / (nM : ℝ)) • ∑ t ∈ Finset.range nM, (UV (s * nM + t, q) - UF (s * nM + t, q))) := by
      simp_rw [← Finset.smul_sum]; rw [smul_smul]; congr 1; rw [hPx_fac]; push_cast; ring
    rw [hpull, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsum_le : ‖∑ q ∈ Finset.range Py, ∑ s ∈ Finset.range Sx,
          ((1 / (nM : ℝ)) • ∑ t ∈ Finset.range nM, (UV (s * nM + t, q) - UF (s * nM + t, q)))‖ ≤
        ((Py * Sx : ℕ) : ℝ) * (2 * D / (n : ℝ)) := by
      calc _ ≤ ∑ q ∈ Finset.range Py, ‖∑ s ∈ Finset.range Sx,
                ((1 / (nM : ℝ)) • ∑ t ∈ Finset.range nM, (UV (s * nM + t, q) - UF (s * nM + t, q)))‖ := norm_sum_le _ _
        _ ≤ ∑ q ∈ Finset.range Py, ∑ s ∈ Finset.range Sx, (2 * D / (n : ℝ)) :=
              Finset.sum_le_sum (fun q hq => le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun s hs => hstrip_avg q hq s hs)))
        _ = ((Py * Sx : ℕ) : ℝ) * (2 * D / (n : ℝ)) := by simp [mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / ((Py * Sx : ℕ) : ℝ))
    have hne : ((Py * Sx : ℕ) : ℝ) ≠ 0 := by positivity
    have hEq : (1 / ((Py * Sx : ℕ) : ℝ)) * (((Py * Sx : ℕ) : ℝ) * (2 * D / (n : ℝ))) = 2 * D / (n : ℝ) := by field_simp [hne]
    linarith
  -- Step 7: Combine the 4 variance bounds to prove `avg_Q (n² ‖UH - UF‖² + ‖VV - VF‖²) < ε_tgt`!
  have hvar_UF : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UF pq - u‖ ^ 2 ≤ α / 2 := by
    have hv := finset_variance_id Grid hGrid_ne UF u; dsimp only at hv
    rw [havg_UF, sub_self, inner_zero_right, mul_zero, sub_zero] at hv
    have hleA : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UF pq‖ ^ 2 ≤ A := by
      have hsum : ∑ pq ∈ Grid, ‖UF pq‖ ^ 2 ≤ ∑ _pq ∈ Grid, A :=
        Finset.sum_le_sum (fun pq hpq => hA_max _ (hF_inK pq hpq))
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Grid.card : ℝ))
      have hne : (Grid.card : ℝ) ≠ 0 := by exact_mod_cast hGrid_ne.card_pos.ne'
      have hEq : (1 / (Grid.card : ℝ)) * ((Grid.card : ℝ) * A) = A := by field_simp [hne]
      linarith
    linarith
  have hvar_UH : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UH pq - u‖ ^ 2 ≤ 3 * α / 4 := by
    have hv := finset_variance_id Grid hGrid_ne UH u; dsimp only at hv
    have hleA : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UH pq‖ ^ 2 ≤ A := by
      have hsum : ∑ pq ∈ Grid, ‖UH pq‖ ^ 2 ≤ ∑ _pq ∈ Grid, A :=
        Finset.sum_le_sum (fun pq hpq => hH_leA pq hpq)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Grid.card : ℝ))
      have hne : (Grid.card : ℝ) ≠ 0 := by exact_mod_cast hGrid_ne.card_pos.ne'
      have hEq : (1 / (Grid.card : ℝ)) * ((Grid.card : ℝ) * A) = A := by field_simp [hne]
      linarith
    have hcs : -2 * ⟪u, (1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, UH pq - u⟫ ≤ 2 * D * (2 * D * r / Lx) := by
      have h1 : |⟪u, (1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, UH pq - u⟫| ≤ ‖u‖ * ‖(1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, UH pq - u‖ :=
        abs_real_inner_le_norm _ _
      have h2 := (abs_le.mp h1).1
      have h3 := mul_le_mul hu_norm hmean_UH (norm_nonneg _) hD0
      linarith only [h2, h3]
    have h4D2 : 2 * D * (2 * D * r / Lx) ≤ α / 4 := by
      have hLx_inv : 1 / Lx ≤ 1 / (Lmin / 2) := one_div_le_one_div_of_le (by positivity) hLx_ge
      have h1 : 4 * D ^ 2 * r / Lx ≤ 4 * D ^ 2 * r / (Lmin / 2) := by
        rw [div_eq_mul_one_div (4 * D ^ 2 * r) Lx, div_eq_mul_one_div (4 * D ^ 2 * r) (Lmin / 2)]
        exact mul_le_mul_of_nonneg_left hLx_inv (by positivity)
      linarith [show 2 * D * (2 * D * r / Lx) = 4 * D ^ 2 * r / Lx by ring]
    linarith
  have hE_H : (n : ℝ) ^ 2 * ((1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UH pq - UF pq‖ ^ 2) < ε_tgt / 2 := by
    have htri : ∑ pq ∈ Grid, ‖UH pq - UF pq‖ ^ 2 ≤
        2 * ∑ pq ∈ Grid, ‖UH pq - u‖ ^ 2 + 2 * ∑ pq ∈ Grid, ‖UF pq - u‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun pq _ => ?_)
      have h1 : ‖UH pq - UF pq‖ ≤ ‖UH pq - u‖ + ‖UF pq - u‖ := by
        have hre : UH pq - UF pq = (UH pq - u) - (UF pq - u) := by abel
        rw [hre]; exact norm_sub_le _ _
      have h2 : ‖UH pq - UF pq‖ ^ 2 ≤ (‖UH pq - u‖ + ‖UF pq - u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖UH pq - u‖ + ‖UF pq - u‖) ^ 2 + (‖UH pq - u‖ - ‖UF pq - u‖) ^ 2 =
          2 * ‖UH pq - u‖ ^ 2 + 2 * ‖UF pq - u‖ ^ 2 := by ring
      linarith only [h2, h3, sq_nonneg (‖UH pq - u‖ - ‖UF pq - u‖)]
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 / (Grid.card : ℝ))
    have hcomb : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UH pq - UF pq‖ ^ 2 ≤ 5 * α / 2 := by linarith
    have hα1 : α ≤ ε_tgt / (48 * (n : ℝ) ^ 2) := hα_le1
    have hn2_mul : (n : ℝ) ^ 2 * (5 * α / 2) ≤ (5 / 96 : ℝ) * ε_tgt := by
      have h1 := mul_le_mul_of_nonneg_left hα1 (by positivity : 0 ≤ (n : ℝ) ^ 2 * (5 / 2 : ℝ))
      have hEq : (n : ℝ) ^ 2 * (5 / 2 : ℝ) * (ε_tgt / (48 * (n : ℝ) ^ 2)) = (5 / 96 : ℝ) * ε_tgt := by
        field_simp [ne_of_gt hn_rpos]; ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (n : ℝ))
    linarith
  have hvar_VF : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖VF pq - v‖ ^ 2 ≤ ε_tgt / 16 := by
    have hv := finset_variance_id Grid hGrid_ne VF v; dsimp only at hv
    rw [havg_VF, sub_self, inner_zero_right, mul_zero, sub_zero] at hv
    have hdef : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, (A - ‖UF pq‖ ^ 2) ≤ α / 2 := by
      have hUF_ge : ‖u‖ ^ 2 ≤ (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UF pq‖ ^ 2 := by
        have h0 := finset_variance_id Grid hGrid_ne UF u; dsimp only at h0
        rw [havg_UF, sub_self, inner_zero_right, mul_zero, sub_zero] at h0
        have hnn : 0 ≤ (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UF pq - u‖ ^ 2 := by positivity
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
      have hne : (Grid.card : ℝ) ≠ 0 := by exact_mod_cast hGrid_ne.card_pos.ne'
      have hEq : (1 / (Grid.card : ℝ)) * ((Grid.card : ℝ) * A) = A := by field_simp [hne]
      linarith
    have hlex := lex_max_finset_avg Grid hGrid_ne (sq_nonneg D) hδ_pos (show 0 ≤ B + ε_tgt / 24 by linarith only [hB_nn, hε_pos])
      hA_max (fun q hq => (hK_box hq).2.2) hδ_near (fun pq => (‖UF pq‖ ^ 2, ‖VF pq‖ ^ 2)) hF_inK
    change (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖VF pq‖ ^ 2 ≤ B + ε_tgt / 24 +
        D ^ 2 * ((1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, (A - ‖UF pq‖ ^ 2)) / δ_lex at hlex
    have hα2 : α ≤ δ_lex * ε_tgt / (48 * (D ^ 2 + 1)) := hα_le2
    have hterm : D ^ 2 * ((1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, (A - ‖UF pq‖ ^ 2)) / δ_lex ≤ ε_tgt / 96 := by
      have h1 : D ^ 2 * ((1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, (A - ‖UF pq‖ ^ 2)) / δ_lex ≤
          D ^ 2 * (α / 2) / δ_lex := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdef (sq_nonneg D)) (le_of_lt hδ_pos)
      have h2 : D ^ 2 * (α / 2) / δ_lex ≤ (D ^ 2 / (D ^ 2 + 1)) * (ε_tgt / 96) := by
        have hmul := mul_le_mul_of_nonneg_left hα2 (by positivity : 0 ≤ D ^ 2 / (2 * δ_lex))
        have hL : D ^ 2 / (2 * δ_lex) * α = D ^ 2 * (α / 2) / δ_lex := by ring
        have hR : D ^ 2 / (2 * δ_lex) * (δ_lex * ε_tgt / (48 * (D ^ 2 + 1))) = (D ^ 2 / (D ^ 2 + 1)) * (ε_tgt / 96) := by
          field_simp [ne_of_gt hδ_pos]; ring
        linarith
      have h3 : D ^ 2 / (D ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ε_tgt / 96 by positivity)
      linarith only [h1, h2, h4]
    have hα_le : α ≤ ε_tgt / 48 := by
      have h1 : α ≤ ε_tgt / (48 * (n : ℝ) ^ 2) := hα_le1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have := mul_le_mul h1n h1n zero_le_one (le_of_lt hn_rpos)
        linarith only [this, show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
      have h2 : ε_tgt / (48 * (n : ℝ) ^ 2) ≤ ε_tgt / 48 :=
        div_le_div_of_nonneg_left (le_of_lt hε_pos) (by positivity) (by linarith only [hn1])
      linarith only [h1, h2]
    linarith only [hv, hlex, hterm, hBv', hα_le]
  have hvar_VV : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖VV pq - v‖ ^ 2 ≤ ε_tgt / 8 := by
    have hv := finset_variance_id Grid hGrid_ne VV v; dsimp only at hv
    -- First bound `avg (A - ‖UV‖²)` via `finset_variance_id` on `UV`!
    have hdef_UV : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, (A - ‖UV pq‖ ^ 2) ≤ δ_lex * ε_tgt / (24 * (D ^ 2 + 1)) := by
      have hvU := finset_variance_id Grid hGrid_ne UV u; dsimp only at hvU
      have hnn : 0 ≤ (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖UV pq - u‖ ^ 2 := by positivity
      have hcs : -2 * ⟪u, (1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, UV pq - u⟫ ≤ 4 * D ^ 2 / (n : ℝ) := by
        have h1 := (abs_le.mp (abs_real_inner_le_norm u ((1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, UV pq - u))).1
        have h2 : ‖u‖ * ‖(1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, UV pq - u‖ ≤ D * (2 * D / (n : ℝ)) :=
          mul_le_mul hu_norm hmean_UV (norm_nonneg _) hD0
        linarith [show 2 * (D * (2 * D / (n : ℝ))) = 4 * D ^ 2 / (n : ℝ) by ring]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
      have hne : (Grid.card : ℝ) ≠ 0 := by exact_mod_cast hGrid_ne.card_pos.ne'
      have hEq : (1 / (Grid.card : ℝ)) * ((Grid.card : ℝ) * A) = A := by field_simp [hne]
      have hα2 : α ≤ δ_lex * ε_tgt / (48 * (D ^ 2 + 1)) := hα_le2
      have h24 : δ_lex * ε_tgt / (48 * (D ^ 2 + 1)) + δ_lex * ε_tgt / (48 * (D ^ 2 + 1)) =
          δ_lex * ε_tgt / (24 * (D ^ 2 + 1)) := by
        have hc : D ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hc]; ring
      linarith only [hvU, hnn, hcs, hEq, hAu', hα2, hα_pos, h4D2_n', h24]
    have hlex := lex_max_finset_avg Grid hGrid_ne (sq_nonneg D) hδ_pos (show 0 ≤ B + ε_tgt / 24 by linarith only [hB_nn, hε_pos])
      hA_max (fun q hq => (hK_box hq).2.2) hδ_near (fun pq => (‖UV pq‖ ^ 2, ‖VV pq‖ ^ 2)) hV_inK
    change (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖VV pq‖ ^ 2 ≤ B + ε_tgt / 24 +
        D ^ 2 * ((1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, (A - ‖UV pq‖ ^ 2)) / δ_lex at hlex
    have hterm : D ^ 2 * ((1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, (A - ‖UV pq‖ ^ 2)) / δ_lex ≤ ε_tgt / 24 := by
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdef_UV (sq_nonneg D)) (le_of_lt hδ_pos)
      have hEq : D ^ 2 * (δ_lex * ε_tgt / (24 * (D ^ 2 + 1))) / δ_lex = (D ^ 2 / (D ^ 2 + 1)) * (ε_tgt / 24) := by
        field_simp [ne_of_gt hδ_pos]
      have h3 : D ^ 2 / (D ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ε_tgt / 24 by positivity)
      linarith only [h1, hEq, h4]
    have hcs_V : -2 * ⟪v, (1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, VV pq - v⟫ ≤ α / 4 := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm v ((1 / (Grid.card : ℝ)) • ∑ pq ∈ Grid, VV pq - v))).1
      have hLy_inv : 1 / Ly ≤ 1 / (Lmin / 2) := one_div_le_one_div_of_le (by positivity) hLy_ge
      have h2 : 4 * D ^ 2 * r / Ly ≤ 4 * D ^ 2 * r / (Lmin / 2) := by
        rw [div_eq_mul_one_div (4 * D ^ 2 * r) Ly, div_eq_mul_one_div (4 * D ^ 2 * r) (Lmin / 2)]
        exact mul_le_mul_of_nonneg_left hLy_inv (by positivity)
      have h3 := mul_le_mul hv_norm hmean_VV (norm_nonneg _) hD0
      have hEq : 2 * (D * (2 * D * r / Ly)) = 4 * D ^ 2 * r / Ly := by ring
      linarith only [h1, h2, h3, hEq, hr_alpha2']
    have hα_le : α ≤ ε_tgt / 48 := by
      have h1 : α ≤ ε_tgt / (48 * (n : ℝ) ^ 2) := hα_le1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have := mul_le_mul h1n h1n zero_le_one (le_of_lt hn_rpos)
        linarith only [this, show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
      exact le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hε_pos) (by positivity) (by linarith))
    linarith
  have hE_V : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ‖VV pq - VF pq‖ ^ 2 < ε_tgt / 2 := by
    have htri : ∑ pq ∈ Grid, ‖VV pq - VF pq‖ ^ 2 ≤
        2 * ∑ pq ∈ Grid, ‖VV pq - v‖ ^ 2 + 2 * ∑ pq ∈ Grid, ‖VF pq - v‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun pq _ => ?_)
      have h1 : ‖VV pq - VF pq‖ ≤ ‖VV pq - v‖ + ‖VF pq - v‖ := by
        have hre : VV pq - VF pq = (VV pq - v) - (VF pq - v) := by abel
        rw [hre]; exact norm_sub_le _ _
      have h2 : ‖VV pq - VF pq‖ ^ 2 ≤ (‖VV pq - v‖ + ‖VF pq - v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖VV pq - v‖ + ‖VF pq - v‖) ^ 2 + (‖VV pq - v‖ - ‖VF pq - v‖) ^ 2 =
          2 * ‖VV pq - v‖ ^ 2 + 2 * ‖VF pq - v‖ ^ 2 := by ring
      linarith only [h2, h3, sq_nonneg (‖VV pq - v‖ - ‖VF pq - v‖)]
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 / (Grid.card : ℝ))
    linarith
  have hE_tot : (1 / (Grid.card : ℝ)) * ∑ pq ∈ Grid, ((n : ℝ) ^ 2 * ‖UH pq - UF pq‖ ^ 2 + ‖VV pq - VF pq‖ ^ 2) < ε_tgt := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    linarith
  exact block_crossing_contradiction hD f hlo hhi J col j hj_notJ N n M Bx By
    hN_gt hN_pos hn_pos hM_gt hM_pos hBx_pos hBy_pos a b Lx Ly hV_Q hV_sq_F hV_sq_H hV_sq_V hE_tot

/-- **MAIN NON-EMBEDDABILITY THEOREM**:
    `langPlautSet ⊆ ℓ₂(ℕ, ℝ)` admits NO bi-Lipschitz embedding into `EuclideanSpace ℝ (Fin k)`
    for ANY `k : ℕ` and ANY finite distortion `D ≥ 1`! -/
theorem langPlautSet_no_bilipschitz_euclidean {k : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (f : H2 → EuclideanSpace ℝ (Fin k))
    (hlo : ∀ z ∈ langPlautSet, ∀ z' ∈ langPlautSet, dist z z' ≤ dist (f z) (f z'))
    (hhi : ∀ z ∈ langPlautSet, ∀ z' ∈ langPlautSet, dist (f z) (f z') ≤ D * dist z z') :
    False := by
  classical
  have hD0 : 0 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  -- Step 1: Compact set `K = closure S_K ⊆ [0, D²] × [0, D²]` of all valid rectangle slope-squared pairs
  let S_K : Set (ℝ × ℝ) :=
    { q | ∃ (J : Finset ℕ) (col : ℕ → ℕ) (a b Lx Ly : ℝ),
            ValidSheetRect J col a b Lx Ly ∧
            q = (‖rectU (sheet f J col) a b Lx Ly‖ ^ 2, ‖rectV (sheet f J col) a b Lx Ly‖ ^ 2) }
  have hSK_sub : S_K ⊆ Set.Icc (0 : ℝ) (D ^ 2) ×ˢ Set.Icc (0 : ℝ) (D ^ 2) := by
    rintro q ⟨J, col, a, b, Lx, Ly, hV, rfl⟩
    have hLip := sheet_rectLipOn hhi hV
    have hU := norm_rectU_le hD0 hV.1 hV.2.1 hLip
    have hV_ := norm_rectV_le hD0 hV.1 hV.2.1 hLip
    refine ⟨⟨sq_nonneg _, ?_⟩, ⟨sq_nonneg _, ?_⟩⟩
    · exact pow_le_pow_left₀ (norm_nonneg _) hU 2
    · exact pow_le_pow_left₀ (norm_nonneg _) hV_ 2
  have hSK_ne : S_K.Nonempty := by
    refine ⟨(‖rectU (sheet f ∅ (fun _ => 0)) 0 0 1 1‖ ^ 2, ‖rectV (sheet f ∅ (fun _ => 0)) 0 0 1 1‖ ^ 2),
      ∅, (fun _ => 0), 0, 0, 1, 1, ⟨zero_lt_one, zero_lt_one, fun _ _ _ _ _ j hj => absurd hj (Finset.notMem_empty j)⟩, rfl⟩
  let K : Set (ℝ × ℝ) := closure S_K
  have hK_box : K ⊆ Set.Icc (0 : ℝ) (D ^ 2) ×ˢ Set.Icc (0 : ℝ) (D ^ 2) :=
    closure_minimal hSK_sub (isClosed_Icc.prod isClosed_Icc)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hK_box
  have hK_ne : K.Nonempty := hSK_ne.mono subset_closure
  obtain ⟨A, B, hAB_mem, hA_max, hB_max⟩ := lex_max_exists hK_comp hK_ne
  have hA_nn : 0 ≤ A := (hK_box hAB_mem).1.1
  have hB_nn : 0 ≤ B := (hK_box hAB_mem).2.1
  -- Step 2: Fix color count `N > (1 + 2 D)^k`, subdivision `M > 20 D`, target energy `ε_tgt`, and `n ≥ 1`!
  let N : ℕ := Nat.floor ((1 + 2 * D) ^ k) + 1
  have hN_gt : (1 + 2 * D) ^ k < (N : ℝ) := by
    dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let M : ℕ := Nat.ceil (20 * D) + 1
  have hM_gt : 20 * D < (M : ℝ) := by
    dsimp [M]; push_cast
    have := Nat.le_ceil (20 * D); linarith
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let ε_tgt : ℝ := 1 / (80000 * (N : ℝ) ^ 3)
  have hε_pos : 0 < ε_tgt := by dsimp [ε_tgt]; positivity
  obtain ⟨δ_lex, hδ_pos, hδ_near⟩ := lex_max_near hK_comp hA_max hB_max (ε := ε_tgt / 24) (by positivity)
  -- Pick `n ≥ 1` so `4 * D² / n ≤ δ_lex * ε_tgt / (48 * (D² + 1))`
  obtain ⟨n0, hn0⟩ := exists_nat_gt (4 * D ^ 2 * (48 * (D ^ 2 + 1)) / (δ_lex * ε_tgt))
  let n : ℕ := max 1 n0
  have hn_pos : 1 ≤ n := le_max_left _ _
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have h4D2_n : 4 * D ^ 2 / (n : ℝ) ≤ δ_lex * ε_tgt / (48 * (D ^ 2 + 1)) := by
    have hn_ge : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right 1 n0
    have hgt : 4 * D ^ 2 * (48 * (D ^ 2 + 1)) / (δ_lex * ε_tgt) < (n : ℝ) := lt_of_lt_of_le hn0 hn_ge
    rw [div_lt_iff₀ (by positivity)] at hgt
    rw [div_le_div_iff₀ hn_rpos (by positivity)]
    linarith
  -- Step 3: Pick small `α > 0` depending on `n`, and a valid sheet rectangle `Q0` near `(A, B)`!
  let α : ℝ := min (ε_tgt / (48 * (n : ℝ) ^ 2)) (δ_lex * ε_tgt / (48 * (D ^ 2 + 1)))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hQ0_ex : ∃ q ∈ S_K, dist (A, B) q < α / 4 := Metric.mem_closure_iff.mp hAB_mem (α / 4) (by positivity)
  rcases hQ0_ex with ⟨q0, ⟨J, col, a0, b0, Lx0, Ly0, hV0, rfl⟩, hq0_dist⟩
  have hq0_fst : |‖rectU (sheet f J col) a0 b0 Lx0 Ly0‖ ^ 2 - A| < α / 4 := by
    rw [Prod.dist_eq, max_lt_iff] at hq0_dist
    have h1 := hq0_dist.1; dsimp only at h1; rwa [Real.dist_eq, abs_sub_comm] at h1
  have hq0_snd : |‖rectV (sheet f J col) a0 b0 Lx0 Ly0‖ ^ 2 - B| < α / 4 := by
    rw [Prod.dist_eq, max_lt_iff] at hq0_dist
    have h2 := hq0_dist.2; dsimp only at h2; rwa [Real.dist_eq, abs_sub_comm] at h2
  let Lmin : ℝ := min Lx0 Ly0
  have hLmin_pos : 0 < Lmin := lt_min hV0.1 hV0.2.1
  -- Step 4: Pick recurring level `j ∉ J` with `(NSeq j, WSeq j) = (N, n)` and tiny `r = rSeq j`!
  let J_bound : ℕ := if hJne : J.Nonempty then J.max' hJne + 1 else 0
  -- Find `j_scale` large enough that `rSeq j` is tiny for all `j ≥ j_scale`
  let r_max : ℝ := min (Lmin / (8 * (N : ℝ) * (n : ℝ)))
    (min (α * Lmin / (512 * D ^ 2 * (N : ℝ) * (n : ℝ))) (α * Lmin / (64 * D ^ 2)))
  have hr_max_pos : 0 < r_max := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hlim_r : Filter.Tendsto rSeq Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev_r := (Metric.tendsto_atTop.mp hlim_r) r_max hr_max_pos
  rcases hev_r with ⟨j_scale, hj_scale⟩
  obtain ⟨j, hj_ge, hNj, hWj⟩ := seq_recurs N n hN_pos hn_pos (max J_bound j_scale)
  have hj_notJ : j ∉ J := by
    intro hjJ
    have hJne : J.Nonempty := ⟨j, hjJ⟩
    have hle : j ≤ J.max' hJne := Finset.le_max' J j hjJ
    have hge : J.max' hJne + 1 ≤ j := by
      have : J_bound ≤ j := le_trans (le_max_left _ _) hj_ge
      dsimp [J_bound] at this; rw [dif_pos hJne] at this; exact this
    omega
  let r : ℝ := rSeq j
  have hr_pos : 0 < r := rSeq_pos j
  have hr_lt : r < r_max := by
    have h := hj_scale j (le_trans (le_max_right _ _) hj_ge)
    dsimp [r]
    simpa [Real.dist_eq, abs_of_pos (rSeq_pos j)] using h
  have hr_trim : 2 * (N : ℝ) * (n : ℝ) * r < Lmin / 4 := by
    have h1 : r < Lmin / (8 * (N : ℝ) * (n : ℝ)) := lt_of_lt_of_le hr_lt (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have hEq : 2 * (N : ℝ) * (n : ℝ) * r = r * (8 * (N : ℝ) * (n : ℝ)) / 4 := by ring
    linarith only [h1, hEq]
  have hr_alpha1 : 32 * D ^ 2 * ((2 * (N : ℝ) * (n : ℝ) * r) / Lmin) < α / 4 := by
    have h1 : r < α * Lmin / (512 * D ^ 2 * (N : ℝ) * (n : ℝ)) :=
      lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    have hEq : 32 * D ^ 2 * ((2 * (N : ℝ) * (n : ℝ) * r) / Lmin) =
        (64 * D ^ 2 * (N : ℝ) * (n : ℝ) * r) / Lmin := by ring
    have hEq2 : 64 * D ^ 2 * (N : ℝ) * (n : ℝ) * r = r * (512 * D ^ 2 * (N : ℝ) * (n : ℝ)) / 8 := by ring
    rw [hEq, div_lt_iff₀ hLmin_pos]
    have hEq3 : α / 4 * Lmin = α * Lmin / 4 := by ring
    linarith only [h1, hEq2, hEq3, mul_pos hα_pos hLmin_pos]
  have hr_alpha2 : 4 * D ^ 2 * r / (Lmin / 2) < α / 4 := by
    have h1 : r < α * Lmin / (64 * D ^ 2) :=
      lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)]
    have hEq1 : 4 * D ^ 2 * r = r * (64 * D ^ 2) / 16 := by ring
    have hEq2 : α / 4 * (Lmin / 2) = α * Lmin / 8 := by ring
    linarith only [h1, hEq1, hEq2, mul_pos hα_pos hLmin_pos]
  -- Step 5: Trim `Q0` to `Q = [a, a + Lx] × [b, b + Ly]` aligned to period blocks `(Nnr, Nr)`!
  let bw : ℝ := (N : ℝ) * (n : ℝ) * r
  let bh : ℝ := (N : ℝ) * r
  have hbw_pos : 0 < bw := by dsimp [bw]; positivity
  have hbh_pos : 0 < bh := by dsimp [bh]; positivity
  let axInt : ℤ := ⌈a0 / bw⌉
  let bxInt : ℤ := ⌊(a0 + Lx0) / bw⌋
  let ayInt : ℤ := ⌈b0 / bh⌉
  let byInt : ℤ := ⌊(b0 + Ly0) / bh⌋
  have hax_le : a0 ≤ (axInt : ℝ) * bw := by
    have := Int.le_ceil (a0 / bw); rwa [div_le_iff₀ hbw_pos] at this
  have hax_lt : (axInt : ℝ) * bw < a0 + bw := by
    have := Int.ceil_lt_add_one (a0 / bw)
    have hmul := mul_lt_mul_of_pos_right this hbw_pos
    have hL : (a0 / bw + 1) * bw = a0 + bw := by field_simp [ne_of_gt hbw_pos]
    linarith
  have hbx_le : (bxInt : ℝ) * bw ≤ a0 + Lx0 := by
    have := Int.floor_le ((a0 + Lx0) / bw); rwa [le_div_iff₀ hbw_pos] at this
  have hbx_gt : a0 + Lx0 - bw < (bxInt : ℝ) * bw := by
    have := Int.lt_floor_add_one ((a0 + Lx0) / bw)
    have hmul := mul_lt_mul_of_pos_right this hbw_pos
    have hL : ((a0 + Lx0) / bw) * bw = a0 + Lx0 := by field_simp [ne_of_gt hbw_pos]
    linarith
  have hay_le : b0 ≤ (ayInt : ℝ) * bh := by
    have := Int.le_ceil (b0 / bh); rwa [div_le_iff₀ hbh_pos] at this
  have hay_lt : (ayInt : ℝ) * bh < b0 + bh := by
    have := Int.ceil_lt_add_one (b0 / bh)
    have hmul := mul_lt_mul_of_pos_right this hbh_pos
    have hL : (b0 / bh + 1) * bh = b0 + bh := by field_simp [ne_of_gt hbh_pos]
    linarith
  have hby_le : (byInt : ℝ) * bh ≤ b0 + Ly0 := by
    have := Int.floor_le ((b0 + Ly0) / bh); rwa [le_div_iff₀ hbh_pos] at this
  have hby_gt : b0 + Ly0 - bh < (byInt : ℝ) * bh := by
    have := Int.lt_floor_add_one ((b0 + Ly0) / bh)
    have hmul := mul_lt_mul_of_pos_right this hbh_pos
    have hL : ((b0 + Ly0) / bh) * bh = b0 + Ly0 := by field_simp [ne_of_gt hbh_pos]
    linarith
  have hLx0_ge : Lmin ≤ Lx0 := min_le_left _ _
  have hLy0_ge : Lmin ≤ Ly0 := min_le_right _ _
  have hbw_small : 2 * bw < Lmin / 4 := by
    dsimp [bw]; linarith only [hr_trim, show 2 * ((N : ℝ) * (n : ℝ) * r) = 2 * (N : ℝ) * (n : ℝ) * r by ring]
  have hbh_le_bw : bh ≤ bw := by
    dsimp [bh, bw]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have h1 := mul_le_mul_of_nonneg_left hn1 (le_of_lt hN_rpos)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hr_pos)
    linarith only [h2]
  have hBx_int_pos : 1 ≤ bxInt - axInt := by
    have h1 : 1 * bw < ((bxInt - axInt : ℤ) : ℝ) * bw := by
      push_cast; linarith only [hax_lt, hbx_gt, hLx0_ge, hbw_small, hLmin_pos]
    have h2 : (1 : ℝ) < ((bxInt - axInt : ℤ) : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hbw_pos)
    have h3 : (1 : ℤ) < bxInt - axInt := by exact_mod_cast h2
    omega
  have hBy_int_pos : 1 ≤ byInt - ayInt := by
    have h1 : 1 * bh < ((byInt - ayInt : ℤ) : ℝ) * bh := by
      push_cast; linarith only [hay_lt, hby_gt, hLy0_ge, hbw_small, hbh_le_bw, hLmin_pos]
    have h2 : (1 : ℝ) < ((byInt - ayInt : ℤ) : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hbh_pos)
    have h3 : (1 : ℤ) < byInt - ayInt := by exact_mod_cast h2
    omega
  let Bx : ℕ := (bxInt - axInt).toNat
  let By : ℕ := (byInt - ayInt).toNat
  have hBx_pos : 1 ≤ Bx := by omega
  have hBy_pos : 1 ≤ By := by omega
  let a : ℝ := (axInt : ℝ) * bw
  let b : ℝ := (ayInt : ℝ) * bh
  let Lx : ℝ := (Bx : ℝ) * bw
  let Ly : ℝ := (By : ℝ) * bh
  have hLx_eq : a + Lx = (bxInt : ℝ) * bw := by
    dsimp [a, Lx, Bx]
    have hcast : (((bxInt - axInt).toNat : ℕ) : ℝ) = (bxInt : ℝ) - (axInt : ℝ) := by
      have : ((bxInt - axInt).toNat : ℤ) = bxInt - axInt := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast]; ring
  have hLy_eq : b + Ly = (byInt : ℝ) * bh := by
    dsimp [b, Ly, By]
    have hcast : (((byInt - ayInt).toNat : ℕ) : ℝ) = (byInt : ℝ) - (ayInt : ℝ) := by
      have : ((byInt - ayInt).toNat : ℤ) = byInt - ayInt := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast]; ring
  have hLx_pos : 0 < Lx := by dsimp [Lx]; positivity
  have hLy_pos : 0 < Ly := by dsimp [Ly]; positivity
  have hLx_ge : Lmin / 2 ≤ Lx := by linarith
  have hLy_ge : Lmin / 2 ≤ Ly := by linarith
  have hV_Q : ValidSheetRect J col a b Lx Ly := by
    refine ⟨hLx_pos, hLy_pos, fun p hp1 hp2 hp3 hp4 =>
      hV0.2.2 p (le_trans hax_le hp1) (le_trans hp2 (hLx_eq ▸ hbx_le))
                (le_trans hay_le hp3) (le_trans hp4 (hLy_eq ▸ hby_le))⟩
  let F := sheet f J col
  have hLip0 : RectLipOn F D a0 b0 Lx0 Ly0 := sheet_rectLipOn hhi hV0
  have hLipQ : RectLipOn F D a b Lx Ly := sheet_rectLipOn hhi hV_Q
  let u := rectU F a b Lx Ly
  let v := rectV F a b Lx Ly
  have hu_norm : ‖u‖ ≤ D := norm_rectU_le hD0 hLx_pos hLy_pos hLipQ
  have hv_norm : ‖v‖ ≤ D := norm_rectV_le hD0 hLx_pos hLy_pos hLipQ
  have hu_trim : ‖u - rectU F a0 b0 Lx0 Ly0‖ ≤ 4 * D * (2 * bw / Lmin) :=
    rectU_trim_close hD0 hLx_pos hLy_pos hax_le (hLx_eq ▸ hbx_le) hay_le (hLy_eq ▸ hby_le)
      (by linarith) (by linarith) hLip0
  have hv_trim : ‖v - rectV F a0 b0 Lx0 Ly0‖ ≤ 4 * D * (2 * bw / Lmin) :=
    rectV_trim_close hD0 hLx_pos hLy_pos hax_le (hLx_eq ▸ hbx_le) hay_le (hLy_eq ▸ hby_le)
      (by linarith) (by linarith) hLip0
  -- Deduce `A - ‖u‖² ≤ α / 2` and `|B - ‖v‖²| ≤ α / 2`!
  have hAu : A - ‖u‖ ^ 2 ≤ α / 2 := by
    have h0 := (abs_lt.mp hq0_fst).1
    have hnorm0 : ‖rectU F a0 b0 Lx0 Ly0‖ ≤ D := norm_rectU_le hD0 hV0.1 hV0.2.1 hLip0
    have hsq_diff : |‖u‖ ^ 2 - ‖rectU F a0 b0 Lx0 Ly0‖ ^ 2| ≤ 2 * D * ‖u - rectU F a0 b0 Lx0 Ly0‖ := by
      have hfac : ‖u‖ ^ 2 - ‖rectU F a0 b0 Lx0 Ly0‖ ^ 2 = (‖u‖ + ‖rectU F a0 b0 Lx0 Ly0‖) * (‖u‖ - ‖rectU F a0 b0 Lx0 Ly0‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : |‖u‖ - ‖rectU F a0 b0 Lx0 Ly0‖| ≤ ‖u - rectU F a0 b0 Lx0 Ly0‖ := abs_norm_sub_norm_le _ _
      exact mul_le_mul (by linarith only [hu_norm, hnorm0]) h1 (abs_nonneg _) (by positivity)
    have h2 : 2 * D * ‖u - rectU F a0 b0 Lx0 Ly0‖ ≤ 8 * D ^ 2 * (2 * bw / Lmin) := by
      have := mul_le_mul_of_nonneg_left hu_trim (by positivity : 0 ≤ 2 * D)
      linarith only [this, show 2 * D * (4 * D * (2 * bw / Lmin)) = 8 * D ^ 2 * (2 * bw / Lmin) by ring]
    have h3 : 8 * D ^ 2 * (2 * bw / Lmin) ≤ 32 * D ^ 2 * (2 * bw / Lmin) := by
      have : 0 ≤ D ^ 2 * (2 * bw / Lmin) := by positivity
      linarith only [this]
    have h3' : 32 * D ^ 2 * (2 * bw / Lmin) < α / 4 := by
      dsimp [bw]
      have hEq : 32 * D ^ 2 * (2 * ((N : ℝ) * (n : ℝ) * r) / Lmin) =
          32 * D ^ 2 * ((2 * (N : ℝ) * (n : ℝ) * r) / Lmin) := by ring
      linarith only [hr_alpha1, hEq]
    linarith only [h0, (abs_le.mp hsq_diff).1, h2, h3, h3']
  have hBv : B - ‖v‖ ^ 2 ≤ α / 2 := by
    have h0 := (abs_lt.mp hq0_snd).1
    have hnorm0 : ‖rectV F a0 b0 Lx0 Ly0‖ ≤ D := norm_rectV_le hD0 hV0.1 hV0.2.1 hLip0
    have hsq_diff : |‖v‖ ^ 2 - ‖rectV F a0 b0 Lx0 Ly0‖ ^ 2| ≤ 2 * D * ‖v - rectV F a0 b0 Lx0 Ly0‖ := by
      have hfac : ‖v‖ ^ 2 - ‖rectV F a0 b0 Lx0 Ly0‖ ^ 2 = (‖v‖ + ‖rectV F a0 b0 Lx0 Ly0‖) * (‖v‖ - ‖rectV F a0 b0 Lx0 Ly0‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : |‖v‖ - ‖rectV F a0 b0 Lx0 Ly0‖| ≤ ‖v - rectV F a0 b0 Lx0 Ly0‖ := abs_norm_sub_norm_le _ _
      exact mul_le_mul (by linarith only [hv_norm, hnorm0]) h1 (abs_nonneg _) (by positivity)
    have h2 : 2 * D * ‖v - rectV F a0 b0 Lx0 Ly0‖ ≤ 8 * D ^ 2 * (2 * bw / Lmin) := by
      have := mul_le_mul_of_nonneg_left hv_trim (by positivity : 0 ≤ 2 * D)
      linarith only [this, show 2 * D * (4 * D * (2 * bw / Lmin)) = 8 * D ^ 2 * (2 * bw / Lmin) by ring]
    have h3 : 8 * D ^ 2 * (2 * bw / Lmin) ≤ 32 * D ^ 2 * (2 * bw / Lmin) := by
      have : 0 ≤ D ^ 2 * (2 * bw / Lmin) := by positivity
      linarith only [this]
    have h3' : 32 * D ^ 2 * (2 * bw / Lmin) < α / 4 := by
      dsimp [bw]
      have hEq : 32 * D ^ 2 * (2 * ((N : ℝ) * (n : ℝ) * r) / Lmin) =
          32 * D ^ 2 * ((2 * (N : ℝ) * (n : ℝ) * r) / Lmin) := by ring
      linarith only [hr_alpha1, hEq]
    linarith only [h0, (abs_le.mp hsq_diff).1, h2, h3, h3']
  exact grid_energy_contradiction hD f hlo hhi K
    (fun J' col' a' b' Lx' Ly' hV' => subset_closure ⟨J', col', a', b', Lx', Ly', hV', rfl⟩)
    hK_box A B δ_lex α Lmin hB_nn hA_max hδ_pos hα_pos hLmin_pos J col j hj_notJ
    N n M Bx By axInt ayInt hN_gt hN_pos hn_pos hM_gt hM_pos hBx_pos hBy_pos hNj hWj
    hδ_near h4D2_n (min_le_left _ _) (min_le_right _ _) hr_alpha2
    a b Lx Ly rfl rfl rfl rfl hLx_pos hLy_pos hLx_ge hLy_ge hV_Q hAu hBv

end LangPlaut.NonEmbed
