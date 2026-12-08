import Mathlib

/-!
# LangPlaut.LexMax — Lexicographic Compactness, Finite Variance Identity & Euclidean Packing Bound

Purely finite-sum / compact-set analytic primitives for the Lang–Plaut counterexample:
1. `lex_max_exists`: every nonempty compact `K ⊆ [0, D²] × [0, D²]` attains a lexicographic maximum `(A, B) ∈ K`.
2. `lex_max_near`: for every `ε > 0`, `∃ δ > 0`, `(s, t) ∈ K ∧ s > A - δ → t ≤ B + ε`.
3. `lex_max_finset_avg`: finite-sum Markov consequence for arbitrary finite index sets `I`:
   `(1/|I|) ∑ t_i ≤ B + ε + D² * ((1/|I|) ∑ (A - s_i)) / δ`.
4. `finset_variance_id`: exact Hilbert finite-average variance identity
   `(1/|I|) ∑ ‖G_i - a‖² = (1/|I|) ∑ ‖G_i‖² - ‖a‖² - 2 ⟪a, avg G - a⟫`.
5. `euclidean_packing_bound`: if `N` points in the radius-`D` ball of `EuclideanSpace ℝ (Fin k)` have
   pairwise distances `> 1`, then `N ≤ (1 + 2 * D) ^ k`.
-/

namespace LangPlaut.LexMax

open scoped BigOperators RealInnerProductSpace
open Finset

/-- Lexicographic maximum `(A, B) ∈ K` of any nonempty compact `K ⊆ ℝ × ℝ`. -/
theorem lex_max_exists {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ A B : ℝ, (A, B) ∈ K ∧ (∀ p ∈ K, p.1 ≤ A) ∧ (∀ t : ℝ, (A, t) ∈ K → t ≤ B) := by
  have h1_comp : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have h1_ne : (Prod.fst '' K).Nonempty := hne.image Prod.fst
  obtain ⟨A, hA_mem, hA_max⟩ := h1_comp.exists_isMaxOn h1_ne continuousOn_id
  let S_A : Set ℝ := { t : ℝ | (A, t) ∈ K }
  have hSA_ne : S_A.Nonempty := by
    rcases hA_mem with ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨b, hab⟩
  have hSA_comp : IsCompact S_A := by
    have hclosed : IsClosed S_A := hK.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : S_A ⊆ Prod.snd '' K := fun t ht => ⟨(A, t), ht, rfl⟩
    exact (hK.image continuous_snd).of_isClosed_subset hclosed hsub
  obtain ⟨B, hB_mem, hB_max⟩ := hSA_comp.exists_isMaxOn hSA_ne continuousOn_id
  refine ⟨A, B, hB_mem, ?_, ?_⟩
  · intro p hp; exact hA_max ⟨p, hp, rfl⟩
  · intro t ht; exact hB_max ht

/-- **Lemma 3 (Part 1 — Near the lexicographic maximum)**:
    for every `ε > 0`, `∃ δ > 0`, `∀ p ∈ K, A - δ < p.1 → p.2 ≤ B + ε`. -/
theorem lex_max_near {K : Set (ℝ × ℝ)} (hK : IsCompact K) {A B : ℝ}
    (hA : ∀ p ∈ K, p.1 ≤ A) (hB : ∀ t : ℝ, (A, t) ∈ K → t ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, A - δ < p.1 → p.2 ≤ B + ε := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ p ∈ K, A - 1 / ((n : ℝ) + 1) < p.1 ∧ B + ε < p.2 := by
    intro n
    exact hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hpK hp1 hp2 using hseq
  obtain ⟨q, hqK, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hpK
  have hq1_le : q.1 ≤ A := hA q hqK
  have hq1_ge : A ≤ q.1 := by
    have hlim1 : Filter.Tendsto (fun n => (p (φ n)).1) Filter.atTop (nhds q.1) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hlow : Filter.Tendsto (fun n : ℕ => A - 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds A) := by
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0' := h0.comp hφ_mono.tendsto_atTop
      simpa using (tendsto_const_nhds (x := A)).sub h0'
    exact le_of_tendsto_of_tendsto hlow hlim1 (Filter.Eventually.of_forall (fun n => le_of_lt (hp1 (φ n))))
  have hq1_eq : q.1 = A := le_antisymm hq1_le hq1_ge
  have hq2_ge : B + ε ≤ q.2 := by
    have hlim2 : Filter.Tendsto (fun n => (p (φ n)).2) Filter.atTop (nhds q.2) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    exact ge_of_tendsto hlim2 (Filter.Eventually.of_forall (fun n => le_of_lt (hp2 (φ n))))
  have hq2_le : q.2 ≤ B := hB q.2 (by rwa [← hq1_eq])
  linarith

/-- **Lemma 3 (Part 2 — Finite-Average Markov Consequence)**:
    If `p : ι → ℝ × ℝ` maps every `i ∈ I` (`I.Nonempty`) into `K ⊆ [0, D²]²`, then for every `ε > 0`
    and its `δ > 0` from `lex_max_near`:
    `(1/|I|) ∑ (p i).2 ≤ B + ε + D² * ((1/|I|) ∑ (A - (p i).1)) / δ`. -/
theorem lex_max_finset_avg {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    {K : Set (ℝ × ℝ)} {A B D2 ε δ : ℝ}
    (hD2 : 0 ≤ D2) (hδ : 0 < δ) (hBε : 0 ≤ B + ε)
    (hA : ∀ q ∈ K, q.1 ≤ A) (hK2 : ∀ q ∈ K, q.2 ≤ D2)
    (hnear : ∀ q ∈ K, A - δ < q.1 → q.2 ≤ B + ε)
    (p : ι → ℝ × ℝ) (hp : ∀ i ∈ I, p i ∈ K) :
    (1 / (I.card : ℝ)) * ∑ i ∈ I, (p i).2 ≤
      B + ε + D2 * ((1 / (I.card : ℝ)) * ∑ i ∈ I, (A - (p i).1)) / δ := by
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI.card_pos
  have hpt : ∀ i ∈ I, (p i).2 ≤ B + ε + D2 * (A - (p i).1) / δ := by
    intro i hi
    have hpi := hp i hi
    have hdef_nn : 0 ≤ A - (p i).1 := sub_nonneg.mpr (hA _ hpi)
    by_cases hgood : A - δ < (p i).1
    · have h1 := hnear _ hpi hgood
      have h2 : 0 ≤ D2 * (A - (p i).1) / δ := by positivity
      linarith
    · push Not at hgood
      have h1 : 1 ≤ (A - (p i).1) / δ := by rw [one_le_div hδ]; linarith
      have h2 : D2 ≤ D2 * (A - (p i).1) / δ := by
        have := mul_le_mul_of_nonneg_left h1 hD2
        linarith [show D2 * ((A - (p i).1) / δ) = D2 * (A - (p i).1) / δ by ring]
      have h3 : (p i).2 ≤ D2 := hK2 _ hpi
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (I.card : ℝ))
  have hcard_ne : (I.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hR : (1 / (I.card : ℝ)) * ((I.card : ℝ) * (B + ε) + D2 * (∑ i ∈ I, (A - (p i).1)) / δ) =
      B + ε + D2 * ((1 / (I.card : ℝ)) * ∑ i ∈ I, (A - (p i).1)) / δ := by
    field_simp [hcard_ne]
  linarith

/-- Exact Hilbert finite-average variance identity (`eq:variance`). -/
theorem finset_variance_id {ι : Type*} {k : ℕ} (I : Finset ι) (hI : I.Nonempty)
    (G : ι → EuclideanSpace ℝ (Fin k)) (a : EuclideanSpace ℝ (Fin k)) :
    let m : ℝ := (I.card : ℝ)
    let avgG : EuclideanSpace ℝ (Fin k) := (1 / m) • ∑ i ∈ I, G i
    (1 / m) * ∑ i ∈ I, ‖G i - a‖ ^ 2 =
      (1 / m) * ∑ i ∈ I, ‖G i‖ ^ 2 - ‖a‖ ^ 2 - 2 * ⟪a, avgG - a⟫ := by
  intro m avgG
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast hI.card_pos
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hexp : ∀ i ∈ I, ‖G i - a‖ ^ 2 = ‖G i‖ ^ 2 - 2 * ⟪a, G i⟫ + ‖a‖ ^ 2 := by
    intro i _
    rw [norm_sub_sq_real, real_inner_comm]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
  have hinner_avg : ⟪a, avgG - a⟫ = (1 / m) * ⟪a, ∑ i ∈ I, G i⟫ - ‖a‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    dsimp [avgG]
    rw [inner_smul_right]
  rw [hinner_avg]
  field_simp [hm_ne]
  ring

/-- **Euclidean Volume Packing Bound (`eq:N`)**:
    If `z : Fin N → EuclideanSpace ℝ (Fin k)` satisfies `‖z i‖ ≤ D` (`0 ≤ D`) for all `i`
    and `1 < ‖z i - z m‖` for all `i ≠ m`, then `(N : ℝ) ≤ (1 + 2 * D) ^ k`. -/
theorem euclidean_packing_bound {N k : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (z : Fin N → EuclideanSpace ℝ (Fin k))
    (hnorm : ∀ i : Fin N, ‖z i‖ ≤ D)
    (hsep : ∀ i m : Fin N, i ≠ m → 1 < ‖z i - z m‖) :
    (N : ℝ) ≤ (1 + 2 * D) ^ k := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [pow_zero]
    have hN1 : N ≤ 1 := by
      by_contra hgt
      have h0 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by intro h; cases h
      have hs := hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h0
      have hsub : z ⟨0, by omega⟩ = z ⟨1, by omega⟩ := Subsingleton.elim _ _
      rw [hsub, sub_self, norm_zero] at hs
      linarith
    exact_mod_cast hN1
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  -- Disjoint open balls `Metric.ball (z i) (1/2)` inside `Metric.ball 0 (D + 1/2)`!
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N)) : Set (Fin N))
      (fun i => Metric.ball (z i) (1 / 2)) := by
    intro i _ m _ him
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxm
    rw [Metric.mem_ball] at hxi hxm
    have htri : dist (z i) (z m) ≤ dist (z i) x + dist x (z m) := dist_triangle _ _ _
    rw [dist_comm (z i) x] at htri
    rw [dist_eq_norm] at htri
    linarith [hsep i m him]
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin N)), Metric.ball (z i) (1 / 2)) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (D + 1 / 2) := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Metric.mem_ball, dist_zero_right] at hx ⊢
    rcases hx with ⟨i, hxi⟩
    calc ‖x‖ = ‖(x - z i) + z i‖ := by abel_nf
      _ ≤ ‖x - z i‖ + ‖z i‖ := norm_add_le _ _
      _ < 1 / 2 + D := by rw [← dist_eq_norm]; linarith [hnorm i]
      _ = D + 1 / 2 := by ring
  open MeasureTheory in
  have hvol_le : (∑ i : Fin N, volume (Metric.ball (z i) (1 / 2))) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (D + 1 / 2)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun i _ => measurableSet_ball)]
    exact MeasureTheory.measure_mono hsub
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hvol_ball : ∀ (c : EuclideanSpace ℝ (Fin k)) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume (Metric.ball c r) = ENNReal.ofReal r ^ k * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    intro c r hr
    rw [MeasureTheory.Measure.addHaar_ball MeasureTheory.volume c hr, hfin, ENNReal.ofReal_pow hr]
  have hunit_pos : 0 < MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    Metric.measure_ball_pos _ _ zero_lt_one
  have hunit_ne_top : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  simp_rw [hvol_ball _ (1 / 2) (by norm_num)] at hvol_le
  rw [hvol_ball 0 (D + 1 / 2) (by linarith)] at hvol_le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hvol_le
  have hR_ne_top : ENNReal.ofReal (D + 1 / 2) ^ k * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hunit_ne_top
  have htoReal := ENNReal.toReal_mono hR_ne_top hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith)] at htoReal
  have hV_pos : 0 < (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal :=
    ENNReal.toReal_pos hunit_pos.ne' hunit_ne_top
  have hcancel : (N : ℝ) * (1 / 2 : ℝ) ^ k ≤ (D + 1 / 2) ^ k :=
    le_of_mul_le_mul_right htoReal hV_pos
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcancel (le_of_lt h2k)
  have hL : (N : ℝ) * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = (N : ℝ) := by
    rw [mul_assoc, ← mul_pow]; norm_num
  have hR : (D + 1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = (1 + 2 * D) ^ k := by
    rw [← mul_pow]; congr 1; ring
  linarith

end LangPlaut.LexMax
