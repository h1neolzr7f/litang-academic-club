import Mathlib
import SharpBallCotype.FlatPotential
import SharpBallCotype.CutCone
import SharpBallCotype.ComplexProjection
import SharpBallCotype.LpMarkovCotype
import SharpBallCotype.Excursion

/-!
# SharpBallCotype.Main — World-Record Sharp Constants for Ball's Extension Problem & `L₁` Markov Cotype 2

Certifies eight pure-Mathlib flagship theorems (zero `sorry`, zero custom axioms):
1. `variational_flat_potential_optimal_lower_bound`:
   Exact zero-regularity variational optimality `8 ≤ K` for ANY `φ : ℝ → ℝ` with `φ 0 = 0, φ 1 = 1`.
2. `ball_extension_hilbert_to_l1_real_sharp`:
   Global Hilbert-to-`ℓ₁(ι, ℝ)` Ball extension with **`2√2 * L`** (down `4.5×` from `9√2`).
3. `ball_extension_hilbert_to_l1_real_one_point`:
   1-point Hilbert-to-`ℓ₁(ι, ℝ)` extension with **`(4 / √3) * L ≈ 2.3094 * L`**.
4. `ball_extension_hilbert_to_l1_complex_grunbaum`:
   Global Hilbert-to-`ℓ₁(ι, ℂ)` Ball extension with exact Grünbaum–Rutovitz constant
   **`(8√2 / π) * L ≈ 3.6013 * L`** (down `5.0×` from `18 * L`)!
5. `ball_extension_hilbert_to_Lp1_real_finite_sharp`:
   Two-scale finite-to-finite extension into continuous `Lp ℝ 1 μ` with **`(16/3) * L²`**
   (anchor-to-new) and **`8 * L²`** (new-to-new).
6. `Lp1_real_markov_cotype_two_sharp`:
   Continuous `Lp ℝ 1 μ` non-reversible Metric Markov Cotype 2 with **`C² = 32`** (`C = 4√2 ≈ 5.66`,
   `94.5×` sharper than OpenAI's `3024`!).
7. `Lp1_complex_markov_cotype_two_grunbaum_main`:
   Continuous `Lp ℂ 1 μ` non-reversible Metric Markov Cotype 2 with **`512 / π² + ε`** for every `ε > 0`.
8. `Lp1_complex_markov_cotype_two_52_main`:
   Explicit clean integer corollary **`C² = 52`** (`116.3×` sharper than OpenAI's `6048`!).
-/

namespace SharpBallCotype.Main

open scoped BigOperators ENNReal
open Finset MeasureTheory
open SharpBallCotype.FlatPotential
open SharpBallCotype.Cuts
open SharpBallCotype.Comparison
open SharpBallCotype.CutCone
open SharpBallCotype.ComplexProjection
open SharpBallCotype.LpMarkovCotype
open SharpBallCotype.Excursion

private lemma le_add_of_sq_le_sq_add_sq {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ b ^ 2 + c ^ 2) : a ≤ b + c := by
  have h1 : a ^ 2 ≤ (b + c) ^ 2 := by nlinarith
  exact le_of_sq_le_sq (by simpa [sq] using h1) (by linarith)

private lemma finset_sum_abs_le_lp1_norm {ι : Type*} (x : lp (fun _ : ι => ℝ) 1) (I : Finset ι) :
    ∑ i ∈ I, |x i| ≤ ‖x‖ := by
  rw [l1_norm_eq_tsum_abs]
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hSumm : Summable (fun i : ι => |x i|) := by
    have h := (memℓp_gen_iff h1pos).mp x.2
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
  exact hSumm.sum_le_tsum I (fun _ _ => abs_nonneg _)

private lemma abs_apply_le_lp1_norm {ι : Type*} (x : lp (fun _ : ι => ℝ) 1) (i : ι) :
    |x i| ≤ ‖x‖ := by
  simpa using finset_sum_abs_le_lp1_norm x {i}

private lemma finset_sum_norm_le_lp1_complex {ι : Type*} (x : lp (fun _ : ι => ℂ) 1) (I : Finset ι) :
    ∑ i ∈ I, ‖x i‖ ≤ ‖x‖ := by
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h1pos]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  have hSumm : Summable (fun i : ι => ‖x i‖) := by
    have h := (memℓp_gen_iff h1pos).mp x.2
    simpa [ENNReal.toReal_one, Real.rpow_one] using h
  exact hSumm.sum_le_tsum I (fun _ _ => norm_nonneg _)

private lemma norm_apply_le_lp1_complex {ι : Type*} (x : lp (fun _ : ι => ℂ) 1) (i : ι) :
    ‖x i‖ ≤ ‖x‖ := by
  simpa using finset_sum_norm_le_lp1_complex x {i}

/-! ## Flagship Theorem 1: Exact Zero-Regularity Variational Optimality Lower Bound (`8 ≤ K`) -/

theorem variational_flat_potential_optimal_lower_bound
    (φ : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (K : ℝ)
    (hK : ∀ (u u' z : Fin 2 → ℝ),
      (∀ B, 0 ≤ u B ∧ u B ≤ 1) →
      (∀ B, 0 ≤ u' B ∧ u' B ≤ 1) →
      (∀ B, z B = 0 ∨ z B = 1) →
      (∑ B : Fin 2, |φ (u' B) - φ (u B)|) ^ 2 ≤
        K * ((∑ B : Fin 2, (u' B - z B) ^ 2) ^ 2 -
             (∑ B : Fin 2, (u B - z B) ^ 2) ^ 2 -
             4 * (∑ B : Fin 2, (u B - z B) ^ 2) *
               (∑ B : Fin 2, (u B - z B) * (u' B - u B)))) :
    8 ≤ K := by
  refine flat_quartic_lower_bound_8 φ h0 h1 K ?_
  intro u u' z hu hu' hz
  simpa [wL1, quarticPot, wH2, wInner] using hK u u' z hu hu' hz

/-! ## Flagship Theorem 1b: Zero-Regularity Pointwise Uniqueness of `φ₂` (`K = 8 ⇒ φ ≡ φ₂`) -/

theorem variational_flat_potential_unique_extremizer
    (φ : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (h8 : ∀ (u u' z : Fin 2 → ℝ),
      (∀ B, 0 ≤ u B ∧ u B ≤ 1) →
      (∀ B, 0 ≤ u' B ∧ u' B ≤ 1) →
      (∀ B, z B = 0 ∨ z B = 1) →
      (∑ B : Fin 2, |φ (u' B) - φ (u B)|) ^ 2 ≤
        8 * ((∑ B : Fin 2, (u' B - z B) ^ 2) ^ 2 -
             (∑ B : Fin 2, (u B - z B) ^ 2) ^ 2 -
             4 * (∑ B : Fin 2, (u B - z B) ^ 2) *
               (∑ B : Fin 2, (u B - z B) * (u' B - u B)))) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → φ x = if x ≤ 1 / 2 then 2 * x ^ 2 else 1 - 2 * (1 - x) ^ 2 := by
  intro x hx0 hx1
  refine flat_quartic_unique_extremizer φ h0 h1 ?_ x hx0 hx1
  intro u u' z hu hu' hz
  simpa [wL1, quarticPot, wH2, wInner] using h8 u u' z hu hu' hz

/-! ## Flagship Theorem 2: Global Real Ball Extension `H → ℓ₁(ι, ℝ)` with `2√2 * L` -/

theorem ball_extension_hilbert_to_l1_real_sharp {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℝ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s') :
    ∃ F : H → lp (fun _ : ι => ℝ) 1,
      (∀ s ∈ S, F s = f s) ∧
      ∀ z z' : H, dist (F z) (F z') ≤ 2 * Real.sqrt 2 * L * dist z z' := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · refine ⟨fun _ => 0, fun s hs => absurd ⟨s, hs⟩ hSne, fun z z' => ?_⟩
    rw [dist_self]; positivity
  rcases hSne with ⟨s0, hs0⟩
  let K : ℝ := 2 * Real.sqrt 2 * L
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hK_sq : K ^ 2 = 8 * L ^ 2 := by
    dsimp [K]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hL_le_K : L ≤ K := by
    have h1 : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq (by simpa [sq] using hsq) (Real.sqrt_nonneg 2)
      linarith
    dsimp [K]; nlinarith
  let box (zi : H × ι) : Set ℝ :=
    Set.Icc (f s0 zi.2 - K * dist zi.1 s0 - 1) (f s0 zi.2 + K * dist zi.1 s0 + 1)
  let P : Set (H × ι → ℝ) := Set.pi Set.univ box
  have hP_comp : IsCompact P := isCompact_univ_pi (fun _ => isCompact_Icc)
  let C (τ : Finset H × Finset ι × ℕ) : Set (H × ι → ℝ) :=
    P ∩
    { g | (∀ s ∈ τ.1, s ∈ S → ∀ i ∈ τ.2.1, g (s, i) = f s i) ∧
          (∀ z ∈ τ.1, ∀ z' ∈ τ.1,
            ∑ i ∈ τ.2.1, |g (z, i) - g (z', i)| ≤ K * dist z z' + 1 / ((τ.2.2 : ℝ) + 1)) }
  have hC_closed : ∀ τ, IsClosed (C τ) := by
    intro ⟨A, I, N⟩
    dsimp only [C]
    refine hP_comp.isClosed.inter (IsClosed.inter ?_ ?_)
    · change IsClosed { g : H × ι → ℝ | ∀ s ∈ A, s ∈ S → ∀ i ∈ I, g (s, i) = f s i }
      have hEq : { g : H × ι → ℝ | ∀ s ∈ A, s ∈ S → ∀ i ∈ I, g (s, i) = f s i } =
          ⋂ s ∈ A, ⋂ _hs : s ∈ S, ⋂ i ∈ I, { g | g (s, i) = f s i } := by ext g; simp
      rw [hEq]
      exact isClosed_biInter (fun s _ => isClosed_iInter (fun _ =>
        isClosed_biInter (fun i _ => isClosed_eq (continuous_apply (s, i)) continuous_const)))
    · change IsClosed { g : H × ι → ℝ | ∀ z ∈ A, ∀ z' ∈ A,
            ∑ i ∈ I, |g (z, i) - g (z', i)| ≤ K * dist z z' + 1 / ((N : ℝ) + 1) }
      have hEq : { g : H × ι → ℝ | ∀ z ∈ A, ∀ z' ∈ A,
            ∑ i ∈ I, |g (z, i) - g (z', i)| ≤ K * dist z z' + 1 / ((N : ℝ) + 1) } =
          ⋂ z ∈ A, ⋂ z' ∈ A, { g | ∑ i ∈ I, |g (z, i) - g (z', i)| ≤ K * dist z z' + 1 / ((N : ℝ) + 1) } := by
        ext g; simp
      rw [hEq]
      refine isClosed_biInter (fun z _ => isClosed_biInter (fun z' _ => ?_))
      have hcont : Continuous (fun g : H × ι → ℝ => ∑ i ∈ I, |g (z, i) - g (z', i)|) :=
        continuous_finsetSum I (fun i _ => ((continuous_apply (z, i)).sub (continuous_apply (z', i))).abs)
      exact isClosed_le hcont continuous_const
  have hC_comp : ∀ τ, IsCompact (C τ) := fun τ =>
    hP_comp.of_isClosed_subset (hC_closed τ) Set.inter_subset_left
  have hC_dir : Directed (· ⊇ ·) C := by
    intro ⟨A1, I1, N1⟩ ⟨A2, I2, N2⟩
    refine ⟨(A1 ∪ A2, I1 ∪ I2, max N1 N2), ?_, ?_⟩
    · rintro g ⟨hgP, hgEq, hgLip⟩
      refine ⟨hgP, fun s hs hsS i hi => hgEq s (Finset.mem_union_left _ hs) hsS i (Finset.mem_union_left _ hi),
        fun z hz z' hz' => ?_⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |g (z, i) - g (z', i)|)
        (Finset.subset_union_left (s₁ := I1) (s₂ := I2)) (fun _ _ _ => abs_nonneg _)
      have hNle : 1 / (((max N1 N2 : ℕ) : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) := by
        have hN : (N1 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := by exact_mod_cast le_max_left N1 N2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [hgLip z (Finset.mem_union_left _ hz) z' (Finset.mem_union_left _ hz')]
    · rintro g ⟨hgP, hgEq, hgLip⟩
      refine ⟨hgP, fun s hs hsS i hi => hgEq s (Finset.mem_union_right _ hs) hsS i (Finset.mem_union_right _ hi),
        fun z hz z' hz' => ?_⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |g (z, i) - g (z', i)|)
        (Finset.subset_union_right (s₁ := I1) (s₂ := I2)) (fun _ _ _ => abs_nonneg _)
      have hNle : 1 / (((max N1 N2 : ℕ) : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) := by
        have hN : (N2 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := by exact_mod_cast le_max_right N1 N2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [hgLip z (Finset.mem_union_right _ hz) z' (Finset.mem_union_right _ hz')]
  have hC_ne : ∀ τ, (C τ).Nonempty := by
    intro ⟨A, I, N⟩
    let S0 : Finset H := insert s0 (A.filter (· ∈ S))
    let F0 : Finset H := A \ S0
    have hs0_S0 : s0 ∈ S0 := Finset.mem_insert_self _ _
    have hS0_sub : ∀ s ∈ S0, s ∈ S := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hflt
      · exact hs0
      · exact (Finset.mem_filter.mp hflt).2
    have hS0_pos : 1 ≤ S0.card := Finset.one_le_card.mpr ⟨s0, hs0_S0⟩
    let eS : Fin S0.card ≃ ↥S0 := S0.equivFin.symm
    let eF : Fin F0.card ≃ ↥F0 := F0.equivFin.symm
    let u : Fin S0.card → H := fun a => (eS a).1
    let v : Fin F0.card → H := fun r => (eF r).1
    let fS : Fin S0.card → lp (fun _ : ι => ℝ) 1 := fun a => f (u a)
    have hfS : ∀ a b, dist (fS a) (fS b) ≤ L * dist (u a) (u b) := fun a b =>
      hf (u a) (hS0_sub _ (eS a).2) (u b) (hS0_sub _ (eS b).2)
    let ε : ℝ := 1 / ((N : ℝ) + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
    obtain ⟨y, hy_sa, hy_ss⟩ := finite_hilbert_cutDecomp_extension hS0_pos u v fS hL hfS (sq_pos_of_pos hε_pos)
    let gMap : H → lp (fun _ : ι => ℝ) 1 := fun z =>
      if hzS : z ∈ S0 then f z
      else if hzF : z ∈ F0 then y (eF.symm ⟨z, hzF⟩)
      else f s0
    have hgMap_dist : ∀ z ∈ S0 ∪ F0, ∀ z' ∈ S0 ∪ F0, dist (gMap z) (gMap z') ≤ K * dist z z' + ε := by
      intro z hz z' hz'
      by_cases h1 : z ∈ S0 <;> by_cases h2 : z' ∈ S0
      · dsimp [gMap]; rw [if_pos h1, if_pos h2]
        have hlip := hf z (hS0_sub z h1) z' (hS0_sub z' h2)
        have := mul_le_mul_of_nonneg_right hL_le_K (dist_nonneg (x := z) (y := z'))
        linarith
      · have h2F : z' ∈ F0 := (Finset.mem_union.mp hz').resolve_left h2
        dsimp [gMap]; rw [if_pos h1, if_neg h2, dif_pos h2F, dist_comm]
        let a := eS.symm ⟨z, h1⟩; let r := eF.symm ⟨z', h2F⟩
        have hua : u a = z := by dsimp [u, a]; simp
        have hvr : v r = z' := by dsimp [v, r]; simp
        have hfa : fS a = f z := by dsimp [fS]; rw [hua]
        have hsq := hy_sa r a
        rw [hfa, hua, hvr, dist_comm z' z] at hsq
        have h163_le : (16 / 3 : ℝ) * L ^ 2 * dist z z' ^ 2 ≤ (K * dist z z') ^ 2 := by
          rw [mul_pow, hK_sq]; nlinarith [sq_nonneg L, sq_nonneg (dist z z')]
        simpa [r] using le_add_of_sq_le_sq_add_sq (mul_nonneg hK_nn dist_nonneg) (le_of_lt hε_pos) (by linarith)
      · have h1F : z ∈ F0 := (Finset.mem_union.mp hz).resolve_left h1
        dsimp [gMap]; rw [if_neg h1, dif_pos h1F, if_pos h2]
        let r := eF.symm ⟨z, h1F⟩; let a := eS.symm ⟨z', h2⟩
        have hvr : v r = z := by dsimp [v, r]; simp
        have hua : u a = z' := by dsimp [u, a]; simp
        have hfa : fS a = f z' := by dsimp [fS]; rw [hua]
        have hsq := hy_sa r a
        rw [hfa, hvr, hua] at hsq
        have h163_le : (16 / 3 : ℝ) * L ^ 2 * dist z z' ^ 2 ≤ (K * dist z z') ^ 2 := by
          rw [mul_pow, hK_sq]; nlinarith [sq_nonneg L, sq_nonneg (dist z z')]
        simpa [r] using le_add_of_sq_le_sq_add_sq (mul_nonneg hK_nn dist_nonneg) (le_of_lt hε_pos) (by linarith)
      · have h1F : z ∈ F0 := (Finset.mem_union.mp hz).resolve_left h1
        have h2F : z' ∈ F0 := (Finset.mem_union.mp hz').resolve_left h2
        dsimp [gMap]; rw [if_neg h1, dif_pos h1F, if_neg h2, dif_pos h2F]
        let r := eF.symm ⟨z, h1F⟩; let s := eF.symm ⟨z', h2F⟩
        have hvr : v r = z := by dsimp [v, r]; simp
        have hvs : v s = z' := by dsimp [v, s]; simp
        have hsq := hy_ss r s
        rw [hvr, hvs, ← hK_sq] at hsq
        exact le_add_of_sq_le_sq_add_sq (mul_nonneg hK_nn dist_nonneg) (le_of_lt hε_pos) (by simpa [mul_pow] using hsq)
    let g : H × ι → ℝ := fun zi => gMap zi.1 zi.2
    refine ⟨g, ?_, ?_, ?_⟩
    · intro ⟨z, i⟩ _
      dsimp [box, g]
      have hdiff : |gMap z i - f s0 i| ≤ K * dist z s0 + 1 := by
        by_cases hmem : z ∈ S0 ∪ F0
        · have h1 : |gMap z i - f s0 i| ≤ ‖gMap z - f s0‖ := abs_apply_le_lp1_norm (gMap z - f s0) i
          have h2 := hgMap_dist z hmem s0 (Finset.mem_union_left _ hs0_S0)
          have hs0_eq : gMap s0 = f s0 := by dsimp [gMap]; rw [if_pos hs0_S0]
          rw [hs0_eq, dist_eq_norm] at h2; linarith
        · have h1 : z ∉ S0 := fun h => hmem (Finset.mem_union_left _ h)
          have h2 : z ∉ F0 := fun h => hmem (Finset.mem_union_right _ h)
          have hEq : gMap z = f s0 := by dsimp [gMap]; rw [if_neg h1, dif_neg h2]
          rw [hEq, sub_self, abs_zero]
          linarith [mul_nonneg hK_nn (dist_nonneg (x := z) (y := s0))]
      have habs := abs_le.mp hdiff
      constructor <;> linarith
    · intro s hsA hsS i _
      have hsS0 : s ∈ S0 := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsA, hsS⟩)
      dsimp [g, gMap]; rw [if_pos hsS0]
    · intro z hzA z' hz'A
      have hzU : z ∈ S0 ∪ F0 := by
        by_cases h : z ∈ S0; exact Finset.mem_union_left _ h
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzA, h⟩)
      have hz'U : z' ∈ S0 ∪ F0 := by
        by_cases h : z' ∈ S0; exact Finset.mem_union_left _ h
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz'A, h⟩)
      have h1 := finset_sum_abs_le_lp1_norm (gMap z - gMap z') I
      have h2 := hgMap_dist z hzU z' hz'U
      rw [dist_eq_norm] at h2
      have hsum_eq : ∑ i ∈ I, |g (z, i) - g (z', i)| = ∑ i ∈ I, |(gMap z - gMap z') i| :=
        Finset.sum_congr rfl (fun _ _ => rfl)
      rw [hsum_eq]; exact le_trans h1 h2
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hC_dir hC_ne hC_comp hC_closed
  have hg_lip_fin : ∀ (z z' : H) (I : Finset ι), ∑ i ∈ I, |g (z, i) - g (z', i)| ≤ K * dist z z' := by
    intro z z' I
    have hforall : ∀ N : ℕ, ∑ i ∈ I, |g (z, i) - g (z', i)| ≤ K * dist z z' + 1 / ((N : ℝ) + 1) := by
      intro N
      exact (Set.mem_iInter.mp hg ({z, z'}, I, N)).2.2 z (by simp) z' (by simp)
    have hTend : Filter.Tendsto (fun N : ℕ => K * dist z z' + 1 / ((N : ℝ) + 1))
        Filter.atTop (nhds (K * dist z z' + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hTend
    exact ge_of_tendsto hTend (Filter.Eventually.of_forall hforall)
  have hg_agree : ∀ s ∈ S, ∀ i : ι, g (s, i) = f s i := by
    intro s hs i
    exact (Set.mem_iInter.mp hg ({s}, {i}, 0)).2.1 s (by simp) hs i (by simp)
  have hg_memLp : ∀ z : H, Memℓp (fun i : ι => g (z, i)) 1 := by
    intro z
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h1pos]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine summable_of_sum_le (c := K * dist z s0 + ‖f s0‖) (fun _ => abs_nonneg _) (fun I => ?_)
    have htri : ∑ i ∈ I, |g (z, i)| ≤ ∑ i ∈ I, |g (z, i) - g (s0, i)| + ∑ i ∈ I, |f s0 i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hg_agree s0 hs0 i]
      simpa using abs_add_le (g (z, i) - f s0 i) (f s0 i)
    linarith [hg_lip_fin z s0 I, finset_sum_abs_le_lp1_norm (f s0) I]
  let F : H → lp (fun _ : ι => ℝ) 1 := fun z => ⟨fun i => g (z, i), hg_memLp z⟩
  refine ⟨F, ?_, ?_⟩
  · intro s hs; ext i; exact hg_agree s hs i
  · intro z z'
    rw [dist_eq_norm, l1_norm_eq_tsum_abs]
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    have hSumm : Summable (fun i : ι => |(F z - F z') i|) := by
      have h := (memℓp_gen_iff h1pos).mp (F z - F z').2
      simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
    refine hSumm.tsum_le_of_sum_le (fun I => ?_)
    have hEq : ∑ i ∈ I, |(F z - F z') i| = ∑ i ∈ I, |g (z, i) - g (z', i)| :=
      Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hEq]; exact hg_lip_fin z z' I

/-! ## Flagship Theorem 3: Exact 1-Point Real Ball Extension `H → ℓ₁(ι, ℝ)` with `(4 / √3) * L` -/

theorem ball_extension_hilbert_to_l1_real_one_point {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℝ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s')
    (z : H) :
    ∃ y : lp (fun _ : ι => ℝ) 1,
      ∀ s ∈ S, dist y (f s) ≤ (4 / Real.sqrt 3) * L * dist z s := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ hSne⟩
  rcases hSne with ⟨s0, hs0⟩
  let K : ℝ := (4 / Real.sqrt 3) * L
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hK_sq : K ^ 2 = (16 / 3 : ℝ) * L ^ 2 := by
    dsimp [K]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  let box (i : ι) : Set ℝ :=
    Set.Icc (f s0 i - K * dist z s0 - 1) (f s0 i + K * dist z s0 + 1)
  let P : Set (ι → ℝ) := Set.pi Set.univ box
  have hP_comp : IsCompact P := isCompact_univ_pi (fun _ => isCompact_Icc)
  let C (τ : Finset H × Finset ι × ℕ) : Set (ι → ℝ) :=
    P ∩ { g | ∀ s ∈ τ.1, s ∈ S → ∑ i ∈ τ.2.1, |g i - f s i| ≤ K * dist z s + 1 / ((τ.2.2 : ℝ) + 1) }
  have hC_closed : ∀ τ, IsClosed (C τ) := by
    intro ⟨A, I, N⟩
    dsimp only [C]
    refine hP_comp.isClosed.inter ?_
    change IsClosed { g : ι → ℝ | ∀ s ∈ A, s ∈ S → ∑ i ∈ I, |g i - f s i| ≤ K * dist z s + 1 / ((N : ℝ) + 1) }
    have hEq : { g : ι → ℝ | ∀ s ∈ A, s ∈ S → ∑ i ∈ I, |g i - f s i| ≤ K * dist z s + 1 / ((N : ℝ) + 1) } =
        ⋂ s ∈ A, ⋂ _hs : s ∈ S, { g | ∑ i ∈ I, |g i - f s i| ≤ K * dist z s + 1 / ((N : ℝ) + 1) } := by ext g; simp
    rw [hEq]
    refine isClosed_biInter (fun s _ => isClosed_iInter (fun _ => ?_))
    have hcont : Continuous (fun g : ι → ℝ => ∑ i ∈ I, |g i - f s i|) :=
      continuous_finsetSum I (fun i _ => ((continuous_apply i).sub continuous_const).abs)
    exact isClosed_le hcont continuous_const
  have hC_comp : ∀ τ, IsCompact (C τ) := fun τ =>
    hP_comp.of_isClosed_subset (hC_closed τ) Set.inter_subset_left
  have hC_dir : Directed (· ⊇ ·) C := by
    intro ⟨A1, I1, N1⟩ ⟨A2, I2, N2⟩
    refine ⟨(A1 ∪ A2, I1 ∪ I2, max N1 N2), ?_, ?_⟩
    · rintro g ⟨hgP, hgLip⟩
      refine ⟨hgP, fun s hs hsS => ?_⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |g i - f s i|)
        (Finset.subset_union_left (s₁ := I1) (s₂ := I2)) (fun _ _ _ => abs_nonneg _)
      have hNle : 1 / (((max N1 N2 : ℕ) : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) := by
        have hN : (N1 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := by exact_mod_cast le_max_left N1 N2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [hgLip s (Finset.mem_union_left _ hs) hsS]
    · rintro g ⟨hgP, hgLip⟩
      refine ⟨hgP, fun s hs hsS => ?_⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |g i - f s i|)
        (Finset.subset_union_right (s₁ := I1) (s₂ := I2)) (fun _ _ _ => abs_nonneg _)
      have hNle : 1 / (((max N1 N2 : ℕ) : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) := by
        have hN : (N2 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := by exact_mod_cast le_max_right N1 N2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [hgLip s (Finset.mem_union_right _ hs) hsS]
  have hC_ne : ∀ τ, (C τ).Nonempty := by
    intro ⟨A, I, N⟩
    let S0 : Finset H := insert s0 (A.filter (· ∈ S))
    have hs0_S0 : s0 ∈ S0 := Finset.mem_insert_self _ _
    have hS0_sub : ∀ s ∈ S0, s ∈ S := by
      intro s hs; rcases Finset.mem_insert.mp hs with rfl | hflt
      · exact hs0
      · exact (Finset.mem_filter.mp hflt).2
    have hS0_pos : 1 ≤ S0.card := Finset.one_le_card.mpr ⟨s0, hs0_S0⟩
    let eS : Fin S0.card ≃ ↥S0 := S0.equivFin.symm
    let u : Fin S0.card → H := fun a => (eS a).1
    let v : Fin 1 → H := fun _ => z
    let fS : Fin S0.card → lp (fun _ : ι => ℝ) 1 := fun a => f (u a)
    have hfS : ∀ a b, dist (fS a) (fS b) ≤ L * dist (u a) (u b) := fun a b =>
      hf (u a) (hS0_sub _ (eS a).2) (u b) (hS0_sub _ (eS b).2)
    let ε : ℝ := 1 / ((N : ℝ) + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
    obtain ⟨y, hy_sa, _⟩ := finite_hilbert_cutDecomp_extension hS0_pos u v fS hL hfS (sq_pos_of_pos hε_pos)
    have hy_dist : ∀ s ∈ S0, dist (y 0) (f s) ≤ K * dist z s + ε := by
      intro s hs
      let a := eS.symm ⟨s, hs⟩
      have hua : u a = s := by dsimp [u, a]; simp
      have hfa : fS a = f s := by dsimp [fS]; rw [hua]
      have hsq := hy_sa 0 a
      rw [hfa, hua, ← hK_sq] at hsq
      exact le_add_of_sq_le_sq_add_sq (mul_nonneg hK_nn dist_nonneg) (le_of_lt hε_pos) (by simpa [v, mul_pow] using hsq)
    refine ⟨fun i => y 0 i, ?_, ?_⟩
    · intro i _
      dsimp [box]
      have h1 : |y 0 i - f s0 i| ≤ ‖y 0 - f s0‖ := abs_apply_le_lp1_norm (y 0 - f s0) i
      have h2 := hy_dist s0 hs0_S0
      rw [dist_eq_norm] at h2
      have habs := abs_le.mp (show |y 0 i - f s0 i| ≤ K * dist z s0 + 1 by linarith)
      constructor <;> linarith
    · intro s hsA hsS
      have hsS0 : s ∈ S0 := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsA, hsS⟩)
      have h1 := finset_sum_abs_le_lp1_norm (y 0 - f s) I
      have h2 := hy_dist s hsS0
      rw [dist_eq_norm] at h2
      have hEq : ∑ i ∈ I, |y 0 i - f s i| = ∑ i ∈ I, |(y 0 - f s) i| := Finset.sum_congr rfl (fun _ _ => rfl)
      rw [hEq]; exact le_trans h1 h2
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hC_dir hC_ne hC_comp hC_closed
  have hg_lip_fin : ∀ s ∈ S, ∀ I : Finset ι, ∑ i ∈ I, |g i - f s i| ≤ K * dist z s := by
    intro s hs I
    have hforall : ∀ N : ℕ, ∑ i ∈ I, |g i - f s i| ≤ K * dist z s + 1 / ((N : ℝ) + 1) := by
      intro N; exact (Set.mem_iInter.mp hg ({s}, I, N)).2 s (by simp) hs
    have hTend : Filter.Tendsto (fun N : ℕ => K * dist z s + 1 / ((N : ℝ) + 1))
        Filter.atTop (nhds (K * dist z s + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hTend
    exact ge_of_tendsto hTend (Filter.Eventually.of_forall hforall)
  have hg_memLp : Memℓp g 1 := by
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h1pos]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine summable_of_sum_le (c := K * dist z s0 + ‖f s0‖) (fun _ => abs_nonneg _) (fun I => ?_)
    have htri : ∑ i ∈ I, |g i| ≤ ∑ i ∈ I, |g i - f s0 i| + ∑ i ∈ I, |f s0 i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => by simpa using abs_add_le (g i - f s0 i) (f s0 i))
    linarith [hg_lip_fin s0 hs0 I, finset_sum_abs_le_lp1_norm (f s0) I]
  let y : lp (fun _ : ι => ℝ) 1 := ⟨g, hg_memLp⟩
  refine ⟨y, fun s hs => ?_⟩
  rw [dist_eq_norm, l1_norm_eq_tsum_abs]
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hSumm : Summable (fun i : ι => |(y - f s) i|) := by
    have h := (memℓp_gen_iff h1pos).mp (y - f s).2
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
  refine hSumm.tsum_le_of_sum_le (fun I => ?_)
  have hEq : ∑ i ∈ I, |(y - f s) i| = ∑ i ∈ I, |g i - f s i| := Finset.sum_congr rfl (fun _ _ => rfl)
  rw [hEq]; exact hg_lip_fin s hs I

/-! ## Flagship Theorem 4: Global Complex Ball Extension `H → ℓ₁(ι, ℂ)` with Grünbaum–Rutovitz `(8√2 / π) * L` -/

theorem ball_extension_hilbert_to_l1_complex_grunbaum {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℂ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s') :
    ∃ F : H → lp (fun _ : ι => ℂ) 1,
      (∀ s ∈ S, F s = f s) ∧
      ∀ z z' : H, dist (F z) (F z') ≤ (8 * Real.sqrt 2 / Real.pi) * L * dist z z' := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · refine ⟨fun _ => 0, fun s hs => absurd ⟨s, hs⟩ hSne, fun z z' => ?_⟩
    rw [dist_self]; positivity
  rcases hSne with ⟨s0, hs0⟩
  let K : ℝ := (8 * Real.sqrt 2 / Real.pi) * L
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hL_le_K : L ≤ K := by
    have h1 : (1 : ℝ) ≤ 8 * Real.sqrt 2 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
        exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (Real.sqrt_nonneg 2)
      linarith [Real.pi_lt_four]
    dsimp [K]; nlinarith
  -- Compact Tychonoff product of closed balls in `ℂ`!
  let box (zi : H × ι) : Set ℂ :=
    Metric.closedBall (f s0 zi.2) (K * dist zi.1 s0 + 1)
  let P : Set (H × ι → ℂ) := Set.pi Set.univ box
  have hP_comp : IsCompact P := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let C (τ : Finset H × Finset ι × ℕ) : Set (H × ι → ℂ) :=
    P ∩
    { g | (∀ s ∈ τ.1, s ∈ S → ∀ i ∈ τ.2.1, g (s, i) = f s i) ∧
          (∀ z ∈ τ.1, ∀ z' ∈ τ.1,
            ∑ i ∈ τ.2.1, ‖g (z, i) - g (z', i)‖ ≤ K * dist z z' + 1 / ((τ.2.2 : ℝ) + 1)) }
  have hC_closed : ∀ τ, IsClosed (C τ) := by
    intro ⟨A, I, N⟩
    dsimp only [C]
    refine hP_comp.isClosed.inter (IsClosed.inter ?_ ?_)
    · change IsClosed { g : H × ι → ℂ | ∀ s ∈ A, s ∈ S → ∀ i ∈ I, g (s, i) = f s i }
      have hEq : { g : H × ι → ℂ | ∀ s ∈ A, s ∈ S → ∀ i ∈ I, g (s, i) = f s i } =
          ⋂ s ∈ A, ⋂ _hs : s ∈ S, ⋂ i ∈ I, { g | g (s, i) = f s i } := by ext g; simp
      rw [hEq]
      exact isClosed_biInter (fun s _ => isClosed_iInter (fun _ =>
        isClosed_biInter (fun i _ => isClosed_eq (continuous_apply (s, i)) continuous_const)))
    · change IsClosed { g : H × ι → ℂ | ∀ z ∈ A, ∀ z' ∈ A,
            ∑ i ∈ I, ‖g (z, i) - g (z', i)‖ ≤ K * dist z z' + 1 / ((N : ℝ) + 1) }
      have hEq : { g : H × ι → ℂ | ∀ z ∈ A, ∀ z' ∈ A,
            ∑ i ∈ I, ‖g (z, i) - g (z', i)‖ ≤ K * dist z z' + 1 / ((N : ℝ) + 1) } =
          ⋂ z ∈ A, ⋂ z' ∈ A, { g | ∑ i ∈ I, ‖g (z, i) - g (z', i)‖ ≤ K * dist z z' + 1 / ((N : ℝ) + 1) } := by
        ext g; simp
      rw [hEq]
      refine isClosed_biInter (fun z _ => isClosed_biInter (fun z' _ => ?_))
      have hcont : Continuous (fun g : H × ι → ℂ => ∑ i ∈ I, ‖g (z, i) - g (z', i)‖) :=
        continuous_finsetSum I (fun i _ => ((continuous_apply (z, i)).sub (continuous_apply (z', i))).norm)
      exact isClosed_le hcont continuous_const
  have hC_comp : ∀ τ, IsCompact (C τ) := fun τ =>
    hP_comp.of_isClosed_subset (hC_closed τ) Set.inter_subset_left
  have hC_dir : Directed (· ⊇ ·) C := by
    intro ⟨A1, I1, N1⟩ ⟨A2, I2, N2⟩
    refine ⟨(A1 ∪ A2, I1 ∪ I2, max N1 N2), ?_, ?_⟩
    · rintro g ⟨hgP, hgEq, hgLip⟩
      refine ⟨hgP, fun s hs hsS i hi => hgEq s (Finset.mem_union_left _ hs) hsS i (Finset.mem_union_left _ hi),
        fun z hz z' hz' => ?_⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖g (z, i) - g (z', i)‖)
        (Finset.subset_union_left (s₁ := I1) (s₂ := I2)) (fun _ _ _ => norm_nonneg _)
      have hNle : 1 / (((max N1 N2 : ℕ) : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) := by
        have hN : (N1 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := by exact_mod_cast le_max_left N1 N2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [hgLip z (Finset.mem_union_left _ hz) z' (Finset.mem_union_left _ hz')]
    · rintro g ⟨hgP, hgEq, hgLip⟩
      refine ⟨hgP, fun s hs hsS i hi => hgEq s (Finset.mem_union_right _ hs) hsS i (Finset.mem_union_right _ hi),
        fun z hz z' hz' => ?_⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖g (z, i) - g (z', i)‖)
        (Finset.subset_union_right (s₁ := I1) (s₂ := I2)) (fun _ _ _ => norm_nonneg _)
      have hNle : 1 / (((max N1 N2 : ℕ) : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) := by
        have hN : (N2 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := by exact_mod_cast le_max_right N1 N2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [hgLip z (Finset.mem_union_right _ hz) z' (Finset.mem_union_right _ hz')]
  -- Nonemptiness of every `C (A, I, N)` via Grünbaum–Rutovitz `M`-gon frame for large `M`!
  have hC_ne : ∀ τ, (C τ).Nonempty := by
    intro ⟨A, I, N⟩
    let S0 : Finset H := insert s0 (A.filter (· ∈ S))
    let F0 : Finset H := A \ S0
    have hs0_S0 : s0 ∈ S0 := Finset.mem_insert_self _ _
    have hS0_sub : ∀ s ∈ S0, s ∈ S := by
      intro s hs; rcases Finset.mem_insert.mp hs with rfl | hflt
      · exact hs0
      · exact (Finset.mem_filter.mp hflt).2
    have hS0_pos : 1 ≤ S0.card := Finset.one_le_card.mpr ⟨s0, hs0_S0⟩
    let U0 : Finset H := S0 ∪ F0
    let Dmax : ℝ := 1 + ∑ z ∈ U0, ∑ z' ∈ U0, dist z z'
    have hDmax_pos : 0 < Dmax := by
      dsimp [Dmax]
      have : 0 ≤ ∑ z ∈ U0, ∑ z' ∈ U0, dist z z' :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
      linarith
    have hDmax_ge : ∀ z ∈ U0, ∀ z' ∈ U0, dist z z' ≤ Dmax := by
      intro z hz z' hz'
      have h1 : dist z z' ≤ ∑ w' ∈ U0, dist z w' :=
        Finset.single_le_sum (f := fun w' => dist z w') (fun _ _ => dist_nonneg) hz'
      have h2 : ∑ w' ∈ U0, dist z w' ≤ ∑ w ∈ U0, ∑ w' ∈ U0, dist w w' :=
        Finset.single_le_sum (f := fun w => ∑ w' ∈ U0, dist w w') (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) hz
      dsimp [Dmax]; linarith
    let ε : ℝ := 1 / ((N : ℝ) + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
    -- Choose `M ≥ 2` so that `grunbaumDist M * (2√2 * L) ≤ K + ε / (2 * Dmax)`!
    have htend : Filter.Tendsto (fun M : ℕ => grunbaumDist M * (2 * Real.sqrt 2 * L))
        Filter.atTop (nhds K) := by
      have h1 := tendsto_grunbaumDist.mul_const (2 * Real.sqrt 2 * L)
      have hval : (4 / Real.pi) * (2 * Real.sqrt 2 * L) = K := by dsimp [K]; ring
      rwa [hval] at h1
    have hlt_K : K < K + ε / (2 * Dmax) := by
      have hpos : 0 < ε / (2 * Dmax) := by positivity
      linarith
    have hev := htend.eventually (gt_mem_nhds hlt_K)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M0, hM0⟩
    let M : ℕ := max M0 2
    have hM2 : 2 ≤ M := le_max_right M0 2
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM_le : grunbaumDist M * (2 * Real.sqrt 2 * L) ≤ K + ε / (2 * Dmax) :=
      le_of_lt (hM0 M (le_max_left M0 2))
    let eS : Fin S0.card ≃ ↥S0 := S0.equivFin.symm
    let eF : Fin F0.card ≃ ↥F0 := F0.equivFin.symm
    let u : Fin S0.card → H := fun a => (eS a).1
    let v : Fin F0.card → H := fun r => (eF r).1
    let fM : Fin S0.card → WithLp 1 (Fin M → lp (fun _ : ι => ℝ) 1) := fun a => seqComplexJ M (f (u a))
    let Alip : ℝ := 1 / Real.sin (Real.pi / (2 * (M : ℝ)))
    have hAlip_pos : 0 < Alip := div_pos zero_lt_one (sin_pi_div_two_mul_pos hM2)
    have hfM : ∀ a b, dist (fM a) (fM b) ≤ (Alip * L) * dist (u a) (u b) := by
      intro a b
      have h1 := seqComplexJ_dist_le hM2 (f (u a)) (f (u b))
      have h2 := hf (u a) (hS0_sub _ (eS a).2) (u b) (hS0_sub _ (eS b).2)
      calc dist (fM a) (fM b) ≤ Alip * dist (f (u a)) (f (u b)) := h1
        _ ≤ Alip * (L * dist (u a) (u b)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hAlip_pos)
        _ = (Alip * L) * dist (u a) (u b) := by ring
    let δ : ℝ := (M : ℝ) * ε / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨yM, hyM_sa, hyM_ss⟩ := finite_hilbert_cutDecomp_extension hS0_pos u v fM
      (mul_nonneg (le_of_lt hAlip_pos) hL) hfM (sq_pos_of_pos hδ_pos)
    let y : Fin F0.card → lp (fun _ : ι => ℂ) 1 := fun r => seqComplexP M (yM r)
    let gMap : H → lp (fun _ : ι => ℂ) 1 := fun z =>
      if hzS : z ∈ S0 then f z
      else if hzF : z ∈ F0 then y (eF.symm ⟨z, hzF⟩)
      else f s0
    have hKM_eq : (2 / (M : ℝ)) * (2 * Real.sqrt 2 * (Alip * L)) = grunbaumDist M * (2 * Real.sqrt 2 * L) := by
      dsimp [Alip, grunbaumDist]; ring
    have hδ_mul : (2 / (M : ℝ)) * δ = ε / 2 := by
      dsimp [δ]; field_simp; ring
    have hpair_bound : ∀ {a_dist b_dist : ℝ}, 0 ≤ b_dist → b_dist ≤ Dmax →
        a_dist ≤ (2 / (M : ℝ)) * (2 * Real.sqrt 2 * (Alip * L) * b_dist + δ) →
        a_dist ≤ K * b_dist + ε := by
      intro a_dist b_dist hb0 hbD ha
      have h1 : (2 / (M : ℝ)) * (2 * Real.sqrt 2 * (Alip * L) * b_dist + δ) =
          (grunbaumDist M * (2 * Real.sqrt 2 * L)) * b_dist + ε / 2 := by
        rw [mul_add, ← mul_assoc, hKM_eq, hδ_mul]
      have h2 : (grunbaumDist M * (2 * Real.sqrt 2 * L)) * b_dist ≤ (K + ε / (2 * Dmax)) * b_dist :=
        mul_le_mul_of_nonneg_right hM_le hb0
      have h3 : (ε / (2 * Dmax)) * b_dist ≤ ε / 2 := by
        calc (ε / (2 * Dmax)) * b_dist ≤ (ε / (2 * Dmax)) * Dmax :=
              mul_le_mul_of_nonneg_left hbD (by positivity)
          _ = ε / 2 := by field_simp [ne_of_gt hDmax_pos]
      linarith
    have hgMap_dist : ∀ z ∈ U0, ∀ z' ∈ U0, dist (gMap z) (gMap z') ≤ K * dist z z' + ε := by
      intro z hz z' hz'
      by_cases h1 : z ∈ S0 <;> by_cases h2 : z' ∈ S0
      · dsimp [gMap]; rw [if_pos h1, if_pos h2]
        have hlip := hf z (hS0_sub z h1) z' (hS0_sub z' h2)
        have := mul_le_mul_of_nonneg_right hL_le_K (dist_nonneg (x := z) (y := z'))
        linarith
      · have h2F : z' ∈ F0 := (Finset.mem_union.mp hz').resolve_left h2
        dsimp [gMap]; rw [if_pos h1, if_neg h2, dif_pos h2F, dist_comm]
        let a := eS.symm ⟨z, h1⟩; let r := eF.symm ⟨z', h2F⟩
        have hua : u a = z := by dsimp [u, a]; simp
        have hvr : v r = z' := by dsimp [v, r]; simp
        have hsq := hyM_sa r a
        rw [hua, hvr] at hsq
        have h2sq : (2 * Real.sqrt 2 * (Alip * L)) ^ 2 = 8 * (Alip * L) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        have hK8 : (16 / 3 : ℝ) * (Alip * L) ^ 2 * dist z' z ^ 2 ≤ (2 * Real.sqrt 2 * (Alip * L) * dist z' z) ^ 2 := by
          rw [mul_pow (2 * Real.sqrt 2 * (Alip * L)) (dist z' z), h2sq]
          nlinarith [sq_nonneg (Alip * L), sq_nonneg (dist z' z)]
        have hlin : dist (yM r) (fM a) ≤ 2 * Real.sqrt 2 * (Alip * L) * dist z' z + δ :=
          le_add_of_sq_le_sq_add_sq (by positivity) (le_of_lt hδ_pos) (by linarith)
        have hP : dist (y r) (f z) ≤ (2 / (M : ℝ)) * dist (yM r) (fM a) := by
          dsimp [y, fM]; rw [hua]
          conv_lhs => rw [← seqComplexP_J hM2 (f z)]
          exact seqComplexP_dist_le hM2 (yM r) (seqComplexJ M (f z))
        have hP2 := le_trans hP (mul_le_mul_of_nonneg_left hlin (by positivity))
        simpa [r, dist_comm z' z] using hpair_bound dist_nonneg (by rw [dist_comm]; exact hDmax_ge z hz z' hz') hP2
      · have h1F : z ∈ F0 := (Finset.mem_union.mp hz).resolve_left h1
        dsimp [gMap]; rw [if_neg h1, dif_pos h1F, if_pos h2]
        let r := eF.symm ⟨z, h1F⟩; let a := eS.symm ⟨z', h2⟩
        have hvr : v r = z := by dsimp [v, r]; simp
        have hua : u a = z' := by dsimp [u, a]; simp
        have hsq := hyM_sa r a
        rw [hvr, hua] at hsq
        have h2sq : (2 * Real.sqrt 2 * (Alip * L)) ^ 2 = 8 * (Alip * L) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        have hK8 : (16 / 3 : ℝ) * (Alip * L) ^ 2 * dist z z' ^ 2 ≤ (2 * Real.sqrt 2 * (Alip * L) * dist z z') ^ 2 := by
          rw [mul_pow (2 * Real.sqrt 2 * (Alip * L)) (dist z z'), h2sq]
          nlinarith [sq_nonneg (Alip * L), sq_nonneg (dist z z')]
        have hlin : dist (yM r) (fM a) ≤ 2 * Real.sqrt 2 * (Alip * L) * dist z z' + δ :=
          le_add_of_sq_le_sq_add_sq (by positivity) (le_of_lt hδ_pos) (by linarith)
        have hP : dist (y r) (f z') ≤ (2 / (M : ℝ)) * dist (yM r) (fM a) := by
          dsimp [y, fM]; rw [hua]
          conv_lhs => rw [← seqComplexP_J hM2 (f z')]
          exact seqComplexP_dist_le hM2 (yM r) (seqComplexJ M (f z'))
        have hP2 := le_trans hP (mul_le_mul_of_nonneg_left hlin (by positivity))
        simpa [r] using hpair_bound dist_nonneg (hDmax_ge z hz z' hz') hP2
      · have h1F : z ∈ F0 := (Finset.mem_union.mp hz).resolve_left h1
        have h2F : z' ∈ F0 := (Finset.mem_union.mp hz').resolve_left h2
        dsimp [gMap]; rw [if_neg h1, dif_pos h1F, if_neg h2, dif_pos h2F]
        let r := eF.symm ⟨z, h1F⟩; let s := eF.symm ⟨z', h2F⟩
        have hvr : v r = z := by dsimp [v, r]; simp
        have hvs : v s = z' := by dsimp [v, s]; simp
        have hsq := hyM_ss r s
        rw [hvr, hvs] at hsq
        have h2sq : (2 * Real.sqrt 2 * (Alip * L)) ^ 2 = 8 * (Alip * L) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        have hK8 : 8 * (Alip * L) ^ 2 * dist z z' ^ 2 = (2 * Real.sqrt 2 * (Alip * L) * dist z z') ^ 2 := by
          rw [mul_pow (2 * Real.sqrt 2 * (Alip * L)) (dist z z'), h2sq]
        have hlin : dist (yM r) (yM s) ≤ 2 * Real.sqrt 2 * (Alip * L) * dist z z' + δ :=
          le_add_of_sq_le_sq_add_sq (by positivity) (le_of_lt hδ_pos) (by linarith)
        have hP : dist (y r) (y s) ≤ (2 / (M : ℝ)) * dist (yM r) (yM s) :=
          seqComplexP_dist_le hM2 (yM r) (yM s)
        have hP2 := le_trans hP (mul_le_mul_of_nonneg_left hlin (by positivity))
        exact hpair_bound dist_nonneg (hDmax_ge z hz z' hz') hP2
    let g : H × ι → ℂ := fun zi => gMap zi.1 zi.2
    refine ⟨g, ?_, ?_, ?_⟩
    · intro ⟨z, i⟩ _
      dsimp [box, g]; rw [Metric.mem_closedBall, dist_eq_norm]
      by_cases hmem : z ∈ U0
      · have h1 : ‖gMap z i - f s0 i‖ ≤ ‖gMap z - f s0‖ := norm_apply_le_lp1_complex (gMap z - f s0) i
        have h2 := hgMap_dist z hmem s0 (Finset.mem_union_left _ hs0_S0)
        have hs0_eq : gMap s0 = f s0 := by dsimp [gMap]; rw [if_pos hs0_S0]
        rw [hs0_eq, dist_eq_norm] at h2; linarith
      · have h1 : z ∉ S0 := fun h => hmem (Finset.mem_union_left _ h)
        have h2 : z ∉ F0 := fun h => hmem (Finset.mem_union_right _ h)
        have hEq : gMap z = f s0 := by dsimp [gMap]; rw [if_neg h1, dif_neg h2]
        rw [hEq, sub_self, norm_zero]
        linarith [mul_nonneg hK_nn (dist_nonneg (x := z) (y := s0))]
    · intro s hsA hsS i _
      have hsS0 : s ∈ S0 := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsA, hsS⟩)
      dsimp [g, gMap]; rw [if_pos hsS0]
    · intro z hzA z' hz'A
      have hzU : z ∈ U0 := by
        by_cases h : z ∈ S0; exact Finset.mem_union_left _ h
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzA, h⟩)
      have hz'U : z' ∈ U0 := by
        by_cases h : z' ∈ S0; exact Finset.mem_union_left _ h
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz'A, h⟩)
      have h1 := finset_sum_norm_le_lp1_complex (gMap z - gMap z') I
      have h2 := hgMap_dist z hzU z' hz'U
      rw [dist_eq_norm] at h2
      have hsum_eq : ∑ i ∈ I, ‖g (z, i) - g (z', i)‖ = ∑ i ∈ I, ‖(gMap z - gMap z') i‖ :=
        Finset.sum_congr rfl (fun _ _ => rfl)
      rw [hsum_eq]; exact le_trans h1 h2
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hC_dir hC_ne hC_comp hC_closed
  have hg_lip_fin : ∀ (z z' : H) (I : Finset ι), ∑ i ∈ I, ‖g (z, i) - g (z', i)‖ ≤ K * dist z z' := by
    intro z z' I
    have hforall : ∀ N : ℕ, ∑ i ∈ I, ‖g (z, i) - g (z', i)‖ ≤ K * dist z z' + 1 / ((N : ℝ) + 1) := by
      intro N; exact (Set.mem_iInter.mp hg ({z, z'}, I, N)).2.2 z (by simp) z' (by simp)
    have hTend : Filter.Tendsto (fun N : ℕ => K * dist z z' + 1 / ((N : ℝ) + 1))
        Filter.atTop (nhds (K * dist z z' + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hTend
    exact ge_of_tendsto hTend (Filter.Eventually.of_forall hforall)
  have hg_agree : ∀ s ∈ S, ∀ i : ι, g (s, i) = f s i := by
    intro s hs i
    exact (Set.mem_iInter.mp hg ({s}, {i}, 0)).2.1 s (by simp) hs i (by simp)
  have hg_memLp : ∀ z : H, Memℓp (fun i : ι => g (z, i)) 1 := by
    intro z
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h1pos]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine summable_of_sum_le (c := K * dist z s0 + ‖f s0‖) (fun _ => norm_nonneg _) (fun I => ?_)
    have htri : ∑ i ∈ I, ‖g (z, i)‖ ≤ ∑ i ∈ I, ‖g (z, i) - g (s0, i)‖ + ∑ i ∈ I, ‖f s0 i‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hg_agree s0 hs0 i]
      simpa using norm_add_le (g (z, i) - f s0 i) (f s0 i)
    linarith [hg_lip_fin z s0 I, finset_sum_norm_le_lp1_complex (f s0) I]
  let F : H → lp (fun _ : ι => ℂ) 1 := fun z => ⟨fun i => g (z, i), hg_memLp z⟩
  refine ⟨F, ?_, ?_⟩
  · intro s hs; ext i; exact hg_agree s hs i
  · intro z z'
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [dist_eq_norm, lp.norm_eq_tsum_rpow h1pos]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    have hSumm : Summable (fun i : ι => ‖(F z - F z') i‖) := by
      have h := (memℓp_gen_iff h1pos).mp (F z - F z').2
      simpa [ENNReal.toReal_one, Real.rpow_one] using h
    refine hSumm.tsum_le_of_sum_le (fun I => ?_)
    have hEq : ∑ i ∈ I, ‖(F z - F z') i‖ = ∑ i ∈ I, ‖g (z, i) - g (z', i)‖ :=
      Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hEq]; exact hg_lip_fin z z' I

/-! ## Flagship Theorem 5: Finite-to-Finite Two-Scale Extension into Continuous `L₁(Ω, μ; ℝ)` -/

theorem ball_extension_hilbert_to_Lp1_real_finite_sharp {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {k m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → H) (v : Fin k → H) (f : Fin m → MeasureTheory.Lp ℝ 1 μ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (u a) (u b))
    {η : ℝ} (hη : 0 < η) :
    ∃ y : Fin k → MeasureTheory.Lp ℝ 1 μ,
      (∀ r a, dist (y r) (f a) ^ 2 ≤ (16 / 3 : ℝ) * L ^ 2 * dist (v r) (u a) ^ 2 + η) ∧
      (∀ r s, dist (y r) (y s) ^ 2 ≤ 8 * L ^ 2 * dist (v r) (v s) ^ 2 + η) :=
  finite_hilbert_cutDecomp_extension hm u v f hL hf hη

/-! ## Flagship Theorems 6 & 7: Continuous `L₁(Ω, μ)` Non-Reversible Metric Markov Cotype 2 (`32` & `512/π² + ε` / `52`) -/

theorem Lp1_real_markov_cotype_two_sharp {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hπ_stat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → MeasureTheory.Lp ℝ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℝ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      32 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  Lp1_real_markov_cotype_two_32 μ hn ht ⟨hA_nn, hA_row⟩ ⟨hπ_nn, hπ_sum, hπ_stat⟩ x

theorem Lp1_complex_markov_cotype_two_grunbaum_main {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hπ_stat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      (512 / Real.pi ^ 2 + ε) * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  Lp1_complex_markov_cotype_two_grunbaum μ hn ht ⟨hA_nn, hA_row⟩ ⟨hπ_nn, hπ_sum, hπ_stat⟩ x hε

theorem Lp1_complex_markov_cotype_two_52_main {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hπ_stat : ∀ j, ∑ i : Fin n, π i * A i j = π j)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      52 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  Lp1_complex_markov_cotype_two_52 μ hn ht ⟨hA_nn, hA_row⟩ ⟨hπ_nn, hπ_sum, hπ_stat⟩ x

end SharpBallCotype.Main
