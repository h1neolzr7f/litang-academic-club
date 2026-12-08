import Mathlib
import L1Extension.CutCone
import L1Extension.LpMarkovCotype
import L1Extension.Excursion

/-!
# L1Extension.Main — Ball's Hilbert-to-`ℓ₁`/`L₁` Lipschitz Extension Theorem (K = 9√2, 18) & Continuous `L₁(Ω, μ)` Markov Cotype 2

Headline theorems proved completely from Mathlib (zero `sorry`, zero custom axioms, zero
probability spaces, zero spectral theory, zero Banach–Alaoglu):

1. `ball_extension_hilbert_to_l1_real`:
   For EVERY real inner product space `H` (arbitrary dimension, even non-separable),
   EVERY index type `ι`, EVERY subset `S : Set H`, and EVERY `L`-Lipschitz map
   `f : H → lp (fun _ : ι => ℝ) 1` on `S` (`0 ≤ L`), there exists a global extension
   `F : H → lp (fun _ : ι => ℝ) 1` with `∀ s ∈ S, F s = f s` and
     `∀ z z' : H, dist (F z) (F z') ≤ 9 * Real.sqrt 2 * L * dist z z'`.
2. `ball_extension_hilbert_to_l1_complex`:
   Same for complex `lp (fun _ : ι => ℂ) 1` with explicit universal constant `18 * L`.
3. `ball_extension_hilbert_to_Lp1_real_finite`:
   Two-scale finite-to-finite extension into continuous `MeasureTheory.Lp ℝ 1 μ` for ANY
   measure space `(Ω, μ)` (`162 L²` anchor-to-new, `81 L²` new-to-new).
4. `Lp1_real_markov_cotype_two` (`C² = 1944`) and `Lp1_complex_markov_cotype_two` (`C² = 3888`)
   for ANY measure space `(Ω, μ)` and ANY stationary (non-reversible) finite Markov chain.
-/

namespace L1Extension.Main

open scoped BigOperators ENNReal
open Finset MeasureTheory
open L1Extension.Cuts
open L1Extension.Comparison
open L1Extension.CutCone
open L1Extension.LpMarkovCotype
open L1Extension.Excursion

/-- Elementary helper: `a² ≤ b² + c² → a ≤ b + c` for nonnegative reals. -/
private lemma le_add_of_sq_le_sq_add_sq {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ b ^ 2 + c ^ 2) : a ≤ b + c := by
  have h1 : a ^ 2 ≤ (b + c) ^ 2 := by nlinarith
  exact le_of_sq_le_sq (by simpa [sq] using h1) (by linarith)

/-- Partial finite sum of coordinate absolute values is bounded by the `lp 1` norm. -/
private lemma finset_sum_abs_le_lp1_norm {ι : Type*} (x : lp (fun _ : ι => ℝ) 1) (I : Finset ι) :
    ∑ i ∈ I, |x i| ≤ ‖x‖ := by
  rw [l1_norm_eq_tsum_abs]
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hSumm : Summable (fun i : ι => |x i|) := by
    have h := (memℓp_gen_iff h1pos).mp x.2
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
  exact hSumm.sum_le_tsum I (fun _ _ => abs_nonneg _)

/-- Single coordinate absolute value is bounded by the `lp 1` norm. -/
private lemma abs_apply_le_lp1_norm {ι : Type*} (x : lp (fun _ : ι => ℝ) 1) (i : ι) :
    |x i| ≤ ‖x‖ := by
  have h := finset_sum_abs_le_lp1_norm x {i}
  simpa using h

/-- **HEADLINE THEOREM 1 (BALL'S EXTENSION PROBLEM FOR REAL `ℓ₁(ι, ℝ)` WITH EXPLICIT CONSTANT `9√2`)**:
    For EVERY real inner product space `H`, EVERY index type `ι`, EVERY subset `S : Set H`,
    and EVERY `L`-Lipschitz map `f : H → lp (fun _ : ι => ℝ) 1` on `S`, there exists a global
    extension `F : H → lp (fun _ : ι => ℝ) 1` agreeing with `f` on `S` with global Lipschitz
    constant at most `9 * √2 * L`! -/
theorem ball_extension_hilbert_to_l1_real {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℝ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s') :
    ∃ F : H → lp (fun _ : ι => ℝ) 1,
      (∀ s ∈ S, F s = f s) ∧
      ∀ z z' : H, dist (F z) (F z') ≤ 9 * Real.sqrt 2 * L * dist z z' := by
  classical
  -- Trivial case: `S = ∅`
  by_cases hSne : S.Nonempty
  swap
  · refine ⟨fun _ => 0, fun s hs => absurd ⟨s, hs⟩ hSne, fun z z' => ?_⟩
    rw [dist_self]; positivity
  rcases hSne with ⟨s0, hs0⟩
  let K : ℝ := 9 * Real.sqrt 2 * L
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hK_sq : K ^ 2 = 162 * L ^ 2 := by
    dsimp [K]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hL_le_K : L ≤ K := by
    have h1 : (1 : ℝ) ≤ 9 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq (by simp [sq]) (Real.sqrt_nonneg 2)
      linarith
    dsimp [K]; nlinarith
  -- Compact Tychonoff product box `P ⊆ (H × ι → ℝ)`
  let box (zi : H × ι) : Set ℝ :=
    Set.Icc (f s0 zi.2 - K * dist zi.1 s0 - 1) (f s0 zi.2 + K * dist zi.1 s0 + 1)
  let P : Set (H × ι → ℝ) := Set.pi Set.univ box
  have hP_comp : IsCompact P := isCompact_univ_pi (fun _ => isCompact_Icc)
  -- Directed family of closed constraint sets indexed by `(A : Finset H, I : Finset ι, N : ℕ)`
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
          ⋂ s ∈ A, ⋂ _hs : s ∈ S, ⋂ i ∈ I, { g | g (s, i) = f s i } := by
        ext g; simp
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
      have hbig := hgLip z (Finset.mem_union_left _ hz) z' (Finset.mem_union_left _ hz')
      linarith
    · rintro g ⟨hgP, hgEq, hgLip⟩
      refine ⟨hgP, fun s hs hsS i hi => hgEq s (Finset.mem_union_right _ hs) hsS i (Finset.mem_union_right _ hi),
        fun z hz z' hz' => ?_⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |g (z, i) - g (z', i)|)
        (Finset.subset_union_right (s₁ := I1) (s₂ := I2)) (fun _ _ _ => abs_nonneg _)
      have hNle : 1 / (((max N1 N2 : ℕ) : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) := by
        have hN : (N2 : ℝ) ≤ ((max N1 N2 : ℕ) : ℝ) := by exact_mod_cast le_max_right N1 N2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hbig := hgLip z (Finset.mem_union_right _ hz) z' (Finset.mem_union_right _ hz')
      linarith
  -- Nonemptiness of every `C (A, I, N)` via `finite_hilbert_cutDecomp_extension`!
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
        let a := eS.symm ⟨z, h1⟩
        let r := eF.symm ⟨z', h2F⟩
        have hua : u a = z := by dsimp [u, a]; simp
        have hvr : v r = z' := by dsimp [v, r]; simp
        have hfa : fS a = f z := by dsimp [fS]; rw [hua]
        have hsq := hy_sa r a
        rw [hfa, hua, hvr, ← hK_sq] at hsq
        have hlin := le_add_of_sq_le_sq_add_sq (mul_nonneg hK_nn dist_nonneg) (le_of_lt hε_pos) (by simpa [mul_pow] using hsq)
        simpa [r, dist_comm z' z] using hlin
      · have h1F : z ∈ F0 := (Finset.mem_union.mp hz).resolve_left h1
        dsimp [gMap]; rw [if_neg h1, dif_pos h1F, if_pos h2]
        let r := eF.symm ⟨z, h1F⟩
        let a := eS.symm ⟨z', h2⟩
        have hvr : v r = z := by dsimp [v, r]; simp
        have hua : u a = z' := by dsimp [u, a]; simp
        have hfa : fS a = f z' := by dsimp [fS]; rw [hua]
        have hsq := hy_sa r a
        rw [hfa, hvr, hua, ← hK_sq] at hsq
        simpa [r] using le_add_of_sq_le_sq_add_sq (mul_nonneg hK_nn dist_nonneg) (le_of_lt hε_pos) (by simpa [mul_pow] using hsq)
      · have h1F : z ∈ F0 := (Finset.mem_union.mp hz).resolve_left h1
        have h2F : z' ∈ F0 := (Finset.mem_union.mp hz').resolve_left h2
        dsimp [gMap]; rw [if_neg h1, dif_pos h1F, if_neg h2, dif_pos h2F]
        let r := eF.symm ⟨z, h1F⟩
        let s := eF.symm ⟨z', h2F⟩
        have hvr : v r = z := by dsimp [v, r]; simp
        have hvs : v s = z' := by dsimp [v, s]; simp
        have hsq := hy_ss r s
        rw [hvr, hvs] at hsq
        have h81_le : 81 * L ^ 2 * dist z z' ^ 2 ≤ (K * dist z z') ^ 2 := by
          rw [mul_pow, hK_sq]; nlinarith [sq_nonneg L, sq_nonneg (dist z z')]
        exact le_add_of_sq_le_sq_add_sq (mul_nonneg hK_nn dist_nonneg) (le_of_lt hε_pos) (by linarith)
    let g : H × ι → ℝ := fun zi => gMap zi.1 zi.2
    refine ⟨g, ?_, ?_, ?_⟩
    · intro ⟨z, i⟩ _
      dsimp [box, g]
      have hdiff : |gMap z i - f s0 i| ≤ K * dist z s0 + 1 := by
        by_cases hmem : z ∈ S0 ∪ F0
        · have h1 : |gMap z i - f s0 i| ≤ ‖gMap z - f s0‖ := abs_apply_le_lp1_norm (gMap z - f s0) i
          have h2 := hgMap_dist z hmem s0 (Finset.mem_union_left _ hs0_S0)
          have hs0_eq : gMap s0 = f s0 := by dsimp [gMap]; rw [if_pos hs0_S0]
          rw [hs0_eq, dist_eq_norm] at h2
          linarith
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
        by_cases h : z ∈ S0
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzA, h⟩)
      have hz'U : z' ∈ S0 ∪ F0 := by
        by_cases h : z' ∈ S0
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz'A, h⟩)
      have h1 := finset_sum_abs_le_lp1_norm (gMap z - gMap z') I
      have h2 := hgMap_dist z hzU z' hz'U
      rw [dist_eq_norm] at h2
      have hsum_eq : ∑ i ∈ I, |g (z, i) - g (z', i)| = ∑ i ∈ I, |(gMap z - gMap z') i| :=
        Finset.sum_congr rfl (fun i _ => rfl)
      rw [hsum_eq]
      exact le_trans h1 h2
  -- Extract global extension `g ∈ ⋂ τ, C τ` via Tychonoff compactness!
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hC_dir hC_ne hC_comp hC_closed
  -- Pass to `N → ∞`: for ALL `z, z' : H` and ALL finite `I : Finset ι`, `∑ i ∈ I, |g(z,i) - g(z',i)| ≤ K * dist z z'`!
  have hg_lip_fin : ∀ (z z' : H) (I : Finset ι), ∑ i ∈ I, |g (z, i) - g (z', i)| ≤ K * dist z z' := by
    intro z z' I
    have hforall : ∀ N : ℕ, ∑ i ∈ I, |g (z, i) - g (z', i)| ≤ K * dist z z' + 1 / ((N : ℝ) + 1) := by
      intro N
      have hmem := (Set.mem_iInter.mp hg ({z, z'}, I, N)).2.2
      exact hmem z (by simp) z' (by simp)
    have hTend : Filter.Tendsto (fun N : ℕ => K * dist z z' + 1 / ((N : ℝ) + 1))
        Filter.atTop (nhds (K * dist z z' + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hTend
    exact ge_of_tendsto hTend (Filter.Eventually.of_forall hforall)
  have hg_agree : ∀ s ∈ S, ∀ i : ι, g (s, i) = f s i := by
    intro s hs i
    exact (Set.mem_iInter.mp hg ({s}, {i}, 0)).2.1 s (by simp) hs i (by simp)
  -- Show `z ↦ g (z, ·)` lies in `lp (fun _ : ι => ℝ) 1` for EVERY `z : H`!
  have hg_memLp : ∀ z : H, Memℓp (fun i : ι => g (z, i)) 1 := by
    intro z
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h1pos]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine summable_of_sum_le (c := K * dist z s0 + ‖f s0‖) (fun i => abs_nonneg _) (fun I => ?_)
    have htri : ∑ i ∈ I, |g (z, i)| ≤ ∑ i ∈ I, |g (z, i) - g (s0, i)| + ∑ i ∈ I, |f s0 i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hg_agree s0 hs0 i]
      have h1 := abs_add_le (g (z, i) - f s0 i) (f s0 i)
      simpa using h1
    linarith [hg_lip_fin z s0 I, finset_sum_abs_le_lp1_norm (f s0) I]
  let F : H → lp (fun _ : ι => ℝ) 1 := fun z => ⟨fun i => g (z, i), hg_memLp z⟩
  refine ⟨F, ?_, ?_⟩
  · intro s hs
    ext i
    exact hg_agree s hs i
  · intro z z'
    rw [dist_eq_norm, l1_norm_eq_tsum_abs]
    have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    have hSumm : Summable (fun i : ι => |(F z - F z') i|) := by
      have h := (memℓp_gen_iff h1pos).mp (F z - F z').2
      simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
    exact Real.tsum_le_of_sum_le (fun i => abs_nonneg _) (fun I => hg_lip_fin z z' I)

/-- Elementary self-contained splitting of nonnegative sums over `ι ⊕ ι`. -/
private lemma summable_sum_type_nonneg {ι : Type*} {h : ι ⊕ ι → ℝ} (hh : ∀ k, 0 ≤ h k)
    (hL : Summable (fun i => h (Sum.inl i))) (hR : Summable (fun i => h (Sum.inr i))) :
    Summable h := by
  classical
  refine summable_of_sum_le (c := (∑' i, h (Sum.inl i)) + (∑' i, h (Sum.inr i))) hh (fun S => ?_)
  let IL : Finset ι := S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
  let IR : Finset ι := S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
  have hsub : S ⊆ IL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ IR.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro k hk
    cases k with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hk, rfl⟩)
    | inr i => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hk, rfl⟩)
  have hdisj : Disjoint (IL.map ⟨Sum.inl, Sum.inl_injective⟩) (IR.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    rcases Finset.mem_map.mp hkL with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hkR with ⟨j, _, hEq⟩
    simp at hEq
  calc ∑ k ∈ S, h k
      ≤ ∑ k ∈ IL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ IR.map ⟨Sum.inr, Sum.inr_injective⟩, h k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hh _)
    _ = (∑ i ∈ IL, h (Sum.inl i)) + (∑ i ∈ IR, h (Sum.inr i)) := by
        rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
    _ ≤ (∑' i, h (Sum.inl i)) + (∑' i, h (Sum.inr i)) :=
        add_le_add (hL.sum_le_tsum IL (fun _ _ => hh _)) (hR.sum_le_tsum IR (fun _ _ => hh _))

private lemma tsum_sum_type_nonneg {ι : Type*} {h : ι ⊕ ι → ℝ} (hh : ∀ k, 0 ≤ h k)
    (hS : Summable h) :
    ∑' k : ι ⊕ ι, h k = (∑' i : ι, h (Sum.inl i)) + (∑' i : ι, h (Sum.inr i)) := by
  classical
  have hL : Summable (fun i => h (Sum.inl i)) := hS.comp_injective Sum.inl_injective
  have hR : Summable (fun i => h (Sum.inr i)) := hS.comp_injective Sum.inr_injective
  apply le_antisymm
  · refine Real.tsum_le_of_sum_le hh (fun S => ?_)
    let IL : Finset ι := S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let IR : Finset ι := S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    have hsub : S ⊆ IL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ IR.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro k hk
      cases k with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hk, rfl⟩)
      | inr i => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hk, rfl⟩)
    have hdisj : Disjoint (IL.map ⟨Sum.inl, Sum.inl_injective⟩) (IR.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro k hkL hkR
      rcases Finset.mem_map.mp hkL with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hkR with ⟨j, _, hEq⟩
      simp at hEq
    calc ∑ k ∈ S, h k
        ≤ ∑ k ∈ IL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ IR.map ⟨Sum.inr, Sum.inr_injective⟩, h k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hh _)
      _ = (∑ i ∈ IL, h (Sum.inl i)) + (∑ i ∈ IR, h (Sum.inr i)) := by
          rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
      _ ≤ (∑' i, h (Sum.inl i)) + (∑' i, h (Sum.inr i)) :=
          add_le_add (hL.sum_le_tsum IL (fun _ _ => hh _)) (hR.sum_le_tsum IR (fun _ _ => hh _))
  · have hboth : ∀ (I J : Finset ι), (∑ i ∈ I, h (Sum.inl i)) + (∑ j ∈ J, h (Sum.inr j)) ≤ ∑' k, h k := by
      intro I J
      have hdisj : Disjoint (I.map ⟨Sum.inl, Sum.inl_injective⟩) (J.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro k hkL hkR
        rcases Finset.mem_map.mp hkL with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hkR with ⟨j, _, hEq⟩
        simp at hEq
      have hEq : (∑ i ∈ I, h (Sum.inl i)) + (∑ j ∈ J, h (Sum.inr j)) =
          ∑ k ∈ I.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J.map ⟨Sum.inr, Sum.inr_injective⟩, h k := by
        rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
      rw [hEq]
      exact hS.sum_le_tsum _ (fun _ _ => hh _)
    have hstep1 : ∀ J : Finset ι, (∑' i, h (Sum.inl i)) ≤ (∑' k, h k) - ∑ j ∈ J, h (Sum.inr j) := fun J =>
      Real.tsum_le_of_sum_le (fun _ => hh _) (fun I => by linarith [hboth I J])
    have hstep2 : (∑' j, h (Sum.inr j)) ≤ (∑' k, h k) - (∑' i, h (Sum.inl i)) :=
      Real.tsum_le_of_sum_le (fun _ => hh _) (fun J => by linarith [hstep1 J])
    linarith

/-- Helper: real-linear embedding `lp (fun _ : ι => ℂ) 1 ≃ lp (fun _ : ι ⊕ ι => ℝ) 1` with distortion `√2`. -/
private noncomputable def complexLpToRealSum {ι : Type*} (x : lp (fun _ : ι => ℂ) 1) :
    lp (fun _ : ι ⊕ ι => ℝ) 1 := by
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hSummC : Summable (fun i : ι => ‖x i‖) := by
    have h := (memℓp_gen_iff h1pos).mp x.2
    simpa [ENNReal.toReal_one, Real.rpow_one] using h
  refine ⟨Sum.elim (fun i => (x i).re) (fun i => (x i).im), ?_⟩
  change Memℓp _ 1
  rw [memℓp_gen_iff h1pos]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  exact summable_sum_type_nonneg (fun _ => abs_nonneg _)
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => Complex.abs_re_le_norm (x i)) hSummC)
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => Complex.abs_im_le_norm (x i)) hSummC)

private noncomputable def realSumToComplexLp {ι : Type*} (y : lp (fun _ : ι ⊕ ι => ℝ) 1) :
    lp (fun _ : ι => ℂ) 1 := by
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hSummR : Summable (fun k : ι ⊕ ι => |y k|) := by
    have h := (memℓp_gen_iff h1pos).mp y.2
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
  have hL : Summable (fun i : ι => |y (Sum.inl i)|) := hSummR.comp_injective Sum.inl_injective
  have hR : Summable (fun i : ι => |y (Sum.inr i)|) := hSummR.comp_injective Sum.inr_injective
  refine ⟨fun i => (y (Sum.inl i) : ℂ) + (y (Sum.inr i) : ℂ) * Complex.I, ?_⟩
  change Memℓp _ 1
  rw [memℓp_gen_iff h1pos]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hL.add hR)
  calc ‖(y (Sum.inl i) : ℂ) + (y (Sum.inr i) : ℂ) * Complex.I‖
      ≤ ‖(y (Sum.inl i) : ℂ)‖ + ‖(y (Sum.inr i) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |y (Sum.inl i)| + |y (Sum.inr i)| := by simp [Complex.norm_real, Real.norm_eq_abs]

/-- **HEADLINE THEOREM 2 (BALL'S EXTENSION PROBLEM FOR COMPLEX `ℓ₁(ι, ℂ)` WITH EXPLICIT CONSTANT `18`)**:
    For EVERY real inner product space `H`, EVERY index type `ι`, EVERY subset `S : Set H`,
    and EVERY `L`-Lipschitz map `f : H → lp (fun _ : ι => ℂ) 1` on `S`, there exists a global
    extension `F : H → lp (fun _ : ι => ℂ) 1` agreeing with `f` on `S` with global Lipschitz
    constant at most `18 * L`! -/
theorem ball_extension_hilbert_to_l1_complex {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (f : H → lp (fun _ : ι => ℂ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, dist (f s) (f s') ≤ L * dist s s') :
    ∃ F : H → lp (fun _ : ι => ℂ) 1,
      (∀ s ∈ S, F s = f s) ∧
      ∀ z z' : H, dist (F z) (F z') ≤ 18 * L * dist z z' := by
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have hnorm_C : ∀ x : lp (fun _ : ι => ℂ) 1, ‖x‖ = ∑' i : ι, ‖x i‖ := by
    intro x
    rw [lp.norm_eq_tsum_rpow h1pos]
    simp [ENNReal.toReal_one]
  have hdist_toReal : ∀ x y : lp (fun _ : ι => ℂ) 1,
      dist (complexLpToRealSum x) (complexLpToRealSum y) ≤ Real.sqrt 2 * dist x y := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, l1_norm_eq_tsum_abs, hnorm_C]
    have hSummR : Summable (fun k : ι ⊕ ι => |(complexLpToRealSum x - complexLpToRealSum y) k|) := by
      have h := (memℓp_gen_iff h1pos).mp (complexLpToRealSum x - complexLpToRealSum y).2
      simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
    have hSummC : Summable (fun i : ι => ‖(x - y) i‖) := by
      have h := (memℓp_gen_iff h1pos).mp (x - y).2
      simpa [ENNReal.toReal_one, Real.rpow_one] using h
    have hL : Summable (fun i : ι => |(complexLpToRealSum x - complexLpToRealSum y) (Sum.inl i)|) :=
      hSummR.comp_injective Sum.inl_injective
    have hR : Summable (fun i : ι => |(complexLpToRealSum x - complexLpToRealSum y) (Sum.inr i)|) :=
      hSummR.comp_injective Sum.inr_injective
    rw [tsum_sum_type_nonneg (fun _ => abs_nonneg _) hSummR, ← Summable.tsum_add hL hR, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) (hL.add hR) (hSummC.mul_left _)
    set z : ℂ := (x - y) i
    have hre : (complexLpToRealSum x - complexLpToRealSum y) (Sum.inl i) = z.re := rfl
    have him : (complexLpToRealSum x - complexLpToRealSum y) (Sum.inr i) = z.im := rfl
    rw [hre, him]
    have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]
    exact le_of_sq_le_sq (by simpa [sq] using hsq) (by positivity)
  have hdist_toComp : ∀ x y : lp (fun _ : ι ⊕ ι => ℝ) 1,
      dist (realSumToComplexLp x) (realSumToComplexLp y) ≤ dist x y := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, hnorm_C, l1_norm_eq_tsum_abs]
    have hSummR : Summable (fun k : ι ⊕ ι => |(x - y) k|) := by
      have h := (memℓp_gen_iff h1pos).mp (x - y).2
      simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h
    have hSummC : Summable (fun i : ι => ‖(realSumToComplexLp x - realSumToComplexLp y) i‖) := by
      have h := (memℓp_gen_iff h1pos).mp (realSumToComplexLp x - realSumToComplexLp y).2
      simpa [ENNReal.toReal_one, Real.rpow_one] using h
    have hL : Summable (fun i : ι => |(x - y) (Sum.inl i)|) := hSummR.comp_injective Sum.inl_injective
    have hR : Summable (fun i : ι => |(x - y) (Sum.inr i)|) := hSummR.comp_injective Sum.inr_injective
    rw [tsum_sum_type_nonneg (fun _ => abs_nonneg _) hSummR, ← Summable.tsum_add hL hR]
    refine Summable.tsum_le_tsum (fun i => ?_) hSummC (hL.add hR)
    have hsub : (realSumToComplexLp x - realSumToComplexLp y) i =
        ((x - y) (Sum.inl i) : ℂ) + ((x - y) (Sum.inr i) : ℂ) * Complex.I := by
      change ((x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I) -
        ((y (Sum.inl i) : ℂ) + (y (Sum.inr i) : ℂ) * Complex.I) =
        ((x (Sum.inl i) - y (Sum.inl i) : ℝ) : ℂ) + ((x (Sum.inr i) - y (Sum.inr i) : ℝ) : ℂ) * Complex.I
      push_cast; ring
    rw [hsub]
    calc ‖((x - y) (Sum.inl i) : ℂ) + ((x - y) (Sum.inr i) : ℂ) * Complex.I‖
        ≤ ‖((x - y) (Sum.inl i) : ℂ)‖ + ‖((x - y) (Sum.inr i) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(x - y) (Sum.inl i)| + |(x - y) (Sum.inr i)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hfR : ∀ s ∈ S, ∀ s' ∈ S, dist (complexLpToRealSum (f s)) (complexLpToRealSum (f s')) ≤
      (Real.sqrt 2 * L) * dist s s' := by
    intro s hs s' hs'
    calc dist (complexLpToRealSum (f s)) (complexLpToRealSum (f s'))
        ≤ Real.sqrt 2 * dist (f s) (f s') := hdist_toReal (f s) (f s')
      _ ≤ Real.sqrt 2 * (L * dist s s') := mul_le_mul_of_nonneg_left (hf s hs s' hs') (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * L * dist s s' := by ring
  obtain ⟨FR, hFR_eq, hFR_lip⟩ := ball_extension_hilbert_to_l1_real S (fun z => complexLpToRealSum (f z))
    (mul_nonneg (Real.sqrt_nonneg 2) hL) hfR
  refine ⟨fun z => realSumToComplexLp (FR z), ?_, ?_⟩
  · intro s hs
    dsimp only
    rw [hFR_eq s hs]
    ext i
    change ((f s i).re : ℂ) + ((f s i).im : ℂ) * Complex.I = f s i
    exact Complex.re_add_im (f s i)
  · intro z z'
    have h1 := le_trans (hdist_toComp (FR z) (FR z')) (hFR_lip z z')
    have hconst : 9 * Real.sqrt 2 * (Real.sqrt 2 * L) = 18 * L := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc 9 * Real.sqrt 2 * (Real.sqrt 2 * L) = 9 * (Real.sqrt 2 * Real.sqrt 2) * L := by ring
        _ = 18 * L := by rw [hsq]; ring
    linarith [show 9 * Real.sqrt 2 * (Real.sqrt 2 * L) * dist z z' = 18 * L * dist z z' by rw [hconst]]

/-- **HEADLINE THEOREM 3 (TWO-SCALE FINITE-TO-FINITE EXTENSION INTO CONTINUOUS `L₁(Ω, μ; ℝ)`)**:
    For ANY real inner product space `H` and ANY measure space `(Ω, μ)`, every `L`-Lipschitz map
    from a finite anchor set `u : Fin m → H` into `MeasureTheory.Lp ℝ 1 μ` extends to ANY finite
    set `v : Fin k → H` with explicit squared constants `162 L²` (anchor-to-new) and `81 L²` (new-to-new)! -/
theorem ball_extension_hilbert_to_Lp1_real_finite {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (μ : Measure Ω)
    {k m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → H) (v : Fin k → H) (f : Fin m → MeasureTheory.Lp ℝ 1 μ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (u a) (u b))
    {η : ℝ} (hη : 0 < η) :
    ∃ y : Fin k → MeasureTheory.Lp ℝ 1 μ,
      (∀ r a, dist (y r) (f a) ^ 2 ≤ 162 * L ^ 2 * dist (v r) (u a) ^ 2 + η) ∧
      (∀ r s, dist (y r) (y s) ^ 2 ≤ 81 * L ^ 2 * dist (v r) (v s) ^ 2 + η) :=
  finite_hilbert_cutDecomp_extension hm u v f hL hf hη

/-- **HEADLINE THEOREM 4 (CONTINUOUS REAL `L₁(Ω, μ; ℝ)` METRIC MARKOV COTYPE 2, `C² = 1944`)**. -/
theorem main_Lp1_real_markov_cotype_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℝ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℝ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      1944 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  Lp1_real_markov_cotype_two μ hn ht hStoch hStat x

/-- **HEADLINE THEOREM 5 (CONTINUOUS COMPLEX `L₁(Ω, μ; ℂ)` METRIC MARKOV COTYPE 2, `C² = 3888`)**. -/
theorem main_Lp1_complex_markov_cotype_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hStoch : IsStochastic A) (hStat : IsStationary A π)
    (x : Fin n → MeasureTheory.Lp ℂ 1 μ) :
    ∃ y : Fin n → MeasureTheory.Lp ℂ 1 μ,
      ∑ i : Fin n, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, π i * A i j * dist (y i) (y j) ^ 2 ≤
      3888 * ∑ i : Fin n, ∑ j : Fin n,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 :=
  Lp1_complex_markov_cotype_two μ hn ht hStoch hStat x

end L1Extension.Main
