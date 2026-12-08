import Mathlib

/-!
# SharpBallCotype.Cuts — Exact Finite Cut Representation & Contractive Reconstruction in `lp (fun _ : ι => ℝ) 1`

Formalizes and generalizes Section 2 (`lem:cuts`) + the expected-median identity (`eq:median`)
for `ℓ₁(ι, ℝ) = lp (fun _ : ι => ℝ) 1` over **ANY** index type `ι` (specializing to `ι = ℕ` for `ℓ₁(ℝ)`
and `ι = ℕ ⊕ ℕ` for `ℓ₁(ℂ)`!):
Given `n ≥ 1` and `x : Fin n → lp (fun _ : ι => ℝ) 1`:
1. Defines cut index type `CutSet n := { B : Finset (Fin n) // B.Nonempty ∧ B ≠ Finset.univ }`
   (finite, `Fintype (CutSet n)`!), base vector `v : lp (fun _ : ι => ℝ) 1`, cut vectors
   `b B : lp (fun _ : ι => ℝ) 1`, nonnegative weights `w B := ‖b B‖`, binary vectors
   `z i B := if i ∈ B.1 then 1 else 0`, and affine reconstruction `T u := v + ∑ B, u B • b B`.
2. **Exact Reconstruction (`cut_reconstruct`)**: `T (z i) = x i` for all `i : Fin n`.
3. **Exact Cut-Distance & Hilbert-Square Identity (`cut_distance_l1`, `cut_distance_H2`)**:
   `‖x i - x j‖ = ∑ B, w B * |z i B - z j B| = ∑ B, w B * (z i B - z j B)²`.
4. **Contraction (`cut_contraction`)**: `‖T u - T u'‖ ≤ ∑ B, w B * |u B - u' B|`.
5. **Expected-Median Identity (`cut_expected_median`)**:
   For any probability vector `G : Fin n → ℝ` (`0 ≤ G j`, `∑ j, G j = 1`), letting `h B = ∑ j, G j * z j B`,
   `T (fun B => 3 * (h B)^2 - 2 * (h B)^3) k = ∑ j₁, ∑ j₂, ∑ j₃, G j₁ * G j₂ * G j₃ * med3 (x j₁ k) (x j₂ k) (x j₃ k)`!
-/

namespace SharpBallCotype.Cuts

open scoped BigOperators
open Finset

/-- Ambient real `ℓ₁(ι)` space over an arbitrary index type `ι`. -/
abbrev L1Space (ι : Type*) : Type _ := ↥(lp (fun _ : ι => ℝ) 1)

/-- Finite index set of nonempty proper cuts `B ⊂ Fin n`. -/
abbrev CutSet (n : ℕ) : Type := { B : Finset (Fin n) // B.Nonempty ∧ B ≠ Finset.univ }

/-- Coordinatewise median of three real numbers: `max (min a b) (min (max a b) c)`. -/
def med3 (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

lemma med3_ge_iff (a b c θ : ℝ) :
    θ ≤ med3 a b c ↔ (θ ≤ a ∧ θ ≤ b) ∨ (θ ≤ a ∧ θ ≤ c) ∨ (θ ≤ b ∧ θ ≤ c) := by
  dsimp [med3]
  simp only [le_max_iff, le_min_iff]
  tauto

section ScalarCutDecomp

/-- Core 1D scalar cut identity for ANY `f : Fin n → ℝ` (`1 ≤ n`):
    for every `B : CutSet n`, let `gap B := max 0 (B.1.inf' B.2.1 f - (Finset.univ \ B.1).sup' _ f)`.
    Then:
    1. `v + ∑ B : CutSet n, (if i ∈ B.1 then 1 else 0) * gap B = f i`
    2. `|f i - f j| = ∑ B : CutSet n, |(if i ∈ B.1 then 1 else 0) - (if j ∈ B.1 then 1 else 0)| * gap B`
    3. `v + ∑ B : CutSet n, (if (i₁ ∈ B.1 ∧ i₂ ∈ B.1) ∨ (i₁ ∈ B.1 ∧ i₃ ∈ B.1) ∨ (i₂ ∈ B.1 ∧ i₃ ∈ B.1) then 1 else 0) * gap B = med3 (f i₁) (f i₂) (f i₃)`. -/
noncomputable def cutGap {n : ℕ} (f : Fin n → ℝ) (B : CutSet n) : ℝ :=
  have hCompNe : (Finset.univ \ B.1).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact B.2.2 (Finset.Subset.antisymm (Finset.subset_univ B.1) h)
  max 0 (B.1.inf' B.2.1 f - (Finset.univ \ B.1).sup' hCompNe f)

lemma cutGap_nonneg {n : ℕ} (f : Fin n → ℝ) (B : CutSet n) : 0 ≤ cutGap f B :=
  le_max_left 0 _

lemma cutGap_le_sum_abs {n : ℕ} (f : Fin n → ℝ) (B : CutSet n) :
    cutGap f B ≤ ∑ i : Fin n, |f i| := by
  dsimp [cutGap]
  refine max_le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ?_
  obtain ⟨a, haB⟩ := B.2.1
  have hCompNe : (Finset.univ \ B.1).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact B.2.2 (Finset.Subset.antisymm (Finset.subset_univ B.1) h)
  have ⟨c, hcC⟩ := hCompNe
  have hcNotB : c ∉ B.1 := (Finset.mem_sdiff.mp hcC).2
  have hac : a ≠ c := fun h => hcNotB (h ▸ haB)
  have hinf : B.1.inf' B.2.1 f ≤ f a := Finset.inf'_le f haB
  have hsup : f c ≤ (Finset.univ \ B.1).sup' hCompNe f := Finset.le_sup' f hcC
  have hpair : |f a| + |f c| ≤ ∑ i : Fin n, |f i| := by
    have hsub : ({a, c} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |f i|) hsub (fun _ _ _ => abs_nonneg _)
    rwa [Finset.sum_pair hac] at hsum
  have ha_le : f a ≤ |f a| := le_abs_self (f a)
  have hc_le : -f c ≤ |f c| := neg_le_abs (f c)
  linarith

/-- Sorting permutation `σ : Fin n ≃ Fin n` making `f ∘ σ` monotone (`Tuple.sort f`). -/
private lemma exists_sort_equiv {n : ℕ} (f : Fin n → ℝ) :
    ∃ σ : Fin n ≃ Fin n, Monotone (f ∘ σ) :=
  ⟨Tuple.sort f, Tuple.monotone_sort f⟩

/-- For any sorted permutation `σ`, a cut `B : CutSet n` has `cutGap f B > 0` ONLY IF `B` is one
    of the `n - 1` upper-suffix cuts `upperCut σ r = { σ j | r + 1 ≤ j }` (`r : Fin (n - 1)`),
    and on `upperCut σ r`, `cutGap f (upperCut σ r) = f (σ (r + 1)) - f (σ r)`. -/
private lemma scalar_cut_identities {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    let v : ℝ := (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) f
    (∀ i : Fin n, v + ∑ B : CutSet n, (if i ∈ B.1 then (1 : ℝ) else 0) * cutGap f B = f i) ∧
    (∀ i j : Fin n,
      |f i - f j| = ∑ B : CutSet n, |(if i ∈ B.1 then (1 : ℝ) else 0) - (if j ∈ B.1 then (1 : ℝ) else 0)| * cutGap f B) ∧
    (∀ i₁ i₂ i₃ : Fin n,
      v + ∑ B : CutSet n,
        (if (i₁ ∈ B.1 ∧ i₂ ∈ B.1) ∨ (i₁ ∈ B.1 ∧ i₃ ∈ B.1) ∨ (i₂ ∈ B.1 ∧ i₃ ∈ B.1) then (1 : ℝ) else 0) * cutGap f B =
        med3 (f i₁) (f i₂) (f i₃)) := by
  intro v
  obtain ⟨σ, hσ⟩ := exists_sort_equiv f
  have hv_eq : v = f (σ ⟨0, hn⟩) := by
    apply le_antisymm
    · exact Finset.inf'_le f (Finset.mem_univ (σ ⟨0, hn⟩))
    · refine Finset.le_inf' _ _ ?_
      intro i _
      have h0 : (⟨0, hn⟩ : Fin n) ≤ σ.symm i := Nat.zero_le _
      simpa using hσ h0
  -- Define the `n - 1` suffix cuts `S r = { σ j | r + 1 ≤ j.val }`
  let Sset : Fin (n - 1) → Finset (Fin n) := fun r =>
    (Finset.univ.filter (fun j : Fin n => r.val + 1 ≤ j.val)).image σ
  have hS_ne : ∀ r : Fin (n - 1), (Sset r).Nonempty := by
    intro r
    refine ⟨σ ⟨r.val + 1, by omega⟩, Finset.mem_image.mpr ⟨⟨r.val + 1, by omega⟩, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩
  have hS_ne_univ : ∀ r : Fin (n - 1), Sset r ≠ Finset.univ := by
    intro r hEq
    have h0 : σ ⟨0, hn⟩ ∈ Sset r := hEq ▸ Finset.mem_univ _
    rcases Finset.mem_image.mp h0 with ⟨j, hj, hσj⟩
    have hj0 : j = ⟨0, hn⟩ := σ.injective hσj
    have hge : r.val + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [hj0] at hge; dsimp at hge; omega
  let S : Fin (n - 1) → CutSet n := fun r => ⟨Sset r, hS_ne r, hS_ne_univ r⟩
  have hS_inj : Function.Injective S := by
    intro r₁ r₂ hEq
    have hset : Sset r₁ = Sset r₂ := congrArg Subtype.val hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hmem : σ ⟨r₁.val + 1, by omega⟩ ∈ Sset r₁ :=
        Finset.mem_image.mpr ⟨⟨r₁.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩, rfl⟩
      rw [hset] at hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hσj⟩
      have hjeq := congrArg Fin.val (σ.injective hσj)
      have hge := (Finset.mem_filter.mp hj).2
      dsimp at hjeq; omega
    · have hmem : σ ⟨r₂.val + 1, by omega⟩ ∈ Sset r₂ :=
        Finset.mem_image.mpr ⟨⟨r₂.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩, rfl⟩
      rw [← hset] at hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hσj⟩
      have hjeq := congrArg Fin.val (σ.injective hσj)
      have hge := (Finset.mem_filter.mp hj).2
      dsimp at hjeq; omega
  -- Exact value of `cutGap f (S r) = f (σ (r + 1)) - f (σ r)`
  have hgap_S : ∀ r : Fin (n - 1),
      cutGap f (S r) = f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩) := by
    intro r
    have hCompNe : (Finset.univ \ Sset r).Nonempty := by
      refine ⟨σ ⟨r.val, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hσj⟩
      have hjeq := congrArg Fin.val (σ.injective hσj)
      have hge := (Finset.mem_filter.mp hj).2
      dsimp at hjeq; omega
    have hmem_inf : σ ⟨r.val + 1, by omega⟩ ∈ Sset r :=
      Finset.mem_image.mpr ⟨⟨r.val + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩, rfl⟩
    have hinf : (Sset r).inf' (hS_ne r) f = f (σ ⟨r.val + 1, by omega⟩) := by
      apply le_antisymm
      · exact Finset.inf'_le f hmem_inf
      · refine Finset.le_inf' (hS_ne r) f ?_
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact hσ (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2)
    have hmem_sup : σ ⟨r.val, by omega⟩ ∈ Finset.univ \ Sset r := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hσj⟩
      have hjeq := congrArg Fin.val (σ.injective hσj)
      have hge := (Finset.mem_filter.mp hj).2
      dsimp at hjeq; omega
    have hsup : (Finset.univ \ Sset r).sup' hCompNe f = f (σ ⟨r.val, by omega⟩) := by
      apply le_antisymm
      · refine Finset.sup'_le hCompNe f ?_
        intro x hx
        have hxnot : x ∉ Sset r := (Finset.mem_sdiff.mp hx).2
        have hlt : (σ.symm x).val ≤ r.val := by
          by_contra hgt
          apply hxnot
          exact Finset.mem_image.mpr ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by simp⟩
        have hle : σ.symm x ≤ ⟨r.val, by omega⟩ := Fin.mk_le_mk.mpr hlt
        simpa using hσ hle
      · exact Finset.le_sup' f hmem_sup
    rw [cutGap]
    change max 0 ((Sset r).inf' (hS_ne r) f - (Finset.univ \ Sset r).sup' hCompNe f) = _
    rw [hinf, hsup]
    have hmono : f (σ ⟨r.val, by omega⟩) ≤ f (σ ⟨r.val + 1, by omega⟩) :=
      hσ (Fin.mk_le_mk.mpr (by omega))
    exact max_eq_right (sub_nonneg.mpr hmono)
  -- Any cut `B` NOT in `range S` has `cutGap f B = 0`!
  have hgap_zero : ∀ B : CutSet n, B ∉ Finset.univ.image S → cutGap f B = 0 := by
    intro B hnot
    dsimp [cutGap]
    refine max_eq_left ?_
    have hCompNe : (Finset.univ \ B.1).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact B.2.2 (Finset.Subset.antisymm (Finset.subset_univ B.1) h)
    -- Find `a ∈ B.1` and `c ∉ B.1` with `σ.symm a < σ.symm c` (otherwise `B.1 = Sset r`!)
    have hex : ∃ a ∈ B.1, ∃ c ∈ Finset.univ \ B.1, σ.symm a < σ.symm c := by
      by_contra hall
      push Not at hall
      let preB : Finset (Fin n) := B.1.image σ.symm
      have hpreB_ne : preB.Nonempty := B.2.1.image σ.symm
      let m0 : Fin n := preB.min' hpreB_ne
      have hm0_mem : σ m0 ∈ B.1 := by
        rcases Finset.mem_image.mp (Finset.min'_mem preB hpreB_ne) with ⟨a, haB, hsym⟩
        dsimp [m0]; rw [← hsym]; simpa using haB
      have hm0_pos : 0 < m0.val := by
        by_contra h0
        have hm0_eq : m0 = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
        have ⟨c, hcC⟩ := hCompNe
        have hc_ge : σ.symm (σ m0) ≤ σ.symm c := by rw [Equiv.symm_apply_apply, hm0_eq]; exact Nat.zero_le _
        have hc_le : σ.symm c ≤ σ.symm (σ m0) := hall (σ m0) hm0_mem c hcC
        have hEq : c = σ m0 := σ.symm.injective (le_antisymm hc_le hc_ge)
        exact (Finset.mem_sdiff.mp hcC).2 (hEq ▸ hm0_mem)
      let r : Fin (n - 1) := ⟨m0.val - 1, by omega⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Subtype.ext ?_⟩
      ext x
      simp only [S, Sset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, r]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_contra hxnot
        have hle := hall (σ m0) hm0_mem (σ j) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hle
        have hval : j.val ≤ m0.val := hle
        have hj_eq : j = m0 := Fin.ext (by omega)
        exact hxnot (hj_eq ▸ hm0_mem)
      · intro hxB
        refine ⟨σ.symm x, ?_, by simp⟩
        have hge : m0 ≤ σ.symm x := Finset.min'_le preB (σ.symm x) (Finset.mem_image.mpr ⟨x, hxB, rfl⟩)
        have : m0.val ≤ (σ.symm x).val := hge
        omega
    obtain ⟨a, haB, c, hcC, hlt⟩ := hex
    have hinf : B.1.inf' B.2.1 f ≤ f a := Finset.inf'_le f haB
    have hsup : f c ≤ (Finset.univ \ B.1).sup' hCompNe f := Finset.le_sup' f hcC
    have hfa_le : f a ≤ f c := by
      have := hσ (le_of_lt hlt)
      simpa using this
    linarith
  -- Helper: reduce ANY sum `∑ B : CutSet n, g B * cutGap f B` to `∑ r : Fin (n - 1), g (S r) * (f (σ (r+1)) - f (σ r))`!
  have hsum_red : ∀ g : CutSet n → ℝ,
      ∑ B : CutSet n, g B * cutGap f B =
        ∑ r : Fin (n - 1), g (S r) * (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) := by
    intro g
    have hsub : ∑ B : CutSet n, g B * cutGap f B = ∑ B ∈ Finset.univ.image S, g B * cutGap f B := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro B _ hnot
      rw [hgap_zero B hnot, mul_zero]
    rw [hsub, Finset.sum_image (fun r₁ _ r₂ _ h => hS_inj h)]
    refine Finset.sum_congr rfl (fun r _ => by rw [hgap_S r])
  -- Helper: telescoping sum over `r : Fin (n - 1)` for `r.val + 1 ≤ k`
  have htelesc : ∀ k : Fin n,
      f (σ ⟨0, hn⟩) +
        ∑ r : Fin (n - 1), (if r.val + 1 ≤ k.val then (1 : ℝ) else 0) *
          (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) = f (σ k) := by
    intro k
    have hAux : ∀ m : ℕ, ∀ hm : m < n,
        f (σ ⟨0, hn⟩) +
          ∑ r : Fin (n - 1), (if r.val + 1 ≤ m then (1 : ℝ) else 0) *
            (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) = f (σ ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hz : ∀ r : Fin (n - 1), ¬ r.val + 1 ≤ 0 := fun r => by omega
        simp [hz]
      | succ m ih =>
        intro hm
        have hm' : m < n := by omega
        let rm : Fin (n - 1) := ⟨m, by omega⟩
        have hstep : ∑ r : Fin (n - 1), (if r.val + 1 ≤ m + 1 then (1 : ℝ) else 0) *
              (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) -
            ∑ r : Fin (n - 1), (if r.val + 1 ≤ m then (1 : ℝ) else 0) *
              (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) =
            f (σ ⟨m + 1, hm⟩) - f (σ ⟨m, hm'⟩) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single rm]
          · simp [rm]
          · intro r _ hne
            have hne_val : r.val ≠ m := fun h => hne (Fin.ext h)
            by_cases hle : r.val + 1 ≤ m
            · have hle' : r.val + 1 ≤ m + 1 := by omega
              simp [hle, hle']
            · have hle' : ¬ r.val + 1 ≤ m + 1 := by omega
              simp [hle, hle']
          · intro hnot; exact absurd (Finset.mem_univ rm) hnot
        have := ih hm'
        linarith
    exact hAux k.val k.isLt
  have hmem_S : ∀ (i : Fin n) (r : Fin (n - 1)), (i ∈ (S r).1) ↔ r.val + 1 ≤ (σ.symm i).val := by
    intro i r
    simp only [S, Sset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; simpa using hj
    · intro hle; exact ⟨σ.symm i, hle, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Exact reconstruction
    intro i
    rw [hv_eq, hsum_red]
    have hcongr : ∑ r : Fin (n - 1), (if i ∈ (S r).1 then (1 : ℝ) else 0) *
        (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) =
        ∑ r : Fin (n - 1), (if r.val + 1 ≤ (σ.symm i).val then (1 : ℝ) else 0) *
          (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) :=
      Finset.sum_congr rfl (fun r _ => by simp [hmem_S])
    rw [hcongr, htelesc (σ.symm i), Equiv.apply_symm_apply]
  · -- (2) Exact distance identity `|f i - f j| = ∑ |z_i - z_j| * gap`
    intro i j
    rw [hsum_red]
    have hdiff : ∀ a b : Fin n, (σ.symm b).val ≤ (σ.symm a).val →
        f a - f b = ∑ r : Fin (n - 1),
          |(if a ∈ (S r).1 then (1 : ℝ) else 0) - (if b ∈ (S r).1 then (1 : ℝ) else 0)| *
            (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) := by
      intro a b hba
      have h1 := htelesc (σ.symm a)
      have h2 := htelesc (σ.symm b)
      rw [Equiv.apply_symm_apply] at h1 h2
      have hsub : f a - f b = ∑ r : Fin (n - 1),
          ((if r.val + 1 ≤ (σ.symm a).val then (1 : ℝ) else 0) -
           (if r.val + 1 ≤ (σ.symm b).val then (1 : ℝ) else 0)) *
          (f (σ ⟨r.val + 1, by omega⟩) - f (σ ⟨r.val, by omega⟩)) := by
        rw [← h1, ← h2]
        have : ∀ g₁ g₂ : Fin (n - 1) → ℝ,
            (f (σ ⟨0, hn⟩) + ∑ r, g₁ r) - (f (σ ⟨0, hn⟩) + ∑ r, g₂ r) = ∑ r, (g₁ r - g₂ r) := by
          intro g₁ g₂; rw [Finset.sum_sub_distrib]; ring
        rw [this]
        refine Finset.sum_congr rfl (fun r _ => by ring)
      rw [hsub]
      refine Finset.sum_congr rfl ?_
      intro r _
      simp only [hmem_S]
      congr 1
      by_cases ha : r.val + 1 ≤ (σ.symm a).val <;> by_cases hb : r.val + 1 ≤ (σ.symm b).val
      · simp [ha, hb]
      · simp [ha, hb]
      · omega
      · simp [ha, hb]
    rcases le_total (σ.symm j).val (σ.symm i).val with hji | hij
    · have hle : f j ≤ f i := by simpa using hσ (Fin.le_def.mpr hji)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hdiff i j hji
    · have hle : f i ≤ f j := by simpa using hσ (Fin.le_def.mpr hij)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have := hdiff j i hij
      rw [this]
      refine Finset.sum_congr rfl (fun r _ => by rw [abs_sub_comm])
  · -- (3) Exact 3-point median identity!
    intro i₁ i₂ i₃
    let k₁ := σ.symm i₁
    let k₂ := σ.symm i₂
    let k₃ := σ.symm i₃
    let kMed : Fin n := max (min k₁ k₂) (min (max k₁ k₂) k₃)
    have hmed_val : f (σ kMed) = med3 (f i₁) (f i₂) (f i₃) := by
      have hf1 : (f ∘ σ) k₁ = f i₁ := by simp [k₁]
      have hf2 : (f ∘ σ) k₂ = f i₂ := by simp [k₂]
      have hf3 : (f ∘ σ) k₃ = f i₃ := by simp [k₃]
      change (f ∘ σ) (max (min k₁ k₂) (min (max k₁ k₂) k₃)) =
        max (min (f i₁) (f i₂)) (min (max (f i₁) (f i₂)) (f i₃))
      simp only [hσ.map_max, hσ.map_min, hf1, hf2, hf3]
    rw [hv_eq, hsum_red, ← hmed_val, ← htelesc kMed]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro r _
    congr 1
    have hiff : ((i₁ ∈ (S r).1 ∧ i₂ ∈ (S r).1) ∨ (i₁ ∈ (S r).1 ∧ i₃ ∈ (S r).1) ∨ (i₂ ∈ (S r).1 ∧ i₃ ∈ (S r).1)) ↔
        r.val + 1 ≤ kMed.val := by
      simp only [hmem_S]
      change ((r.val + 1 ≤ k₁.val ∧ r.val + 1 ≤ k₂.val) ∨
              (r.val + 1 ≤ k₁.val ∧ r.val + 1 ≤ k₃.val) ∨
              (r.val + 1 ≤ k₂.val ∧ r.val + 1 ≤ k₃.val)) ↔ r.val + 1 ≤ kMed.val
      have hkMed : kMed.val = max (min k₁.val k₂.val) (min (max k₁.val k₂.val) k₃.val) := rfl
      rw [hkMed]
      simp only [le_max_iff, le_min_iff]
      tauto
    simp [hiff]

end ScalarCutDecomp

section L1Cuts

variable {ι : Type*} {n : ℕ}

/-- Coordinatewise `ℓ₁` membership from domination by a finite sum of `ℓ₁` vectors. -/
private lemma memℓp_one_of_abs_le_sum (x : Fin n → L1Space ι) (g : ι → ℝ)
    (hdom : ∀ k : ι, |g k| ≤ ∑ i : Fin n, |x i k|) :
    Memℓp g 1 := by
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff h1pos]
  have hsum_each : ∀ i : Fin n, Summable (fun k : ι => ‖x i k‖ ^ (1 : ℝ)) :=
    fun i => (memℓp_gen_iff h1pos).mp (x i).2
  have hsum_tot : Summable (fun k : ι => ∑ i : Fin n, |x i k|) := by
    have := summable_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hsum_each i)
    simpa [Real.rpow_one, Real.norm_eq_abs] using this
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hsum_tot
  intro k
  simpa [Real.rpow_one, Real.norm_eq_abs] using hdom k

/-- Base vector `v k = min_i (x i k)` in `L1Space ι`. -/
noncomputable def cutBase (hn : 1 ≤ n) (x : Fin n → L1Space ι) : L1Space ι :=
  ⟨fun k => (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i => x i k),
   memℓp_one_of_abs_le_sum x _ (fun k => by
     have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
     obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' hne (fun i => x i k)
     rw [hi0]
     exact Finset.single_le_sum (f := fun i => |x i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i0))⟩

/-- Cut vector `b_B ∈ L1Space ι` (`b_B k = cutGap (fun i => x i k) B`). -/
noncomputable def cutVec (x : Fin n → L1Space ι) (B : CutSet n) : L1Space ι :=
  ⟨fun k => cutGap (fun i => x i k) B,
   memℓp_one_of_abs_le_sum x _ (fun k => by
     rw [abs_of_nonneg (cutGap_nonneg _ B)]
     exact cutGap_le_sum_abs (fun i => x i k) B)⟩

/-- Positive/nonnegative cut weight `w B = ‖cutVec x B‖`. -/
noncomputable def cutWeight (x : Fin n → L1Space ι) (B : CutSet n) : ℝ := ‖cutVec x B‖

/-- Binary indicator vector `z i B = 1_{i ∈ B}`. -/
def cutInd (i : Fin n) (B : CutSet n) : ℝ := if i ∈ B.1 then 1 else 0

/-- Affine reconstruction map `T u = cutBase + ∑ B, u B • cutVec x B`. -/
noncomputable def cutRecon (hn : 1 ≤ n) (x : Fin n → L1Space ι) (u : CutSet n → ℝ) : L1Space ι :=
  cutBase hn x + ∑ B : CutSet n, u B • cutVec x B

lemma cutWeight_nonneg (x : Fin n → L1Space ι) (B : CutSet n) : 0 ≤ cutWeight x B := norm_nonneg _

lemma cutInd_binary (i : Fin n) (B : CutSet n) : cutInd i B = 0 ∨ cutInd i B = 1 := by
  dsimp [cutInd]; split_ifs <;> simp

lemma l1_norm_eq_tsum_abs (f : L1Space ι) : ‖f‖ = ∑' k : ι, |f k| := by
  have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h1pos f
  simpa [Real.rpow_one, Real.norm_eq_abs] using h

lemma l1_sum_apply {α : Type*} (s : Finset α) (f : α → L1Space ι) (k : ι) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

/-- **Lemma 2.1 (1): Exact Reconstruction `T (z i) = x i`**. -/
theorem cut_reconstruct (hn : 1 ≤ n) (x : Fin n → L1Space ι) (i : Fin n) :
    cutRecon hn x (cutInd i) = x i := by
  ext k
  rw [cutRecon, lp.coeFn_add, Pi.add_apply, l1_sum_apply]
  have hterm : ∀ B : CutSet n, (cutInd i B • cutVec x B) k = (if i ∈ B.1 then (1 : ℝ) else 0) * cutGap (fun j => x j k) B := by
    intro B
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  simp_rw [hterm]
  exact (scalar_cut_identities hn (fun j => x j k)).1 i

/-- **Lemma 2.1 (2): Exact Cut-Distance & Hilbert-Square Identities**:
    `‖x i - x j‖ = ∑ B, w B * |z i B - z j B|` AND `‖x i - x j‖ = ∑ B, w B * (z i B - z j B)²`. -/
theorem cut_distance (hn : 1 ≤ n) (x : Fin n → L1Space ι) (i j : Fin n) :
    ‖x i - x j‖ = ∑ B : CutSet n, cutWeight x B * |cutInd i B - cutInd j B| ∧
    ‖x i - x j‖ = ∑ B : CutSet n, cutWeight x B * (cutInd i B - cutInd j B) ^ 2 := by
  have h1 : ‖x i - x j‖ = ∑ B : CutSet n, cutWeight x B * |cutInd i B - cutInd j B| := by
    rw [l1_norm_eq_tsum_abs]
    have hpt : ∀ k : ι, |(x i - x j) k| =
        ∑ B : CutSet n, |cutInd i B - cutInd j B| * cutGap (fun m => x m k) B := by
      intro k
      exact (scalar_cut_identities hn (fun m => x m k)).2.1 i j
    simp_rw [hpt]
    have hSumm : ∀ B : CutSet n, Summable (fun k : ι => |cutInd i B - cutInd j B| * cutGap (fun m => x m k) B) := by
      intro B
      have h1pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
      have hB : Summable (fun k : ι => cutGap (fun m => x m k) B) := by
        have h := (memℓp_gen_iff h1pos).mp (cutVec x B).2
        simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, cutVec,
          abs_of_nonneg (cutGap_nonneg _ B)] using h
      exact hB.mul_left _
    rw [Summable.tsum_finsetSum (fun B _ => hSumm B)]
    refine Finset.sum_congr rfl ?_
    intro B _
    rw [tsum_mul_left, cutWeight, l1_norm_eq_tsum_abs]
    have hEq : (fun k : ι => |(cutVec x B) k|) = (fun k : ι => cutGap (fun m => x m k) B) := by
      ext k; exact abs_of_nonneg (cutGap_nonneg _ B)
    rw [hEq, mul_comm]
  refine ⟨h1, ?_⟩
  rw [h1]
  refine Finset.sum_congr rfl ?_
  intro B _
  congr 1
  dsimp [cutInd]
  split_ifs <;> norm_num

/-- **Lemma 2.1 (3): Exact Weighted-`ℓ₁` Contractivity of `T`**:
    `‖T u - T u'‖ ≤ ∑ B, w B * |u B - u' B|`. -/
theorem cut_contraction (hn : 1 ≤ n) (x : Fin n → L1Space ι) (u u' : CutSet n → ℝ) :
    ‖cutRecon hn x u - cutRecon hn x u'‖ ≤ ∑ B : CutSet n, cutWeight x B * |u B - u' B| := by
  have hsub : cutRecon hn x u - cutRecon hn x u' = ∑ B : CutSet n, (u B - u' B) • cutVec x B := by
    dsimp [cutRecon]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun B _ => (sub_smul _ _ _).symm)
  rw [hsub]
  calc ‖∑ B : CutSet n, (u B - u' B) • cutVec x B‖
      ≤ ∑ B : CutSet n, ‖(u B - u' B) • cutVec x B‖ := norm_sum_le _ _
    _ = ∑ B : CutSet n, cutWeight x B * |u B - u' B| := by
        refine Finset.sum_congr rfl ?_
        intro B _
        rw [norm_smul, Real.norm_eq_abs, mul_comm, cutWeight]

/-- **Section 4.3 Expected-Median Identity (`eq:median`)**:
    For ANY probability distribution `G : Fin n → ℝ` (`0 ≤ G j`, `∑ j, G j = 1`), letting
    `h B = ∑ j, G j * cutInd j B` and `φ(r) = 3r² - 2r³`, each coordinate of `T(φ ∘ h)` equals
    the expected coordinatewise median of 3 independent draws from `G`! -/
theorem cut_expected_median (hn : 1 ≤ n) (x : Fin n → L1Space ι)
    (G : Fin n → ℝ) (hG_sum : ∑ j : Fin n, G j = 1) (k : ι) :
    let h : CutSet n → ℝ := fun B => ∑ j : Fin n, G j * cutInd j B
    cutRecon hn x (fun B => 3 * (h B) ^ 2 - 2 * (h B) ^ 3) k =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        G j₁ * G j₂ * G j₃ * med3 (x j₁ k) (x j₂ k) (x j₃ k) := by
  intro h
  have hLHS : cutRecon hn x (fun B => 3 * (h B) ^ 2 - 2 * (h B) ^ 3) k =
      (cutBase hn x) k + ∑ B : CutSet n, (3 * (h B) ^ 2 - 2 * (h B) ^ 3) * cutGap (fun j => x j k) B := by
    rw [cutRecon, lp.coeFn_add, Pi.add_apply, l1_sum_apply]
    congr 1
  rw [hLHS]
  -- Expand each `med3 (x j₁ k) (x j₂ k) (x j₃ k)` via `scalar_cut_identities.2.2`!
  have hmed_exp : ∀ j₁ j₂ j₃ : Fin n,
      med3 (x j₁ k) (x j₂ k) (x j₃ k) =
        (cutBase hn x) k + ∑ B : CutSet n,
          (if (j₁ ∈ B.1 ∧ j₂ ∈ B.1) ∨ (j₁ ∈ B.1 ∧ j₃ ∈ B.1) ∨ (j₂ ∈ B.1 ∧ j₃ ∈ B.1) then (1 : ℝ) else 0) *
          cutGap (fun j => x j k) B := by
    intro j₁ j₂ j₃
    exact ((scalar_cut_identities hn (fun j => x j k)).2.2 j₁ j₂ j₃).symm
  -- Identity: `∑_{j₁,j₂,j₃} G j₁ G j₂ G j₃ * 1_{at least 2 in B} = 3 (h B)² - 2 (h B)³`!
  have hprob_cubic : ∀ B : CutSet n,
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        G j₁ * G j₂ * G j₃ *
          (if (j₁ ∈ B.1 ∧ j₂ ∈ B.1) ∨ (j₁ ∈ B.1 ∧ j₃ ∈ B.1) ∨ (j₂ ∈ B.1 ∧ j₃ ∈ B.1) then (1 : ℝ) else 0) =
      3 * (h B) ^ 2 - 2 * (h B) ^ 3 := by
    intro B
    -- Exact indicator identity on `{0, 1}³`: `1_{a+b+c ≥ 2} = a*b + a*c + b*c - 2*a*b*c`!
    have hind : ∀ j₁ j₂ j₃ : Fin n,
        (if (j₁ ∈ B.1 ∧ j₂ ∈ B.1) ∨ (j₁ ∈ B.1 ∧ j₃ ∈ B.1) ∨ (j₂ ∈ B.1 ∧ j₃ ∈ B.1) then (1 : ℝ) else 0) =
        cutInd j₁ B * cutInd j₂ B + cutInd j₁ B * cutInd j₃ B + cutInd j₂ B * cutInd j₃ B -
          2 * (cutInd j₁ B * cutInd j₂ B * cutInd j₃ B) := by
      intro j₁ j₂ j₃
      dsimp [cutInd]
      by_cases h1 : j₁ ∈ B.1 <;> by_cases h2 : j₂ ∈ B.1 <;> by_cases h3 : j₃ ∈ B.1 <;> simp [h1, h2, h3] ; try norm_num
    simp_rw [hind]
    -- Factor each of the 4 triple sums cleanly!
    have hT : ∀ f₁ f₂ f₃ : Fin n → ℝ,
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, (G j₁ * f₁ j₁) * (G j₂ * f₂ j₂) * (G j₃ * f₃ j₃) =
          (∑ j₁, G j₁ * f₁ j₁) * (∑ j₂, G j₂ * f₂ j₂) * (∑ j₃, G j₃ * f₃ j₃) := by
      intro f₁ f₂ f₃
      calc ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, (G j₁ * f₁ j₁) * (G j₂ * f₂ j₂) * (G j₃ * f₃ j₃)
          = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ((G j₁ * f₁ j₁) * (G j₂ * f₂ j₂)) * (∑ j₃ : Fin n, G j₃ * f₃ j₃) := by
            simp_rw [← Finset.mul_sum]
        _ = (∑ j₁ : Fin n, ∑ j₂ : Fin n, (G j₁ * f₁ j₁) * (G j₂ * f₂ j₂)) * (∑ j₃ : Fin n, G j₃ * f₃ j₃) := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ j₁ : Fin n, (G j₁ * f₁ j₁) * (∑ j₂ : Fin n, G j₂ * f₂ j₂)) * (∑ j₃ : Fin n, G j₃ * f₃ j₃) := by
            simp_rw [← Finset.mul_sum]
        _ = (∑ j₁ : Fin n, G j₁ * f₁ j₁) * (∑ j₂ : Fin n, G j₂ * f₂ j₂) * (∑ j₃ : Fin n, G j₃ * f₃ j₃) := by
            simp_rw [← Finset.sum_mul]
    have hS1 : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₂ B) = (h B) ^ 2 := by
      have hrw : ∀ j₁ j₂ j₃ : Fin n, G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₂ B) =
          (G j₁ * cutInd j₁ B) * (G j₂ * cutInd j₂ B) * (G j₃ * 1) := fun _ _ _ => by ring
      simp_rw [hrw]
      rw [hT]
      simp [h, hG_sum, sq]
    have hS2 : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₃ B) = (h B) ^ 2 := by
      have hrw : ∀ j₁ j₂ j₃ : Fin n, G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₃ B) =
          (G j₁ * cutInd j₁ B) * (G j₂ * 1) * (G j₃ * cutInd j₃ B) := fun _ _ _ => by ring
      simp_rw [hrw]
      rw [hT]
      simp [h, hG_sum, sq]
    have hS3 : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, G j₁ * G j₂ * G j₃ * (cutInd j₂ B * cutInd j₃ B) = (h B) ^ 2 := by
      have hrw : ∀ j₁ j₂ j₃ : Fin n, G j₁ * G j₂ * G j₃ * (cutInd j₂ B * cutInd j₃ B) =
          (G j₁ * 1) * (G j₂ * cutInd j₂ B) * (G j₃ * cutInd j₃ B) := fun _ _ _ => by ring
      simp_rw [hrw]
      rw [hT]
      simp [h, hG_sum, sq]
    have hS4 : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₂ B * cutInd j₃ B) = (h B) ^ 3 := by
      have hrw : ∀ j₁ j₂ j₃ : Fin n, G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₂ B * cutInd j₃ B) =
          (G j₁ * cutInd j₁ B) * (G j₂ * cutInd j₂ B) * (G j₃ * cutInd j₃ B) := fun _ _ _ => by ring
      simp_rw [hrw]
      rw [hT]
      dsimp [h]; ring
    have hexpand : ∀ j₁ j₂ j₃ : Fin n,
        G j₁ * G j₂ * G j₃ *
          (cutInd j₁ B * cutInd j₂ B + cutInd j₁ B * cutInd j₃ B + cutInd j₂ B * cutInd j₃ B -
            2 * (cutInd j₁ B * cutInd j₂ B * cutInd j₃ B)) =
        G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₂ B) +
        G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₃ B) +
        G j₁ * G j₂ * G j₃ * (cutInd j₂ B * cutInd j₃ B) -
        2 * (G j₁ * G j₂ * G j₃ * (cutInd j₁ B * cutInd j₂ B * cutInd j₃ B)) := fun _ _ _ => by ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hS1, hS2, hS3, hS4]
    ring
  have hG3 : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, G j₁ * G j₂ * G j₃ = 1 := by
    calc ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, G j₁ * G j₂ * G j₃
        = ∑ j₁ : Fin n, ∑ j₂ : Fin n, G j₁ * G j₂ := by
          refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => ?_))
          rw [← Finset.mul_sum, hG_sum, mul_one]
      _ = ∑ j₁ : Fin n, G j₁ := by
          refine Finset.sum_congr rfl (fun j₁ _ => ?_)
          rw [← Finset.mul_sum, hG_sum, mul_one]
      _ = 1 := hG_sum
  simp_rw [hmed_exp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hG3, one_mul]
  congr 1
  -- Swap `∑_{j₁, j₂, j₃}` with `∑_{B : CutSet n}` cleanly
  refine Eq.symm ?_
  calc ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          G j₁ * G j₂ * G j₃ *
            ∑ B : CutSet n,
              (if (j₁ ∈ B.1 ∧ j₂ ∈ B.1) ∨ (j₁ ∈ B.1 ∧ j₃ ∈ B.1) ∨ (j₂ ∈ B.1 ∧ j₃ ∈ B.1) then (1 : ℝ) else 0) *
              cutGap (fun j => x j k) B
      = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ B : CutSet n, ∑ j₃ : Fin n,
          (G j₁ * G j₂ * G j₃ *
            (if (j₁ ∈ B.1 ∧ j₂ ∈ B.1) ∨ (j₁ ∈ B.1 ∧ j₃ ∈ B.1) ∨ (j₂ ∈ B.1 ∧ j₃ ∈ B.1) then (1 : ℝ) else 0)) *
            cutGap (fun j => x j k) B := by
        refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => ?_))
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun j₃ _ => by ring))
    _ = ∑ j₁ : Fin n, ∑ B : CutSet n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          (G j₁ * G j₂ * G j₃ *
            (if (j₁ ∈ B.1 ∧ j₂ ∈ B.1) ∨ (j₁ ∈ B.1 ∧ j₃ ∈ B.1) ∨ (j₂ ∈ B.1 ∧ j₃ ∈ B.1) then (1 : ℝ) else 0)) *
            cutGap (fun j => x j k) B := by
        refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_comm)
    _ = ∑ B : CutSet n, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          (G j₁ * G j₂ * G j₃ *
            (if (j₁ ∈ B.1 ∧ j₂ ∈ B.1) ∨ (j₁ ∈ B.1 ∧ j₃ ∈ B.1) ∨ (j₂ ∈ B.1 ∧ j₃ ∈ B.1) then (1 : ℝ) else 0)) *
            cutGap (fun j => x j k) B := Finset.sum_comm
    _ = ∑ B : CutSet n, (3 * (h B) ^ 2 - 2 * (h B) ^ 3) * cutGap (fun j => x j k) B := by
        refine Finset.sum_congr rfl (fun B _ => ?_)
        simp_rw [← Finset.sum_mul]
        rw [hprob_cubic B]

end L1Cuts

end SharpBallCotype.Cuts
