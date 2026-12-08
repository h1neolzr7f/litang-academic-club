import OMAStatements.S_mo_499696

namespace MO499696Disproof

open OMA.S_mo_499696

abbrev X : Type := Set.Icc (0 : ℝ) 1

private instance : CompactSpace X :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private instance : PreconnectedSpace X :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

private lemma retroCompact_open_eq_empty_or_univ {U : Set X}
    (hopen : IsOpen U) (hrc : RetroCompact U) : U = ∅ ∨ U = Set.univ := by
  have hcomp : IsCompact U := by
    simpa using hrc Set.univ isOpen_univ isCompact_univ
  exact isClopen_iff.mp ⟨hcomp.isClosed, hopen⟩

private lemma globallyConstructible_eq_empty_or_univ {C : Set X}
    (hC : GloballyConstructible C) : C = ∅ ∨ C = Set.univ := by
  rcases hC with ⟨n, U, V, hU, hV, rfl⟩
  by_cases h : ∃ i, U i ∩ (Set.univ \ V i) = Set.univ
  · right
    rcases h with ⟨i, hi⟩
    exact Set.eq_univ_of_subset (Set.subset_iUnion _ i) hi
  · left
    refine Set.iUnion_eq_empty.mpr fun i => ?_
    rcases retroCompact_open_eq_empty_or_univ (hU i).1 (hU i).2 with hUi | hUi
    · simp [hUi]
    · rcases retroCompact_open_eq_empty_or_univ (hV i).1 (hV i).2 with hVi | hVi
      · exfalso
        exact h ⟨i, by simp [hUi, hVi]⟩
      · simp [hVi]

private def C : Set X := {y | (0 : ℝ) < y.1}

private def W1 : Set X := {y | y.1 < (1 : ℝ)}

private lemma isOpen_C : IsOpen C :=
  isOpen_lt continuous_const continuous_subtype_val

private lemma isOpen_W1 : IsOpen W1 :=
  isOpen_lt continuous_subtype_val continuous_const

private lemma not_globallyConstructible_C : ¬ GloballyConstructible C := by
  intro hC
  rcases globallyConstructible_eq_empty_or_univ hC with h0 | h1
  · have hmem : (⟨1, by norm_num⟩ : X) ∈ C := by simp [C]
    rw [h0] at hmem
    exact hmem
  · have hmem : (⟨0, by norm_num⟩ : X) ∈ C := by
      rw [h1]
      trivial
    simp [C] at hmem

private def W1HomeoIco : W1 ≃ₜ Set.Ico (0 : ℝ) 1 where
  toFun y := ⟨y.1.1, y.1.2.1, y.2⟩
  invFun z := ⟨⟨z.1, z.2.1, le_of_lt z.2.2⟩, z.2.2⟩
  left_inv y := by ext; rfl
  right_inv z := by ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private instance : PreconnectedSpace W1 := by
  have : PreconnectedSpace (Set.Ico (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  refine ⟨?_⟩
  have h := (isPreconnected_univ : IsPreconnected (Set.univ : Set (Set.Ico (0 : ℝ) 1))).image
    W1HomeoIco.symm W1HomeoIco.symm.continuous.continuousOn
  simpa [W1HomeoIco.symm.surjective.range_eq] using h

private lemma compact_open_W1_eq_empty {A : Set W1}
    (hopen : IsOpen A) (hcomp : IsCompact A) : A = ∅ := by
  rcases isClopen_iff.mp ⟨hcomp.isClosed, hopen⟩ with rfl | rfl
  · rfl
  · exfalso
    have hW1_comp : IsCompact W1 := by
      have h := hcomp.image (continuous_subtype_val : Continuous (Subtype.val : W1 → X))
      simpa using h
    rcases isClopen_iff.mp ⟨hW1_comp.isClosed, isOpen_W1⟩ with h0 | h1
    · have hmem : (⟨0, by norm_num⟩ : X) ∈ W1 := by simp [W1]
      rw [h0] at hmem
      exact hmem
    · have hmem : (⟨1, by norm_num⟩ : X) ∈ W1 := by
        rw [h1]
        trivial
      simp [W1] at hmem

private lemma globallyConstructible_univ {Y : Type} [TopologicalSpace Y] :
    GloballyConstructible (Set.univ : Set Y) := by
  refine ⟨1, fun _ => Set.univ, fun _ => ∅, ?_, ?_, ?_⟩
  · intro _; exact ⟨isOpen_univ, fun U _ hU => by simpa using hU⟩
  · intro _; exact ⟨isOpen_empty, fun U _ _ => by simp⟩
  · ext x; simp

private lemma constructible_C : Constructible C := by
  intro x
  by_cases hx : (0 : ℝ) < x.1
  · refine ⟨C, isOpen_C, hx, ?_⟩
    have hpre : ((Subtype.val : C → X) ⁻¹' C) = Set.univ := by
      ext y; exact iff_true_intro y.2
    rw [hpre]
    exact globallyConstructible_univ
  · have hx1 : x.1 < (1 : ℝ) := by linarith [x.2.1]
    refine ⟨W1, isOpen_W1, hx1, ?_⟩
    set C' : Set W1 := (Subtype.val : W1 → X) ⁻¹' C
    have hC'_open : IsOpen C' := isOpen_C.preimage continuous_subtype_val
    have hC'_rc : RetroCompact C' := by
      intro A hAopen hAcomp
      rw [compact_open_W1_eq_empty hAopen hAcomp]
      simp
    refine ⟨1, fun _ => C', fun _ => ∅, ?_, ?_, ?_⟩
    · intro _; exact ⟨hC'_open, hC'_rc⟩
    · intro _; exact ⟨isOpen_empty, fun A _ _ => by simp⟩
    · ext y; simp

end MO499696Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro h
  have hiff := h MO499696Disproof.X inferInstance MO499696Disproof.C
  exact MO499696Disproof.not_globallyConstructible_C (hiff.mp MO499696Disproof.constructible_C)
