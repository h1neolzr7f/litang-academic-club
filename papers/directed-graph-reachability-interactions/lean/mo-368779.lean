import OMAStatements.S_mo_368779

-- Problem: Optimal Directed Graph with Maximum Number of Interactions
-- Upstream: formal-conjectures statements/mo-368779.lean:0 (declaration OMA.S_mo_368779.main)

namespace OMA.S_mo_368779.Proof

private lemma mem_sublists_map_toFinset {α : Type*} [DecidableEq α]
    {L : List α} (hL : ∀ x : α, x ∈ L) (S : Finset α) :
    S ∈ L.sublists.map List.toFinset := by
  rw [List.mem_map]
  refine ⟨L.filter (fun x => decide (x ∈ S)), List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext x
  simp [hL x]

private lemma reach_eq_true_iff {n : ℕ} (E : Edges n) (a b : Fin n) :
    reach E a b = true ↔ Path E a b := by
  rw [reach, List.all_eq_true]
  constructor
  · intro h
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun x => Path E a x
    have hS : S ∈ (List.finRange n).sublists.map List.toFinset :=
      mem_sublists_map_toFinset List.mem_finRange S
    have h1 := of_decide_eq_true (h S hS)
    have hb : b ∈ S := h1 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, Relation.ReflTransGen.refl⟩, by
      intro x y hx hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Relation.ReflTransGen.tail hx hxy⟩
    exact (Finset.mem_filter.mp hb).2
  · intro h S _
    rw [decide_eq_true_eq]
    rintro ⟨ha, hclosed⟩
    induction h with
    | refl => exact ha
    | tail _ hxy ih => exact hclosed _ _ ih hxy

private lemma reach_eq_false_iff {n : ℕ} (E : Edges n) (a b : Fin n) :
    reach E a b = false ↔ ¬ Path E a b := by
  rw [← reach_eq_true_iff]
  cases reach E a b <;> simp

private lemma mem_candidates_iff {n : ℕ} (A B : Finset (Fin n)) (N : ℕ) (E : Edges n) :
    E ∈ candidates A B N ↔ Feasible A B N E := by
  have hE : E ∈ ((List.finRange n).product (List.finRange n)).sublists.map List.toFinset :=
    mem_sublists_map_toFinset
      (fun ⟨a, b⟩ => List.mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩) E
  simp only [candidates, List.mem_filter, hE, true_and, decide_eq_true_eq, Feasible,
    reach_eq_true_iff, reach_eq_false_iff]

private lemma score_eq_interactions {n : ℕ} (E : Edges n) :
    score E = interactions E := by
  classical
  rw [score, interactions, Set.ncard_eq_toFinset_card']
  congr 1
  ext p
  simp [reach_eq_true_iff]

end OMA.S_mo_368779.Proof

theorem OMA.solution : type_of% @OMA.S_mo_368779.main := by
  intro n N A B _ _ _ _
  refine ⟨?_, ?_⟩
  · rw [OMA.S_mo_368779.best, List.argmax_eq_none]
    constructor
    · rintro h ⟨E, hE⟩
      have hmem : E ∈ OMA.S_mo_368779.candidates A B N :=
        (OMA.S_mo_368779.Proof.mem_candidates_iff A B N E).mpr hE
      simp [h] at hmem
    · intro h
      cases hcand : OMA.S_mo_368779.candidates A B N with
      | nil => rfl
      | cons E _ =>
        exact (h ⟨E, (OMA.S_mo_368779.Proof.mem_candidates_iff A B N E).mp (by simp [hcand])⟩).elim
  · intro E hE
    rw [OMA.S_mo_368779.best] at hE
    refine ⟨(OMA.S_mo_368779.Proof.mem_candidates_iff A B N E).mp (List.argmax_mem hE), ?_⟩
    intro F hF
    rw [← OMA.S_mo_368779.Proof.score_eq_interactions F,
        ← OMA.S_mo_368779.Proof.score_eq_interactions E]
    exact List.le_of_mem_argmax
      ((OMA.S_mo_368779.Proof.mem_candidates_iff A B N F).mpr hF) hE
