import OMAStatements.S_mo_480706

open Finset OMA.S_mo_480706

namespace MO480706Proof

private def ContList {V : Type} (adj : V → V → Prop) (dest : V)
    (k : ℕ) (u : V) (S : Finset V) : Type :=
  {l : List V // l.length = k ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧
    (u :: l).IsChain adj ∧ (u :: l).getLastD u = dest}

private lemma finite_contList {V : Type} [DecidableEq V] (adj : V → V → Prop) (dest : V)
    (k : ℕ) (u : V) (S : Finset V) : Finite (ContList adj dest k u S) := by
  have : Finite {l : List V // l.length = k ∧ ∀ x ∈ l, x ∈ S} := by
    let f : {l : List V // l.length = k ∧ ∀ x ∈ l, x ∈ S} → (Fin k → S) :=
      fun l i => ⟨l.1.get (i.cast l.2.1.symm), l.2.2 _ (List.get_mem _ _)⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply List.ext_get (a.2.1.trans b.2.1.symm)
      intro i ha hb
      have hi := congrFun hab ⟨i, a.2.1 ▸ ha⟩
      exact congrArg Subtype.val hi
    exact Finite.of_injective f hf
  let g : ContList adj dest k u S → {l : List V // l.length = k ∧ ∀ x ∈ l, x ∈ S} :=
    fun l => ⟨l.1, l.2.1, l.2.2.2.1⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg (fun x : {l : List V // l.length = k ∧ ∀ x ∈ l, x ∈ S} => x.1) h)
  exact Finite.of_injective g hg

private lemma getLastD_cons_cons {V : Type} (u v : V) (l : List V) :
    (u :: v :: l).getLastD u = (v :: l).getLastD v := by
  cases l with
  | nil => rfl
  | cons w tl => simp [List.getLastD]

private lemma card_contList {V : Type} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (dest : V) :
    ∀ (k : ℕ) (u : V) (S : Finset V),
      Nat.card (ContList adj dest k u S) = continuations adj dest k u S
  | 0, u, S => by
    unfold continuations
    by_cases h : u = dest
    · rw [if_pos h]
      let _ : Unique (ContList adj dest 0 u S) :=
        { default := ⟨[], rfl, List.nodup_nil, by simp, List.isChain_singleton u, by simp [h]⟩
          uniq := fun a => Subtype.ext (List.eq_nil_of_length_eq_zero a.2.1) }
      exact Nat.card_unique
    · rw [if_neg h]
      have : IsEmpty (ContList adj dest 0 u S) :=
        ⟨fun a => by
          have hnil : a.1 = [] := List.eq_nil_of_length_eq_zero a.2.1
          have hlast := a.2.2.2.2.2
          rw [hnil] at hlast
          exact h hlast⟩
      simp
  | k + 1, u, S => by
    unfold continuations
    let e : ContList adj dest (k + 1) u S ≃
        Σ v : {v : V // v ∈ S.filter (adj u)}, ContList adj dest k v.1 (S.erase v.1) :=
      { toFun := fun ⟨l, hl⟩ =>
          match l, hl with
          | [], ⟨hlen, _⟩ => absurd hlen (Nat.succ_ne_zero k).symm
          | v :: l', ⟨hlen, hnd, hmem, hch, hlast⟩ =>
            let hvS : v ∈ S := hmem v (by simp)
            let hadj : adj u v := (List.isChain_cons_cons.mp hch).1
            let hch' : (v :: l').IsChain adj := (List.isChain_cons_cons.mp hch).2
            let hnd' : v ∉ l' ∧ l'.Nodup := List.nodup_cons.mp hnd
            ⟨⟨v, Finset.mem_filter.mpr ⟨hvS, hadj⟩⟩,
              ⟨l', Nat.succ.inj hlen, hnd'.2,
                fun x hx => Finset.mem_erase.mpr
                  ⟨fun hxv => hnd'.1 (by change x = v at hxv; rwa [← hxv]), hmem x (by simp [hx])⟩,
                hch', by rwa [getLastD_cons_cons] at hlast⟩⟩
        invFun := fun p =>
          let hv := Finset.mem_filter.mp p.1.2
          let a := p.2
          ⟨p.1.1 :: a.1,
            by simp [a.2.1],
            List.nodup_cons.mpr ⟨fun hmem => (Finset.mem_erase.mp (a.2.2.2.1 _ hmem)).1 rfl, a.2.2.1⟩,
            fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hv.1
              · exact Finset.mem_of_mem_erase (a.2.2.2.1 x hx'),
            List.isChain_cons_cons.mpr ⟨hv.2, a.2.2.2.2.1⟩,
            by rw [getLastD_cons_cons]; exact a.2.2.2.2.2⟩
        left_inv := fun ⟨l, hl⟩ => by
          cases l with
          | nil => exact absurd hl.1 (Nat.succ_ne_zero k).symm
          | cons v l' =>
            rcases hl with ⟨hlen, hnd, hmem, hch, hlast⟩
            rfl
        right_inv := fun ⟨⟨v, hv⟩, ⟨l', hl'⟩⟩ => rfl }
    have : ∀ v : {v : V // v ∈ S.filter (adj u)}, Finite (ContList adj dest k v.1 (S.erase v.1)) :=
      fun v => finite_contList adj dest k v.1 (S.erase v.1)
    rw [Nat.card_congr e, Nat.card_sigma]
    have hsum : ∑ v : {v : V // v ∈ S.filter (adj u)},
        Nat.card (ContList adj dest k v.1 (S.erase v.1)) =
        ∑ v ∈ S.filter (adj u), Nat.card (ContList adj dest k v (S.erase v)) := by
      exact Finset.sum_coe_sort (S.filter (adj u))
        (fun v => Nat.card (ContList adj dest k v (S.erase v)))
    rw [hsum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact card_contList adj dest k v (S.erase v)

end MO480706Proof

theorem OMA.solution : type_of% @OMA.S_mo_480706.main := by
  intro n _hodd
  let _ : DecidableRel (@latticeAdj (n + 1)) := fun u v => inferInstanceAs (Decidable (_ = 1))
  let e : CornerPaths n ≃
      MO480706Proof.ContList (@latticeAdj (n + 1)) (Fin.last n, Fin.last n)
        ((n + 1) ^ 2 - 1) (0, 0) (univ.erase (0, 0)) :=
    { toFun := fun a =>
        let hnd := List.nodup_cons.mp a.2.2.1
        ⟨a.1, a.2.1, hnd.2,
          fun x hx => Finset.mem_erase.mpr ⟨fun h0 => hnd.1 (h0 ▸ hx), Finset.mem_univ x⟩,
          a.2.2.2.1, a.2.2.2.2⟩
      invFun := fun a =>
        ⟨a.1, a.2.1,
          List.nodup_cons.mpr ⟨fun h0 => (Finset.mem_erase.mp (a.2.2.2.1 _ h0)).1 rfl, a.2.2.1⟩,
          a.2.2.2.2.1, a.2.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact MO480706Proof.card_contList (@latticeAdj (n + 1)) (Fin.last n, Fin.last n)
    ((n + 1) ^ 2 - 1) (0, 0) (univ.erase (0, 0))
