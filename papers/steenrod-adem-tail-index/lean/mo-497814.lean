import OMAStatements.S_mo_497814

open scoped BigOperators

namespace OMA.P_mo_497814

open OMA.S_mo_497814

/-! ### Section 1: Characteristic 2 and `ZMod 2` helpers -/

lemma zmod2_add_self {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (x : A) :
    x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  rwa [two_smul] at h

lemma zmod2_sub_eq_add {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (x y : A) :
    x - y = x + y := by
  have hy : -y = y := (eq_neg_of_add_eq_zero_left (zmod2_add_self y)).symm
  rw [sub_eq_add_neg, hy]

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma sum_symmDiff_zmod2 {α A : Type*} [DecidableEq α] [AddCommGroup A] [Module (ZMod 2) A]
    (s t : Finset α) (f : α → A) :
    (∑ x ∈ s, f x) + (∑ x ∈ t, f x) = ∑ x ∈ symmDiff s t, f x := by
  have hs : s = (s \ t) ∪ (s ∩ t) := by
    ext x; simp; tauto
  have ht : t = (t \ s) ∪ (s ∩ t) := by
    ext x; simp; tauto
  have hsd : Disjoint (s \ t) (s ∩ t) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have htd : Disjoint (t \ s) (s ∩ t) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hst : Disjoint (s \ t) (t \ s) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsym : symmDiff s t = (s \ t) ∪ (t \ s) := by
    ext x; simp [Finset.mem_symmDiff]
  conv_lhs => arg 1; rw [hs]
  conv_lhs => arg 2; rw [ht]
  rw [Finset.sum_union hsd, Finset.sum_union htd, hsym, Finset.sum_union hst]
  have hcancel : (∑ x ∈ s ∩ t, f x) + (∑ x ∈ s ∩ t, f x) = 0 := zmod2_add_self _
  calc
    (∑ x ∈ s \ t, f x + ∑ x ∈ s ∩ t, f x) + (∑ x ∈ t \ s, f x + ∑ x ∈ s ∩ t, f x)
        = (∑ x ∈ s \ t, f x + ∑ x ∈ t \ s, f x) +
            ((∑ x ∈ s ∩ t, f x) + (∑ x ∈ s ∩ t, f x)) := by abel
    _ = ∑ x ∈ s \ t, f x + ∑ x ∈ t \ s, f x := by rw [hcancel, add_zero]

/-! ### Section 2: Part A — Constructive Adem reduction preserving the tail-excess invariant -/

lemma sqWord_nil : sqWord [] = 1 := by
  simp [sqWord]

lemma sqWord_cons (a : ℕ) (I : List ℕ) : sqWord (a :: I) = Sq a * sqWord I := by
  simp [sqWord]

lemma sqWord_append (u v : List ℕ) : sqWord (u ++ v) = sqWord u * sqWord v := by
  simp [sqWord, List.map_append, List.prod_append]

lemma sq0_sub_one_mem_ademIdeal : Sq 0 - 1 ∈ ademIdeal := by
  apply TwoSidedIdeal.subset_span
  exact Set.mem_union_left _ (Set.mem_singleton _)

lemma ademRelation_mem_ademIdeal {a b : ℕ} (hab : a < 2 * b) :
    ademRelation a b ∈ ademIdeal := by
  apply TwoSidedIdeal.subset_span
  exact Set.mem_union_right _ ⟨a, b, hab, rfl⟩

lemma sum_mem_ademIdeal {α : Type*} (s : Finset α) (f : α → WordAlgebra)
    (hf : ∀ x ∈ s, f x ∈ ademIdeal) : (∑ x ∈ s, f x) ∈ ademIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ademIdeal.zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ademIdeal.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- Tail-excess condition: every entry is at least `M` plus the sum of all later entries. -/
def AllGood (M : ℕ) (w : List ℕ) : Prop :=
  ∀ r (hr : r < w.length), M + (w.drop (r + 1)).sum ≤ w[r]

/-- Almost-tail-excess condition: all entries except at most one bad index `p` satisfy the bound. -/
def AlmostGood (M : ℕ) (w : List ℕ) : Prop :=
  ∃ p, ∀ r (hr : r < w.length), r ≠ p → M + (w.drop (r + 1)).sum ≤ w[r]

/-- The invariant preserved by every Adem reduction step. -/
def GoodWord (M k : ℕ) (w : List ℕ) : Prop :=
  (∀ x ∈ w, 0 < x) ∧
    ((w.length = k ∧ AllGood M w) ∨ (w.length = k + 1 ∧ AlmostGood M w))

/-- Termination measure for Adem reduction: `∑ (r + 1) * w[r]`. -/
def weight : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + xs.sum + weight xs

lemma weight_append (u v : List ℕ) :
    weight (u ++ v) = weight u + u.length * v.sum + weight v := by
  induction u with
  | nil => simp [weight]
  | cons x xs ih =>
    simp only [List.cons_append, weight, List.sum_append, List.length_cons, ih]
    ring

lemma allGood_of_admissible :
    ∀ (I : List ℕ), I ≠ [] → Admissible I → AllGood (I.getLast?.getD 0) I
  | [], hne, _ => (hne rfl).elim
  | [m], _, _ => by
    intro r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp
  | a :: b :: rest, _, hadm => by
    have hchain := hadm.2
    rw [List.isChain_cons_cons] at hchain
    have hab : 2 * b ≤ a := hchain.1
    have hadm' : Admissible (b :: rest) :=
      ⟨fun x hx => hadm.1 x (List.mem_cons_of_mem a hx), hchain.2⟩
    have hlast : (a :: b :: rest).getLast?.getD 0 = (b :: rest).getLast?.getD 0 := by
      simp
    have ih := allGood_of_admissible (b :: rest) (by simp) hadm'
    rw [hlast]
    intro r hr
    cases r with
    | zero =>
      have hb := ih 0 (by simp)
      simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
        List.sum_cons] at hb ⊢
      omega
    | succ r' =>
      have h' := ih r' (by simpa using hr)
      simpa using h'

lemma goodWord_cons_of_admissible (n : ℕ) (hn : 0 < n) (I : List ℕ)
    (hne : I ≠ []) (hadm : Admissible I) :
    GoodWord (I.getLast?.getD 0) I.length (n :: I) := by
  refine ⟨?_, Or.inr ⟨by simp, 0, ?_⟩⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn
    · exact hadm.1 x hx
  · intro r hr hr0
    cases r with
    | zero => exact (hr0 rfl).elim
    | succ r' =>
      have h := allGood_of_admissible I hne hadm r' (by simpa using hr)
      simpa using h

lemma exists_inadmissible_pair :
    ∀ (w : List ℕ), ¬ w.IsChain (fun a b => 2 * b ≤ a) →
      ∃ u a b v, w = u ++ a :: b :: v ∧ a < 2 * b
  | [], h => (h List.IsChain.nil).elim
  | [a], h => (h (List.IsChain.singleton a)).elim
  | a :: b :: rest, h => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : 2 * b ≤ a
    · have hrest : ¬ (b :: rest).IsChain (fun a b => 2 * b ≤ a) := fun hc => h ⟨hab, hc⟩
      obtain ⟨u, a', b', v, heq, hlt⟩ := exists_inadmissible_pair (b :: rest) hrest
      exact ⟨a :: u, a', b', v, by simp [heq], hlt⟩
    · exact ⟨[], a, b, rest, rfl, by omega⟩

/-- One term produced by applying the Adem relation to `(a, b)` inside `u ++ a :: b :: v`. -/
def stepWord (u : List ℕ) (a b : ℕ) (v : List ℕ) (j : ℕ) : List ℕ :=
  if j = 0 then u ++ (a + b) :: v else u ++ (a + b - j) :: j :: v

lemma sqWord_stepWord_sub_mem (u : List ℕ) (a b : ℕ) (v : List ℕ) (j : ℕ) :
    sqWord u * (Sq (a + b - j) * Sq j) * sqWord v - sqWord (stepWord u a b v j) ∈ ademIdeal := by
  by_cases hj : j = 0
  · subst hj
    simp only [stepWord, ↓reduceIte, Nat.sub_zero, sqWord_append, sqWord_cons]
    have hEq :
        sqWord u * (Sq (a + b) * Sq 0) * sqWord v - sqWord u * (Sq (a + b) * sqWord v) =
        (sqWord u * Sq (a + b)) * (Sq 0 - 1) * sqWord v := by
      noncomm_ring
    rw [hEq]
    exact ademIdeal.mul_mem_right _ _ (ademIdeal.mul_mem_left _ _ sq0_sub_one_mem_ademIdeal)
  · simp only [stepWord, hj, ↓reduceIte, sqWord_append, sqWord_cons]
    have hEq :
        sqWord u * (Sq (a + b - j) * Sq j) * sqWord v -
          sqWord u * (Sq (a + b - j) * (Sq j * sqWord v)) = 0 := by
      noncomm_ring
    rw [hEq]
    exact ademIdeal.zero_mem

lemma sqWord_adem_step_mem (u : List ℕ) (a b : ℕ) (v : List ℕ) (hab : a < 2 * b) :
    sqWord (u ++ a :: b :: v) -
      ∑ j ∈ (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
        sqWord (stepWord u a b v j) ∈ ademIdeal := by
  have h1 :
      sqWord u * ademRelation a b * sqWord v ∈ ademIdeal :=
    ademIdeal.mul_mem_right _ _ (ademIdeal.mul_mem_left _ _ (ademRelation_mem_ademIdeal hab))
  have h2 :
      sqWord u * ademRelation a b * sqWord v =
        sqWord (u ++ a :: b :: v) -
          ∑ j ∈ Finset.range (a / 2 + 1),
            ((Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) •
              (sqWord u * (Sq (a + b - j) * Sq j) * sqWord v)) := by
    simp only [ademRelation, sqWord_append, sqWord_cons, mul_sub, sub_mul,
      Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
  rw [h2] at h1
  have h3 :
      (∑ j ∈ Finset.range (a / 2 + 1),
        ((Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) •
          (sqWord u * (Sq (a + b - j) * Sq j) * sqWord v))) =
      ∑ j ∈ (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
        (sqWord u * (Sq (a + b - j) * Sq j) * sqWord v) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) with h | h
    · simp [h]
    · simp [h]
  rw [h3] at h1
  have h4 :
      (∑ j ∈ (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
        (sqWord u * (Sq (a + b - j) * Sq j) * sqWord v)) -
      (∑ j ∈ (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
        sqWord (stepWord u a b v j)) ∈ ademIdeal := by
    rw [← Finset.sum_sub_distrib]
    exact sum_mem_ademIdeal _ _ fun j _ => sqWord_stepWord_sub_mem u a b v j
  have h5 := ademIdeal.add_mem h1 h4
  have hEq :
      (sqWord (u ++ a :: b :: v) -
        ∑ j ∈ (Finset.range (a / 2 + 1)).filter
          (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
          (sqWord u * (Sq (a + b - j) * Sq j) * sqWord v)) +
      ((∑ j ∈ (Finset.range (a / 2 + 1)).filter
          (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
          (sqWord u * (Sq (a + b - j) * Sq j) * sqWord v)) -
        ∑ j ∈ (Finset.range (a / 2 + 1)).filter
          (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
          sqWord (stepWord u a b v j)) =
      sqWord (u ++ a :: b :: v) -
        ∑ j ∈ (Finset.range (a / 2 + 1)).filter
          (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
          sqWord (stepWord u a b v j) := by
    abel
  rwa [hEq] at h5

lemma weight_stepWord_lt (u : List ℕ) (a b : ℕ) (v : List ℕ) (j : ℕ)
    (hb : 0 < b) (hab : a < 2 * b) (hj : j ≤ a / 2) :
    weight (stepWord u a b v j) < weight (u ++ a :: b :: v) := by
  have h2j : 2 * j ≤ a := by omega
  have hjb : j < b := by omega
  by_cases hj0 : j = 0
  · subst hj0
    simp only [stepWord, ↓reduceIte, weight_append, weight, List.sum_cons]
    have h1 : u.length * (a + b + v.sum) = u.length * (a + (b + v.sum)) := by
      congr 1; omega
    omega
  · simp only [stepWord, hj0, ↓reduceIte, weight_append, weight, List.sum_cons]
    have h1 : u.length * ((a + b - j) + (j + v.sum)) = u.length * (a + (b + v.sum)) := by
      congr 1; omega
    omega

lemma drop_sum_append_of_lt (u w : List ℕ) {r : ℕ} (hr : r < u.length) :
    ((u ++ w).drop (r + 1)).sum = (u.drop (r + 1)).sum + w.sum := by
  rw [List.drop_append_of_le_length (by omega), List.sum_append]

lemma drop_sum_append_of_ge (u w : List ℕ) {r : ℕ} (hr : u.length ≤ r + 1) :
    ((u ++ w).drop (r + 1)).sum = (w.drop (r + 1 - u.length)).sum := by
  rw [List.drop_append, List.drop_eq_nil_of_le hr, List.nil_append]

lemma getElem_append_eq (u w : List ℕ) {r k : ℕ} (hr : u.length ≤ r) (hk : r - u.length = k)
    (h1 : r < (u ++ w).length) (h2 : k < w.length) :
    (u ++ w)[r]'h1 = w[k]'h2 := by
  rw [List.getElem_append_right hr]
  congr 1

lemma goodWord_stepWord {M k : ℕ} (hM : 1 ≤ M) (u : List ℕ) (a b : ℕ) (v : List ℕ) (j : ℕ)
    (hab : a < 2 * b) (hj : j ≤ a / 2)
    (hchoose : (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0)
    (hgood : GoodWord M k (u ++ a :: b :: v)) :
    GoodWord M k (stepWord u a b v j) := by
  have h2j : 2 * j ≤ a := by omega
  have hjb : j + 1 ≤ b := by omega
  have hchoose_nat : Nat.choose (b - j - 1) (a - 2 * j) ≠ 0 := by
    intro h0
    apply hchoose
    simp [h0]
  have hle : a - 2 * j ≤ b - j - 1 := by
    by_contra hlt
    exact hchoose_nat (Nat.choose_eq_zero_of_lt (by omega))
  have hbj : a + 1 ≤ b + j := by omega
  have hpos_all := hgood.1
  have ha_pos : 0 < a := hpos_all a (by simp)
  have hb_pos : 0 < b := hpos_all b (by simp)
  have hpos_step : ∀ x ∈ stepWord u a b v j, 0 < x := by
    intro x hx
    by_cases hj0 : j = 0
    · simp only [stepWord, hj0, ↓reduceIte, List.mem_append, List.mem_cons] at hx
      rcases hx with hu | rfl | hv
      · exact hpos_all x (by simp [hu])
      · omega
      · exact hpos_all x (by simp [hv])
    · simp only [stepWord, hj0, ↓reduceIte, List.mem_append, List.mem_cons] at hx
      rcases hx with hu | rfl | rfl | hv
      · exact hpos_all x (by simp [hu])
      · omega
      · omega
      · exact hpos_all x (by simp [hv])
  -- Helper: check the bound at position r for the non-merge replacement `(a + b - j) :: j :: v`
  have check_nonmerge_lt : ∀ (r : ℕ) (hr : r < u.length),
      (M + ((u ++ a :: b :: v).drop (r + 1)).sum ≤ (u ++ a :: b :: v)[r]'(by simp; omega)) →
      M + ((u ++ (a + b - j) :: j :: v).drop (r + 1)).sum ≤
        (u ++ (a + b - j) :: j :: v)[r]'(by simp; omega) := by
    intro r hr h
    rw [drop_sum_append_of_lt _ _ hr, List.getElem_append_left hr] at h ⊢
    simp only [List.sum_cons] at h ⊢
    omega
  have check_nonmerge_gt : ∀ (r : ℕ) (hr : u.length + 2 ≤ r) (hr' : r < (u ++ (a + b - j) :: j :: v).length),
      (M + ((u ++ a :: b :: v).drop (r + 1)).sum ≤ (u ++ a :: b :: v)[r]'(by simp at hr' ⊢; omega)) →
      M + ((u ++ (a + b - j) :: j :: v).drop (r + 1)).sum ≤
        (u ++ (a + b - j) :: j :: v)[r]'hr' := by
    intro r hr hr' h
    have hge1 : u.length ≤ r + 1 := by omega
    rw [drop_sum_append_of_ge _ _ hge1] at h ⊢
    have hidx : r - u.length = (r - u.length - 2) + 2 := by omega
    have hidx1 : r + 1 - u.length = (r - u.length - 2) + 3 := by omega
    have hvlt : r - u.length - 2 < v.length := by simp at hr'; omega
    rw [getElem_append_eq u (a :: b :: v) (by omega) hidx _ (by simp; omega)] at h
    rw [getElem_append_eq u ((a + b - j) :: j :: v) (by omega) hidx _ (by simp; omega)]
    rw [hidx1] at h ⊢
    simpa using h
  have hsub1 : u.length + 1 - u.length = 1 := by omega
  have hsub2 : u.length + 1 + 1 - u.length = 2 := by omega
  refine ⟨hpos_step, ?_⟩
  rcases hgood.2 with ⟨hlen, hall⟩ | ⟨hlen, p, halmost⟩
  · -- Subcase A: w.length = k and AllGood M w
    have ha_good := hall u.length (by simp)
    rw [drop_sum_append_of_ge _ _ (by omega), hsub1,
      getElem_append_eq u (a :: b :: v) (le_refl _) (Nat.sub_self _) _ (by simp)] at ha_good
    simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons, List.getElem_cons_zero] at ha_good
    have hb_good := hall (u.length + 1) (by simp)
    rw [drop_sum_append_of_ge _ _ (by omega), hsub2,
      getElem_append_eq u (a :: b :: v) (by omega) (by omega) _ (by simp)] at hb_good
    simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_succ,
      List.getElem_cons_zero] at hb_good
    have hj0 : j ≠ 0 := by omega
    left
    refine ⟨?_, ?_⟩
    · simp only [stepWord, hj0, ↓reduceIte, List.length_append, List.length_cons] at hlen ⊢
      exact hlen
    · simp only [stepWord, hj0, ↓reduceIte]
      intro r hr
      by_cases h1 : r < u.length
      · exact check_nonmerge_lt r h1 (hall r (by simp at hr ⊢; omega))
      · by_cases h2 : r = u.length
        · subst h2
          rw [drop_sum_append_of_ge _ _ (by omega), hsub1,
            getElem_append_eq u ((a + b - j) :: j :: v) (le_refl _) (Nat.sub_self _) _ (by simp)]
          simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons, List.getElem_cons_zero]
          omega
        · by_cases h3 : r = u.length + 1
          · subst h3
            rw [drop_sum_append_of_ge _ _ (by omega), hsub2,
              getElem_append_eq u ((a + b - j) :: j :: v) (by omega) (by omega) _ (by simp)]
            simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_succ,
              List.getElem_cons_zero]
            omega
          · exact check_nonmerge_gt r (by omega) hr (hall r (by simp at hr ⊢; omega))
  · -- Subcase B: w.length = k + 1 and AlmostGood M w with bad index p
    by_cases hp_idx : p = u.length
    · -- Case B3: p = u.length, so idx+1 is GOOD
      have hb_good := halmost (u.length + 1) (by simp) (by omega)
      rw [drop_sum_append_of_ge _ _ (by omega), hsub2,
        getElem_append_eq u (a :: b :: v) (by omega) (by omega) _ (by simp)] at hb_good
      simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_succ,
        List.getElem_cons_zero] at hb_good
      by_cases hj0 : j = 0
      · -- Merge! Length drops from k+1 to k, and AllGood M holds!
        left
        simp only [stepWord, hj0, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_cons] at hlen ⊢; omega
        · intro r hr
          by_cases h1 : r < u.length
          · have h := halmost r (by simp at hr ⊢; omega) (by omega)
            rw [drop_sum_append_of_lt _ _ h1, List.getElem_append_left h1] at h ⊢
            simp only [List.sum_cons] at h ⊢
            omega
          · by_cases h2 : r = u.length
            · subst h2
              rw [drop_sum_append_of_ge _ _ (by omega), hsub1,
                getElem_append_eq u ((a + b) :: v) (le_refl _) (Nat.sub_self _) _ (by simp)]
              simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero]
              omega
            · have h := halmost (r + 1) (by simp at hr ⊢; omega) (by omega)
              rw [drop_sum_append_of_ge _ _ (by omega)] at h ⊢
              have hvlt : r - u.length - 1 < v.length := by simp at hr; omega
              have hi1 : r + 1 - u.length = (r - u.length - 1) + 2 := by omega
              have hi2 : r + 1 + 1 - u.length = (r - u.length - 1) + 3 := by omega
              have hi3 : r - u.length = (r - u.length - 1) + 1 := by omega
              have hi4 : r + 1 - u.length = (r - u.length - 1) + 2 := by omega
              rw [getElem_append_eq u (a :: b :: v) (by omega) hi1 _ (by simp; omega), hi2] at h
              rw [getElem_append_eq u ((a + b) :: v) (by omega) hi3 _ (by simp; omega), hi4]
              simpa using h
      · -- Non-merge! Bad index moves right from u.length to u.length + 1
        right
        simp only [stepWord, hj0, ↓reduceIte]
        refine ⟨?_, u.length + 1, ?_⟩
        · simp only [List.length_append, List.length_cons] at hlen ⊢; exact hlen
        · intro r hr hrp
          by_cases h1 : r < u.length
          · exact check_nonmerge_lt r h1 (halmost r (by simp at hr ⊢; omega) (by omega))
          · by_cases h2 : r = u.length
            · subst h2
              rw [drop_sum_append_of_ge _ _ (by omega), hsub1,
                getElem_append_eq u ((a + b - j) :: j :: v) (le_refl _) (Nat.sub_self _) _ (by simp)]
              simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons, List.getElem_cons_zero]
              omega
            · exact check_nonmerge_gt r (by omega) hr
                (halmost r (by simp at hr ⊢; omega) (by omega))
    · -- Here p ≠ u.length, so u.length is GOOD, hence j ≠ 0!
      have ha_good := halmost u.length (by simp) (by omega)
      rw [drop_sum_append_of_ge _ _ (by omega), hsub1,
        getElem_append_eq u (a :: b :: v) (le_refl _) (Nat.sub_self _) _ (by simp)] at ha_good
      simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons, List.getElem_cons_zero] at ha_good
      have hj0 : j ≠ 0 := by omega
      right
      simp only [stepWord, hj0, ↓reduceIte]
      by_cases hp_idx1 : p = u.length + 1
      · -- Case B2: p = u.length + 1 -> bad index moves left to u.length
        refine ⟨?_, u.length, ?_⟩
        · simp only [List.length_append, List.length_cons] at hlen ⊢; exact hlen
        · intro r hr hrp
          by_cases h1 : r < u.length
          · exact check_nonmerge_lt r h1 (halmost r (by simp at hr ⊢; omega) (by omega))
          · by_cases h3 : r = u.length + 1
            · subst h3
              rw [drop_sum_append_of_ge _ _ (by omega), hsub2,
                getElem_append_eq u ((a + b - j) :: j :: v) (by omega) (by omega) _ (by simp)]
              simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_succ,
                List.getElem_cons_zero]
              omega
            · exact check_nonmerge_gt r (by omega) hr
                (halmost r (by simp at hr ⊢; omega) (by omega))
      · -- Case B1: p ∉ {u.length, u.length + 1} -> both good, p stays bad
        have hb_good := halmost (u.length + 1) (by simp) (by omega)
        rw [drop_sum_append_of_ge _ _ (by omega), hsub2,
          getElem_append_eq u (a :: b :: v) (by omega) (by omega) _ (by simp)] at hb_good
        simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_succ,
          List.getElem_cons_zero] at hb_good
        refine ⟨?_, p, ?_⟩
        · simp only [List.length_append, List.length_cons] at hlen ⊢; exact hlen
        · intro r hr hrp
          by_cases h1 : r < u.length
          · exact check_nonmerge_lt r h1 (halmost r (by simp at hr ⊢; omega) hrp)
          · by_cases h2 : r = u.length
            · subst h2
              rw [drop_sum_append_of_ge _ _ (by omega), hsub1,
                getElem_append_eq u ((a + b - j) :: j :: v) (le_refl _) (Nat.sub_self _) _ (by simp)]
              simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons, List.getElem_cons_zero]
              omega
            · by_cases h3 : r = u.length + 1
              · subst h3
                rw [drop_sum_append_of_ge _ _ (by omega), hsub2,
                  getElem_append_eq u ((a + b - j) :: j :: v) (by omega) (by omega) _ (by simp)]
                simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_succ,
                  List.getElem_cons_zero]
                omega
              · exact check_nonmerge_gt r (by omega) hr (halmost r (by simp at hr ⊢; omega) hrp)

lemma exists_symmDiff_sum (idx : Finset ℕ) (F : ℕ → Finset (List ℕ)) :
    ∃ S : Finset (List ℕ),
      (∀ x ∈ S, ∃ j ∈ idx, x ∈ F j) ∧
      (∑ j ∈ idx, ∑ x ∈ F j, sqWord x) = ∑ x ∈ S, sqWord x := by
  classical
  induction idx using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨S, hS, hsum⟩ := ih
    refine ⟨symmDiff (F a) S, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨hxa, _⟩ | ⟨hxS, _⟩
      · exact ⟨a, Finset.mem_insert_self a s, hxa⟩
      · obtain ⟨j, hj, hxj⟩ := hS x hxS
        exact ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
    · rw [Finset.sum_insert ha, hsum, sum_symmDiff_zmod2]

/-- Every `GoodWord M k` word reduces mod `ademIdeal` to a sum of admissible `GoodWord M k` words. -/
lemma exists_good_admissible_expansion {M k : ℕ} (hM : 1 ≤ M) :
    ∀ (W : ℕ) (w : List ℕ), weight w ≤ W → GoodWord M k w →
      ∃ S : Finset (List ℕ),
        (∀ J ∈ S, Admissible J ∧ GoodWord M k J) ∧
        sqWord w - ∑ J ∈ S, sqWord J ∈ ademIdeal := by
  intro W
  induction W with
  | zero =>
    intro w hw hgood
    have hchain : w.IsChain (fun a b => 2 * b ≤ a) := by
      by_contra hnc
      obtain ⟨u, a, b, v, rfl, hab⟩ := exists_inadmissible_pair w hnc
      have hb : 0 < b := hgood.1 b (by simp)
      have hpos : 0 < weight (u ++ a :: b :: v) := by
        rw [weight_append]; simp [weight]; omega
      omega
    exact ⟨{w}, fun J hJ => by
      rw [Finset.mem_singleton.mp hJ]
      exact ⟨⟨hgood.1, hchain⟩, hgood⟩, by simp [ademIdeal.zero_mem]⟩
  | succ W ih =>
    intro w hw hgood
    by_cases hchain : w.IsChain (fun a b => 2 * b ≤ a)
    · exact ⟨{w}, fun J hJ => by
        rw [Finset.mem_singleton.mp hJ]
        exact ⟨⟨hgood.1, hchain⟩, hgood⟩, by simp [ademIdeal.zero_mem]⟩
    · obtain ⟨u, a, b, v, rfl, hab⟩ := exists_inadmissible_pair w hchain
      have hb : 0 < b := hgood.1 b (by simp)
      let idx := (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0)
      have hex : ∀ j : ℕ, ∃ S : Finset (List ℕ),
          j ∈ idx → (∀ J ∈ S, Admissible J ∧ GoodWord M k J) ∧
            sqWord (stepWord u a b v j) - ∑ J ∈ S, sqWord J ∈ ademIdeal := by
        intro j
        by_cases hj : j ∈ idx
        · have hj' := Finset.mem_filter.mp hj
          have hjle : j ≤ a / 2 := by
            have := Finset.mem_range.mp hj'.1; omega
          have hlt := weight_stepWord_lt u a b v j hb hab hjle
          have hgood' := goodWord_stepWord hM u a b v j hab hjle hj'.2 hgood
          obtain ⟨S, h1, h2⟩ := ih (stepWord u a b v j) (by omega) hgood'
          exact ⟨S, fun _ => ⟨h1, h2⟩⟩
        · exact ⟨∅, fun h => (hj h).elim⟩
      classical
      choose F hF using hex
      obtain ⟨S, hS_mem, hS_sum⟩ := exists_symmDiff_sum idx F
      refine ⟨S, ?_, ?_⟩
      · intro J hJ
        obtain ⟨j, hj, hJF⟩ := hS_mem J hJ
        exact (hF j hj).1 J hJF
      · have hstep := sqWord_adem_step_mem u a b v hab
        have hdiff :
            (∑ j ∈ idx, sqWord (stepWord u a b v j)) - ∑ J ∈ S, sqWord J ∈ ademIdeal := by
          rw [← hS_sum, ← Finset.sum_sub_distrib]
          exact sum_mem_ademIdeal idx _ fun j hj => (hF j hj).2
        have hsum := ademIdeal.add_mem hstep hdiff
        have hEq :
            (sqWord (u ++ a :: b :: v) - ∑ j ∈ idx, sqWord (stepWord u a b v j)) +
            ((∑ j ∈ idx, sqWord (stepWord u a b v j)) - ∑ J ∈ S, sqWord J) =
            sqWord (u ++ a :: b :: v) - ∑ J ∈ S, sqWord J := by
          abel
        rwa [hEq] at hsum

lemma exists_good_expansion_of_Sq_mul (n : ℕ) (I : List ℕ) (hne : I ≠ []) (hadm : Admissible I) :
    ∃ S : Finset (List ℕ),
      (∀ J ∈ S, Admissible J ∧ GoodWord (I.getLast?.getD 0) I.length J) ∧
      Sq n * sqWord I - ∑ J ∈ S, sqWord J ∈ ademIdeal := by
  have hM : 1 ≤ I.getLast?.getD 0 := by
    cases h : I.getLast? with
    | none =>
      exact (hne (List.getLast?_eq_none_iff.mp h)).elim
    | some m =>
      have hm : m ∈ I := List.mem_of_getLast? h
      have hpos : 0 < m := hadm.1 m hm
      simp only [Option.getD_some]
      omega
  by_cases hn : n = 0
  · subst hn
    refine ⟨{I}, ?_, ?_⟩
    · intro J hJ
      rw [Finset.mem_singleton.mp hJ]
      exact ⟨hadm, hadm.1, Or.inl ⟨rfl, allGood_of_admissible I hne hadm⟩⟩
    · simp only [Finset.sum_singleton]
      have hEq : Sq 0 * sqWord I - sqWord I = (Sq 0 - 1) * sqWord I := by noncomm_ring
      rw [hEq]
      exact ademIdeal.mul_mem_right _ _ sq0_sub_one_mem_ademIdeal
  · have hgood := goodWord_cons_of_admissible n (by omega) I hne hadm
    obtain ⟨S, hS, hmem⟩ := exists_good_admissible_expansion hM (weight (n :: I)) (n :: I) le_rfl hgood
    rw [sqWord_cons] at hmem
    exact ⟨S, hS, hmem⟩

/-! ### Section 3: Part B — Action on `MvPolynomial (Fin m) (ZMod 2)` and Bullett-Macdonald -/

abbrev PolyRing (m : ℕ) := MvPolynomial (Fin m) (ZMod 2)

noncomputable def totalSq (m : ℕ) : PolyRing m →ₐ[ZMod 2] Polynomial (PolyRing m) :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.X i ^ 2)

noncomputable def sqOp (m n : ℕ) : PolyRing m →ₗ[ZMod 2] PolyRing m :=
  ((Polynomial.lcoeff (PolyRing m) n).restrictScalars (ZMod 2)).comp (totalSq m).toLinearMap

lemma sqOp_apply (m n : ℕ) (f : PolyRing m) :
    sqOp m n f = (totalSq m f).coeff n := rfl

lemma sqOp_zero (m : ℕ) : sqOp m 0 = LinearMap.id := by
  apply LinearMap.ext
  intro f
  change (totalSq m f).coeff 0 = f
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have hcomp : (Polynomial.evalRingHom (0 : PolyRing m)).comp (totalSq m).toRingHom =
      RingHom.id (PolyRing m) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [totalSq]
    · intro i
      simp [totalSq]
  exact RingHom.congr_fun hcomp f

/-! #### Binomial mod-2 lemmas for Bullett-Macdonald -/

lemma choose_two_mul_self_zmod2 (k : ℕ) (hk : 0 < k) :
    ((2 * k).choose k : ZMod 2) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : (2 * (d + 1)).choose (d + 1) =
      (2 * d + 1).choose d + (2 * d + 1).choose (d + 1) := by
    have : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    rw [this, Nat.choose_succ_succ]
  have h2 : (2 * d + 1).choose (d + 1) = (2 * d + 1).choose d := by
    have hsym := Nat.choose_symm (show d ≤ 2 * d + 1 by omega)
    have hsub : 2 * d + 1 - d = d + 1 := by omega
    rw [hsub] at hsym
    exact hsym
  rw [h1, h2, Nat.cast_add]
  exact zmod2_add_self _

lemma one_add_X_pow_two_pow_zmod2 (K : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ K)) = 1 + Polynomial.X ^ (2 ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, pow_mul, ih, sq]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      change ((2 : ℕ) : Polynomial (ZMod 2)) = 0
      rw [← Polynomial.C_eq_natCast]
      have : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    calc
      (1 + Polynomial.X ^ 2 ^ K) * (1 + Polynomial.X ^ 2 ^ K)
          = 1 + Polynomial.X ^ (2 ^ K * 2) + 2 * Polynomial.X ^ 2 ^ K := by
            rw [pow_mul, sq]; ring
      _ = 1 + Polynomial.X ^ (2 ^ K * 2) := by rw [h2]; ring

lemma coeff_one_add_X_pow {R : Type*} [CommRing R] (n r : ℕ) :
    ((1 + Polynomial.X : Polynomial R) ^ n).coeff r = (Nat.choose n r : R) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
  by_cases hr : r ≤ n
  · rw [Finset.sum_eq_single r]
    · rw [Polynomial.coeff_X_pow_mul', if_pos (le_refl r), tsub_self,
        ← Polynomial.C_eq_natCast, Polynomial.coeff_C_zero]
    · intro b _ hbr
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hle : b ≤ r
      · have hne0 : r - b ≠ 0 := by omega
        rw [if_pos hle, ← Polynomial.C_eq_natCast, Polynomial.coeff_C, if_neg hne0]
      · rw [if_neg hle]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hblt : b < r := by have := Finset.mem_range.mp hb; omega
    rw [Polynomial.coeff_X_pow_mul', if_pos (le_of_lt hblt),
      ← Polynomial.C_eq_natCast, Polynomial.coeff_C, if_neg (by omega)]

lemma choose_two_pow_zmod2 (K r : ℕ) (hr0 : 0 < r) (hr : r < 2 ^ K) :
    ((2 ^ K).choose r : ZMod 2) = 0 := by
  have h := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff r) (one_add_X_pow_two_pow_zmod2 K)
  rw [coeff_one_add_X_pow] at h
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow] at h
  have hne0 : r ≠ 0 := by omega
  have hneK : r ≠ 2 ^ K := by omega
  simpa [hne0, hneK] using h

lemma choose_two_pow_sub_one_zmod2 (K r : ℕ) (hr : r < 2 ^ K) :
    ((2 ^ K - 1).choose r : ZMod 2) = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have hpas : (2 ^ K).choose (r + 1) = (2 ^ K - 1).choose r + (2 ^ K - 1).choose (r + 1) := by
      have : 2 ^ K = (2 ^ K - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.choose_succ_succ]
    have h0 := choose_two_pow_zmod2 K (r + 1) (by omega) hr
    rw [hpas, Nat.cast_add, ih (by omega)] at h0
    rcases zmod2_eq_zero_or_one (((2 ^ K - 1).choose (r + 1) : ℕ) : ZMod 2) with h | h
    · rw [h] at h0; exfalso; revert h0; decide
    · exact h

lemma choose_two_pow_sub_zmod2 (K : ℕ) :
    ∀ (m : ℕ), 1 ≤ m → m < 2 ^ K → ∀ (r : ℕ), r < 2 ^ K →
      ((2 ^ K - m).choose r : ZMod 2) = ((m + r - 1).choose r : ZMod 2) := by
  intro m hm1 hm2
  induction m with
  | zero => omega
  | succ m ihm =>
    cases m with
    | zero =>
      intro r hr
      simpa using choose_two_pow_sub_one_zmod2 K r hr
    | succ m' =>
      intro r hr
      induction r with
      | zero => simp
      | succ r ihr =>
        have hpas1 : (2 ^ K - (m' + 1)).choose (r + 1) =
            (2 ^ K - (m' + 2)).choose r + (2 ^ K - (m' + 2)).choose (r + 1) := by
          have : 2 ^ K - (m' + 1) = (2 ^ K - (m' + 2)) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.choose_succ_succ]
        have hpas2 : (m' + 2 + (r + 1) - 1).choose (r + 1) =
            (m' + 1 + r).choose r + (m' + 1 + r).choose (r + 1) := by
          have : m' + 2 + (r + 1) - 1 = (m' + 1 + r) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        have h1 := ihm (by omega) (by omega) (r + 1) hr
        have h2 := ihr (by omega)
        have hm1r : m' + 1 + (r + 1) - 1 = m' + 1 + r := by omega
        have hm2r : m' + 2 + r - 1 = m' + 1 + r := by omega
        rw [hm1r] at h1
        rw [hm2r] at h2
        rw [hpas1, Nat.cast_add, h2] at h1
        rw [hpas2, Nat.cast_add]
        have hadd := congr_arg (fun z : ZMod 2 => z + ((m' + 1 + r).choose r : ZMod 2)) h1
        have hc : (((m' + 1 + r).choose r : ZMod 2) + ((2 ^ K - (m' + 2)).choose (r + 1) : ZMod 2)) +
            ((m' + 1 + r).choose r : ZMod 2) =
            ((2 ^ K - (m' + 2)).choose (r + 1) : ZMod 2) := by
          have hz := zmod2_add_self ((m' + 1 + r).choose r : ZMod 2)
          calc
            (((m' + 1 + r).choose r : ZMod 2) + ((2 ^ K - (m' + 2)).choose (r + 1) : ZMod 2)) +
                ((m' + 1 + r).choose r : ZMod 2)
                = ((2 ^ K - (m' + 2)).choose (r + 1) : ZMod 2) +
                    (((m' + 1 + r).choose r : ZMod 2) + ((m' + 1 + r).choose r : ZMod 2)) := by abel
            _ = _ := by rw [hz, add_zero]
        rw [hc] at hadd
        rw [hadd, add_comm]

lemma choose_two_pow_add_zmod2 (K d r : ℕ) (hr : r < 2 ^ K) :
    ((2 ^ K + d).choose r : ZMod 2) = (d.choose r : ZMod 2) := by
  have h : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ K + d)).coeff r =
      ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ d).coeff r := by
    rw [pow_add, one_add_X_pow_two_pow_zmod2, add_mul, one_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul']
    have hnot : ¬ (2 ^ K ≤ r) := by omega
    simp [hnot]
  simpa [coeff_one_add_X_pow] using h

/-! #### Bullett-Macdonald identity on `PolyRing m` -/

lemma bm_commring_id {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (z x y : R) :
    z + x * (1 + y) * z ^ 2 + (x * y ^ 2) * (z ^ 2 + (x * (1 + y) * z ^ 2) ^ 2) =
    z + x * y * z ^ 2 + (x * (1 + y) ^ 2) * (z ^ 2 + (x * y * z ^ 2) ^ 2) := by
  have hsq : ∀ a b : R, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2]; ring
  have hsum : x * (1 + y) + x * y ^ 2 = x * y + x * (1 + y) ^ 2 := by
    rw [hsq]; ring
  have hprod : (x * (1 + y)) ^ 2 * (x * y ^ 2) = (x * y) ^ 2 * (x * (1 + y) ^ 2) := by ring
  calc
    z + x * (1 + y) * z ^ 2 + (x * y ^ 2) * (z ^ 2 + (x * (1 + y) * z ^ 2) ^ 2)
        = z + (x * (1 + y) + x * y ^ 2) * z ^ 2 + ((x * (1 + y)) ^ 2 * (x * y ^ 2)) * z ^ 4 := by ring
    _ = z + (x * y + x * (1 + y) ^ 2) * z ^ 2 + ((x * y) ^ 2 * (x * (1 + y) ^ 2)) * z ^ 4 := by
        rw [hsum, hprod]
    _ = z + x * y * z ^ 2 + (x * (1 + y) ^ 2) * (z ^ 2 + (x * y * z ^ 2) ^ 2) := by ring

lemma bullett_macdonald_poly (m N : ℕ) (f : PolyRing m) :
    (∑ j ∈ Finset.range (N + 1),
      ((1 + Polynomial.X : Polynomial (PolyRing m)) ^ (N - j) * Polynomial.X ^ (2 * j)) *
        Polynomial.C (sqOp m (N - j) (sqOp m j f))) =
    (∑ k ∈ Finset.range (N + 1),
      (Polynomial.X ^ k * (1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 * (N - k))) *
        Polynomial.C (sqOp m k (sqOp m (N - k) f))) := by
  let A := Polynomial (Polynomial (PolyRing m))
  let x : A := Polynomial.X
  let y : A := Polynomial.C Polynomial.X
  let emb : PolyRing m →+* A := Polynomial.C.comp Polynomial.C
  let Phom : A → (PolyRing m →+* A) := fun u =>
    (MvPolynomial.aeval (R := ZMod 2) (S₁ := A)
      (fun i : Fin m => emb (MvPolynomial.X i) + u * emb (MvPolynomial.X i) ^ 2)).toRingHom
  have hPhom_eval₂ : ∀ (u : A) (g : PolyRing m),
      Phom u g = Polynomial.eval₂ emb u (totalSq m g) := by
    intro u g
    have hEq : Phom u = (Polynomial.eval₂RingHom emb u).comp (totalSq m).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Phom, totalSq, emb]
      · intro i
        simp only [Phom, totalSq, emb, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rw [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.comp_apply, RingHom.comp_apply,
          map_pow, map_pow]
    exact RingHom.congr_fun hEq g
  let Phi : A → A → (PolyRing m →+* A) := fun u v =>
    (Polynomial.eval₂RingHom (Phom u) v).comp (totalSq m).toRingHom
  have h2A : (2 : A) = 0 := by
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
    have h := congr_arg (algebraMap (ZMod 2) A) h2z
    rw [map_natCast, map_zero] at h
    exact h
  have hsq_add : ∀ a b : A, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    calc
      (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2A]; ring
  have hPhi_eq : Phi (x * (1 + y)) (x * y ^ 2) = Phi (x * y) (x * (1 + y) ^ 2) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Phi, Phom, totalSq, emb]
    · intro i
      simp only [Phi, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        totalSq, MvPolynomial.aeval_X]
      rw [map_add, map_mul, map_add, map_mul, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
      have hp : ∀ u : A, Phom u (MvPolynomial.X i) = emb (MvPolynomial.X i) + u * emb (MvPolynomial.X i) ^ 2 := by
        intro u; simp [Phom]
      have hp2 : ∀ u : A, Phom u (MvPolynomial.X i ^ 2) = (Phom u (MvPolynomial.X i)) ^ 2 := by
        intro u; rw [map_pow]
      rw [hp2, hp2, hp, hp, hsq_add (emb (MvPolynomial.X i)), hsq_add (emb (MvPolynomial.X i))]
      exact bm_commring_id h2A (emb (MvPolynomial.X i)) x y
  -- Expand `(Phi (x * C u₀) (x * C v₀) f).coeff N`
  have hPhi_coeff : ∀ (u₀ v₀ : Polynomial (PolyRing m)),
      (Phi (x * Polynomial.C u₀) (x * Polynomial.C v₀) f).coeff N =
      ∑ b ∈ Finset.range (N + 1),
        (u₀ ^ (N - b) * v₀ ^ b) * Polynomial.C (sqOp m (N - b) (sqOp m b f)) := by
    intro u₀ v₀
    have hexpand : Phi (x * Polynomial.C u₀) (x * Polynomial.C v₀) f =
        ∑ b ∈ Finset.range ((totalSq m f).natDegree + 1),
          ∑ a ∈ Finset.range ((totalSq m (sqOp m b f)).natDegree + 1),
            Polynomial.X ^ (a + b) *
              Polynomial.C ((u₀ ^ a * v₀ ^ b) * Polynomial.C (sqOp m a (sqOp m b f))) := by
      simp only [Phi, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_eval₂RingHom]
      rw [Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← sqOp_apply, hPhom_eval₂, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sqOp_apply]
      simp only [x, emb, RingHom.comp_apply, pow_add, Polynomial.C_mul, Polynomial.C_pow]
      ring
    rw [hexpand, Polynomial.finsetSum_coeff]
    have hinner : ∀ b,
        (∑ a ∈ Finset.range ((totalSq m (sqOp m b f)).natDegree + 1),
          Polynomial.X ^ (a + b) *
            Polynomial.C ((u₀ ^ a * v₀ ^ b) * Polynomial.C (sqOp m a (sqOp m b f)))).coeff N =
        if b ≤ N then
          (u₀ ^ (N - b) * v₀ ^ b) * Polynomial.C (sqOp m (N - b) (sqOp m b f))
        else 0 := by
      intro b
      rw [Polynomial.finsetSum_coeff]
      by_cases hb : b ≤ N
      · simp only [hb, ↓reduceIte]
        by_cases ha : N - b < (totalSq m (sqOp m b f)).natDegree + 1
        · rw [Finset.sum_eq_single (N - b)]
          · have hadd : N - b + b = N := by omega
            rw [hadd, Polynomial.coeff_X_pow_mul', if_pos (le_refl N), tsub_self, Polynomial.coeff_C_zero]
          · intro a _ hane
            rw [Polynomial.coeff_X_pow_mul']
            by_cases hle : a + b ≤ N
            · have hne0 : N - (a + b) ≠ 0 := by omega
              rw [if_pos hle, Polynomial.coeff_C, if_neg hne0]
            · rw [if_neg hle]
          · intro hmem; exact (hmem (Finset.mem_range.mpr ha)).elim
        · have hzero : sqOp m (N - b) (sqOp m b f) = 0 := by
            rw [sqOp_apply]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero, map_zero, mul_zero]
          refine Finset.sum_eq_zero fun a ha' => ?_
          have halt : a < (totalSq m (sqOp m b f)).natDegree + 1 := Finset.mem_range.mp ha'
          rw [Polynomial.coeff_X_pow_mul']
          by_cases hle : a + b ≤ N
          · have hne0 : N - (a + b) ≠ 0 := by omega
            rw [if_pos hle, Polynomial.coeff_C, if_neg hne0]
          · rw [if_neg hle]
      · simp only [hb, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Polynomial.coeff_X_pow_mul']
        have hnot : ¬ (a + b ≤ N) := by omega
        rw [if_neg hnot]
    simp_rw [hinner]
    let s1 := Finset.range ((totalSq m f).natDegree + 1)
    let s2 := Finset.range (N + 1)
    calc
      (∑ b ∈ s1, if b ≤ N then u₀ ^ (N - b) * v₀ ^ b * Polynomial.C (sqOp m (N - b) (sqOp m b f)) else 0)
          = ∑ b ∈ s1 ∪ s2, if b ≤ N then u₀ ^ (N - b) * v₀ ^ b * Polynomial.C (sqOp m (N - b) (sqOp m b f)) else 0 := by
            refine Finset.sum_subset Finset.subset_union_left fun b _ hbnot => ?_
            by_cases hle : b ≤ N
            · simp only [hle, ↓reduceIte]
              have hzero : sqOp m b f = 0 := by
                rw [sqOp_apply]
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
                  have := Finset.mem_range.not.mp hbnot; omega)
              simp [hzero]
            · simp [hle]
      _ = ∑ b ∈ s2, if b ≤ N then u₀ ^ (N - b) * v₀ ^ b * Polynomial.C (sqOp m (N - b) (sqOp m b f)) else 0 := by
            refine (Finset.sum_subset Finset.subset_union_right fun b _ hbnot => ?_).symm
            have hgt : ¬ (b ≤ N) := by
              have := Finset.mem_range.not.mp hbnot; omega
            simp [hgt]
      _ = ∑ b ∈ s2, u₀ ^ (N - b) * v₀ ^ b * Polynomial.C (sqOp m (N - b) (sqOp m b f)) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hle : b ≤ N := by have := Finset.mem_range.mp hb; omega
            simp [hle]
  have hmain := congr_arg (fun p : A => p.coeff N) (RingHom.congr_fun hPhi_eq f)
  have h1 : x * (1 + y) = x * Polynomial.C (1 + Polynomial.X) := by simp [x, y]
  have h2 : x * y ^ 2 = x * Polynomial.C (Polynomial.X ^ 2) := by simp [x, y]
  have h3 : x * y = x * Polynomial.C Polynomial.X := by simp [x, y]
  have h4 : x * (1 + y) ^ 2 = x * Polynomial.C ((1 + Polynomial.X) ^ 2) := by simp [x, y]
  rw [h1, h2, h3, h4, hPhi_coeff, hPhi_coeff] at hmain
  -- LHS matches directly; on RHS reindex `b ↦ N - k`
  have hlhs :
      (∑ b ∈ Finset.range (N + 1),
        ((1 + Polynomial.X : Polynomial (PolyRing m)) ^ (N - b) * (Polynomial.X ^ 2) ^ b) *
          Polynomial.C (sqOp m (N - b) (sqOp m b f))) =
      (∑ j ∈ Finset.range (N + 1),
        ((1 + Polynomial.X : Polynomial (PolyRing m)) ^ (N - j) * Polynomial.X ^ (2 * j)) *
          Polynomial.C (sqOp m (N - j) (sqOp m j f))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul]
  have hrhs :
      (∑ b ∈ Finset.range (N + 1),
        (Polynomial.X ^ (N - b) * ((1 + Polynomial.X : Polynomial (PolyRing m)) ^ 2) ^ b) *
          Polynomial.C (sqOp m (N - b) (sqOp m b f))) =
      (∑ k ∈ Finset.range (N + 1),
        (Polynomial.X ^ k * (1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 * (N - k))) *
          Polynomial.C (sqOp m k (sqOp m (N - k) f))) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := by have := Finset.mem_range.mp hk; omega
    have hsub : N + 1 - 1 - k = N - k := by omega
    have hsub2 : N - (N - k) = k := by omega
    rw [hsub, hsub2, ← pow_mul]
  rw [← hlhs, ← hrhs]
  exact hmain

lemma sqOp_adem_relation (m a b : ℕ) (hab : a < 2 * b) (f : PolyRing m) :
    sqOp m a (sqOp m b f) =
      ∑ j ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • sqOp m (a + b - j) (sqOp m j f) := by
  let N := a + b
  let K := a + 2 * b + 1
  have hK : a + 2 * b < 2 ^ K := by
    have := Nat.lt_two_pow_self (n := K)
    omega
  have hbm := bullett_macdonald_poly m N f
  have hmul := congr_arg
    (fun p : Polynomial (PolyRing m) =>
      ((1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 ^ K - 2 * b) * p).coeff a) hbm
  -- Helper to cast `(n : PolyRing m)` from `ZMod 2`
  have hcast_smul : ∀ (n : ℕ) (g : PolyRing m),
      (n : PolyRing m) * g = (n : ZMod 2) • g := by
    intro n g
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  -- Evaluate RHS
  have hrhs_eval :
      ((1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 ^ K - 2 * b) *
        ∑ k ∈ Finset.range (N + 1),
          (Polynomial.X ^ k * (1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 * (N - k))) *
            Polynomial.C (sqOp m k (sqOp m (N - k) f))).coeff a =
      sqOp m a (sqOp m b f) := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single a]
    · have hexp : 2 ^ K - 2 * b + 2 * (N - a) = 2 ^ K := by omega
      have hterm :
          (1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 ^ K - 2 * b) *
            ((Polynomial.X ^ a * (1 + Polynomial.X) ^ (2 * (N - a))) *
              Polynomial.C (sqOp m a (sqOp m (N - a) f))) =
          Polynomial.X ^ a * ((1 + Polynomial.X) ^ (2 ^ K) *
            Polynomial.C (sqOp m a (sqOp m b f))) := by
        have hNa : N - a = b := by omega
        calc
          (1 + Polynomial.X) ^ (2 ^ K - 2 * b) *
              ((Polynomial.X ^ a * (1 + Polynomial.X) ^ (2 * (N - a))) *
                Polynomial.C (sqOp m a (sqOp m (N - a) f)))
              = Polynomial.X ^ a * (((1 + Polynomial.X) ^ (2 ^ K - 2 * b) *
                  (1 + Polynomial.X) ^ (2 * (N - a))) *
                  Polynomial.C (sqOp m a (sqOp m (N - a) f))) := by ring
          _ = Polynomial.X ^ a * ((1 + Polynomial.X) ^ (2 ^ K) *
                  Polynomial.C (sqOp m a (sqOp m b f))) := by
              rw [← pow_add, hexp, hNa]
      rw [hterm, Polynomial.coeff_X_pow_mul', if_pos (le_refl a), tsub_self, Polynomial.coeff_mul_C,
        coeff_one_add_X_pow, Nat.choose_zero_right, Nat.cast_one, one_mul]
    · intro k hk hka
      have hterm :
          (1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 ^ K - 2 * b) *
            ((Polynomial.X ^ k * (1 + Polynomial.X) ^ (2 * (N - k))) *
              Polynomial.C (sqOp m k (sqOp m (N - k) f))) =
          Polynomial.X ^ k * ((1 + Polynomial.X) ^ (2 ^ K - 2 * b + 2 * (N - k)) *
            Polynomial.C (sqOp m k (sqOp m (N - k) f))) := by
        rw [pow_add]; ring
      rw [hterm, Polynomial.coeff_X_pow_mul']
      by_cases hka_le : k ≤ a
      · simp only [hka_le, ↓reduceIte, Polynomial.coeff_mul_C, coeff_one_add_X_pow, hcast_smul]
        have hexp : 2 ^ K - 2 * b + 2 * (N - k) = 2 ^ K + 2 * (a - k) := by omega
        rw [hexp, choose_two_pow_add_zmod2 K (2 * (a - k)) (a - k) (by omega),
          choose_two_mul_self_zmod2 (a - k) (by omega), zero_smul]
      · simp [hka_le]
    · intro ha; exact (ha (Finset.mem_range.mpr (by omega))).elim
  -- Evaluate LHS
  have hlhs_eval :
      ((1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 ^ K - 2 * b) *
        ∑ j ∈ Finset.range (N + 1),
          ((1 + Polynomial.X : Polynomial (PolyRing m)) ^ (N - j) * Polynomial.X ^ (2 * j)) *
            Polynomial.C (sqOp m (N - j) (sqOp m j f))).coeff a =
      ∑ j ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • sqOp m (a + b - j) (sqOp m j f) := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hsub : Finset.range (a / 2 + 1) ⊆ Finset.range (N + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : 2 * j ≤ a := by
        have := Finset.mem_range.mp hj; omega
      have hterm :
          (1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 ^ K - 2 * b) *
            (((1 + Polynomial.X) ^ (N - j) * Polynomial.X ^ (2 * j)) *
              Polynomial.C (sqOp m (N - j) (sqOp m j f))) =
          Polynomial.X ^ (2 * j) * ((1 + Polynomial.X) ^ (2 ^ K - 2 * b + (N - j)) *
            Polynomial.C (sqOp m (N - j) (sqOp m j f))) := by
        rw [pow_add]; ring
      rw [hterm, Polynomial.coeff_X_pow_mul']
      simp only [hjle, ↓reduceIte, Polynomial.coeff_mul_C, coeff_one_add_X_pow, hcast_smul]
      congr 1
      by_cases hcase : a < b + j
      · have hexp : 2 ^ K - 2 * b + (N - j) = 2 ^ K - (b + j - a) := by omega
        rw [hexp, choose_two_pow_sub_zmod2 K (b + j - a) (by omega) (by omega) (a - 2 * j) (by omega)]
        congr 1
        have heq1 : b + j - a + (a - 2 * j) - 1 = b - j - 1 := by omega
        rw [heq1]
      · have hexp : 2 ^ K - 2 * b + (N - j) = 2 ^ K + (a - b - j) := by omega
        rw [hexp, choose_two_pow_add_zmod2 K (a - b - j) (a - 2 * j) (by omega)]
        have hlt1 : a - b - j < a - 2 * j := by omega
        have hlt2 : b - j - 1 < a - 2 * j := by omega
        rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    · intro j _ hjnot
      have hgt : ¬ (2 * j ≤ a) := by
        have := Finset.mem_range.not.mp hjnot; omega
      have hterm :
          (1 + Polynomial.X : Polynomial (PolyRing m)) ^ (2 ^ K - 2 * b) *
            (((1 + Polynomial.X) ^ (N - j) * Polynomial.X ^ (2 * j)) *
              Polynomial.C (sqOp m (N - j) (sqOp m j f))) =
          Polynomial.X ^ (2 * j) * ((1 + Polynomial.X) ^ (2 ^ K - 2 * b + (N - j)) *
            Polynomial.C (sqOp m (N - j) (sqOp m j f))) := by
        rw [pow_add]; ring
      rw [hterm, Polynomial.coeff_X_pow_mul']
      simp [hgt]
  rw [hlhs_eval, hrhs_eval] at hmul
  exact hmul.symm

/-! #### Representation of `WordAlgebra` vanishing on `ademIdeal` -/

noncomputable def rep (m : ℕ) : WordAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (PolyRing m) :=
  FreeAlgebra.lift (ZMod 2) (sqOp m)

lemma rep_Sq (m n : ℕ) : rep m (Sq n) = sqOp m n := by
  simp [rep, Sq]

lemma rep_eq_zero_of_mem_ademIdeal (m : ℕ) {x : WordAlgebra} (hx : x ∈ ademIdeal) :
    rep m x = 0 := by
  have hle : ademIdeal ≤ (⊥ : TwoSidedIdeal (Module.End (ZMod 2) (PolyRing m))).comap (rep m).toRingHom := by
    rw [ademIdeal, TwoSidedIdeal.span_le]
    rintro r (hr | ⟨a, b, hab, rfl⟩)
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      change Sq 0 - 1 ∈ (⊥ : TwoSidedIdeal (Module.End (ZMod 2) (PolyRing m))).comap (rep m).toRingHom
      rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot]
      change rep m (Sq 0 - 1) = 0
      rw [map_sub, rep_Sq, map_one, sqOp_zero]
      exact sub_self _
    · change ademRelation a b ∈ (⊥ : TwoSidedIdeal (Module.End (ZMod 2) (PolyRing m))).comap (rep m).toRingHom
      rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot]
      change rep m (ademRelation a b) = 0
      apply LinearMap.ext
      intro f
      simp only [ademRelation, map_sub, map_mul, map_sum, map_smul, rep_Sq,
        LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.zero_apply]
      rw [sqOp_adem_relation m a b hab f, sub_self]
  have hmem := hle hx
  rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot] at hmem
  exact hmem

noncomputable def sqWordOp (m : ℕ) (I : List ℕ) : PolyRing m →ₗ[ZMod 2] PolyRing m :=
  rep m (sqWord I)

lemma sqWordOp_nil (m : ℕ) : sqWordOp m [] = LinearMap.id := by
  simp [sqWordOp, sqWord_nil]; rfl

lemma sqWordOp_cons (m a : ℕ) (I : List ℕ) :
    sqWordOp m (a :: I) = (sqOp m a).comp (sqWordOp m I) := by
  simp [sqWordOp, sqWord_cons, rep_Sq, Module.End.mul_eq_comp]

lemma sqWordOp_append (m : ℕ) (u v : List ℕ) :
    sqWordOp m (u ++ v) = (sqWordOp m u).comp (sqWordOp m v) := by
  simp [sqWordOp, sqWord_append, Module.End.mul_eq_comp]

/-! ### Section 4: Exact monomial action and Serre-Cartan linear independence -/

lemma totalSq_monomial (m : ℕ) (d : Fin m →₀ ℕ) :
    totalSq m (MvPolynomial.monomial d 1) =
      ∏ i : Fin m, (Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.X i ^ 2)) ^ (d i) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [totalSq]
  · intro i _; simp

lemma coeff_sqOp_monomial (m n : ℕ) (d e : Fin m →₀ ℕ) :
    MvPolynomial.coeff e (sqOp m n (MvPolynomial.monomial d 1)) =
      if (∀ i : Fin m, d i ≤ e i) ∧ (∑ i : Fin m, (e i - d i)) = n then
        ∏ i : Fin m, (Nat.choose (d i) (e i - d i) : ZMod 2)
      else 0 := by
  rw [sqOp_apply, totalSq_monomial]
  have hfactor : ∀ i : Fin m,
      (Polynomial.C (MvPolynomial.X i : PolyRing m) +
        Polynomial.X * Polynomial.C (MvPolynomial.X i ^ 2)) ^ (d i) =
      ∑ k : Finset.range (d i + 1),
        (Polynomial.X ^ k.1 *
          Polynomial.C (((Nat.choose (d i) k.1 : ZMod 2) • (MvPolynomial.X i : PolyRing m) ^ (d i + k.1)))) := by
    intro i
    rw [add_comm, add_pow, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk' : k.1 ≤ d i := by have := Finset.mem_range.mp k.2; omega
    have hpow : (MvPolynomial.X i : PolyRing m) ^ (2 * k.1) * (MvPolynomial.X i) ^ (d i - k.1) =
        (MvPolynomial.X i) ^ (d i + k.1) := by
      rw [← pow_add]; congr 1; omega
    have hnat : ((Nat.choose (d i) k.1 : ℕ) : Polynomial (PolyRing m)) =
        Polynomial.C ((Nat.choose (d i) k.1 : ℕ) : PolyRing m) := by
      rw [Polynomial.C_eq_natCast]
    have hsmul : ((Nat.choose (d i) k.1 : ℕ) : PolyRing m) * (MvPolynomial.X i) ^ (d i + k.1) =
        (Nat.choose (d i) k.1 : ZMod 2) • (MvPolynomial.X i : PolyRing m) ^ (d i + k.1) := by
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← pow_mul, hnat]
    calc
      Polynomial.X ^ k.1 * Polynomial.C (MvPolynomial.X i ^ (2 * k.1)) *
          Polynomial.C (MvPolynomial.X i ^ (d i - k.1)) *
          Polynomial.C ((Nat.choose (d i) k.1 : ℕ) : PolyRing m)
          = Polynomial.X ^ k.1 *
              Polynomial.C (((Nat.choose (d i) k.1 : ℕ) : PolyRing m) *
                (MvPolynomial.X i ^ (2 * k.1) * MvPolynomial.X i ^ (d i - k.1))) := by
            simp only [Polynomial.C_mul]; ring
      _ = Polynomial.X ^ k.1 *
            Polynomial.C ((Nat.choose (d i) k.1 : ZMod 2) • MvPolynomial.X i ^ (d i + k.1)) := by
            rw [hpow, hsmul]
  simp_rw [hfactor]
  rw [Fintype.prod_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  -- Simplify each summand indexed by `c : ∀ i : Fin m, Finset.range (d i + 1)`
  have hterm : ∀ (c : ∀ i : Fin m, Finset.range (d i + 1)),
      MvPolynomial.coeff e
        ((∏ i : Fin m, Polynomial.X ^ (c i).1 *
          Polynomial.C ((Nat.choose (d i) (c i).1 : ZMod 2) •
            (MvPolynomial.X i : PolyRing m) ^ (d i + (c i).1))).coeff n) =
      if (∑ i : Fin m, (c i).1) = n ∧ (∀ i : Fin m, d i + (c i).1 = e i) then
        ∏ i : Fin m, (Nat.choose (d i) (c i).1 : ZMod 2)
      else 0 := by
    intro c
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod]
    have hprod_poly :
        (∏ i : Fin m, ((Nat.choose (d i) (c i).1 : ZMod 2) •
          (MvPolynomial.X i : PolyRing m) ^ (d i + (c i).1))) =
        (∏ i : Fin m, (Nat.choose (d i) (c i).1 : ZMod 2)) •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => d i + (c i).1) (1 : ZMod 2) := by
      simp_rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq, map_one, one_mul]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp
      · intro i _; simp
    rw [hprod_poly, Polynomial.coeff_X_pow_mul']
    by_cases hsum : (∑ i : Fin m, (c i).1) = n
    · rw [if_pos (le_of_eq hsum)]
      have htsub : n - ∑ i : Fin m, (c i).1 = 0 := by omega
      rw [htsub, Polynomial.coeff_C_zero,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases heq : Finsupp.equivFunOnFinite.symm (fun i => d i + (c i).1) = e
      · have hpt : ∀ i : Fin m, d i + (c i).1 = e i := by
          intro i; simpa using congr_arg (fun f : Fin m →₀ ℕ => f i) heq
        rw [if_pos heq, mul_one, if_pos ⟨hsum, hpt⟩]
      · have hnpt : ¬ (∀ i : Fin m, d i + (c i).1 = e i) := by
          intro hpt; apply heq; ext i; simpa using hpt i
        rw [if_neg heq, mul_zero, if_neg (by tauto)]
    · by_cases hle : (∑ i : Fin m, (c i).1) ≤ n
      · have hne0 : n - (∑ i : Fin m, (c i).1) ≠ 0 := by omega
        rw [if_pos hle, Polynomial.coeff_C, if_neg hne0, MvPolynomial.coeff_zero, if_neg (by tauto)]
      · rw [if_neg hle, MvPolynomial.coeff_zero, if_neg (by tauto)]
  simp_rw [hterm]
  by_cases hcond : (∀ i : Fin m, d i ≤ e i) ∧ (∑ i : Fin m, (e i - d i)) = n
  · rw [if_pos hcond]
    by_cases hrange : ∀ i : Fin m, e i - d i < d i + 1
    · let c₀ : ∀ i : Fin m, Finset.range (d i + 1) :=
        fun i => ⟨e i - d i, Finset.mem_range.mpr (hrange i)⟩
      rw [Finset.sum_eq_single c₀]
      · have h1 : (∑ i : Fin m, (c₀ i).1) = n := hcond.2
        have h2 : ∀ i : Fin m, d i + (c₀ i).1 = e i := fun i => by
          have := hcond.1 i; dsimp [c₀]; omega
        rw [if_pos ⟨h1, h2⟩]
      · intro c _ hcne
        rw [if_neg]
        rintro ⟨_, hpt⟩
        apply hcne
        funext i
        apply Subtype.ext
        have := hpt i
        have := hcond.1 i
        dsimp [c₀]; omega
      · intro hnot; exact (hnot (Finset.mem_univ c₀)).elim
    · push Not at hrange
      obtain ⟨i₀, hi₀⟩ := hrange
      have hprod0 : (∏ i : Fin m, (Nat.choose (d i) (e i - d i) : ZMod 2)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hprod0]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      rintro ⟨_, hpt⟩
      have hc := Finset.mem_range.mp (c i₀).2
      have h1 := hpt i₀
      have h2 := hcond.1 i₀
      omega
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    rintro ⟨hsum, hpt⟩
    apply hcond
    refine ⟨fun i => by have := hpt i; omega, ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hpt i; omega

lemma coeff_sqOp_monomial_ne_zero {m n : ℕ} {d e : Fin m →₀ ℕ}
    (h : MvPolynomial.coeff e (sqOp m n (MvPolynomial.monomial d 1)) ≠ 0) :
    (∀ i, d i ≤ e i ∧ e i ≤ 2 * d i) ∧ (∑ i : Fin m, (e i - d i)) = n := by
  rw [coeff_sqOp_monomial] at h
  split_ifs at h with hcond
  · refine ⟨fun i => ⟨hcond.1 i, ?_⟩, hcond.2⟩
    by_contra hgt
    apply h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · exact (h rfl).elim

lemma coeff_sqWordOp_bound (m : ℕ) :
    ∀ (J : List ℕ) (d e : Fin m →₀ ℕ),
      MvPolynomial.coeff e (sqWordOp m J (MvPolynomial.monomial d 1)) ≠ 0 →
      ∀ i, e i ≤ 2 ^ J.length * d i
  | [], d, e, h, i => by
    rw [sqWordOp_nil, LinearMap.id_apply, MvPolynomial.coeff_monomial] at h
    split_ifs at h with hde
    · subst hde; simp
    · exact (h rfl).elim
  | a :: J, d, e, h, i => by
    rw [sqWordOp_cons, LinearMap.comp_apply] at h
    -- Expand `sqWordOp m J (monomial d 1)` into monomials
    have hdecomp : sqWordOp m J (MvPolynomial.monomial d 1) =
        ∑ f ∈ (sqWordOp m J (MvPolynomial.monomial d 1)).support,
          MvPolynomial.coeff f (sqWordOp m J (MvPolynomial.monomial d 1)) • MvPolynomial.monomial f 1 := by
      conv_lhs => rw [MvPolynomial.as_sum (sqWordOp m J (MvPolynomial.monomial d 1))]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hdecomp, map_sum, MvPolynomial.coeff_sum] at h
    obtain ⟨f, hf_supp, hf_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul] at hf_ne
    have hf1 : MvPolynomial.coeff f (sqWordOp m J (MvPolynomial.monomial d 1)) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hf_supp
    have hf2 : MvPolynomial.coeff e (sqOp m a (MvPolynomial.monomial f 1)) ≠ 0 :=
      right_ne_zero_of_mul hf_ne
    have h1 := coeff_sqWordOp_bound m J d f hf1 i
    have h2 := (coeff_sqOp_monomial_ne_zero hf2).1 i
    calc
      e i ≤ 2 * f i := h2.2
      _ ≤ 2 * (2 ^ J.length * d i) := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (a :: J).length * d i := by simp only [List.length_cons, pow_succ']; ring

/-- Excess of an admissible sequence. -/
def excess : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: rest => (a - 2 * b) + excess (b :: rest)

lemma excess_le_cons (a : ℕ) (R : List ℕ) : excess R ≤ excess (a :: R) := by
  cases R with
  | nil => simp [excess]
  | cons b rest => simp [excess]

lemma excess_le_append (L R : List ℕ) : excess R ≤ excess (L ++ R) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    exact le_trans ih (excess_le_cons x (xs ++ R))

/-- Target exponent vector `v(J)` for admissible `J`. -/
noncomputable def targetExp (m : ℕ) : List ℕ → (Fin m →₀ ℕ)
  | [] => Finsupp.equivFunOnFinite.symm (fun _ => 1)
  | a :: R => Finsupp.equivFunOnFinite.symm fun i =>
      if i.1 < excess (a :: R) then 2 * targetExp m R i else 1

lemma targetExp_nil (m : ℕ) (i : Fin m) : targetExp m [] i = 1 := by
  simp [targetExp]

lemma targetExp_cons (m a : ℕ) (R : List ℕ) (i : Fin m) :
    targetExp m (a :: R) i = if i.1 < excess (a :: R) then 2 * targetExp m R i else 1 := by
  simp [targetExp]

lemma targetExp_ge_one (m : ℕ) (J : List ℕ) (i : Fin m) : 1 ≤ targetExp m J i := by
  induction J with
  | nil => simp [targetExp]
  | cons a R ih =>
    rw [targetExp_cons]
    split_ifs <;> omega

lemma targetExp_eq_one_of_ge (m : ℕ) : ∀ (J : List ℕ) (i : Fin m),
    excess J ≤ i.1 → targetExp m J i = 1
  | [], i, _ => targetExp_nil m i
  | a :: R, i, hi => by
    rw [targetExp_cons]
    have hnot : ¬ (i.1 < excess (a :: R)) := by omega
    simp [hnot]

lemma targetExp_append_lt (m : ℕ) : ∀ (L R : List ℕ) (i : Fin m),
    i.1 < excess R → targetExp m (L ++ R) i = 2 ^ L.length * targetExp m R i
  | [], R, i, _ => by simp
  | a :: L, R, i, hi => by
    have hlt : i.1 < excess (a :: (L ++ R)) :=
      lt_of_lt_of_le hi (excess_le_append (a :: L) R)
    simp only [List.cons_append, targetExp_cons, hlt, ↓reduceIte, List.length_cons, pow_succ']
    rw [targetExp_append_lt m L R i hi]
    ring

lemma sum_targetExp_lt_excess (m : ℕ) :
    ∀ (a : ℕ) (R : List ℕ), Admissible (a :: R) → excess (a :: R) ≤ m →
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (a :: R)), targetExp m R i) = a
  | a, [], _, hm => by
    simp only [excess] at hm ⊢
    simp_rw [targetExp_nil]
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun i : Fin m => i.1 < a)).card = a := by
      have hbij : (Finset.univ.filter (fun i : Fin m => i.1 < a)).card = (Finset.range a).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hka := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka⟩, rfl⟩
      rw [hbij, Finset.card_range]
    exact hcard
  | a, b :: rest, hadm, hm => by
    have hchain := hadm.2
    rw [List.isChain_cons_cons] at hchain
    have hab : 2 * b ≤ a := hchain.1
    have hadm' : Admissible (b :: rest) :=
      ⟨fun x hx => hadm.1 x (List.mem_cons_of_mem a hx), hchain.2⟩
    have hm' : excess (b :: rest) ≤ m := le_trans (excess_le_cons a (b :: rest)) hm
    have ih := sum_targetExp_lt_excess m b rest hadm' hm'
    have hsplit :
        Finset.univ.filter (fun i : Fin m => i.1 < excess (a :: b :: rest)) =
        Finset.univ.filter (fun i : Fin m => i.1 < excess (b :: rest)) ∪
        Finset.univ.filter (fun i : Fin m => excess (b :: rest) ≤ i.1 ∧ i.1 < excess (a :: b :: rest)) := by
      have hex_le := excess_le_cons a (b :: rest)
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin m => i.1 < excess (b :: rest)))
        (Finset.univ.filter (fun i : Fin m => excess (b :: rest) ≤ i.1 ∧ i.1 < excess (a :: b :: rest))) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (b :: rest)),
          targetExp m (b :: rest) i) = 2 * b := by
      calc
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (b :: rest)),
            targetExp m (b :: rest) i)
            = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (b :: rest)),
                2 * targetExp m rest i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [targetExp_cons]
              simp [(Finset.mem_filter.mp hi).2]
        _ = 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (b :: rest)),
              targetExp m rest i := by rw [Finset.mul_sum]
        _ = 2 * b := by rw [ih]
    have hpart2 :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => excess (b :: rest) ≤ i.1 ∧ i.1 < excess (a :: b :: rest)),
          targetExp m (b :: rest) i) = a - 2 * b := by
      have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => excess (b :: rest) ≤ i.1 ∧ i.1 < excess (a :: b :: rest)),
          targetExp m (b :: rest) i = 1 := by
        intro i hi
        exact targetExp_eq_one_of_ge m (b :: rest) i (Finset.mem_filter.mp hi).2.1
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij :
          (Finset.univ.filter (fun i : Fin m => excess (b :: rest) ≤ i.1 ∧ i.1 < excess (a :: b :: rest))).card =
          (Finset.Ico (excess (b :: rest)) (excess (a :: b :: rest))).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Ico.mpr h
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' := Finset.mem_Ico.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      rw [hbij, Nat.card_Ico, excess]
      omega
    rw [hpart1, hpart2]
    omega

/-- Lexicographic order on `List ℕ` using `≤` (on reversed lists). -/
def revLexLe (L₁ L₂ : List ℕ) : Prop :=
  L₁ = L₂ ∨ List.Lex (· < ·) L₁.reverse L₂.reverse

lemma revLexLe_snoc {L₁ L₂ : List ℕ} {a₁ a₂ : ℕ}
    (h : revLexLe (L₁ ++ [a₁]) (L₂ ++ [a₂])) :
    a₁ < a₂ ∨ (a₁ = a₂ ∧ revLexLe L₁ L₂) := by
  rcases h with heq | hlex
  · have h1 := List.append_inj_right' heq rfl
    have h2 := List.append_inj_left' heq rfl
    simp only [List.cons.injEq, and_true] at h1
    exact Or.inr ⟨h1, Or.inl h2⟩
  · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] at hlex
    cases hlex with
    | rel hlt => exact Or.inl hlt
    | cons hrest => exact Or.inr ⟨rfl, Or.inr hrest⟩

lemma exists_snoc_of_ne_nil {L : List ℕ} (h : L ≠ []) :
    ∃ L₁ a, L = L₁ ++ [a] :=
  ⟨L.dropLast, L.getLast h, (List.dropLast_append_getLast h).symm⟩

lemma isChain_of_append_right {α : Type*} {r : α → α → Prop} :
    ∀ (u v : List α), (u ++ v).IsChain r → v.IsChain r
  | [], v, h => h
  | _ :: xs, v, h => by
    cases xs with
    | nil =>
      cases v with
      | nil => exact List.IsChain.nil
      | cons y ys =>
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
        exact h.2
    | cons y ys =>
      simp only [List.cons_append, List.isChain_cons_cons] at h
      exact isChain_of_append_right (y :: ys) v h.2

/-- Key Serre-Cartan evaluation lemma: unique detection of `targetExp m (L ++ R)`. -/
lemma coeff_sqWordOp_targetExp (m : ℕ) :
    ∀ (k : ℕ) (L L' R : List ℕ),
      L.length = k → L'.length = k →
      Admissible (L ++ R) → excess (L ++ R) ≤ m →
      revLexLe L' L →
      MvPolynomial.coeff (targetExp m (L ++ R))
        (sqWordOp m L' (MvPolynomial.monomial (targetExp m R) 1)) =
      if L' = L then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro L L' R hL hL' _ _ _
    have h1 : L = [] := List.eq_nil_of_length_eq_zero hL
    have h2 : L' = [] := List.eq_nil_of_length_eq_zero hL'
    subst h1; subst h2
    simp [sqWordOp_nil, MvPolynomial.coeff_monomial]
  | succ k ih =>
    intro L L' R hL hL' hadm hm hlex
    obtain ⟨L₁, a, rfl⟩ := exists_snoc_of_ne_nil (L := L) (by rintro rfl; simp at hL)
    obtain ⟨L'₁, a', rfl⟩ := exists_snoc_of_ne_nil (L := L') (by rintro rfl; simp at hL')
    have hL₁ : L₁.length = k := by simp at hL; omega
    have hL'₁ : L'₁.length = k := by simp at hL'; omega
    have hsnoc := revLexLe_snoc hlex
    have hLR : (L₁ ++ [a]) ++ R = L₁ ++ (a :: R) := by simp
    rw [hLR] at hadm hm ⊢
    rw [sqWordOp_append, LinearMap.comp_apply]
    have hsq_single : sqWordOp m [a'] = sqOp m a' := by
      rw [sqWordOp_cons, sqWordOp_nil, LinearMap.comp_id]
    rw [hsq_single]
    -- Expand `sqOp m a' (monomial (targetExp m R) 1)` into monomials
    let g := sqOp m a' (MvPolynomial.monomial (targetExp m R) 1)
    have hdecomp : g = ∑ d ∈ g.support, MvPolynomial.coeff d g • MvPolynomial.monomial d 1 := by
      conv_lhs => rw [MvPolynomial.as_sum g]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    change MvPolynomial.coeff (targetExp m (L₁ ++ a :: R)) (sqWordOp m L'₁ g) = _
    rw [hdecomp, map_sum, MvPolynomial.coeff_sum]
    have hadm_aR : Admissible (a :: R) :=
      ⟨fun x hx => hadm.1 x (by simp [hx]), isChain_of_append_right L₁ (a :: R) hadm.2⟩
    have hm_aR : excess (a :: R) ≤ m := le_trans (excess_le_append L₁ (a :: R)) hm
    have hsum_a := sum_targetExp_lt_excess m a R hadm_aR hm_aR
    -- Any contributing monomial `d` must satisfy `a ≤ a'` and if `a' = a`, `d = targetExp m (a :: R)`!
    have hcontrib : ∀ d ∈ g.support,
        MvPolynomial.coeff (targetExp m (L₁ ++ a :: R))
          (sqWordOp m L'₁ (MvPolynomial.monomial d 1)) ≠ 0 →
        a ≤ a' ∧ (a' = a → d = targetExp m (a :: R)) := by
      intro d hd hne
      have hd_ne : MvPolynomial.coeff d g ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hstep := coeff_sqOp_monomial_ne_zero hd_ne
      have hbound := coeff_sqWordOp_bound m L'₁ d (targetExp m (L₁ ++ a :: R)) hne
      have hdoubled : ∀ i : Fin m, i.1 < excess (a :: R) → d i = 2 * targetExp m R i := by
        intro i hi
        have h1 := hbound i
        have h2 := targetExp_append_lt m L₁ (a :: R) i hi
        rw [targetExp_cons, if_pos hi] at h2
        rw [h2, hL'₁, hL₁] at h1
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hle_d : 2 * targetExp m R i ≤ d i := Nat.le_of_mul_le_mul_left h1 hpos
        have hd_le : d i ≤ 2 * targetExp m R i := (hstep.1 i).2
        omega
      have hge_a : a ≤ a' := by
        calc
          a = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (a :: R)),
                targetExp m R i := hsum_a.symm
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (a :: R)),
                (d i - targetExp m R i) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hd2 := hdoubled i (Finset.mem_filter.mp hi).2
                omega
          _ ≤ ∑ i : Fin m, (d i - targetExp m R i) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = a' := hstep.2
      refine ⟨hge_a, fun haeq => ?_⟩
      ext i
      rw [targetExp_cons]
      by_cases hi : i.1 < excess (a :: R)
      · rw [if_pos hi]; exact hdoubled i hi
      · rw [if_neg hi]
        -- Since total sum equals `a` and the `< excess (a :: R)` part already sums to `a`,
        -- `d i - targetExp m R i = 0` for `i ≥ excess (a :: R)`!
        have hdiff_zero : d i - targetExp m R i = 0 := by
          have htot : (∑ j : Fin m, (d j - targetExp m R j)) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < excess (a :: R)),
                (d j - targetExp m R j) := by
            calc
              (∑ j : Fin m, (d j - targetExp m R j)) = a' := hstep.2
              _ = a := haeq
              _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < excess (a :: R)),
                    targetExp m R j := hsum_a.symm
              _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < excess (a :: R)),
                    (d j - targetExp m R j) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hd2 := hdoubled j (Finset.mem_filter.mp hj).2
                  omega
          have hcomp :
              (∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (j.1 < excess (a :: R))),
                (d j - targetExp m R j)) = 0 := by
            have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : Fin m => j.1 < excess (a :: R)) (fun j => d j - targetExp m R j)
            omega
          have hi_mem : i ∈ Finset.univ.filter (fun j : Fin m => ¬ (j.1 < excess (a :: R))) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          exact (Finset.sum_eq_zero_iff.mp hcomp) i hi_mem
        have hge := (hstep.1 i).1
        have h1 := targetExp_eq_one_of_ge m R i (le_trans (excess_le_cons a R) (by omega))
        omega
    rcases hsnoc with hlt | ⟨haeq, hlex₁⟩
    · -- Case a' < a: every term is 0, and L'₁ ++ [a'] ≠ L₁ ++ [a]
      have hneq : L'₁ ++ [a'] ≠ L₁ ++ [a] := by
        intro heq
        have := List.append_inj_right' heq rfl
        simp at this; omega
      rw [if_neg hneq]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hne : MvPolynomial.coeff (targetExp m (L₁ ++ a :: R))
          (sqWordOp m L'₁ (MvPolynomial.monomial d 1)) = 0
      · simp [hne]
      · exfalso
        have := (hcontrib d hd hne).1
        omega
    · -- Case a' = a: only d = targetExp m (a :: R) can contribute, with coeff 1 in g!
      subst a'
      have hg_coeff : MvPolynomial.coeff (targetExp m (a :: R)) g = 1 := by
        change MvPolynomial.coeff (targetExp m (a :: R)) (sqOp m a (MvPolynomial.monomial (targetExp m R) 1)) = 1
        rw [coeff_sqOp_monomial]
        have hle : ∀ i : Fin m, targetExp m R i ≤ targetExp m (a :: R) i := by
          intro i
          rw [targetExp_cons]
          split_ifs with hi
          · omega
          · have h1 := targetExp_eq_one_of_ge m R i (le_trans (excess_le_cons a R) (by omega))
            omega
        have hsum_eq : (∑ i : Fin m, (targetExp m (a :: R) i - targetExp m R i)) = a := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin m => i.1 < excess (a :: R))]
          have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (a :: R)),
              (targetExp m (a :: R) i - targetExp m R i)) = a := by
            calc
              (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (a :: R)),
                  (targetExp m (a :: R) i - targetExp m R i))
                  = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < excess (a :: R)),
                      targetExp m R i := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    rw [targetExp_cons, if_pos (Finset.mem_filter.mp hi).2]
                    omega
              _ = a := hsum_a
          have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i.1 < excess (a :: R))),
              (targetExp m (a :: R) i - targetExp m R i)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hni := (Finset.mem_filter.mp hi).2
            rw [targetExp_cons, if_neg hni]
            have hR1 := targetExp_eq_one_of_ge m R i (le_trans (excess_le_cons a R) (by omega))
            omega
          omega
        rw [if_pos ⟨hle, hsum_eq⟩]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [targetExp_cons]
        split_ifs with hi
        · have hsub : 2 * targetExp m R i - targetExp m R i = targetExp m R i := by omega
          rw [hsub, Nat.choose_self, Nat.cast_one]
        · have hR1 := targetExp_eq_one_of_ge m R i (le_trans (excess_le_cons a R) (by omega))
          rw [hR1, tsub_self, Nat.choose_zero_right, Nat.cast_one]
      have hmem_supp : targetExp m (a :: R) ∈ g.support := by
        rw [MvPolynomial.mem_support_iff, hg_coeff]; decide
      rw [Finset.sum_eq_single (targetExp m (a :: R))]
      · rw [LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul, hg_coeff, one_mul]
        have hih := ih L₁ L'₁ (a :: R) hL₁ hL'₁ hadm hm hlex₁
        rw [hih]
        have heq_iff : (L'₁ ++ [a] = L₁ ++ [a]) ↔ (L'₁ = L₁) := by simp
        simp [heq_iff]
      · intro d hd hdne
        rw [LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hne : MvPolynomial.coeff (targetExp m (L₁ ++ a :: R))
            (sqWordOp m L'₁ (MvPolynomial.monomial d 1)) = 0
        · simp [hne]
        · exfalso
          exact hdne ((hcontrib d hd hne).2 rfl)
      · intro hnot; exact (hnot hmem_supp).elim

/-! #### Linear independence of admissible monomials mod `ademIdeal` -/

lemma list_lex_total : ∀ (A B : List ℕ), A = B ∨ List.Lex (· < ·) A B ∨ List.Lex (· < ·) B A
  | [], [] => Or.inl rfl
  | [], _ :: _ => Or.inr (Or.inl List.Lex.nil)
  | _ :: _, [] => Or.inr (Or.inr List.Lex.nil)
  | a :: as, b :: bs => by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact Or.inr (Or.inl (List.Lex.rel hlt))
    · rcases list_lex_total as bs with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (List.Lex.cons h1))
      · exact Or.inr (Or.inr (List.Lex.cons h2))
    · exact Or.inr (Or.inr (List.Lex.rel hgt))

lemma list_lex_trans : ∀ {A B C : List ℕ},
    List.Lex (· < ·) A B → List.Lex (· < ·) B C → List.Lex (· < ·) A C
  | _, _, _, List.Lex.nil, List.Lex.rel _ => List.Lex.nil
  | _, _, _, List.Lex.nil, List.Lex.cons _ => List.Lex.nil
  | _, _, _, List.Lex.rel h1, List.Lex.rel h2 => List.Lex.rel (lt_trans h1 h2)
  | _, _, _, List.Lex.rel h1, List.Lex.cons _ => List.Lex.rel h1
  | _, _, _, List.Lex.cons _, List.Lex.rel h2 => List.Lex.rel h2
  | _, _, _, List.Lex.cons h1, List.Lex.cons h2 => List.Lex.cons (list_lex_trans h1 h2)

lemma revLexLe_total (L₁ L₂ : List ℕ) : revLexLe L₁ L₂ ∨ revLexLe L₂ L₁ := by
  rcases list_lex_total L₁.reverse L₂.reverse with heq | h1 | h2
  · exact Or.inl (Or.inl (List.reverse_injective heq))
  · exact Or.inl (Or.inr h1)
  · exact Or.inr (Or.inr h2)

lemma revLexLe_trans {L₁ L₂ L₃ : List ℕ} (h1 : revLexLe L₁ L₂) (h2 : revLexLe L₂ L₃) :
    revLexLe L₁ L₃ := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (list_lex_trans h1 h2)

lemma exists_max_in_finset (T : Finset (List ℕ)) (hne : T.Nonempty) :
    ∃ J ∈ T, ∀ J' ∈ T, J'.length < J.length ∨ (J'.length = J.length ∧ revLexLe J' J) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at hne
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨J, hJ, hmax⟩ := ih hs
      by_cases hlen : J.length < a.length
      · refine ⟨a, Finset.mem_insert_self a s, fun J' hJ' => ?_⟩
        rcases Finset.mem_insert.mp hJ' with rfl | hJ's
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · rcases hmax J' hJ's with hlt | ⟨heq, _⟩
          · exact Or.inl (lt_trans hlt hlen)
          · exact Or.inl (by omega)
      · by_cases heq : J.length = a.length
        · rcases revLexLe_total a J with haJ | hJa
          · refine ⟨J, Finset.mem_insert_of_mem hJ, fun J' hJ' => ?_⟩
            rcases Finset.mem_insert.mp hJ' with rfl | hJ's
            · exact Or.inr ⟨heq.symm, haJ⟩
            · exact hmax J' hJ's
          · refine ⟨a, Finset.mem_insert_self a s, fun J' hJ' => ?_⟩
            rcases Finset.mem_insert.mp hJ' with rfl | hJ's
            · exact Or.inr ⟨rfl, Or.inl rfl⟩
            · rcases hmax J' hJ's with hlt | ⟨heq', hlex'⟩
              · exact Or.inl (by omega)
              · exact Or.inr ⟨by omega, revLexLe_trans hlex' hJa⟩
        · refine ⟨J, Finset.mem_insert_of_mem hJ, fun J' hJ' => ?_⟩
          rcases Finset.mem_insert.mp hJ' with rfl | hJ's
          · exact Or.inl (by omega)
          · exact hmax J' hJ's
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun J' hJ' => by
        rw [Finset.mem_singleton.mp hJ']; exact Or.inr ⟨rfl, Or.inl rfl⟩⟩

lemma excess_pos_of_admissible :
    ∀ (J : List ℕ), J ≠ [] → Admissible J → 0 < excess J
  | [], hne, _ => (hne rfl).elim
  | [a], _, hadm => hadm.1 a (by simp)
  | a :: b :: rest, _, hadm => by
    have hchain := hadm.2
    rw [List.isChain_cons_cons] at hchain
    have hadm' : Admissible (b :: rest) :=
      ⟨fun x hx => hadm.1 x (List.mem_cons_of_mem a hx), hchain.2⟩
    have hpos := excess_pos_of_admissible (b :: rest) (by simp) hadm'
    simp only [excess]
    omega

lemma targetExp_zero_eq_two_pow (m : ℕ) :
    ∀ (J : List ℕ), J ≠ [] → Admissible J → ∀ (hm : 0 < m),
      targetExp m J ⟨0, hm⟩ = 2 ^ J.length
  | [], hne, _, _ => (hne rfl).elim
  | [a], _, hadm, hm => by
    have ha : 0 < a := hadm.1 a (by simp)
    simp [targetExp, excess, ha]
  | a :: b :: rest, _, hadm, hm => by
    have hchain := hadm.2
    rw [List.isChain_cons_cons] at hchain
    have hadm' : Admissible (b :: rest) :=
      ⟨fun x hx => hadm.1 x (List.mem_cons_of_mem a hx), hchain.2⟩
    have ih := targetExp_zero_eq_two_pow m (b :: rest) (by simp) hadm' hm
    have hex_pos : 0 < excess (a :: b :: rest) :=
      excess_pos_of_admissible (a :: b :: rest) (by simp) hadm
    simp only [targetExp_cons, hex_pos, ↓reduceIte, ih, List.length_cons, pow_succ']

theorem admissible_linear_independent (T : Finset (List ℕ))
    (hT : ∀ J ∈ T, Admissible J)
    (hmem : (∑ J ∈ T, sqWord J) ∈ ademIdeal) :
    T = ∅ := by
  by_contra hne
  obtain ⟨J, hJ, hmax⟩ := exists_max_in_finset T (Finset.nonempty_iff_ne_empty.mpr hne)
  let m := excess J + 1
  have hm_pos : 0 < m := by omega
  have hrep := rep_eq_zero_of_mem_ademIdeal m hmem
  have happ := congr_arg
    (fun φ : Module.End (ZMod 2) (PolyRing m) =>
      MvPolynomial.coeff (targetExp m J) (φ (MvPolynomial.monomial (targetExp m []) 1))) hrep
  simp only [map_sum, LinearMap.sum_apply, LinearMap.zero_apply] at happ
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at happ
  change (∑ J' ∈ T, MvPolynomial.coeff (targetExp m J)
    (sqWordOp m J' (MvPolynomial.monomial (targetExp m []) 1))) = 0 at happ
  rw [Finset.sum_eq_single J] at happ
  · have hJ_val := coeff_sqWordOp_targetExp m J.length J J [] rfl rfl
      (by simpa using hT J hJ) (by simp [m]) (Or.inl rfl)
    simp only [List.append_nil, ↓reduceIte] at hJ_val
    rw [hJ_val] at happ
    revert happ; decide
  · intro J' hJ' hne'
    rcases hmax J' hJ' with hlt | ⟨heq, hlex⟩
    · by_contra hnz
      have hbd := coeff_sqWordOp_bound m J' (targetExp m []) (targetExp m J) hnz ⟨0, hm_pos⟩
      rw [targetExp_nil, mul_one] at hbd
      have hJne : J ≠ [] := by
        intro hnil; simp [hnil] at hlt
      rw [targetExp_zero_eq_two_pow m J hJne (hT J hJ) hm_pos] at hbd
      have hpow : 2 ^ J'.length < 2 ^ J.length := Nat.pow_lt_pow_right (by omega) hlt
      omega
    · have hval := coeff_sqWordOp_targetExp m J.length J J' [] rfl heq
        (by simpa using hT J hJ) (by simp [m]) hlex
      simpa [List.append_nil, hne'] using hval
  · intro hnot; exact (hnot hJ).elim

end OMA.P_mo_497814

theorem OMA.solution : type_of% @OMA.S_mo_497814.main := by
  intro n I support hIne hadmI hadmS hmem J hJ hlen
  open OMA.S_mo_497814 OMA.P_mo_497814 in
  obtain ⟨S, hS, hSmem⟩ := exists_good_expansion_of_Sq_mul n I hIne hadmI
  have hdiff : (∑ K ∈ S, sqWord K) - (∑ K ∈ support, sqWord K) ∈ ademIdeal := by
    have h := ademIdeal.sub_mem hmem hSmem
    have hEq :
        (Sq n * sqWord I - ∑ K ∈ support, sqWord K) - (Sq n * sqWord I - ∑ K ∈ S, sqWord K) =
        (∑ K ∈ S, sqWord K) - (∑ K ∈ support, sqWord K) := by
      abel
    rwa [hEq] at h
  rw [zmod2_sub_eq_add, sum_symmDiff_zmod2] at hdiff
  have hsym_adm : ∀ K ∈ symmDiff S support, Admissible K := by
    intro K hK
    rw [Finset.mem_symmDiff] at hK
    rcases hK with ⟨hKS, _⟩ | ⟨hKsup, _⟩
    · exact (hS K hKS).1
    · exact hadmS K hKsup
  have hempty := admissible_linear_independent (symmDiff S support) hsym_adm hdiff
  have hJS : J ∈ S := by
    by_contra hnot
    have hmem_sym : J ∈ symmDiff S support := Finset.mem_symmDiff.mpr (Or.inr ⟨hJ, hnot⟩)
    rw [hempty] at hmem_sym
    simp at hmem_sym
  have hgood := (hS J hJS).2
  rcases hgood.2 with ⟨_, hall⟩ | ⟨hlen', _⟩
  · have hJne : J ≠ [] := by
      intro hnil; subst hnil; simp at hlen; exact hIne (List.eq_nil_of_length_eq_zero hlen.symm)
    have hpos : 0 < J.length := List.length_pos_of_ne_nil hJne
    have hlast := hall (J.length - 1) (by omega)
    have hdrop : J.drop (J.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.sum_nil, add_zero] at hlast
    have hget : J.getLast?.getD 0 = J[J.length - 1]'(by omega) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getElem?_eq_getElem (by omega : J.length - 1 < J.length)]
    rw [hget]
    exact hlast
  · omega
