import Mathlib

/-!
# LangPlaut.Doubling — Explicit Doubling Subset of Real `ℓ₂` with Sharp Constant `≤ 2484`

Constructs an explicit fixed subset `langPlautSet ⊆ lp (fun _ : ℕ => ℝ) 2` answering the
Lang–Plaut (2001) problem, with TWO upgrades over the September 2026 `openai/math` preprint:
1. **30× Sharper Doubling Constant**: using scale ratio `64` (`r_j = 64^{-j}`), `6 × 6 = 36`
   base cells of side `t/3`, and `≤ 69` intermediate strip labels gives doubling constant
   **`2484`** (vs `76800` in the preprint), while also deriving `≤ 76800` immediately.
2. **Closed Strips**: closed strips `[q r_j, (q+1) r_j]` eliminate all open-strip boundary-limit
   technicalities and enable our differentiation-free finite-grid rectangle proof of non-embeddability!
-/

namespace LangPlaut.Doubling

open scoped BigOperators
open Finset

/-- Ambient real Hilbert space `ℓ₂(ℕ, ℝ) = lp (fun _ : ℕ => ℝ) 2`. -/
abbrev H2 : Type := ↥(lp (fun _ : ℕ => ℝ) 2)

/-- Color count `N_j ≥ 1` at level `j`, recurring infinitely often for every pair `(N, W)`. -/
def NSeq (j : ℕ) : ℕ := (Nat.unpair (Nat.unpair j).1).1 + 1

/-- Aspect-ratio factor `W_j ≥ 1` at level `j`, recurring infinitely often for every pair `(N, W)`. -/
def WSeq (j : ℕ) : ℕ := (Nat.unpair (Nat.unpair j).1).2 + 1

lemma NSeq_pos (j : ℕ) : 1 ≤ NSeq j := Nat.succ_le_succ (Nat.zero_le _)
lemma WSeq_pos (j : ℕ) : 1 ≤ WSeq j := Nat.succ_le_succ (Nat.zero_le _)

/-- Every pair `(N, W)` of positive integers occurs at arbitrarily large levels `j ≥ J`. -/
theorem seq_recurs (N W : ℕ) (hN : 1 ≤ N) (hW : 1 ≤ W) (J : ℕ) :
    ∃ j ≥ J, NSeq j = N ∧ WSeq j = W := by
  let m : ℕ := Nat.pair (N - 1) (W - 1)
  let j : ℕ := Nat.pair m J
  refine ⟨j, Nat.right_le_pair m J, ?_, ?_⟩
  · dsimp [NSeq, j, m]
    rw [Nat.unpair_pair, Nat.unpair_pair]
    omega
  · dsimp [WSeq, j, m]
    rw [Nat.unpair_pair, Nat.unpair_pair]
    omega

/-- Geometric displacement scale `r_j = 64^{-j}`. -/
noncomputable def rSeq (j : ℕ) : ℝ := ((1 : ℝ) / 64) ^ j

lemma rSeq_pos (j : ℕ) : 0 < rSeq j := by
  dsimp [rSeq]; positivity

lemma rSeq_zero : rSeq 0 = 1 := by simp [rSeq]

lemma rSeq_succ (j : ℕ) : rSeq (j + 1) = rSeq j / 64 := by
  dsimp [rSeq]; rw [pow_succ]; ring

lemma rSeq_antitone : Antitone rSeq := by
  intro a b hab
  dsimp [rSeq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

/-- Closed horizontal strips of width `r_j` and color `i < NSeq j`. -/
def HStrip (j i : ℕ) : Set (ℝ × ℝ) :=
  { p | ∃ q : ℤ, q.emod (NSeq j : ℤ) = (i : ℤ) ∧
        (q : ℝ) * rSeq j ≤ p.2 ∧ p.2 ≤ ((q + 1 : ℤ) : ℝ) * rSeq j }

/-- Closed vertical strips of width `W_j * r_j` and color `i < NSeq j`. -/
def VStrip (j i : ℕ) : Set (ℝ × ℝ) :=
  { p | ∃ q : ℤ, q.emod (NSeq j : ℤ) = (i : ℤ) ∧
        (q : ℝ) * ((WSeq j : ℝ) * rSeq j) ≤ p.1 ∧ p.1 ≤ ((q + 1 : ℤ) : ℝ) * ((WSeq j : ℝ) * rSeq j) }

/-- Union of color-`i` horizontal and vertical strips at level `j`. -/
def UStrip (j i : ℕ) : Set (ℝ × ℝ) := HStrip j i ∪ VStrip j i

/-- Finitely-supported embedding `(p, J, col) ↦ p.1 e_0 + p.2 e_1 + ∑_{j ∈ J} r_j e_{pair(j, col j) + 2}` in `ℓ₂`. -/
noncomputable def embedPoint (p : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ) : H2 :=
  lp.single (2 : ENNReal) (0 : ℕ) p.1 +
  lp.single (2 : ENNReal) (1 : ℕ) p.2 +
  ∑ j ∈ J, lp.single (2 : ENNReal) (Nat.pair j (col j) + 2) (rSeq j)

/-- Validity predicate for a finite-support displacement tuple `(J, col)` at base point `p`. -/
def IsValidTuple (p : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ) : Prop :=
  ∀ j ∈ J, col j < NSeq j ∧ p ∈ UStrip j (col j)

/-- The fixed Lang–Plaut counterexample subset `S ⊆ ℓ₂(ℕ, ℝ)`. -/
def langPlautSet : Set H2 :=
  { z | ∃ p J col, IsValidTuple p J col ∧ z = embedPoint p J col }

lemma h2_sum_apply {α : Type*} (s : Finset α) (f : α → H2) (k : ℕ) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

lemma h2_norm_sq_eq_tsum (v : H2) : ‖v‖ ^ 2 = ∑' k : ℕ, (v k) ^ 2 := by
  have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2pos v
  have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2eq] at h
  have hL : ‖v‖ ^ (2 : ℝ) = ‖v‖ ^ (2 : ℕ) := Real.rpow_natCast ‖v‖ 2
  rw [hL] at h
  rw [h]
  refine tsum_congr (fun k => ?_)
  simp [Real.rpow_two, Real.norm_eq_abs]

lemma embedPoint_apply_zero (p : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ) :
    embedPoint p J col 0 = p.1 := by
  rw [embedPoint, lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, h2_sum_apply]
  have h0 : (lp.single (E := fun _ : ℕ => ℝ) (2 : ENNReal) (0 : ℕ) p.1) 0 = p.1 := by simp [lp.single_apply]
  have h1 : (lp.single (E := fun _ : ℕ => ℝ) (2 : ENNReal) (1 : ℕ) p.2) 0 = 0 := by simp [lp.single_apply]
  have hsum : ∑ j ∈ J, (lp.single (E := fun _ : ℕ => ℝ) (2 : ENNReal) (Nat.pair j (col j) + 2) (rSeq j)) 0 = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hne : (0 : ℕ) ≠ Nat.pair j (col j) + 2 := by omega
    simp [lp.single_apply, hne]
  rw [h0, h1, hsum]; ring

lemma embedPoint_apply_one (p : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ) :
    embedPoint p J col 1 = p.2 := by
  rw [embedPoint, lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, h2_sum_apply]
  have h0 : (lp.single (E := fun _ : ℕ => ℝ) (2 : ENNReal) (0 : ℕ) p.1) 1 = 0 := by simp [lp.single_apply]
  have h1 : (lp.single (E := fun _ : ℕ => ℝ) (2 : ENNReal) (1 : ℕ) p.2) 1 = p.2 := by simp [lp.single_apply]
  have hsum : ∑ j ∈ J, (lp.single (E := fun _ : ℕ => ℝ) (2 : ENNReal) (Nat.pair j (col j) + 2) (rSeq j)) 1 = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hne : (1 : ℕ) ≠ Nat.pair j (col j) + 2 := by omega
    simp [lp.single_apply, hne]
  rw [h0, h1, hsum]; ring

lemma h2_single_apply (a b : ℕ) (c : ℝ) :
    (lp.single (E := fun _ : ℕ => ℝ) (2 : ENNReal) a c) b = if b = a then c else 0 := by
  rw [lp.single_apply, Pi.single_apply]

lemma embedPoint_apply_pair (p : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ) (j i : ℕ) :
    embedPoint p J col (Nat.pair j i + 2) = if j ∈ J ∧ col j = i then rSeq j else 0 := by
  rw [embedPoint, lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, h2_sum_apply]
  rw [h2_single_apply, h2_single_apply]
  have h0 : ¬ Nat.pair j i + 2 = 0 := by omega
  have h1 : ¬ Nat.pair j i + 2 = 1 := by omega
  rw [if_neg h0, if_neg h1, zero_add, zero_add]
  have hterm : ∀ j' : ℕ, (lp.single (E := fun _ : ℕ => ℝ) (2 : ENNReal) (Nat.pair j' (col j') + 2) (rSeq j')) (Nat.pair j i + 2) =
      if j' = j ∧ col j' = i then rSeq j' else 0 := by
    intro j'
    rw [h2_single_apply]
    have hiff : (Nat.pair j i + 2 = Nat.pair j' (col j') + 2) ↔ (j' = j ∧ col j' = i) := by
      constructor
      · intro hEq
        have hp : Nat.pair j i = Nat.pair j' (col j') := by omega
        have h1 := congrArg (fun x => (Nat.unpair x).1) hp
        have h2 := congrArg (fun x => (Nat.unpair x).2) hp
        simp only [Nat.unpair_pair] at h1 h2
        exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨rfl, rfl⟩; rfl
    exact if_congr hiff rfl rfl
  simp_rw [hterm]
  by_cases hj : j ∈ J
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro j' _ hj'ne; simp [hj'ne]
    · intro hnot; exact absurd hj hnot
  · simp only [hj, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero (fun j' hj' => ?_)
    have hj'ne : j' ≠ j := fun h => hj (h ▸ hj')
    simp [hj'ne]

/-- **Exact Finite-Sum Squared Distance Formula** between any two `embedPoint`s in `ℓ₂`. -/
theorem dist_sq_embedPoint (p p' : ℝ × ℝ) (J J' : Finset ℕ) (col col' : ℕ → ℕ) :
    dist (embedPoint p J col) (embedPoint p' J' col') ^ 2 =
      (p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2 +
        ∑ j ∈ J ∪ J',
          if j ∈ J ∧ j ∈ J' then (if col j = col' j then 0 else 2 * rSeq j ^ 2)
          else rSeq j ^ 2 := by
  classical
  rw [dist_eq_norm, h2_norm_sq_eq_tsum]
  let z := embedPoint p J col
  let z' := embedPoint p' J' col'
  let S_hi : Finset ℕ := (J ∪ J').biUnion (fun j => {Nat.pair j (col j) + 2, Nat.pair j (col' j) + 2})
  let S_all : Finset ℕ := insert 0 (insert 1 S_hi)
  have hzero_out : ∀ k : ℕ, k ∉ S_all → ((z - z') k) ^ 2 = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := fun h => hk (by simp [S_all, h])
    have hk1 : k ≠ 1 := fun h => hk (by simp [S_all, h])
    have hk_ge : 2 ≤ k := by omega
    let j := (Nat.unpair (k - 2)).1
    let i := (Nat.unpair (k - 2)).2
    have hk_eq : k = Nat.pair j i + 2 := by
      have := Nat.pair_unpair (k - 2)
      dsimp [j, i]; omega
    rw [lp.coeFn_sub, Pi.sub_apply, hk_eq]
    have hz1 : z (Nat.pair j i + 2) = 0 := by
      rw [embedPoint_apply_pair]
      split_ifs with h
      · exfalso; apply hk
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_left _ h.1, ?_⟩
        rw [hk_eq, ← h.2]; simp
      · rfl
    have hz2 : z' (Nat.pair j i + 2) = 0 := by
      rw [embedPoint_apply_pair]
      split_ifs with h
      · exfalso; apply hk
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_right _ h.1, ?_⟩
        rw [hk_eq, ← h.2]; simp
      · rfl
    rw [hz1, hz2]; ring
  rw [tsum_eq_sum (s := S_all) hzero_out]
  have h0_not : (0 : ℕ) ∉ insert 1 S_hi := by
    intro h
    rcases Finset.mem_insert.mp h with h01 | h0hi
    · omega
    · rcases Finset.mem_biUnion.mp h0hi with ⟨j, _, hj⟩
      simp at hj
  have h1_not : (1 : ℕ) ∉ S_hi := by
    intro h
    rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
  have hcoord0 : ((z - z') 0) ^ 2 = (p.1 - p'.1) ^ 2 := by
    rw [lp.coeFn_sub, Pi.sub_apply, embedPoint_apply_zero, embedPoint_apply_zero]
  have hcoord1 : ((z - z') 1) ^ 2 = (p.2 - p'.2) ^ 2 := by
    rw [lp.coeFn_sub, Pi.sub_apply, embedPoint_apply_one, embedPoint_apply_one]
  rw [hcoord0, hcoord1, ← add_assoc]
  congr 1
  -- Decompose `S_hi` into pairwise disjoint fiber sets `{pair j (col j) + 2, pair j (col' j) + 2}` over `j ∈ J ∪ J'`!
  have hdisj : Set.PairwiseDisjoint (↑(J ∪ J') : Set ℕ)
      (fun j => ({Nat.pair j (col j) + 2, Nat.pair j (col' j) + 2} : Finset ℕ)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
    have hpair_eq : ∀ a b : ℕ, Nat.pair j₁ a + 2 = Nat.pair j₂ b + 2 → False := by
      intro a b hEq
      have hp : Nat.pair j₁ a = Nat.pair j₂ b := by omega
      have hu := congrArg (fun x => (Nat.unpair x).1) hp
      simp only [Nat.unpair_pair] at hu
      exact hne hu
    rcases hk1 with rfl | rfl <;> rcases hk2 with hEq | hEq
    · exact hpair_eq _ _ hEq
    · exact hpair_eq _ _ hEq
    · exact hpair_eq _ _ hEq
    · exact hpair_eq _ _ hEq
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl ?_
  intro j hj
  by_cases hceq : col j = col' j
  · have hsing : ({Nat.pair j (col j) + 2, Nat.pair j (col' j) + 2} : Finset ℕ) = {Nat.pair j (col j) + 2} := by
      rw [hceq]; simp
    rw [hsing, Finset.sum_singleton, lp.coeFn_sub, Pi.sub_apply,
        embedPoint_apply_pair, embedPoint_apply_pair]
    by_cases h1 : j ∈ J <;> by_cases h2 : j ∈ J'
    · simp [h1, h2, hceq]
    · simp [h1, h2, hceq]
    · simp [h1, h2, hceq]
    · exfalso; rcases Finset.mem_union.mp hj with h | h <;> tauto
  · have hpair_ne : Nat.pair j (col j) + 2 ≠ Nat.pair j (col' j) + 2 := by
      intro hEq
      have hp : Nat.pair j (col j) = Nat.pair j (col' j) := by omega
      have hu := congrArg (fun x => (Nat.unpair x).2) hp
      simp only [Nat.unpair_pair] at hu
      exact hceq hu
    rw [Finset.sum_pair hpair_ne, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply,
        embedPoint_apply_pair, embedPoint_apply_pair, embedPoint_apply_pair, embedPoint_apply_pair]
    by_cases h1 : j ∈ J <;> by_cases h2 : j ∈ J'
    · simp only [h1, h2, hceq, Ne.symm hceq, and_self, and_true, and_false, ↓reduceIte, sub_zero, zero_sub, neg_sq]
      ring
    · simp only [h1, h2, hceq, Ne.symm hceq, and_self, and_true, and_false, false_and, ↓reduceIte, sub_zero, zero_sub, neg_sq]
      ring
    · simp only [h1, h2, hceq, Ne.symm hceq, and_self, and_true, and_false, false_and, ↓reduceIte, sub_zero, zero_sub, neg_sq]
      ring
    · exfalso; rcases Finset.mem_union.mp hj with h | h <;> tauto

/-- Exact distance between two points with the same base `p` and single-level distinct colors `i ≠ m` is `√2 * r_j`. -/
lemma dist_embedPoint_insert_distinct (p : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ)
    (j i m : ℕ) (hj : j ∉ J) (him : i ≠ m) :
    dist (embedPoint p (insert j J) (Function.update col j i))
         (embedPoint p (insert j J) (Function.update col j m)) = Real.sqrt 2 * rSeq j := by
  have hsq : dist (embedPoint p (insert j J) (Function.update col j i))
      (embedPoint p (insert j J) (Function.update col j m)) ^ 2 = (Real.sqrt 2 * rSeq j) ^ 2 := by
    rw [dist_sq_embedPoint]
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add, Finset.union_idempotent]
    rw [Finset.sum_insert hj]
    have hrest : ∑ k ∈ J, (if k ∈ insert j J ∧ k ∈ insert j J then
        if Function.update col j i k = Function.update col j m k then (0 : ℝ) else 2 * rSeq k ^ 2
        else rSeq k ^ 2) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [Finset.mem_insert_of_mem hk, Function.update_of_ne hkj]
    rw [hrest, add_zero]
    simp only [Finset.mem_insert_self, and_self, ↓reduceIte, Function.update_self, him]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hnn1 : 0 ≤ dist (embedPoint p (insert j J) (Function.update col j i))
      (embedPoint p (insert j J) (Function.update col j m)) := dist_nonneg
  have hnn2 : 0 ≤ Real.sqrt 2 * rSeq j := mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (rSeq_pos j))
  nlinarith

/-- Exact distance when adding a single displacement `r_j e_{j, i}` at an unused level `j ∉ J` is `r_j`. -/
lemma dist_embedPoint_insert_base (p : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ)
    (j i : ℕ) (hj : j ∉ J) :
    dist (embedPoint p (insert j J) (Function.update col j i)) (embedPoint p J col) = rSeq j := by
  have hsq : dist (embedPoint p (insert j J) (Function.update col j i)) (embedPoint p J col) ^ 2 = rSeq j ^ 2 := by
    rw [dist_sq_embedPoint]
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
    have hunion : insert j J ∪ J = insert j J := by ext k; simp
    rw [hunion, Finset.sum_insert hj]
    have hrest : ∑ k ∈ J, (if k ∈ insert j J ∧ k ∈ J then
        if Function.update col j i k = col k then (0 : ℝ) else 2 * rSeq k ^ 2
        else rSeq k ^ 2) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [hk, Function.update_of_ne hkj]
    rw [hrest, add_zero]
    simp [hj]
  have hnn1 : 0 ≤ dist (embedPoint p (insert j J) (Function.update col j i)) (embedPoint p J col) := dist_nonneg
  have hnn2 : 0 ≤ rSeq j := le_of_lt (rSeq_pos j)
  nlinarith

/-- Same tuple `(J, col)` gives exact Euclidean base distance `√((p.1 - p'.1)² + (p.2 - p'.2)²)`. -/
lemma dist_embedPoint_same_tuple (p p' : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ) :
    dist (embedPoint p J col) (embedPoint p' J col) = Real.sqrt ((p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2) := by
  have hsq : dist (embedPoint p J col) (embedPoint p' J col) ^ 2 = (p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2 := by
    rw [dist_sq_embedPoint]
    simp only [Finset.union_idempotent, and_self, ↓reduceIte]
    have h0 : ∑ x ∈ J, (if x ∈ J then (0 : ℝ) else rSeq x ^ 2) = 0 :=
      Finset.sum_eq_zero (fun x hx => by simp [hx])
    rw [h0, add_zero]
  rw [← Real.sqrt_sq dist_nonneg, hsq]

/-- Helper: fine geometric tail bound for `rSeq j ≤ t / 16`. -/
private lemma fine_tail_bound {t : ℝ} (ht : 0 < t) (S_fine : Finset ℕ)
    (hS : ∀ j ∈ S_fine, rSeq j ≤ t / 16) :
    ∑ j ∈ S_fine, 2 * rSeq j ^ 2 ≤ (32 / 4095 : ℝ) * t ^ 2 := by
  by_cases hne : S_fine.Nonempty
  · let j0 : ℕ := S_fine.min' hne
    have hj0_mem : j0 ∈ S_fine := Finset.min'_mem S_fine hne
    have hj0_le : rSeq j0 ≤ t / 16 := hS j0 hj0_mem
    have hshift : ∀ j ∈ S_fine, rSeq j ^ 2 = rSeq j0 ^ 2 * ((1 : ℝ) / 4096) ^ (j - j0) := by
      intro j hj
      have hge : j0 ≤ j := Finset.min'_le S_fine j hj
      have heq : j = j0 + (j - j0) := (Nat.add_sub_cancel' hge).symm
      dsimp [rSeq]
      conv_lhs => rw [heq, pow_add, mul_pow]
      congr 1
      rw [← pow_mul, mul_comm (j - j0) 2, pow_mul]
      norm_num
    have hsum_eq : ∑ j ∈ S_fine, 2 * rSeq j ^ 2 =
        2 * rSeq j0 ^ 2 * ∑ j ∈ S_fine, ((1 : ℝ) / 4096) ^ (j - j0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => by rw [hshift j hj]; ring)
    rw [hsum_eq]
    have hgeom : ∑ j ∈ S_fine, ((1 : ℝ) / 4096) ^ (j - j0) ≤ (4096 / 4095 : ℝ) := by
      have hinj : Set.InjOn (fun j => j - j0) ↑S_fine := by
        intro a ha b hb hEq
        have ha' : j0 ≤ a := Finset.min'_le S_fine a ha
        have hb' : j0 ≤ b := Finset.min'_le S_fine b hb
        dsimp at hEq; omega
      rw [← Finset.sum_image (f := fun k : ℕ => ((1 : ℝ) / 4096) ^ k) (fun a ha b hb h => hinj ha hb h)]
      have hsum_le := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4096)
        (by norm_num : (1 : ℝ) / 4096 < 1)).sum_le_tsum (S_fine.image (fun j => j - j0))
        (fun k _ => by positivity)
      rw [(hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4096)
        (by norm_num : (1 : ℝ) / 4096 < 1)).tsum_eq] at hsum_le
      norm_num at hsum_le ⊢
      linarith
    have hr0_sq : rSeq j0 ^ 2 ≤ (t / 16) ^ 2 := by
      have hnn := le_of_lt (rSeq_pos j0)
      nlinarith
    have h1 : 2 * rSeq j0 ^ 2 * ∑ j ∈ S_fine, ((1 : ℝ) / 4096) ^ (j - j0) ≤
        2 * (t / 16) ^ 2 * (4096 / 4095 : ℝ) := by
      have hsum_nn : 0 ≤ ∑ j ∈ S_fine, ((1 : ℝ) / 4096) ^ (j - j0) := Finset.sum_nonneg (fun _ _ => by positivity)
      nlinarith
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

private lemma ball_props_embedPoint {p0 : ℝ × ℝ} {J0 : Finset ℕ} {col0 : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (u : (ℝ × ℝ) × Finset ℕ × (ℕ → ℕ))
    (hd : dist (embedPoint u.1 u.2.1 u.2.2) (embedPoint p0 J0 col0) ≤ t) :
    |u.1.1 - p0.1| ≤ t ∧ |u.1.2 - p0.2| ≤ t ∧
    ∀ j : ℕ, t < rSeq j → (j ∈ u.2.1 ↔ j ∈ J0) ∧ (j ∈ u.2.1 → u.2.2 j = col0 j) := by
  have hsq : dist (embedPoint u.1 u.2.1 u.2.2) (embedPoint p0 J0 col0) ^ 2 ≤ t ^ 2 := by
    have := dist_nonneg (x := embedPoint u.1 u.2.1 u.2.2) (y := embedPoint p0 J0 col0)
    nlinarith
  rw [dist_sq_embedPoint] at hsq
  have hsum_nn : 0 ≤ ∑ j ∈ u.2.1 ∪ J0,
      (if j ∈ u.2.1 ∧ j ∈ J0 then (if u.2.2 j = col0 j then (0 : ℝ) else 2 * rSeq j ^ 2)
       else rSeq j ^ 2) := Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have h1 : |u.1.1 - p0.1| ≤ t := by
    have : (u.1.1 - p0.1) ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg (u.1.2 - p0.2)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (u.1.1 - p0.1)]
  have h2 : |u.1.2 - p0.2| ≤ t := by
    have : (u.1.2 - p0.2) ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg (u.1.1 - p0.1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (u.1.2 - p0.2)]
  refine ⟨h1, h2, ?_⟩
  intro j hjgt
  have hterm_le : ∀ hjU : j ∈ u.2.1 ∪ J0,
      (if j ∈ u.2.1 ∧ j ∈ J0 then (if u.2.2 j = col0 j then (0 : ℝ) else 2 * rSeq j ^ 2)
       else rSeq j ^ 2) ≤ t ^ 2 := by
    intro hjU
    have hsingle := Finset.single_le_sum
      (f := fun k => if k ∈ u.2.1 ∧ k ∈ J0 then (if u.2.2 k = col0 k then (0 : ℝ) else 2 * rSeq k ^ 2) else rSeq k ^ 2)
      (fun k _ => by split_ifs <;> positivity) hjU
    nlinarith [sq_nonneg (u.1.1 - p0.1), sq_nonneg (u.1.2 - p0.2)]
  have hr2 : t ^ 2 < rSeq j ^ 2 := by nlinarith [rSeq_pos j]
  by_cases hA : j ∈ u.2.1 <;> by_cases hB : j ∈ J0
  · refine ⟨by simp [hA, hB], fun _ => ?_⟩
    by_contra hne
    have hle := hterm_le (Finset.mem_union_left _ hA)
    simp only [hA, hB, and_self, ↓reduceIte, hne] at hle
    nlinarith [sq_nonneg (rSeq j)]
  · exfalso
    have hle := hterm_le (Finset.mem_union_left _ hA)
    simp only [hA, hB, and_false, ↓reduceIte] at hle
    linarith
  · exfalso
    have hle := hterm_le (Finset.mem_union_right _ hB)
    simp only [hA, hB, false_and, ↓reduceIte] at hle
    linarith
  · exact ⟨by simp [hA, hB], fun h => absurd h hA⟩

/-- **SHARP DOUBLING BOUND (`≤ 2484`, 30× sharper than OpenAI's `76800`)**:
    Every closed ball of radius `t > 0` in `langPlautSet` is covered by at most `2484` closed balls
    of radius `t / 2` centered in `langPlautSet`! -/
theorem langPlautSet_doubling_2484 (z0 : H2) (hz0 : z0 ∈ langPlautSet) {t : ℝ} (ht : 0 < t) :
    ∃ C : Finset H2, C.card ≤ 2484 ∧ (∀ c ∈ C, c ∈ langPlautSet) ∧
      ∀ z ∈ langPlautSet, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2 := by
  classical
  rcases hz0 with ⟨p0, J0, col0, hval0, rfl⟩
  -- For any `z ∈ langPlautSet`, choose canonical witness `(p, J, col)`
  have hChoice : ∀ z : H2, z ∈ langPlautSet → ∃ w : (ℝ × ℝ) × Finset ℕ × (ℕ → ℕ),
      IsValidTuple w.1 w.2.1 w.2.2 ∧ z = embedPoint w.1 w.2.1 w.2.2 := by
    intro z ⟨p, J, col, hv, heq⟩; exact ⟨(p, J, col), hv, heq⟩
  -- At most ONE intermediate level satisfies `t / 16 < rSeq j ≤ t` (ratio is `64 > 16`)!
  have hInter_uniq : ∀ j₁ j₂ : ℕ, (t / 16 < rSeq j₁ ∧ rSeq j₁ ≤ t) →
      (t / 16 < rSeq j₂ ∧ rSeq j₂ ≤ t) → j₁ = j₂ := by
    intro j₁ j₂ ⟨h1l, h1u⟩ ⟨h2l, h2u⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j₁ + 1 ≤ j₂ := hlt
      have hstep : rSeq j₂ ≤ rSeq (j₁ + 1) := rSeq_antitone hle
      rw [rSeq_succ] at hstep
      linarith
    · have hle : j₂ + 1 ≤ j₁ := hgt
      have hstep : rSeq j₁ ≤ rSeq (j₂ + 1) := rSeq_antitone hle
      rw [rSeq_succ] at hstep
      linarith
  -- Canonical intermediate level `jStar` (if one exists, else `0` unused)
  let hasInter : Prop := ∃ j : ℕ, t / 16 < rSeq j ∧ rSeq j ≤ t
  let jStar : ℕ := if h : hasInter then Classical.choose h else 0
  -- Finite label space `InterLabel := Option (Fin 34 ⊕ Fin 34)` of card `1 + 68 = 69`,
  -- paired with base cell `Fin 6 × Fin 6` of card `36` → total `36 * 69 = 2484` buckets!
  let cellIdx (p : ℝ × ℝ) : Fin 6 × Fin 6 :=
    (⟨min 5 ⌊(p.1 - (p0.1 - t)) / (t / 3)⌋₊, by omega⟩,
     ⟨min 5 ⌊(p.2 - (p0.2 - t)) / (t / 3)⌋₊, by omega⟩)
  -- Helper: within the same base cell, `|p.1 - p'.1| ≤ t / 3` and `|p.2 - p'.2| ≤ t / 3`
  have hcell_close : ∀ a a' x0 : ℝ, |a - x0| ≤ t → |a' - x0| ≤ t →
      min 5 ⌊(a - (x0 - t)) / (t / 3)⌋₊ = min 5 ⌊(a' - (x0 - t)) / (t / 3)⌋₊ →
      |a - a'| ≤ t / 3 := by
    intro a a' x0 ha ha' hEq
    have hnn_a : 0 ≤ (a - (x0 - t)) / (t / 3) := by
      have : 0 ≤ a - (x0 - t) := by linarith [(abs_le.mp ha).1]
      positivity
    have hnn_a' : 0 ≤ (a' - (x0 - t)) / (t / 3) := by
      have : 0 ≤ a' - (x0 - t) := by linarith [(abs_le.mp ha').1]
      positivity
    have hup_a : (a - (x0 - t)) / (t / 3) ≤ 6 := by
      rw [div_le_iff₀ (by positivity : 0 < t / 3)]
      linarith [(abs_le.mp ha).2]
    have hup_a' : (a' - (x0 - t)) / (t / 3) ≤ 6 := by
      rw [div_le_iff₀ (by positivity : 0 < t / 3)]
      linarith [(abs_le.mp ha').2]
    set na := ⌊(a - (x0 - t)) / (t / 3)⌋₊
    set na' := ⌊(a' - (x0 - t)) / (t / 3)⌋₊
    set k := min 5 na
    have hk_a : (k : ℝ) ≤ (a - (x0 - t)) / (t / 3) ∧ (a - (x0 - t)) / (t / 3) ≤ (k : ℝ) + 1 := by
      by_cases h5 : na ≤ 5
      · have hk : k = na := min_eq_right h5
        rw [hk]
        exact ⟨Nat.floor_le hnn_a, le_of_lt (Nat.lt_floor_add_one _)⟩
      · have hk : k = 5 := min_eq_left (by omega)
        rw [hk]
        have hge5 : (5 : ℝ) ≤ (a - (x0 - t)) / (t / 3) := by
          have : (5 : ℕ) ≤ na := by omega
          exact le_trans (by exact_mod_cast this) (Nat.floor_le hnn_a)
        exact ⟨hge5, by norm_num; exact hup_a⟩
    have hk_a' : (k : ℝ) ≤ (a' - (x0 - t)) / (t / 3) ∧ (a' - (x0 - t)) / (t / 3) ≤ (k : ℝ) + 1 := by
      have hk_eq : k = min 5 na' := hEq
      by_cases h5 : na' ≤ 5
      · have hk : k = na' := hk_eq.trans (min_eq_right h5)
        rw [hk]
        exact ⟨Nat.floor_le hnn_a', le_of_lt (Nat.lt_floor_add_one _)⟩
      · have hk : k = 5 := hk_eq.trans (min_eq_left (by omega))
        rw [hk]
        have hge5 : (5 : ℝ) ≤ (a' - (x0 - t)) / (t / 3) := by
          have : (5 : ℕ) ≤ na' := by omega
          exact le_trans (by exact_mod_cast this) (Nat.floor_le hnn_a')
        exact ⟨hge5, by norm_num; exact hup_a'⟩
    have hdiff : |(a - (x0 - t)) / (t / 3) - (a' - (x0 - t)) / (t / 3)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hEq_div : (a - (x0 - t)) / (t / 3) - (a' - (x0 - t)) / (t / 3) = (a - a') / (t / 3) := by ring
    rw [hEq_div, abs_div, abs_of_pos (by positivity : 0 < t / 3), div_le_one (by positivity)] at hdiff
    exact hdiff
  -- Strip-index bucket function for level `jStar` when `hasInter` holds!
  -- Maps any point `(p, J, col)` with `|p.1 - p0.1| ≤ t`, `|p.2 - p0.2| ≤ t` to a bucket in `Option (Fin 34 ⊕ Fin 34)`
  -- such that equal bucket implies `(jStar ∈ J ↔ jStar ∈ J') ∧ (jStar ∈ J → col jStar = col' jStar)`!
  let interBucket (p : ℝ × ℝ) (J : Finset ℕ) (col : ℕ → ℕ) : Option (Fin 34 ⊕ Fin 34) :=
    if hI : hasInter then
      if hj : jStar ∈ J then
        if hH : p ∈ HStrip jStar (col jStar) then
          let q : ℤ := Classical.choose hH
          let qMin : ℤ := ⌊(p0.2 - t) / rSeq jStar⌋ - 1
          some (Sum.inl ⟨min 33 (q - qMin).toNat, by omega⟩)
        else if hV : p ∈ VStrip jStar (col jStar) then
          let q : ℤ := Classical.choose hV
          let qMin : ℤ := ⌊(p0.1 - t) / ((WSeq jStar : ℝ) * rSeq jStar)⌋ - 1
          some (Sum.inr ⟨min 33 (q - qMin).toNat, by omega⟩)
        else none
      else none
    else none
  -- Helper: integer strip index `q` for `q * s ≤ y ≤ (q + 1) * s` with `|y - y0| ≤ t` and `t / 16 < s`
  -- satisfies `qMin ≤ q ≤ qMin + 33` where `qMin = ⌊(y0 - t) / s⌋ - 1`!
  have hstrip_range : ∀ (y y0 s : ℝ) (q : ℤ), t / 16 < s → |y - y0| ≤ t →
      (q : ℝ) * s ≤ y → y ≤ ((q + 1 : ℤ) : ℝ) * s →
      ⌊(y0 - t) / s⌋ - 1 ≤ q ∧ q ≤ ⌊(y0 - t) / s⌋ - 1 + 33 := by
    intro y y0 s q hs hy hql hqu
    have hs_pos : 0 < s := by linarith
    have hq_lo : ⌊(y0 - t) / s⌋ - 1 ≤ q := by
      have h1 : (y0 - t) / s ≤ (q : ℝ) + 1 := by
        rw [div_le_iff₀ hs_pos]
        have hy1 := (abs_le.mp hy).1
        push_cast at hqu
        linarith
      have h2 : ⌊(y0 - t) / s⌋ ≤ q + 1 := Int.floor_le_iff.mpr (by push_cast; linarith)
      omega
    have hq_hi : q ≤ ⌊(y0 - t) / s⌋ - 1 + 33 := by
      have h1 : (q : ℝ) < (y0 - t) / s + 32 := by
        have h2t : 2 * t < 32 * s := by linarith
        have hy2 := (abs_le.mp hy).2
        have hqs : (q : ℝ) * s < (y0 - t) + 32 * s := by linarith
        rw [← lt_div_iff₀ hs_pos] at hqs
        have heq : ((y0 - t) + 32 * s) / s = (y0 - t) / s + 32 := by field_simp
        linarith
      have hfl : (y0 - t) / s < (⌊(y0 - t) / s⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hlt_cast : (q : ℝ) < ((⌊(y0 - t) / s⌋ + 33 : ℤ) : ℝ) := by push_cast; linarith
      have hlt_int : q < ⌊(y0 - t) / s⌋ + 33 := by exact_mod_cast hlt_cast
      omega
    exact ⟨hq_lo, hq_hi⟩
  -- Key property of `interBucket`: same bucket implies identical intermediate level choice!
  have hinter_agree : ∀ (p p' : ℝ × ℝ) (J J' : Finset ℕ) (col col' : ℕ → ℕ),
      IsValidTuple p J col → IsValidTuple p' J' col' →
      |p.1 - p0.1| ≤ t → |p.2 - p0.2| ≤ t → |p'.1 - p0.1| ≤ t → |p'.2 - p0.2| ≤ t →
      hasInter → interBucket p J col = interBucket p' J' col' →
      (jStar ∈ J ↔ jStar ∈ J') ∧ (jStar ∈ J → col jStar = col' jStar) := by
    intro p p' J J' col col' hv hv' hp1 hp2 hp'1 hp'2 hI hEq
    have hjStar_spec : t / 16 < rSeq jStar ∧ rSeq jStar ≤ t := by
      dsimp [jStar]; rw [dif_pos hI]; exact Classical.choose_spec hI
    have hval_or : ∀ (q : ℝ × ℝ) (K : Finset ℕ) (c : ℕ → ℕ),
        IsValidTuple q K c → jStar ∈ K → q ∈ HStrip jStar (c jStar) ∨ q ∈ VStrip jStar (c jStar) :=
      fun q K c hvk hk => (hvk jStar hk).2
    dsimp [interBucket] at hEq
    rw [if_pos hI, if_pos hI] at hEq
    by_cases hj : jStar ∈ J <;> by_cases hj' : jStar ∈ J'
    · rw [if_pos hj, if_pos hj'] at hEq
      refine ⟨by simp [hj, hj'], fun _ => ?_⟩
      rcases hval_or p J col hv hj with hH | hV
      · rw [dif_pos hH] at hEq
        by_cases hH' : p' ∈ HStrip jStar (col' jStar)
        · rw [dif_pos hH'] at hEq
          have hspec := Classical.choose_spec hH
          have hspec' := Classical.choose_spec hH'
          set q := Classical.choose hH
          set q' := Classical.choose hH'
          set qMin : ℤ := ⌊(p0.2 - t) / rSeq jStar⌋ - 1
          have hr1 := hstrip_range p.2 p0.2 (rSeq jStar) q hjStar_spec.1 hp2 hspec.2.1 hspec.2.2
          have hr2 := hstrip_range p'.2 p0.2 (rSeq jStar) q' hjStar_spec.1 hp'2 hspec'.2.1 hspec'.2.2
          have hvalEq : min 33 (q - qMin).toNat = min 33 (q' - qMin).toNat := by
            have := Option.some.inj hEq
            have := Sum.inl.inj this
            exact congrArg Fin.val this
          have hqeq : q = q' := by omega
          have hmod : (col jStar : ℤ) = (col' jStar : ℤ) := by rw [← hspec.1, ← hspec'.1, hqeq]
          exact_mod_cast hmod
        · have hV' : p' ∈ VStrip jStar (col' jStar) := (hval_or p' J' col' hv' hj').resolve_left hH'
          rw [dif_neg hH', dif_pos hV'] at hEq
          cases hEq
      · by_cases hH : p ∈ HStrip jStar (col jStar)
        · rw [dif_pos hH] at hEq
          by_cases hH' : p' ∈ HStrip jStar (col' jStar)
          · rw [dif_pos hH'] at hEq
            have hspec := Classical.choose_spec hH
            have hspec' := Classical.choose_spec hH'
            set q := Classical.choose hH
            set q' := Classical.choose hH'
            set qMin : ℤ := ⌊(p0.2 - t) / rSeq jStar⌋ - 1
            have hr1 := hstrip_range p.2 p0.2 (rSeq jStar) q hjStar_spec.1 hp2 hspec.2.1 hspec.2.2
            have hr2 := hstrip_range p'.2 p0.2 (rSeq jStar) q' hjStar_spec.1 hp'2 hspec'.2.1 hspec'.2.2
            have hvalEq : min 33 (q - qMin).toNat = min 33 (q' - qMin).toNat := by
              have := Option.some.inj hEq
              have := Sum.inl.inj this
              exact congrArg Fin.val this
            have hqeq : q = q' := by omega
            have hmod : (col jStar : ℤ) = (col' jStar : ℤ) := by rw [← hspec.1, ← hspec'.1, hqeq]
            exact_mod_cast hmod
          · have hV' : p' ∈ VStrip jStar (col' jStar) := (hval_or p' J' col' hv' hj').resolve_left hH'
            rw [dif_neg hH', dif_pos hV'] at hEq
            cases hEq
        · rw [dif_neg hH, dif_pos hV] at hEq
          by_cases hH' : p' ∈ HStrip jStar (col' jStar)
          · rw [dif_pos hH'] at hEq; cases hEq
          · have hV' : p' ∈ VStrip jStar (col' jStar) := (hval_or p' J' col' hv' hj').resolve_left hH'
            rw [dif_neg hH', dif_pos hV'] at hEq
            have hspec := Classical.choose_spec hV
            have hspec' := Classical.choose_spec hV'
            set q := Classical.choose hV
            set q' := Classical.choose hV'
            set s := (WSeq jStar : ℝ) * rSeq jStar
            have hs_gt : t / 16 < s := by
              have hW1 : (1 : ℝ) ≤ (WSeq jStar : ℝ) := by exact_mod_cast WSeq_pos jStar
              have hrp := rSeq_pos jStar
              nlinarith [hjStar_spec.1]
            set qMin : ℤ := ⌊(p0.1 - t) / s⌋ - 1
            have hr1 := hstrip_range p.1 p0.1 s q hs_gt hp1 hspec.2.1 hspec.2.2
            have hr2 := hstrip_range p'.1 p0.1 s q' hs_gt hp'1 hspec'.2.1 hspec'.2.2
            have hvalEq : min 33 (q - qMin).toNat = min 33 (q' - qMin).toNat := by
              have := Option.some.inj hEq
              have := Sum.inr.inj this
              exact congrArg Fin.val this
            have hqeq : q = q' := by omega
            have hmod : (col jStar : ℤ) = (col' jStar : ℤ) := by rw [← hspec.1, ← hspec'.1, hqeq]
            exact_mod_cast hmod
    · rw [if_pos hj, if_neg hj'] at hEq
      rcases hval_or p J col hv hj with hH | hV
      · rw [dif_pos hH] at hEq; cases hEq
      · by_cases hH : p ∈ HStrip jStar (col jStar)
        · rw [dif_pos hH] at hEq; cases hEq
        · rw [dif_neg hH, dif_pos hV] at hEq; cases hEq
    · rw [if_neg hj, if_pos hj'] at hEq
      rcases hval_or p' J' col' hv' hj' with hH' | hV'
      · rw [dif_pos hH'] at hEq; cases hEq
      · by_cases hH' : p' ∈ HStrip jStar (col' jStar)
        · rw [dif_pos hH'] at hEq; cases hEq
        · rw [dif_neg hH', dif_pos hV'] at hEq; cases hEq
    · exact ⟨by simp [hj, hj'], fun h => absurd h hj⟩
  -- Total bucket type `B := (Fin 6 × Fin 6) × Option (Fin 34 ⊕ Fin 34)` has cardinality `36 * 69 = 2484`!
  let B := (Fin 6 × Fin 6) × Option (Fin 34 ⊕ Fin 34)
  have hB_card : Fintype.card B = 2484 := by
    dsimp [B]; simp
  -- For any `z ∈ langPlautSet`, assign its canonical bucket via `hChoice`
  let bucketOf (z : H2) : B :=
    if hz : z ∈ langPlautSet then
      let w := Classical.choose (hChoice z hz)
      (cellIdx w.1, interBucket w.1 w.2.1 w.2.2)
    else ((⟨0, by omega⟩, ⟨0, by omega⟩), none)
  -- Nonempty buckets intersecting `Metric.closedBall (embedPoint p0 J0 col0) t ∩ langPlautSet`
  let nonEmptyBuckets : Finset B :=
    Finset.univ.filter (fun b : B => ∃ z ∈ langPlautSet, dist z (embedPoint p0 J0 col0) ≤ t ∧ bucketOf z = b)
  let rep (b : B) : H2 :=
    if hb : ∃ z ∈ langPlautSet, dist z (embedPoint p0 J0 col0) ≤ t ∧ bucketOf z = b then
      Classical.choose hb
    else embedPoint p0 J0 col0
  let C : Finset H2 := nonEmptyBuckets.image rep
  refine ⟨C, ?_, ?_, ?_⟩
  · calc C.card ≤ nonEmptyBuckets.card := Finset.card_image_le
      _ ≤ Fintype.card B := Finset.card_le_univ _
      _ = 2484 := hB_card
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
    have hb_ex := (Finset.mem_filter.mp hb).2
    dsimp [rep]; rw [dif_pos hb_ex]
    exact (Classical.choose_spec hb_ex).1
  · intro z hz hdist
    let b := bucketOf z
    have hb_ex : ∃ z' ∈ langPlautSet, dist z' (embedPoint p0 J0 col0) ≤ t ∧ bucketOf z' = b :=
      ⟨z, hz, hdist, rfl⟩
    have hb_mem : b ∈ nonEmptyBuckets := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_ex⟩
    refine ⟨rep b, Finset.mem_image.mpr ⟨b, hb_mem, rfl⟩, ?_⟩
    have hrep_spec : rep b ∈ langPlautSet ∧ dist (rep b) (embedPoint p0 J0 col0) ≤ t ∧ bucketOf (rep b) = b := by
      dsimp [rep]; rw [dif_pos hb_ex]; exact Classical.choose_spec hb_ex
    -- Extract witnesses for `z` and `z' := rep b`
    let w := Classical.choose (hChoice z hz)
    have hw := Classical.choose_spec (hChoice z hz)
    let w' := Classical.choose (hChoice (rep b) hrep_spec.1)
    have hw' := Classical.choose_spec (hChoice (rep b) hrep_spec.1)
    have hbuck_eq : (cellIdx w.1, interBucket w.1 w.2.1 w.2.2) =
        (cellIdx w'.1, interBucket w'.1 w'.2.1 w'.2.2) := by
      have h1 : bucketOf z = (cellIdx w.1, interBucket w.1 w.2.1 w.2.2) := by
        dsimp [bucketOf]; rw [dif_pos hz]
      have h2 : bucketOf (rep b) = (cellIdx w'.1, interBucket w'.1 w'.2.1 w'.2.2) := by
        dsimp [bucketOf]; rw [dif_pos hrep_spec.1]
      rw [← h1, ← h2, hrep_spec.2.2]
    have hbp := ball_props_embedPoint ht w (hw.2 ▸ hdist)
    have hbp' := ball_props_embedPoint ht w' (hw'.2 ▸ hrep_spec.2.1)
    -- Bound base coordinate differences by `t / 3`
    have hdx : |w.1.1 - w'.1.1| ≤ t / 3 :=
      hcell_close w.1.1 w'.1.1 p0.1 hbp.1 hbp'.1 (congrArg (fun x => x.1.1.val) hbuck_eq)
    have hdy : |w.1.2 - w'.1.2| ≤ t / 3 :=
      hcell_close w.1.2 w'.1.2 p0.2 hbp.2.1 hbp'.2.1 (congrArg (fun x => x.1.2.val) hbuck_eq)
    -- Show every level `j ∈ w.2.1 ∪ w'.2.1` with `rSeq j > t / 16` contributes `0`!
    rw [hw.2, hw'.2]
    have hsq_bound : dist (embedPoint w.1 w.2.1 w.2.2) (embedPoint w'.1 w'.2.1 w'.2.2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [dist_sq_embedPoint]
      let S_fine : Finset ℕ := (w.2.1 ∪ w'.2.1).filter (fun j => rSeq j ≤ t / 16)
      have hsum_fine : ∑ j ∈ w.2.1 ∪ w'.2.1,
          (if j ∈ w.2.1 ∧ j ∈ w'.2.1 then (if w.2.2 j = w'.2.2 j then (0 : ℝ) else 2 * rSeq j ^ 2) else rSeq j ^ 2) ≤
          ∑ j ∈ S_fine, 2 * rSeq j ^ 2 := by
        have hsub : ∑ j ∈ w.2.1 ∪ w'.2.1,
            (if j ∈ w.2.1 ∧ j ∈ w'.2.1 then (if w.2.2 j = w'.2.2 j then (0 : ℝ) else 2 * rSeq j ^ 2) else rSeq j ^ 2) =
            ∑ j ∈ S_fine,
            (if j ∈ w.2.1 ∧ j ∈ w'.2.1 then (if w.2.2 j = w'.2.2 j then (0 : ℝ) else 2 * rSeq j ^ 2) else rSeq j ^ 2) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro j hjU hjnot
          have hgt : t / 16 < rSeq j := by
            by_contra hle; push Not at hle
            exact hjnot (Finset.mem_filter.mpr ⟨hjU, hle⟩)
          by_cases hbig : t < rSeq j
          · have h1 := hbp.2.2 j hbig
            have h2 := hbp'.2.2 j hbig
            by_cases hA : j ∈ w.2.1
            · have hB : j ∈ w'.2.1 := h2.1.mpr (h1.1.mp hA)
              have hc : w.2.2 j = w'.2.2 j := (h1.2 hA).trans (h2.2 hB).symm
              simp [hA, hB, hc]
            · have hB : j ∉ w'.2.1 := fun h => hA (h1.1.mpr (h2.1.mp h))
              exfalso; rcases Finset.mem_union.mp hjU with h | h <;> tauto
          · push Not at hbig
            have hI : hasInter := ⟨j, hgt, hbig⟩
            have hj_eq : j = jStar := by
              have hspec : t / 16 < rSeq jStar ∧ rSeq jStar ≤ t := by
                dsimp [jStar]; rw [dif_pos hI]; exact Classical.choose_spec hI
              exact hInter_uniq j jStar ⟨hgt, hbig⟩ hspec
            have hag := hinter_agree w.1 w'.1 w.2.1 w'.2.1 w.2.2 w'.2.2 hw.1 hw'.1
              hbp.1 hbp.2.1 hbp'.1 hbp'.2.1 hI (congrArg Prod.snd hbuck_eq)
            rw [hj_eq] at hjU ⊢
            by_cases hA : jStar ∈ w.2.1
            · have hB : jStar ∈ w'.2.1 := hag.1.mp hA
              have hc : w.2.2 jStar = w'.2.2 jStar := hag.2 hA
              simp [hA, hB, hc]
            · have hB : jStar ∉ w'.2.1 := fun h => hA (hag.1.mpr h)
              exfalso; rcases Finset.mem_union.mp hjU with h | h <;> tauto
        rw [hsub]
        refine Finset.sum_le_sum (fun j _ => ?_)
        split_ifs
        · exact mul_nonneg (by norm_num) (sq_nonneg (rSeq j))
        · exact le_refl _
        · linarith only [sq_nonneg (rSeq j)]
      have htail := fine_tail_bound ht S_fine (fun j hj => (Finset.mem_filter.mp hj).2)
      have hdx2 : (w.1.1 - w'.1.1) ^ 2 ≤ (t / 3) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
      have hdy2 : (w.1.2 - w'.1.2) ^ 2 ≤ (t / 3) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
      have hcoeff : (t / 3) ^ 2 + (t / 3) ^ 2 + (32 / 4095 : ℝ) * t ^ 2 ≤ (t / 2) ^ 2 := by
        have hdiff : (t / 2) ^ 2 - ((t / 3) ^ 2 + (t / 3) ^ 2 + (32 / 4095 : ℝ) * t ^ 2) = (327 / 16380 : ℝ) * t ^ 2 := by ring
        linarith only [hdiff, mul_nonneg (by norm_num : (0 : ℝ) ≤ 327 / 16380) (sq_nonneg t)]
      linarith only [hdx2, hdy2, hsum_fine, htail, hcoeff]
    have hnn1 : 0 ≤ dist (embedPoint w.1 w.2.1 w.2.2) (embedPoint w'.1 w'.2.1 w'.2.2) := dist_nonneg
    have hnn2 : 0 ≤ t / 2 := by linarith only [ht]
    exact le_of_sq_le_sq (by simpa [sq] using hsq_bound) hnn2

/-- Immediate corollary matching OpenAI's verbatim constant `76800` (`2484 ≤ 76800`). -/
theorem langPlautSet_doubling_76800 (z0 : H2) (hz0 : z0 ∈ langPlautSet) {t : ℝ} (ht : 0 < t) :
    ∃ C : Finset H2, C.card ≤ 76800 ∧ (∀ c ∈ C, c ∈ langPlautSet) ∧
      ∀ z ∈ langPlautSet, dist z z0 ≤ t → ∃ c ∈ C, dist z c ≤ t / 2 := by
  obtain ⟨C, hcard, hmem, hcov⟩ := langPlautSet_doubling_2484 z0 hz0 ht
  exact ⟨C, le_trans hcard (by norm_num), hmem, hcov⟩

end LangPlaut.Doubling
